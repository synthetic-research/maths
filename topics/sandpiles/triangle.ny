{` The triangle sandpile: two vertices, each joined to the other and to a sink.
   One toppling removes two grains locally and transfers one to the other vertex.
   The sink is implicit; every successful toppling loses one active grain. `}

def Nat : Type ≔ data [ zero. | suc. (_ : Nat) ]

def nat_add (a b : Nat) : Nat ≔ match b [
| zero. ↦ a
| suc. b ↦ suc. (nat_add a b)]

def Config : Type ≔ data [ pile. (a b : Nat) ]

def Move : Type ≔ data [ blocked. | moved. (_ : Config) ]

def fire_a (c : Config) : Move ≔ match c [
| pile. zero. _ ↦ blocked.
| pile. (suc. zero.) _ ↦ blocked.
| pile. (suc. (suc. a)) b ↦ moved. (pile. a (suc. b))]

def fire_b (c : Config) : Move ≔ match c [
| pile. _ zero. ↦ blocked.
| pile. _ (suc. zero.) ↦ blocked.
| pile. a (suc. (suc. b)) ↦ moved. (pile. (suc. a) b)]

def after_a (m : Move) : Move ≔ match m [
| blocked. ↦ blocked.
| moved. c ↦ fire_a c]

def after_b (m : Move) : Move ≔ match m [
| blocked. ↦ blocked.
| moved. c ↦ fire_b c]

{` Uniform local diamond: both orders are legal whenever both vertices
   initially have at least two grains. The endpoint is explicit. `}
def ab_endpoint (a b : Nat)
  : Id Move
      (after_b (fire_a (pile. (suc. (suc. a)) (suc. (suc. b)))))
      (moved. (pile. (suc. a) (suc. b)))
  ≔ refl _

def ba_endpoint (a b : Nat)
  : Id Move
      (after_a (fire_b (pile. (suc. (suc. a)) (suc. (suc. b)))))
      (moved. (pile. (suc. a) (suc. b)))
  ≔ refl _

def local_diamond (a b : Nat)
  : Id Move
      (after_b (fire_a (pile. (suc. (suc. a)) (suc. (suc. b)))))
      (after_a (fire_b (pile. (suc. (suc. a)) (suc. (suc. b)))))
  ≔ refl _

{` A deterministic, fuel-bounded stabiliser. Exhaustion is not stability. `}
def next (c : Config) : Move ≔ match (fire_a c) return _ [
| blocked. ↦ fire_b c
| moved. d ↦ moved. d]

def Outcome : Type ≔ data [ stable. (_ : Config) | exhausted. ]

def stabilise (fuel : Nat) (c : Config) : Outcome ≔ match fuel [
| zero. ↦ match (next c) return _ [
  | blocked. ↦ stable. c
  | moved. _ ↦ exhausted.]
| suc. k ↦ match (next c) return _ [
  | blocked. ↦ stable. c
  | moved. d ↦ stabilise k d]]

def example : Id Outcome (stabilise 2 (pile. 2 2)) (stable. (pile. 1 1))
  ≔ refl _

def insufficient_fuel
  : Id Outcome (stabilise 1 (pile. 2 2)) exhausted.
  ≔ refl _

def pile_add (c d : Config) : Config ≔ match c, d [
| pile. a b, pile. x y ↦ pile. (nat_add a x) (nat_add b y)]

{` Three recurrent representatives, with the identity at (1,1).
   Their table is checked against the actual toppling algorithm below. `}
def Recurrent : Type ≔ data [ neutral. | first. | second. ]

def represent (x : Recurrent) : Config ≔ match x [
| neutral. ↦ pile. 1 1
| first. ↦ pile. 1 0
| second. ↦ pile. 0 1]

def group_add (x y : Recurrent) : Recurrent ≔ match x, y [
| neutral., neutral. ↦ neutral.
| neutral., first. ↦ first.
| neutral., second. ↦ second.
| first., neutral. ↦ first.
| first., first. ↦ second.
| first., second. ↦ neutral.
| second., neutral. ↦ second.
| second., first. ↦ neutral.
| second., second. ↦ first.]

def group_inv (x : Recurrent) : Recurrent ≔ match x [
| neutral. ↦ neutral.
| first. ↦ second.
| second. ↦ first.]

{` Every entry agrees with addition followed by legal topplings;
   four units of fuel suffice for these nine inputs. `}
def group_add_realised (x y : Recurrent)
  : Id Outcome
      (stabilise 4 (pile_add (represent x) (represent y)))
      (stable. (represent (group_add x y)))
  ≔ match x, y [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ refl _
| neutral., second. ↦ refl _
| first., neutral. ↦ refl _
| first., first. ↦ refl _
| first., second. ↦ refl _
| second., neutral. ↦ refl _
| second., first. ↦ refl _
| second., second. ↦ refl _]

def left_unit (x : Recurrent)
  : Id Recurrent (group_add neutral. x) x
  ≔ match x [
| neutral. ↦ refl _
| first. ↦ refl _
| second. ↦ refl _]

def right_unit (x : Recurrent)
  : Id Recurrent (group_add x neutral.) x
  ≔ match x [
| neutral. ↦ refl _
| first. ↦ refl _
| second. ↦ refl _]

def left_inverse (x : Recurrent)
  : Id Recurrent (group_add (group_inv x) x) neutral.
  ≔ match x [
| neutral. ↦ refl _
| first. ↦ refl _
| second. ↦ refl _]

def right_inverse (x : Recurrent)
  : Id Recurrent (group_add x (group_inv x)) neutral.
  ≔ match x [
| neutral. ↦ refl _
| first. ↦ refl _
| second. ↦ refl _]

def commutative (x y : Recurrent)
  : Id Recurrent (group_add x y) (group_add y x)
  ≔ match x, y [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ refl _
| neutral., second. ↦ refl _
| first., neutral. ↦ refl _
| first., first. ↦ refl _
| first., second. ↦ refl _
| second., neutral. ↦ refl _
| second., first. ↦ refl _
| second., second. ↦ refl _]

def associative (x y z : Recurrent)
  : Id Recurrent (group_add (group_add x y) z) (group_add x (group_add y z))
  ≔ match x, y, z [
| neutral., neutral., neutral. ↦ refl _
| neutral., neutral., first. ↦ refl _
| neutral., neutral., second. ↦ refl _
| neutral., first., neutral. ↦ refl _
| neutral., first., first. ↦ refl _
| neutral., first., second. ↦ refl _
| neutral., second., neutral. ↦ refl _
| neutral., second., first. ↦ refl _
| neutral., second., second. ↦ refl _
| first., neutral., neutral. ↦ refl _
| first., neutral., first. ↦ refl _
| first., neutral., second. ↦ refl _
| first., first., neutral. ↦ refl _
| first., first., first. ↦ refl _
| first., first., second. ↦ refl _
| first., second., neutral. ↦ refl _
| first., second., first. ↦ refl _
| first., second., second. ↦ refl _
| second., neutral., neutral. ↦ refl _
| second., neutral., first. ↦ refl _
| second., neutral., second. ↦ refl _
| second., first., neutral. ↦ refl _
| second., first., first. ↦ refl _
| second., first., second. ↦ refl _
| second., second., neutral. ↦ refl _
| second., second., first. ↦ refl _
| second., second., second. ↦ refl _]

{` Single-grain additions preserve the recurrent subset. They realise
   translations by first and second respectively. `}
def add_a_realised (x : Recurrent)
  : Id Outcome (stabilise 4 (pile_add (represent x) (pile. 1 0)))
      (stable. (represent (group_add x first.)))
  ≔ group_add_realised x first.

def add_b_realised (x : Recurrent)
  : Id Outcome (stabilise 4 (pile_add (represent x) (pile. 0 1)))
      (stable. (represent (group_add x second.)))
  ≔ group_add_realised x second.

def empty_enters_recurrent
  : Id Outcome (stabilise 0 (pile_add (pile. 0 0) (pile. 1 0)))
      (stable. (represent first.))
  ≔ refl _
