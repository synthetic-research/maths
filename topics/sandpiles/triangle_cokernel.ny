{` The triangle sandpile through the cokernel of its Laplacian.
The residue φ(a, b) = a + 2b mod 3 is the quotient map from ℤ² onto
ℤ²/Δℤ² ≅ ℤ/3 for the reduced Laplacian Δ = [[2, -1], [-1, 2]]. Both
topplings preserve it, and it determines every non-empty stable
configuration. From these two facts, for every configuration c: every
legal toppling order that ends in a stable configuration ends at the
closed-form result stab c, and some order reaches it; the left-first
stabiliser of triangle.ny returns stab c whenever its fuel is at least the
number of grains; the recurrent configurations are exactly the three
representatives; and the residue turns sandpile addition into addition in
ℤ/3. The rows of the adjugate of Δ, the weights 2a + b and a + 2b, lift
the residue to ℕ and count topplings: every legal order that ends in a
stable configuration topples each vertex the same number of times. `}

import "triangle"

{` Equality as an inductive family, eliminated by matching: the proofs
below rewrite along it. Narya reserves ap as a degeneracy name, so
congruence is called cong. `}
section eq ≔

  def eq (A : Type) (a : A) : A → Type ≔ data [ rfl. : eq A a a ]

  def cat (A : Type) (x y z : A) (u : eq A x y) (v : eq A y z) : eq A x z
    ≔ match v [ rfl. ↦ u ]

  def inv (A : Type) (x y : A) (u : eq A x y) : eq A y x ≔ match u [
  | rfl. ↦ rfl.]

  def cong (A B : Type) (f : A → B) (x y : A) (u : eq A x y)
    : eq B (f x) (f y)
    ≔ match u [ rfl. ↦ rfl. ]

  def tr (A : Type) (P : A → Type) (x y : A) (u : eq A x y) (p : P x) : P y
    ≔ match u [ rfl. ↦ p ]

end

def eq ≔ eq.eq

def Empty : Type ≔ data []

def Unit : Type ≔ sig ()

def Pair (A : Type) (B : A → Type) : Type ≔ sig ( fst : A, snd : B fst )

def Sum (A B : Type) : Type ≔ data [ left. (_ : A) | right. (_ : B) ]

{` ℤ/3 and the residue. `}
def Z3 : Type ≔ data [ z0. | z1. | z2. ]

def z3_succ (x : Z3) : Z3 ≔ match x [ z0. ↦ z1. | z1. ↦ z2. | z2. ↦ z0. ]

def z3_add (x y : Z3) : Z3 ≔ match y [
| z0. ↦ x
| z1. ↦ z3_succ x
| z2. ↦ z3_succ (z3_succ x)]

def z3_double (x : Z3) : Z3 ≔ match x [ z0. ↦ z0. | z1. ↦ z2. | z2. ↦ z1. ]

def mod3 (n : Nat) : Z3 ≔ match n [
| zero. ↦ z0.
| suc. n ↦ z3_succ (mod3 n)]

def residue (c : Config) : Z3 ≔ match c [
| pile. a b ↦ z3_add (mod3 a) (z3_double (mod3 b))]

def z3_add_succ_left (x y : Z3)
  : eq Z3 (z3_add (z3_succ x) y) (z3_succ (z3_add x y))
  ≔ match y [ z0. ↦ rfl. | z1. ↦ rfl. | z2. ↦ rfl. ]

def z3_add_succ_right (x y : Z3)
  : eq Z3 (z3_add x (z3_succ y)) (z3_succ (z3_add x y))
  ≔ match x, y [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

def z3_add_succ_succ_right (x y : Z3)
  : eq Z3 (z3_add x (z3_succ (z3_succ y))) (z3_succ (z3_succ (z3_add x y)))
  ≔ match x, y [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

def z3_add_double_succ (x y : Z3)
  : eq Z3 (z3_add x (z3_double (z3_succ y)))
      (z3_succ (z3_succ (z3_add x (z3_double y))))
  ≔ match x, y [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

def z3_topple_a (x y : Z3)
  : eq Z3 (z3_add (z3_succ (z3_succ x)) (z3_double y))
      (z3_add x (z3_double (z3_succ y)))
  ≔ match x, y [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

def z3_topple_b (x y : Z3)
  : eq Z3 (z3_add x (z3_double (z3_succ (z3_succ y))))
      (z3_add (z3_succ x) (z3_double y))
  ≔ match x, y [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

{` The inductive step of residue_add, for f one or two successors. `}
def z3_shift (f : Z3 → Z3)
  (comm : (u w : Z3) → eq Z3 (z3_add u (f w)) (f (z3_add u w)))
  (r s u w q : Z3) (g1 : eq Z3 r (f s)) (ih : eq Z3 s (z3_add u w))
  (g2 : eq Z3 q (f w))
  : eq Z3 r (z3_add u q)
  ≔ eq.cat Z3 r (f (z3_add u w)) (z3_add u q)
      (eq.cat Z3 r (f s) (f (z3_add u w)) g1
         (eq.cong Z3 Z3 f s (z3_add u w) ih))
      (eq.cat Z3 (f (z3_add u w)) (z3_add u (f w)) (z3_add u q)
         (eq.inv Z3 (z3_add u (f w)) (f (z3_add u w)) (comm u w))
         (eq.cong Z3 Z3 (z ↦ z3_add u z) (f w) q (eq.inv Z3 q (f w) g2)))

{` A grain at A adds one to the residue, and a grain at B adds two. `}
def residue_grain_a (a b : Nat)
  : eq Z3 (residue (pile. (suc. a) b)) (z3_succ (residue (pile. a b)))
  ≔ z3_add_succ_left (mod3 a) (z3_double (mod3 b))

def residue_grain_b (a b : Nat)
  : eq Z3 (residue (pile. a (suc. b)))
      (z3_succ (z3_succ (residue (pile. a b))))
  ≔ z3_add_double_succ (mod3 a) (mod3 b)

{` Both topplings preserve the residue. Toppling A moves two grains out of
A and one into B, which changes a + 2b by -2 + 2 = 0; toppling B changes
it by 1 - 4 = -3. `}
def residue_topple_a (a b : Nat)
  : eq Z3 (residue (pile. (suc. (suc. a)) b)) (residue (pile. a (suc. b)))
  ≔ z3_topple_a (mod3 a) (mod3 b)

def residue_topple_b (a b : Nat)
  : eq Z3 (residue (pile. a (suc. (suc. b)))) (residue (pile. (suc. a) b))
  ≔ z3_topple_b (mod3 a) (mod3 b)

{` The residue is additive. `}
def residue_add (c d : Config)
  : eq Z3 (residue (pile_add c d)) (z3_add (residue c) (residue d))
  ≔ match c, d [
| pile. a b, pile. zero. zero. ↦ rfl.
| pile. a b, pile. zero. (suc. y) ↦
    z3_shift (z ↦ z3_succ (z3_succ z)) z3_add_succ_succ_right
      (residue (pile. a (suc. (nat_add b y))))
      (residue (pile. a (nat_add b y))) (residue (pile. a b))
      (residue (pile. 0 y)) (residue (pile. 0 (suc. y)))
      (residue_grain_b a (nat_add b y))
      (residue_add (pile. a b) (pile. 0 y)) (residue_grain_b 0 y)
| pile. a b, pile. (suc. x) y ↦
    z3_shift z3_succ z3_add_succ_right
      (residue (pile. (suc. (nat_add a x)) (nat_add b y)))
      (residue (pile. (nat_add a x) (nat_add b y))) (residue (pile. a b))
      (residue (pile. x y)) (residue (pile. (suc. x) y))
      (residue_grain_a (nat_add a x) (nat_add b y))
      (residue_add (pile. a b) (pile. x y)) (residue_grain_a x y)]

{` Legal toppling as a relation: a vertex with at least two grains sends
one to the other vertex and one to the sink. No order is fixed. `}
def Step : Config → Config → Type ≔ data [
| topple_a. (a b : Nat) : Step (pile. (suc. (suc. a)) b) (pile. a (suc. b))
| topple_b. (a b : Nat) : Step (pile. a (suc. (suc. b))) (pile. (suc. a) b) ]

{` Finite sequences of legal topplings. `}
def Reach : Config → Config → Type ≔ data [
| done. (c : Config) : Reach c c
| step. (c d e : Config) (s : Step c d) (r : Reach d e) : Reach c e ]

{` A configuration is stable when no vertex can topple. `}
def Stable (c : Config) : Type ≔ (d : Config) → Step c d → Empty

{` The relation is exactly what fire_a and fire_b of triangle.ny
compute. `}
def fire_from_step (c d : Config) (s : Step c d)
  : Sum (eq Move (fire_a c) (moved. d)) (eq Move (fire_b c) (moved. d))
  ≔ match s [ topple_a. _ _ ↦ left. rfl. | topple_b. _ _ ↦ right. rfl. ]

def MovedCode (m : Move) : Type ≔ match m [
| blocked. ↦ Empty
| moved. _ ↦ Unit]

def no_blocked_moved (d : Config) (p : eq Move blocked. (moved. d)) : Empty
  ≔ eq.tr Move MovedCode (moved. d) blocked.
      (eq.inv Move blocked. (moved. d) p) ()

def moved_or (c : Config) (m : Move) : Config ≔ match m [
| blocked. ↦ c
| moved. d ↦ d]

def moved_injective (c d : Config) (p : eq Move (moved. c) (moved. d))
  : eq Config c d
  ≔ eq.cong Move Config (moved_or c) (moved. c) (moved. d) p

def step_from_fire_a (c d : Config) (p : eq Move (fire_a c) (moved. d))
  : Step c d
  ≔ match c [
| pile. zero. _ ↦ match no_blocked_moved d p [ ]
| pile. (suc. zero.) _ ↦ match no_blocked_moved d p [ ]
| pile. (suc. (suc. a)) b ↦
    eq.tr Config (x ↦ Step (pile. (suc. (suc. a)) b) x) (pile. a (suc. b))
      d (moved_injective (pile. a (suc. b)) d p) (topple_a. a b)]

def step_from_fire_b (c d : Config) (p : eq Move (fire_b c) (moved. d))
  : Step c d
  ≔ match c [
| pile. _ zero. ↦ match no_blocked_moved d p [ ]
| pile. _ (suc. zero.) ↦ match no_blocked_moved d p [ ]
| pile. a (suc. (suc. b)) ↦
    eq.tr Config (x ↦ Step (pile. a (suc. (suc. b))) x) (pile. (suc. a) b)
      d (moved_injective (pile. (suc. a) b) d p) (topple_b. a b)]

{` Only a vertex holding two or more grains can topple. `}
def Loaded (c : Config) : Type ≔ match c [
| pile. (suc. (suc. _)) _ ↦ Unit
| pile. zero. (suc. (suc. _)) ↦ Unit
| pile. (suc. zero.) (suc. (suc. _)) ↦ Unit
| pile. zero. zero. ↦ Empty
| pile. zero. (suc. zero.) ↦ Empty
| pile. (suc. zero.) zero. ↦ Empty
| pile. (suc. zero.) (suc. zero.) ↦ Empty]

def loaded_from_step (c d : Config) (s : Step c d) : Loaded c ≔ match s [
| topple_a. _ _ ↦ ()
| topple_b. a _ ↦ match a [
  | zero. ↦ ()
  | suc. zero. ↦ ()
  | suc. (suc. _) ↦ ()]]

{` The stabiliser in closed form: the empty configuration is stable, and
any other configuration stabilises to the representative of its
residue. `}
def classify (x : Z3) : Recurrent ≔ match x [
| z0. ↦ neutral.
| z1. ↦ first.
| z2. ↦ second.]

def stab (c : Config) : Config ≔ match c [
| pile. zero. zero. ↦ pile. zero. zero.
| pile. zero. (suc. b) ↦
    represent (classify (residue (pile. zero. (suc. b))))
| pile. (suc. a) b ↦ represent (classify (residue (pile. (suc. a) b)))]

def stab_suc_b (a b : Nat)
  : eq Config (stab (pile. a (suc. b)))
      (represent (classify (residue (pile. a (suc. b)))))
  ≔ match a [ zero. ↦ rfl. | suc. _ ↦ rfl. ]

{` A toppling does not change the closed-form result. `}
def stab_eq_from_step (c d : Config) (s : Step c d)
  : eq Config (stab d) (stab c)
  ≔ match s [
| topple_a. a b ↦
    eq.cat Config (stab (pile. a (suc. b)))
      (represent (classify (residue (pile. a (suc. b)))))
      (stab (pile. (suc. (suc. a)) b)) (stab_suc_b a b)
      (eq.cong Z3 Config (x ↦ represent (classify x))
         (residue (pile. a (suc. b))) (residue (pile. (suc. (suc. a)) b))
         (eq.inv Z3 (residue (pile. (suc. (suc. a)) b))
            (residue (pile. a (suc. b))) (residue_topple_a a b)))
| topple_b. a b ↦
    eq.cat Config (stab (pile. (suc. a) b))
      (represent (classify (residue (pile. a (suc. (suc. b))))))
      (stab (pile. a (suc. (suc. b))))
      (eq.cong Z3 Config (x ↦ represent (classify x))
         (residue (pile. (suc. a) b)) (residue (pile. a (suc. (suc. b))))
         (eq.inv Z3 (residue (pile. a (suc. (suc. b))))
            (residue (pile. (suc. a) b)) (residue_topple_b a b)))
      (eq.inv Config (stab (pile. a (suc. (suc. b))))
         (represent (classify (residue (pile. a (suc. (suc. b))))))
         (stab_suc_b a (suc. b)))]

{` A stable configuration is its own result, and every result is stable. `}
def stab_fixed_from_stable (c : Config) (h : Stable c)
  : eq Config c (stab c)
  ≔ match c [
| pile. (suc. (suc. a)) b ↦ match h (pile. a (suc. b)) (topple_a. a b) [ ]
| pile. zero. (suc. (suc. b)) ↦ match h (pile. 1 b) (topple_b. 0 b) [ ]
| pile. (suc. zero.) (suc. (suc. b)) ↦
  match h (pile. 2 b) (topple_b. 1 b) [ ]
| pile. zero. zero. ↦ rfl.
| pile. zero. (suc. zero.) ↦ rfl.
| pile. (suc. zero.) zero. ↦ rfl.
| pile. (suc. zero.) (suc. zero.) ↦ rfl.]

def stable_represent (r : Recurrent) : Stable (represent r) ≔ match r [
| neutral. ↦ d s ↦ loaded_from_step (pile. 1 1) d s
| first. ↦ d s ↦ loaded_from_step (pile. 1 0) d s
| second. ↦ d s ↦ loaded_from_step (pile. 0 1) d s]

def stable_stab (c : Config) : Stable (stab c) ≔ match c [
| pile. zero. zero. ↦ d s ↦ loaded_from_step (pile. 0 0) d s
| pile. zero. (suc. b) ↦
    stable_represent (classify (residue (pile. zero. (suc. b))))
| pile. (suc. a) b ↦
    stable_represent (classify (residue (pile. (suc. a) b)))]

{` Uniqueness: every legal toppling order that ends in a stable
configuration ends at stab c. The local diamond of triangle.ny is not
needed; the residue does the work. `}
def stab_from_reach (c s : Config) (r : Reach c s) (h : Stable s)
  : eq Config s (stab c)
  ≔ match r [
| done. c0 ↦ stab_fixed_from_stable c0 h
| step. c0 d0 s0 t r0 ↦
    eq.cat Config s0 (stab d0) (stab c0) (stab_from_reach d0 s0 r0 h)
      (stab_eq_from_step c0 d0 t)]

def eq_from_reach_stable (c s0 s1 : Config) (r0 : Reach c s0)
  (h0 : Stable s0) (r1 : Reach c s1) (h1 : Stable s1)
  : eq Config s0 s1
  ≔ eq.cat Config s0 (stab c) s1 (stab_from_reach c s0 r0 h0)
      (eq.inv Config s1 (stab c) (stab_from_reach c s1 r1 h1))

{` Arithmetic on Nat. The nat_add of triangle.ny recurses on its second
argument. `}
def nat_add_suc_left (x y : Nat)
  : eq Nat (nat_add (suc. x) y) (suc. (nat_add x y))
  ≔ match y [
| zero. ↦ rfl.
| suc. y ↦
    eq.cong Nat Nat (n ↦ suc. n) (nat_add (suc. x) y) (suc. (nat_add x y))
      (nat_add_suc_left x y)]

def nat_add_suc_suc_left (x y : Nat)
  : eq Nat (nat_add (suc. (suc. x)) y) (suc. (suc. (nat_add x y)))
  ≔ eq.cat Nat (nat_add (suc. (suc. x)) y) (suc. (nat_add (suc. x) y))
      (suc. (suc. (nat_add x y))) (nat_add_suc_left (suc. x) y)
      (eq.cong Nat Nat (n ↦ suc. n) (nat_add (suc. x) y)
         (suc. (nat_add x y)) (nat_add_suc_left x y))

def nat_add_zero_left (n : Nat) : eq Nat (nat_add 0 n) n ≔ match n [
| zero. ↦ rfl.
| suc. n ↦
    eq.cong Nat Nat (m ↦ suc. m) (nat_add 0 n) n (nat_add_zero_left n)]

def nat_pred (n : Nat) : Nat ≔ match n [ zero. ↦ zero. | suc. n ↦ n ]

def suc_injective (m n : Nat) (p : eq Nat (suc. m) (suc. n)) : eq Nat m n
  ≔ eq.cong Nat Nat nat_pred (suc. m) (suc. n) p

def ZeroCode (n : Nat) : Type ≔ match n [ zero. ↦ Unit | suc. _ ↦ Empty ]

def no_suc_eq_zero (k : Nat) (p : eq Nat (suc. k) zero.) : Empty
  ≔ eq.tr Nat ZeroCode zero. (suc. k) (eq.inv Nat (suc. k) zero. p) ()

def nat_add_cancel_left (x m n : Nat)
  (p : eq Nat (nat_add x m) (nat_add x n))
  : eq Nat m n
  ≔ match x [
| zero. ↦
    eq.cat Nat m (nat_add 0 n) n
      (eq.cat Nat m (nat_add 0 m) (nat_add 0 n)
         (eq.inv Nat (nat_add 0 m) m (nat_add_zero_left m)) p)
      (nat_add_zero_left n)
| suc. x ↦
    nat_add_cancel_left x m n
      (suc_injective (nat_add x m) (nat_add x n)
         (eq.cat Nat (suc. (nat_add x m)) (nat_add (suc. x) m)
            (suc. (nat_add x n))
            (eq.inv Nat (nat_add (suc. x) m) (suc. (nat_add x m))
               (nat_add_suc_left x m))
            (eq.cat Nat (nat_add (suc. x) m) (nat_add (suc. x) n)
               (suc. (nat_add x n)) p (nat_add_suc_left x n))))]

def double (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ suc. (suc. (double n))]

def triple (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ suc. (suc. (suc. (triple n)))]

def triple_injective (m n : Nat) (p : eq Nat (triple m) (triple n))
  : eq Nat m n
  ≔ match m, n [
| zero., zero. ↦ rfl.
| zero., suc. n ↦
  match
    no_suc_eq_zero (suc. (suc. (triple n)))
      (eq.inv Nat zero. (suc. (suc. (suc. (triple n)))) p) [ ]
| suc. m, zero. ↦ match no_suc_eq_zero (suc. (suc. (triple m))) p [ ]
| suc. m, suc. n ↦
    eq.cong Nat Nat (k ↦ suc. k) m n
      (triple_injective m n
         (suc_injective (triple m) (triple n)
            (suc_injective (suc. (triple m)) (suc. (triple n))
               (suc_injective (suc. (suc. (triple m)))
                  (suc. (suc. (triple n))) p))))]

{` Fuel bounds: Le m n says that m is at most n. `}
def Le (m n : Nat) : Type ≔ match m, n [
| zero., _ ↦ Unit
| suc. _, zero. ↦ Empty
| suc. m, suc. n ↦ Le m n]

def le_refl (n : Nat) : Le n n ≔ match n [
| zero. ↦ ()
| suc. n ↦ le_refl n]

{` Each toppling sends exactly one grain to the sink, so the number of
grains bounds the length of every legal toppling order. `}
def total (c : Config) : Nat ≔ match c [ pile. a b ↦ nat_add a b ]

def total_from_step (c d : Config) (s : Step c d)
  : eq Nat (total c) (suc. (total d))
  ≔ match s [
| topple_a. a b ↦ nat_add_suc_suc_left a b
| topple_b. a b ↦
    eq.cong Nat Nat (n ↦ suc. n) (suc. (nat_add a b)) (nat_add (suc. a) b)
      (eq.inv Nat (nat_add (suc. a) b) (suc. (nat_add a b))
         (nat_add_suc_left a b))]

{` Termination: every legal toppling order from c has exactly as many
topplings as grains lost, so none is longer than the number of grains. `}
def reach_length (c s : Config) (r : Reach c s) : Nat ≔ match r [
| done. _ ↦ 0
| step. _ d0 s0 _ r0 ↦ suc. (reach_length d0 s0 r0)]

def total_from_reach (c s : Config) (r : Reach c s)
  : eq Nat (total c) (nat_add (total s) (reach_length c s r))
  ≔ match r [
| done. _ ↦ rfl.
| step. c0 d0 s0 t r0 ↦
    eq.cat Nat (total c0) (suc. (total d0))
      (suc. (nat_add (total s0) (reach_length d0 s0 r0)))
      (total_from_step c0 d0 t)
      (eq.cong Nat Nat (n ↦ suc. n) (total d0)
         (nat_add (total s0) (reach_length d0 s0 r0))
         (total_from_reach d0 s0 r0))]

def le_from_step (c d : Config) (t : Step c d) (n : Nat)
  (e : Le (total c) n)
  : Le (suc. (total d)) n
  ≔ eq.tr Nat (m ↦ Le m n) (total c) (suc. (total d))
      (total_from_step c d t) e

{` Existence: some legal toppling order reaches stab c. The recursion is on
fuel at least the number of grains, which each toppling lowers by one. `}
def reach_stab_from_le (n : Nat) (c : Config) (e : Le (total c) n)
  : Reach c (stab c)
  ≔ match c [
| pile. zero. zero. ↦ done. (pile. 0 0)
| pile. zero. (suc. zero.) ↦ done. (pile. 0 1)
| pile. (suc. zero.) zero. ↦ done. (pile. 1 0)
| pile. (suc. zero.) (suc. zero.) ↦ done. (pile. 1 1)
| pile. (suc. (suc. a)) b ↦
    reach_stab_via n (pile. (suc. (suc. a)) b) (pile. a (suc. b))
      (topple_a. a b) e
| pile. zero. (suc. (suc. b)) ↦
    reach_stab_via n (pile. 0 (suc. (suc. b))) (pile. 1 b) (topple_b. 0 b)
      e
| pile. (suc. zero.) (suc. (suc. b)) ↦
    reach_stab_via n (pile. 1 (suc. (suc. b))) (pile. 2 b) (topple_b. 1 b)
      e]

and reach_stab_via (n : Nat) (c d : Config) (t : Step c d)
  (e : Le (total c) n)
  : Reach c (stab c)
  ≔ match n [
| zero. ↦ match le_from_step c d t 0 e [ ]
| suc. n ↦
    step. c d (stab c) t
      (eq.tr Config (x ↦ Reach d x) (stab d) (stab c)
         (stab_eq_from_step c d t)
         (reach_stab_from_le n d (le_from_step c d t (suc. n) e)))]

def reach_stab (c : Config) : Reach c (stab c)
  ≔ reach_stab_from_le (total c) c (le_refl (total c))

{` The left-first stabiliser of triangle.ny returns stab c whenever its
fuel is at least the number of grains. In stabilise_via, next_eq says
that one unit of fuel performs the toppling t; at each call it holds by
computation. `}
def stabilise_from_le (n : Nat) (c : Config) (e : Le (total c) n)
  : eq Outcome (stabilise n c) (stable. (stab c))
  ≔ match c [
| pile. zero. zero. ↦ match n [ zero. ↦ rfl. | suc. _ ↦ rfl. ]
| pile. zero. (suc. zero.) ↦ match n [ zero. ↦ rfl. | suc. _ ↦ rfl. ]
| pile. (suc. zero.) zero. ↦ match n [ zero. ↦ rfl. | suc. _ ↦ rfl. ]
| pile. (suc. zero.) (suc. zero.) ↦ match n [
  | zero. ↦ rfl.
  | suc. _ ↦ rfl.]
| pile. (suc. (suc. a)) b ↦
    stabilise_via n (pile. (suc. (suc. a)) b) (pile. a (suc. b))
      (topple_a. a b) (_ ↦ rfl.) e
| pile. zero. (suc. (suc. b)) ↦
    stabilise_via n (pile. 0 (suc. (suc. b))) (pile. 1 b) (topple_b. 0 b)
      (_ ↦ rfl.) e
| pile. (suc. zero.) (suc. (suc. b)) ↦
    stabilise_via n (pile. 1 (suc. (suc. b))) (pile. 2 b) (topple_b. 1 b)
      (_ ↦ rfl.) e]

and stabilise_via (n : Nat) (c d : Config) (t : Step c d)
  (next_eq : (k : Nat) → eq Outcome (stabilise (suc. k) c) (stabilise k d))
  (e : Le (total c) n)
  : eq Outcome (stabilise n c) (stable. (stab c))
  ≔ match n [
| zero. ↦ match le_from_step c d t 0 e [ ]
| suc. n ↦
    eq.cat Outcome (stabilise (suc. n) c) (stabilise n d)
      (stable. (stab c)) (next_eq n)
      (eq.cat Outcome (stabilise n d) (stable. (stab d)) (stable. (stab c))
         (stabilise_from_le n d (le_from_step c d t (suc. n) e))
         (eq.cong Config Outcome (x ↦ stable. x) (stab d) (stab c)
            (stab_eq_from_step c d t)))]

def stabilise_total (c : Config)
  : eq Outcome (stabilise (total c) c) (stable. (stab c))
  ≔ stabilise_from_le (total c) c (le_refl (total c))

{` The adjugate of Δ is [[2, 1], [1, 2]], and adj Δ · Δ = 3I. So the
weight 2a + b drops by exactly three when A topples and is unchanged when B
topples, and a + 2b the other way round. Reduced mod 3, a + 2b is the
residue. `}
def weight_a (c : Config) : Nat ≔ match c [
| pile. a b ↦ nat_add b (double a)]

def weight_b (c : Config) : Nat ≔ match c [
| pile. a b ↦ nat_add a (double b)]

def z3_double_succ (x : Z3)
  : eq Z3 (z3_double (z3_succ x)) (z3_succ (z3_succ (z3_double x)))
  ≔ match x [ z0. ↦ rfl. | z1. ↦ rfl. | z2. ↦ rfl. ]

def mod3_double (n : Nat) : eq Z3 (mod3 (double n)) (z3_double (mod3 n))
  ≔ match n [
| zero. ↦ rfl.
| suc. n ↦
    eq.cat Z3 (z3_succ (z3_succ (mod3 (double n))))
      (z3_succ (z3_succ (z3_double (mod3 n))))
      (z3_double (z3_succ (mod3 n)))
      (eq.cong Z3 Z3 (x ↦ z3_succ (z3_succ x)) (mod3 (double n))
         (z3_double (mod3 n)) (mod3_double n))
      (eq.inv Z3 (z3_double (z3_succ (mod3 n)))
         (z3_succ (z3_succ (z3_double (mod3 n)))) (z3_double_succ (mod3 n)))]

def mod3_add (x y : Nat)
  : eq Z3 (mod3 (nat_add x y)) (z3_add (mod3 x) (mod3 y))
  ≔ match y [
| zero. ↦ rfl.
| suc. y ↦
    eq.cat Z3 (z3_succ (mod3 (nat_add x y)))
      (z3_succ (z3_add (mod3 x) (mod3 y)))
      (z3_add (mod3 x) (z3_succ (mod3 y)))
      (eq.cong Z3 Z3 z3_succ (mod3 (nat_add x y))
         (z3_add (mod3 x) (mod3 y)) (mod3_add x y))
      (eq.inv Z3 (z3_add (mod3 x) (z3_succ (mod3 y)))
         (z3_succ (z3_add (mod3 x) (mod3 y)))
         (z3_add_succ_right (mod3 x) (mod3 y)))]

def residue_eq_weight_b (c : Config)
  : eq Z3 (residue c) (mod3 (weight_b c))
  ≔ match c [
| pile. a b ↦
    eq.inv Z3 (mod3 (nat_add a (double b)))
      (z3_add (mod3 a) (z3_double (mod3 b)))
      (eq.cat Z3 (mod3 (nat_add a (double b)))
         (z3_add (mod3 a) (mod3 (double b)))
         (z3_add (mod3 a) (z3_double (mod3 b))) (mod3_add a (double b))
         (eq.cong Z3 Z3 (x ↦ z3_add (mod3 a) x) (mod3 (double b))
            (z3_double (mod3 b)) (mod3_double b)))]

{` The number of topplings at each vertex in a legal toppling order. `}
def at_a (c d : Config) (t : Step c d) : Nat ≔ match t [
| topple_a. _ _ ↦ 1
| topple_b. _ _ ↦ 0]

def at_b (c d : Config) (t : Step c d) : Nat ≔ match t [
| topple_a. _ _ ↦ 0
| topple_b. _ _ ↦ 1]

def topplings_a (c s : Config) (r : Reach c s) : Nat ≔ match r [
| done. _ ↦ 0
| step. c0 d0 s0 t r0 ↦ nat_add (topplings_a d0 s0 r0) (at_a c0 d0 t)]

def topplings_b (c s : Config) (r : Reach c s) : Nat ≔ match r [
| done. _ ↦ 0
| step. c0 d0 s0 t r0 ↦ nat_add (topplings_b d0 s0 r0) (at_b c0 d0 t)]

def weight_a_step (c d s : Config) (t : Step c d) (k : Nat)
  (ih : eq Nat (weight_a d) (nat_add (weight_a s) (triple k)))
  : eq Nat (weight_a c)
      (nat_add (weight_a s) (triple (nat_add k (at_a c d t))))
  ≔ match t [
| topple_a. a b ↦
    eq.cong Nat Nat (n ↦ suc. (suc. (suc. n)))
      (suc. (nat_add b (double a))) (nat_add (weight_a s) (triple k))
      (eq.cat Nat (suc. (nat_add b (double a)))
         (nat_add (suc. b) (double a)) (nat_add (weight_a s) (triple k))
         (eq.inv Nat (nat_add (suc. b) (double a))
            (suc. (nat_add b (double a))) (nat_add_suc_left b (double a)))
         ih)
| topple_b. a b ↦
    eq.cat Nat (nat_add (suc. (suc. b)) (double a))
      (suc. (suc. (nat_add b (double a))))
      (nat_add (weight_a s) (triple k)) (nat_add_suc_suc_left b (double a))
      ih]

def weight_b_step (c d s : Config) (t : Step c d) (k : Nat)
  (ih : eq Nat (weight_b d) (nat_add (weight_b s) (triple k)))
  : eq Nat (weight_b c)
      (nat_add (weight_b s) (triple (nat_add k (at_b c d t))))
  ≔ match t [
| topple_a. a b ↦
    eq.cat Nat (nat_add (suc. (suc. a)) (double b))
      (suc. (suc. (nat_add a (double b))))
      (nat_add (weight_b s) (triple k)) (nat_add_suc_suc_left a (double b))
      ih
| topple_b. a b ↦
    eq.cong Nat Nat (n ↦ suc. (suc. (suc. n)))
      (suc. (nat_add a (double b))) (nat_add (weight_b s) (triple k))
      (eq.cat Nat (suc. (nat_add a (double b)))
         (nat_add (suc. a) (double b)) (nat_add (weight_b s) (triple k))
         (eq.inv Nat (nat_add (suc. a) (double b))
            (suc. (nat_add a (double b))) (nat_add_suc_left a (double b)))
         ih)]

def weight_a_from_reach (c s : Config) (r : Reach c s)
  : eq Nat (weight_a c) (nat_add (weight_a s) (triple (topplings_a c s r)))
  ≔ match r [
| done. _ ↦ rfl.
| step. c0 d0 s0 t r0 ↦
    weight_a_step c0 d0 s0 t (topplings_a d0 s0 r0)
      (weight_a_from_reach d0 s0 r0)]

def weight_b_from_reach (c s : Config) (r : Reach c s)
  : eq Nat (weight_b c) (nat_add (weight_b s) (triple (topplings_b c s r)))
  ≔ match r [
| done. _ ↦ rfl.
| step. c0 d0 s0 t r0 ↦
    weight_b_step c0 d0 s0 t (topplings_b d0 s0 r0)
      (weight_b_from_reach d0 s0 r0)]

{` A weight that drops by three per toppling, and is the same at both
ends, counts the topplings. `}
def topplings_eq_from_weight (w : Config → Nat) (c s0 s1 : Config)
  (k0 k1 : Nat) (p0 : eq Nat (w c) (nat_add (w s0) (triple k0)))
  (p1 : eq Nat (w c) (nat_add (w s1) (triple k1))) (q : eq Config s0 s1)
  : eq Nat k0 k1
  ≔ triple_injective k0 k1
      (nat_add_cancel_left (w s0) (triple k0) (triple k1)
         (eq.cat Nat (nat_add (w s0) (triple k0)) (w c)
            (nat_add (w s0) (triple k1))
            (eq.inv Nat (w c) (nat_add (w s0) (triple k0)) p0)
            (eq.cat Nat (w c) (nat_add (w s1) (triple k1))
               (nat_add (w s0) (triple k1)) p1
               (eq.cong Config Nat (x ↦ nat_add (w x) (triple k1)) s1 s0
                  (eq.inv Config s0 s1 q)))))

{` Every legal toppling order that ends in a stable configuration topples
each vertex the same number of times. `}
def topplings_a_eq_from_reach_stable (c s0 s1 : Config) (r0 : Reach c s0)
  (h0 : Stable s0) (r1 : Reach c s1) (h1 : Stable s1)
  : eq Nat (topplings_a c s0 r0) (topplings_a c s1 r1)
  ≔ topplings_eq_from_weight weight_a c s0 s1 (topplings_a c s0 r0)
      (topplings_a c s1 r1) (weight_a_from_reach c s0 r0)
      (weight_a_from_reach c s1 r1)
      (eq_from_reach_stable c s0 s1 r0 h0 r1 h1)

def topplings_b_eq_from_reach_stable (c s0 s1 : Config) (r0 : Reach c s0)
  (h0 : Stable s0) (r1 : Reach c s1) (h1 : Stable s1)
  : eq Nat (topplings_b c s0 r0) (topplings_b c s1 r1)
  ≔ topplings_eq_from_weight weight_b c s0 s1 (topplings_b c s0 r0)
      (topplings_b c s1 r1) (weight_b_from_reach c s0 r0)
      (weight_b_from_reach c s1 r1)
      (eq_from_reach_stable c s0 s1 r0 h0 r1 h1)

{` Recurrence, as in the Markov chain that adds grains and stabilises:
every configuration can be brought to c by adding grains. `}
def IsRecurrent (c : Config) : Type
  ≔ (d : Config) → Pair Config (x ↦ eq Config (stab (pile_add d x)) c)

def offset (t x : Z3) : Nat ≔ match t, x [
| z0., z0. ↦ 2
| z0., z1. ↦ 1
| z0., z2. ↦ 0
| z1., z0. ↦ 0
| z1., z1. ↦ 2
| z1., z2. ↦ 1
| z2., z0. ↦ 1
| z2., z1. ↦ 0
| z2., z2. ↦ 2]

def offset_reaches (t x : Z3)
  : eq Z3 (z3_add x (z3_succ (mod3 (offset t x)))) t
  ≔ match t, x [
| z0., z0. ↦ rfl.
| z0., z1. ↦ rfl.
| z0., z2. ↦ rfl.
| z1., z0. ↦ rfl.
| z1., z1. ↦ rfl.
| z1., z2. ↦ rfl.
| z2., z0. ↦ rfl.
| z2., z1. ↦ rfl.
| z2., z2. ↦ rfl.]

def classify_residue (r : Recurrent)
  : eq Recurrent (classify (residue (represent r))) r
  ≔ match r [ neutral. ↦ rfl. | first. ↦ rfl. | second. ↦ rfl. ]

def recurrent_represent (r : Recurrent) : IsRecurrent (represent r)
  ≔ d ↦ match d [
| pile. a b ↦
    let t : Z3 ≔ residue (represent r) in
    let o : Nat ≔ offset t (residue (pile. a b)) in
    (pile. (suc. o) 0,
     eq.cong Recurrent Config represent
       (classify (residue (pile. (suc. (nat_add a o)) b))) r
       (eq.cat Recurrent
          (classify (residue (pile. (suc. (nat_add a o)) b))) (classify t)
          r
          (eq.cong Z3 Recurrent classify
             (residue (pile. (suc. (nat_add a o)) b)) t
             (eq.cat Z3 (residue (pile. (suc. (nat_add a o)) b))
                (z3_add (residue (pile. a b)) (z3_succ (mod3 o))) t
                (residue_add (pile. a b) (pile. (suc. o) 0))
                (offset_reaches t (residue (pile. a b)))))
          (classify_residue r)))]

def represent_from_added (x c : Config)
  (p : eq Config (stab (pile_add (pile. 1 0) x)) c)
  : Pair Recurrent (r ↦ eq Config c (represent r))
  ≔ match x [
| pile. zero. y ↦
    let r : Recurrent ≔ classify (residue (pile. 1 (nat_add 0 y))) in
    (r, eq.inv Config (represent r) c p)
| pile. (suc. x) y ↦
    let r : Recurrent
      ≔ classify (residue (pile. (suc. (nat_add 1 x)) (nat_add 0 y))) in
    (r, eq.inv Config (represent r) c p)]

def represent_from_recurrent (c : Config) (h : IsRecurrent c)
  : Pair Recurrent (r ↦ eq Config c (represent r))
  ≔ represent_from_added (h (pile. 1 0) .fst) c (h (pile. 1 0) .snd)

def EmptyPileCode (c : Config) : Type ≔ match c [
| pile. zero. zero. ↦ Unit
| pile. zero. (suc. _) ↦ Empty
| pile. (suc. _) _ ↦ Empty]

def no_empty_represent (r : Recurrent)
  (p : eq Config (pile. 0 0) (represent r))
  : Empty
  ≔ match r [
| neutral. ↦ eq.tr Config EmptyPileCode (pile. 0 0) (pile. 1 1) p ()
| first. ↦ eq.tr Config EmptyPileCode (pile. 0 0) (pile. 1 0) p ()
| second. ↦ eq.tr Config EmptyPileCode (pile. 0 0) (pile. 0 1) p ()]

def no_recurrent_empty (h : IsRecurrent (pile. 0 0)) : Empty
  ≔ no_empty_represent (represent_from_recurrent (pile. 0 0) h .fst)
      (represent_from_recurrent (pile. 0 0) h .snd)

{` The residue turns sandpile addition into addition in ℤ/3, for all
configurations, and on the three representatives it is a bijection onto
ℤ/3. So the recurrent group is ℤ/3, and triangle.ny's table is its
addition. `}
def residue_classify (t : Z3) : eq Z3 (residue (represent (classify t))) t
  ≔ match t [ z0. ↦ rfl. | z1. ↦ rfl. | z2. ↦ rfl. ]

def residue_stab (c : Config) : eq Z3 (residue (stab c)) (residue c)
  ≔ match c [
| pile. zero. zero. ↦ rfl.
| pile. zero. (suc. b) ↦ residue_classify (residue (pile. zero. (suc. b)))
| pile. (suc. a) b ↦ residue_classify (residue (pile. (suc. a) b))]

def residue_oplus (c d : Config)
  : eq Z3 (residue (stab (pile_add c d))) (z3_add (residue c) (residue d))
  ≔ eq.cat Z3 (residue (stab (pile_add c d))) (residue (pile_add c d))
      (z3_add (residue c) (residue d)) (residue_stab (pile_add c d))
      (residue_add c d)

def oplus_represent (x y : Recurrent)
  : eq Config (stab (pile_add (represent x) (represent y)))
      (represent (group_add x y))
  ≔ match x, y [
| neutral., neutral. ↦ rfl.
| neutral., first. ↦ rfl.
| neutral., second. ↦ rfl.
| first., neutral. ↦ rfl.
| first., first. ↦ rfl.
| first., second. ↦ rfl.
| second., neutral. ↦ rfl.
| second., first. ↦ rfl.
| second., second. ↦ rfl.]

def residue_group_add (x y : Recurrent)
  : eq Z3 (residue (represent (group_add x y)))
      (z3_add (residue (represent x)) (residue (represent y)))
  ≔ eq.cat Z3 (residue (represent (group_add x y)))
      (residue (stab (pile_add (represent x) (represent y))))
      (z3_add (residue (represent x)) (residue (represent y)))
      (eq.cong Config Z3 residue (represent (group_add x y))
         (stab (pile_add (represent x) (represent y)))
         (eq.inv Config (stab (pile_add (represent x) (represent y)))
            (represent (group_add x y)) (oplus_represent x y)))
      (residue_oplus (represent x) (represent y))
