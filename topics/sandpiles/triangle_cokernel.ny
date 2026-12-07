{` The triangle sandpile through the cokernel of its Laplacian.

The residue φ(a, b) = a + 2b mod 3 is the quotient map from ℤ² onto
ℤ²/Δℤ² ≅ ℤ/3 for the reduced Laplacian Δ = [[2, -1], [-1, 2]]. Both
topplings preserve it, and it determines every non-empty stable
configuration. From these two facts, for every configuration c: every
legal toppling sequence that ends in a stable configuration ends at the
closed-form result stab c, and the left-first schedule reaches it; the
stabiliser of triangle.ny returns stab c whenever its fuel is at least
the number of grains; the recurrent configurations are exactly the three
representatives; and the residue turns sandpile addition into addition
in ℤ/3. The rows of the adjugate of Δ, the weights 2a + b and a + 2b,
lift the residue to ℕ and count topplings: every legal sequence that ends
in a stable configuration topples each vertex the same number of times.

Statements use Narya's identity type Id. Every recursion is structural:
on a natural number, a word or a configuration. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/fin"
import "../../lib/zmod"
import "triangle"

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
  : Id Z3 (z3_add (z3_succ x) y) (z3_succ (z3_add x y))
  ≔ match y [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def z3_add_succ_right (x y : Z3)
  : Id Z3 (z3_add x (z3_succ y)) (z3_succ (z3_add x y))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_add_succ_succ_right (x y : Z3)
  : Id Z3 (z3_add x (z3_succ (z3_succ y))) (z3_succ (z3_succ (z3_add x y)))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_add_double_succ (x y : Z3)
  : Id Z3 (z3_add x (z3_double (z3_succ y)))
      (z3_succ (z3_succ (z3_add x (z3_double y))))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_topple_a (x y : Z3)
  : Id Z3 (z3_add (z3_succ (z3_succ x)) (z3_double y))
      (z3_add x (z3_double (z3_succ y)))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_topple_b (x y : Z3)
  : Id Z3 (z3_add x (z3_double (z3_succ (z3_succ y))))
      (z3_add (z3_succ x) (z3_double y))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

{` Addition in ℤ/3 is commutative, and adding t and then double t
adds nothing, so addition cancels. `}
def z3_add_comm (x y : Z3) : Id Z3 (z3_add x y) (z3_add y x) ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_add_double_cancel (x t : Z3)
  : Id Z3 (z3_add (z3_add x t) (z3_double t)) x
  ≔ match x, t [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_cancel_right (x y t : Z3) (p : Id Z3 (z3_add x t) (z3_add y t))
  : Id Z3 x y
  ≔ calc
  x
  = z3_add (z3_add x t) (z3_double t)
      by ← z3_add_double_cancel x t
  = z3_add (z3_add y t) (z3_double t)
      by ap (z ↦ z3_add z (z3_double t)) p
  = y
      by z3_add_double_cancel y t ∎

{` Z3 is the library's ℤ/3, Fin 3 with zmod_add 2 of lib/zmod.ny:
z3_fin and fin_z3 are mutually inverse, and z3_fin turns z3_add into
zmod_add 2. Through it, the residue of (a, b) is a + 2b reduced mod 3. `}
def z3_fin (x : Z3) : Fin 3 ≔ match x [
| z0. ↦ none.
| z1. ↦ some. none.
| z2. ↦ some. (some. none.)]

def fin_z3 (x : Fin 3) : Z3 ≔ match x [
| none. ↦ z0.
| some. none. ↦ z1.
| some. (some. none.) ↦ z2.
| some. (some. (some. e)) ↦ match e [ ]]

def fin_z3_fin (x : Z3) : Id Z3 (fin_z3 (z3_fin x)) x ≔ match x [
| z0. ↦ refl _
| z1. ↦ refl _
| z2. ↦ refl _]

def z3_fin_z3 (x : Fin 3) : Id (Fin 3) (z3_fin (fin_z3 x)) x ≔ match x [
| none. ↦ refl _
| some. none. ↦ refl _
| some. (some. none.) ↦ refl _
| some. (some. (some. e)) ↦ match e [ ]]

def z3_fin_succ (x : Z3)
  : Id (Fin 3) (z3_fin (z3_succ x)) (zmod_succ 2 (z3_fin x))
  ≔ match x [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def z3_fin_add (x y : Z3)
  : Id (Fin 3) (z3_fin (z3_add x y)) (zmod_add 2 (z3_fin x) (z3_fin y))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def z3_fin_mod3 (n : Nat) : Id (Fin 3) (z3_fin (mod3 n)) (zmod_of_nat 2 n)
  ≔ match n [
| zero. ↦ refl _
| suc. n ↦
    cat (Fin 3) (z3_fin (z3_succ (mod3 n))) (zmod_succ 2 (z3_fin (mod3 n)))
      (zmod_succ 2 (zmod_of_nat 2 n)) (z3_fin_succ (mod3 n))
      (ap (zmod_succ 2) (z3_fin_mod3 n))]

def z3_double_add (x : Z3) : Id Z3 (z3_double x) (z3_add x x) ≔ match x [
| z0. ↦ refl _
| z1. ↦ refl _
| z2. ↦ refl _]

def residue_fin (a b : Nat)
  : Id (Fin 3) (z3_fin (residue (pile. a b)))
      (zmod_of_nat 2 (nat_add a (nat_add b b)))
  ≔ calc
  z3_fin (z3_add (mod3 a) (z3_double (mod3 b)))
  = zmod_add 2 (z3_fin (mod3 a)) (z3_fin (z3_double (mod3 b)))
      by z3_fin_add (mod3 a) (z3_double (mod3 b))
  = zmod_add 2 (z3_fin (mod3 a)) (z3_fin (z3_add (mod3 b) (mod3 b)))
      by ap (t ↦ zmod_add 2 (z3_fin (mod3 a)) (z3_fin t))
           (z3_double_add (mod3 b))
  = zmod_add 2 (z3_fin (mod3 a))
      (zmod_add 2 (z3_fin (mod3 b)) (z3_fin (mod3 b)))
      by ap (zmod_add 2 (z3_fin (mod3 a))) (z3_fin_add (mod3 b) (mod3 b))
  = zmod_add 2 (zmod_of_nat 2 a)
      (zmod_add 2 (z3_fin (mod3 b)) (z3_fin (mod3 b)))
      by ap
           (t ↦
            zmod_add 2 t (zmod_add 2 (z3_fin (mod3 b)) (z3_fin (mod3 b))))
           (z3_fin_mod3 a)
  = zmod_add 2 (zmod_of_nat 2 a)
      (zmod_add 2 (zmod_of_nat 2 b) (zmod_of_nat 2 b))
      by ap (t ↦ zmod_add 2 (zmod_of_nat 2 a) (zmod_add 2 t t))
           (z3_fin_mod3 b)
  = zmod_add 2 (zmod_of_nat 2 a) (zmod_of_nat 2 (nat_add b b))
      by ← ap (zmod_add 2 (zmod_of_nat 2 a)) (zmod_of_nat_add 2 b b)
  = zmod_of_nat 2 (nat_add a (nat_add b b))
      by ← zmod_of_nat_add 2 a (nat_add b b) ∎

{` A grain at A adds one to the residue, and a grain at B adds two. `}
def residue_grain_a (a b : Nat)
  : Id Z3 (residue (pile. (suc. a) b)) (z3_succ (residue (pile. a b)))
  ≔ z3_add_succ_left (mod3 a) (z3_double (mod3 b))

def residue_grain_b (a b : Nat)
  : Id Z3 (residue (pile. a (suc. b)))
      (z3_succ (z3_succ (residue (pile. a b))))
  ≔ z3_add_double_succ (mod3 a) (mod3 b)

{` Both topplings preserve the residue. Toppling A moves two grains out of
A and one into B, which changes a + 2b by -2 + 2 = 0; toppling B changes
it by 1 - 4 = -3. `}
def residue_topple_a (a b : Nat)
  : Id Z3 (residue (pile. (suc. (suc. a)) b)) (residue (pile. a (suc. b)))
  ≔ z3_topple_a (mod3 a) (mod3 b)

def residue_topple_b (a b : Nat)
  : Id Z3 (residue (pile. a (suc. (suc. b)))) (residue (pile. (suc. a) b))
  ≔ z3_topple_b (mod3 a) (mod3 b)

{` The residue is additive. `}
def residue_add (c d : Config)
  : Id Z3 (residue (pile_add c d)) (z3_add (residue c) (residue d))
  ≔ match c, d [
| pile. a b, pile. zero. zero. ↦ refl _
| pile. a b, pile. zero. (suc. y) ↦ calc
    residue (pile. a (suc. (nat_add b y)))
    = z3_succ (z3_succ (residue (pile. a (nat_add b y))))
        by residue_grain_b a (nat_add b y)
    = z3_succ
        (z3_succ (z3_add (residue (pile. a b)) (residue (pile. 0 y))))
        by ap (z ↦ z3_succ (z3_succ z))
             (residue_add (pile. a b) (pile. 0 y))
    = z3_add (residue (pile. a b))
        (z3_succ (z3_succ (residue (pile. 0 y))))
        by ← z3_add_succ_succ_right (residue (pile. a b))
               (residue (pile. 0 y))
    = z3_add (residue (pile. a b)) (residue (pile. 0 (suc. y)))
        by ← ap (z3_add (residue (pile. a b))) (residue_grain_b 0 y) ∎
| pile. a b, pile. (suc. x) y ↦ calc
    residue (pile. (suc. (nat_add a x)) (nat_add b y))
    = z3_succ (residue (pile. (nat_add a x) (nat_add b y)))
        by residue_grain_a (nat_add a x) (nat_add b y)
    = z3_succ (z3_add (residue (pile. a b)) (residue (pile. x y)))
        by ap z3_succ (residue_add (pile. a b) (pile. x y))
    = z3_add (residue (pile. a b)) (z3_succ (residue (pile. x y)))
        by ← z3_add_succ_right (residue (pile. a b)) (residue (pile. x y))
    = z3_add (residue (pile. a b)) (residue (pile. (suc. x) y))
        by ← ap (z3_add (residue (pile. a b))) (residue_grain_a x y) ∎]

{` Legal toppling sequences. A sequence is a word in the two vertices; it
is legal from c when each vertex fires, in turn, with at least two
grains. Legality and the endpoint are computed by fire_a and fire_b of
triangle.ny, so no order is fixed. `}
def Vertex : Type ≔ data [ va. | vb. ]

def Word : Type ≔ List Vertex

def fire (v : Vertex) (c : Config) : Move ≔ match v [
| va. ↦ fire_a c
| vb. ↦ fire_b c]

def legal_bind (m : Move) (k : Config → Type) : Type ≔ match m [
| blocked. ↦ Empty
| moved. d ↦ k d]

def Legal (c : Config) (w : Word) : Type ≔ match w [
| nil. ↦ Unit
| cons. v w ↦ legal_bind (fire v c) (d ↦ Legal d w)]

def end_bind (c : Config) (m : Move) (k : Config → Config) : Config
  ≔ match m [ blocked. ↦ c | moved. d ↦ k d ]

def endpoint (c : Config) (w : Word) : Config ≔ match w [
| nil. ↦ c
| cons. v w ↦ end_bind c (fire v c) (d ↦ endpoint d w)]

{` A configuration is stable when no vertex can fire. `}
def Stable (c : Config) : Type
  ≔ (v : Vertex) → Legal c (cons. v nil.) → Empty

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
  : Id Config (stab (pile. a (suc. b)))
      (represent (classify (residue (pile. a (suc. b)))))
  ≔ match a [ zero. ↦ refl _ | suc. _ ↦ refl _ ]

{` A toppling does not change the closed-form result. `}
def stab_topple_a (a b : Nat)
  : Id Config (stab (pile. a (suc. b))) (stab (pile. (suc. (suc. a)) b))
  ≔ cat Config (stab (pile. a (suc. b)))
      (represent (classify (residue (pile. a (suc. b)))))
      (stab (pile. (suc. (suc. a)) b)) (stab_suc_b a b)
      (ap (x ↦ represent (classify x))
         (inv Z3 (residue (pile. (suc. (suc. a)) b))
            (residue (pile. a (suc. b))) (residue_topple_a a b)))

def stab_topple_b (a b : Nat)
  : Id Config (stab (pile. (suc. a) b)) (stab (pile. a (suc. (suc. b))))
  ≔ cat Config (stab (pile. (suc. a) b))
      (represent (classify (residue (pile. a (suc. (suc. b))))))
      (stab (pile. a (suc. (suc. b))))
      (ap (x ↦ represent (classify x))
         (inv Z3 (residue (pile. a (suc. (suc. b))))
            (residue (pile. (suc. a) b)) (residue_topple_b a b)))
      (inv Config (stab (pile. a (suc. (suc. b))))
         (represent (classify (residue (pile. a (suc. (suc. b))))))
         (stab_suc_b a (suc. b)))

{` A stable configuration is its own result, and every result is
stable. `}
def stab_fixed_from_stable (c : Config) (h : Stable c)
  : Id Config c (stab c)
  ≔ match c [
| pile. (suc. (suc. _)) _ ↦ match h va. () [ ]
| pile. zero. (suc. (suc. _)) ↦ match h vb. () [ ]
| pile. (suc. zero.) (suc. (suc. _)) ↦ match h vb. () [ ]
| pile. zero. zero. ↦ refl _
| pile. zero. (suc. zero.) ↦ refl _
| pile. (suc. zero.) zero. ↦ refl _
| pile. (suc. zero.) (suc. zero.) ↦ refl _]

def stable_represent (r : Recurrent) : Stable (represent r) ≔ match r [
| neutral. ↦ v l ↦ match v [ va. ↦ match l [ ] | vb. ↦ match l [ ] ]
| first. ↦ v l ↦ match v [ va. ↦ match l [ ] | vb. ↦ match l [ ] ]
| second. ↦ v l ↦ match v [ va. ↦ match l [ ] | vb. ↦ match l [ ] ]]

def stable_stab (c : Config) : Stable (stab c) ≔ match c [
| pile. zero. zero. ↦ v l ↦ match v [
  | va. ↦ match l [ ]
  | vb. ↦ match l [ ]]
| pile. zero. (suc. b) ↦
    stable_represent (classify (residue (pile. zero. (suc. b))))
| pile. (suc. a) b ↦
    stable_represent (classify (residue (pile. (suc. a) b)))]

{` Uniqueness: every legal toppling sequence that ends in a stable
configuration ends at stab c. The local diamond of triangle.ny is not
needed; the residue does the work. `}
def stab_from_legal (c : Config) (w : Word) (l : Legal c w)
  (h : Stable (endpoint c w))
  : Id Config (endpoint c w) (stab c)
  ≔ match w [
| nil. ↦ stab_fixed_from_stable c h
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      cat Config (endpoint (pile. a (suc. b)) w) (stab (pile. a (suc. b)))
        (stab (pile. (suc. (suc. a)) b))
        (stab_from_legal (pile. a (suc. b)) w l h) (stab_topple_a a b)
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      cat Config (endpoint (pile. (suc. a) b) w) (stab (pile. (suc. a) b))
        (stab (pile. a (suc. (suc. b))))
        (stab_from_legal (pile. (suc. a) b) w l h) (stab_topple_b a b)]]

def endpoint_eq_from_legal_stable (c : Config) (w0 w1 : Word)
  (l0 : Legal c w0) (h0 : Stable (endpoint c w0)) (l1 : Legal c w1)
  (h1 : Stable (endpoint c w1))
  : Id Config (endpoint c w0) (endpoint c w1)
  ≔ cat Config (endpoint c w0) (stab c) (endpoint c w1)
      (stab_from_legal c w0 l0 h0)
      (inv Config (endpoint c w1) (stab c) (stab_from_legal c w1 l1 h1))

{` Termination: each toppling sends exactly one grain to the sink, so
every legal sequence from c has exactly as many topplings as grains lost,
and none is longer than the number of grains. `}
def total (c : Config) : Nat ≔ match c [ pile. a b ↦ nat_add a b ]

def nat_add_suc_suc_left (x y : Nat)
  : Id Nat (nat_add (suc. (suc. x)) y) (suc. (suc. (nat_add x y)))
  ≔ cat Nat (nat_add (suc. (suc. x)) y) (suc. (nat_add (suc. x) y))
      (suc. (suc. (nat_add x y))) (nat_add_suc_left (suc. x) y)
      (suc. (nat_add_suc_left x y))

def total_topple_a (a b : Nat)
  : Id Nat (total (pile. (suc. (suc. a)) b))
      (suc. (total (pile. a (suc. b))))
  ≔ nat_add_suc_suc_left a b

def total_topple_b (a b : Nat)
  : Id Nat (total (pile. a (suc. (suc. b))))
      (suc. (total (pile. (suc. a) b)))
  ≔ suc.
      (inv Nat (nat_add (suc. a) b) (suc. (nat_add a b))
         (nat_add_suc_left a b))

def total_from_legal (c : Config) (w : Word) (l : Legal c w)
  : Id Nat (total c) (nat_add (total (endpoint c w)) (length Vertex w))
  ≔ match w [
| nil. ↦ refl _
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      cat Nat (total (pile. (suc. (suc. a)) b))
        (suc. (total (pile. a (suc. b))))
        (suc.
           (nat_add (total (endpoint (pile. a (suc. b)) w))
              (length Vertex w))) (total_topple_a a b)
        (suc. (total_from_legal (pile. a (suc. b)) w l))
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      cat Nat (total (pile. a (suc. (suc. b))))
        (suc. (total (pile. (suc. a) b)))
        (suc.
           (nat_add (total (endpoint (pile. (suc. a) b) w))
              (length Vertex w))) (total_topple_b a b)
        (suc. (total_from_legal (pile. (suc. a) b) w l))]]

def length_le_from_legal (c : Config) (w : Word) (l : Legal c w)
  : Le (length Vertex w) (total c)
  ≔ tr Nat (k ↦ Le (length Vertex w) k)
      (nat_add (total (endpoint c w)) (length Vertex w)) (total c)
      (inv Nat (total c) (nat_add (total (endpoint c w)) (length Vertex w))
         (total_from_legal c w l))
      (le_add_left (total (endpoint c w)) (length Vertex w))

{` Existence: the left-first schedule. Its recursion is on fuel; with fuel
at least the number of grains it is legal and reaches stab c. `}
def schedule (n : Nat) (c : Config) : Word ≔ match n [
| zero. ↦ nil.
| suc. n ↦ match c [
  | pile. (suc. (suc. a)) b ↦ cons. va. (schedule n (pile. a (suc. b)))
  | pile. zero. (suc. (suc. b)) ↦ cons. vb. (schedule n (pile. 1 b))
  | pile. (suc. zero.) (suc. (suc. b)) ↦ cons. vb. (schedule n (pile. 2 b))
  | pile. zero. zero. ↦ nil.
  | pile. zero. (suc. zero.) ↦ nil.
  | pile. (suc. zero.) zero. ↦ nil.
  | pile. (suc. zero.) (suc. zero.) ↦ nil.]]

def legal_schedule (n : Nat) (c : Config) : Legal c (schedule n c)
  ≔ match n [
| zero. ↦ ()
| suc. n ↦ match c [
  | pile. (suc. (suc. a)) b ↦ legal_schedule n (pile. a (suc. b))
  | pile. zero. (suc. (suc. b)) ↦ legal_schedule n (pile. 1 b)
  | pile. (suc. zero.) (suc. (suc. b)) ↦ legal_schedule n (pile. 2 b)
  | pile. zero. zero. ↦ ()
  | pile. zero. (suc. zero.) ↦ ()
  | pile. (suc. zero.) zero. ↦ ()
  | pile. (suc. zero.) (suc. zero.) ↦ ()]]

{` One toppling lowers the number of grains by one, so it uses one unit
of fuel. `}
def le_topple_a (a b n : Nat) (e : Le (total (pile. (suc. (suc. a)) b)) n)
  : Le (suc. (total (pile. a (suc. b)))) n
  ≔ le_from_id (total (pile. (suc. (suc. a)) b))
      (suc. (total (pile. a (suc. b)))) n (total_topple_a a b) e

def le_topple_b (a b n : Nat) (e : Le (total (pile. a (suc. (suc. b)))) n)
  : Le (suc. (total (pile. (suc. a) b))) n
  ≔ le_from_id (total (pile. a (suc. (suc. b))))
      (suc. (total (pile. (suc. a) b))) n (total_topple_b a b) e

def endpoint_schedule (n : Nat) (c : Config) (e : Le (total c) n)
  : Id Config (endpoint c (schedule n c)) (stab c)
  ≔ match c [
| pile. (suc. (suc. a)) b ↦ match n [
  | zero. ↦ match le_topple_a a b 0 e [ ]
  | suc. n ↦
      cat Config
        (endpoint (pile. a (suc. b)) (schedule n (pile. a (suc. b))))
        (stab (pile. a (suc. b))) (stab (pile. (suc. (suc. a)) b))
        (endpoint_schedule n (pile. a (suc. b))
           (le_topple_a a b (suc. n) e)) (stab_topple_a a b)]
| pile. zero. (suc. (suc. b)) ↦ match n [
  | zero. ↦ match le_topple_b 0 b 0 e [ ]
  | suc. n ↦
      cat Config (endpoint (pile. 1 b) (schedule n (pile. 1 b)))
        (stab (pile. 1 b)) (stab (pile. 0 (suc. (suc. b))))
        (endpoint_schedule n (pile. 1 b) (le_topple_b 0 b (suc. n) e))
        (stab_topple_b 0 b)]
| pile. (suc. zero.) (suc. (suc. b)) ↦ match n [
  | zero. ↦ match le_topple_b 1 b 0 e [ ]
  | suc. n ↦
      cat Config (endpoint (pile. 2 b) (schedule n (pile. 2 b)))
        (stab (pile. 2 b)) (stab (pile. 1 (suc. (suc. b))))
        (endpoint_schedule n (pile. 2 b) (le_topple_b 1 b (suc. n) e))
        (stab_topple_b 1 b)]
| pile. zero. zero. ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. zero. (suc. zero.) ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. (suc. zero.) zero. ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. (suc. zero.) (suc. zero.) ↦ match n [
  | zero. ↦ refl _
  | suc. _ ↦ refl _]]

def stab_word (c : Config) : Word ≔ schedule (total c) c

def legal_stab_word (c : Config) : Legal c (stab_word c)
  ≔ legal_schedule (total c) c

def endpoint_stab_word (c : Config)
  : Id Config (endpoint c (stab_word c)) (stab c)
  ≔ endpoint_schedule (total c) c (le_refl (total c))

def stable_endpoint_stab_word (c : Config)
  : Stable (endpoint c (stab_word c))
  ≔ tr Config Stable (stab c) (endpoint c (stab_word c))
      (inv Config (endpoint c (stab_word c)) (stab c)
         (endpoint_stab_word c)) (stable_stab c)

{` The stabiliser of triangle.ny returns stab c whenever its fuel is at
least the number of grains. `}
def stabilise_from_le (n : Nat) (c : Config) (e : Le (total c) n)
  : Id Outcome (stabilise n c) (stable. (stab c))
  ≔ match c [
| pile. (suc. (suc. a)) b ↦ match n [
  | zero. ↦ match le_topple_a a b 0 e [ ]
  | suc. n ↦
      cat Outcome (stabilise n (pile. a (suc. b)))
        (stable. (stab (pile. a (suc. b))))
        (stable. (stab (pile. (suc. (suc. a)) b)))
        (stabilise_from_le n (pile. a (suc. b))
           (le_topple_a a b (suc. n) e)) (stable. (stab_topple_a a b))]
| pile. zero. (suc. (suc. b)) ↦ match n [
  | zero. ↦ match le_topple_b 0 b 0 e [ ]
  | suc. n ↦
      cat Outcome (stabilise n (pile. 1 b)) (stable. (stab (pile. 1 b)))
        (stable. (stab (pile. 0 (suc. (suc. b)))))
        (stabilise_from_le n (pile. 1 b) (le_topple_b 0 b (suc. n) e))
        (stable. (stab_topple_b 0 b))]
| pile. (suc. zero.) (suc. (suc. b)) ↦ match n [
  | zero. ↦ match le_topple_b 1 b 0 e [ ]
  | suc. n ↦
      cat Outcome (stabilise n (pile. 2 b)) (stable. (stab (pile. 2 b)))
        (stable. (stab (pile. 1 (suc. (suc. b)))))
        (stabilise_from_le n (pile. 2 b) (le_topple_b 1 b (suc. n) e))
        (stable. (stab_topple_b 1 b))]
| pile. zero. zero. ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. zero. (suc. zero.) ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. (suc. zero.) zero. ↦ match n [ zero. ↦ refl _ | suc. _ ↦ refl _ ]
| pile. (suc. zero.) (suc. zero.) ↦ match n [
  | zero. ↦ refl _
  | suc. _ ↦ refl _]]

def stabilise_total (c : Config)
  : Id Outcome (stabilise (total c) c) (stable. (stab c))
  ≔ stabilise_from_le (total c) c (le_refl (total c))

{` The adjugate of Δ is [[2, 1], [1, 2]], and adj Δ · Δ = 3I. So the
weight 2a + b drops by exactly three when A topples and is unchanged when
B topples, and a + 2b the other way round. Reduced mod 3, a + 2b is the
residue. `}
def double (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ suc. (suc. (double n))]

def triple (n : Nat) : Nat ≔ match n [
| zero. ↦ zero.
| suc. n ↦ suc. (suc. (suc. (triple n)))]

def triple_injective (m n : Nat) (p : Id Nat (triple m) (triple n))
  : Id Nat m n
  ≔ match m, n [
| zero., zero. ↦ refl _
| zero., suc. n ↦ match no_zero_eq_suc (suc. (suc. (triple n))) p [ ]
| suc. m, zero. ↦ match no_suc_eq_zero (suc. (suc. (triple m))) p [ ]
| suc. m, suc. n ↦
    suc.
      (triple_injective m n
         (suc_injective (triple m) (triple n)
            (suc_injective (suc. (triple m)) (suc. (triple n))
               (suc_injective (suc. (suc. (triple m)))
                  (suc. (suc. (triple n))) p))))]

def weight_a (c : Config) : Nat ≔ match c [
| pile. a b ↦ nat_add b (double a)]

def weight_b (c : Config) : Nat ≔ match c [
| pile. a b ↦ nat_add a (double b)]

def z3_double_succ (x : Z3)
  : Id Z3 (z3_double (z3_succ x)) (z3_succ (z3_succ (z3_double x)))
  ≔ match x [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def mod3_double (n : Nat) : Id Z3 (mod3 (double n)) (z3_double (mod3 n))
  ≔ match n [
| zero. ↦ refl _
| suc. n ↦
    cat Z3 (z3_succ (z3_succ (mod3 (double n))))
      (z3_succ (z3_succ (z3_double (mod3 n))))
      (z3_double (z3_succ (mod3 n)))
      (ap (x ↦ z3_succ (z3_succ x)) (mod3_double n))
      (inv Z3 (z3_double (z3_succ (mod3 n)))
         (z3_succ (z3_succ (z3_double (mod3 n)))) (z3_double_succ (mod3 n)))]

def mod3_add (x y : Nat)
  : Id Z3 (mod3 (nat_add x y)) (z3_add (mod3 x) (mod3 y))
  ≔ match y [
| zero. ↦ refl _
| suc. y ↦
    cat Z3 (z3_succ (mod3 (nat_add x y)))
      (z3_succ (z3_add (mod3 x) (mod3 y)))
      (z3_add (mod3 x) (z3_succ (mod3 y))) (ap z3_succ (mod3_add x y))
      (inv Z3 (z3_add (mod3 x) (z3_succ (mod3 y)))
         (z3_succ (z3_add (mod3 x) (mod3 y)))
         (z3_add_succ_right (mod3 x) (mod3 y)))]

def residue_eq_weight_b (c : Config)
  : Id Z3 (residue c) (mod3 (weight_b c))
  ≔ match c [
| pile. a b ↦ calc
    z3_add (mod3 a) (z3_double (mod3 b))
    = z3_add (mod3 a) (mod3 (double b))
        by ← ap (z3_add (mod3 a)) (mod3_double b)
    = mod3 (nat_add a (double b))
        by ← mod3_add a (double b) ∎]

{` The number of topplings at a vertex in a sequence. `}
def hits (v u : Vertex) : Nat ≔ match v, u [
| va., va. ↦ 1
| va., vb. ↦ 0
| vb., va. ↦ 0
| vb., vb. ↦ 1]

def count (v : Vertex) (w : Word) : Nat ≔ match w [
| nil. ↦ 0
| cons. u w ↦ nat_add (count v w) (hits v u)]

def weight_a_from_legal (c : Config) (w : Word) (l : Legal c w)
  : Id Nat (weight_a c)
      (nat_add (weight_a (endpoint c w)) (triple (count va. w)))
  ≔ match w [
| nil. ↦ refl _
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      ap (n ↦ suc. (suc. (suc. n)))
        (cat Nat (suc. (nat_add b (double a)))
           (nat_add (suc. b) (double a))
           (nat_add (weight_a (endpoint (pile. a (suc. b)) w))
              (triple (count va. w)))
           (inv Nat (nat_add (suc. b) (double a))
              (suc. (nat_add b (double a))) (nat_add_suc_left b (double a)))
           (weight_a_from_legal (pile. a (suc. b)) w l))
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      cat Nat (nat_add (suc. (suc. b)) (double a))
        (suc. (suc. (nat_add b (double a))))
        (nat_add (weight_a (endpoint (pile. (suc. a) b) w))
           (triple (count va. w))) (nat_add_suc_suc_left b (double a))
        (weight_a_from_legal (pile. (suc. a) b) w l)]]

def weight_b_from_legal (c : Config) (w : Word) (l : Legal c w)
  : Id Nat (weight_b c)
      (nat_add (weight_b (endpoint c w)) (triple (count vb. w)))
  ≔ match w [
| nil. ↦ refl _
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      cat Nat (nat_add (suc. (suc. a)) (double b))
        (suc. (suc. (nat_add a (double b))))
        (nat_add (weight_b (endpoint (pile. a (suc. b)) w))
           (triple (count vb. w))) (nat_add_suc_suc_left a (double b))
        (weight_b_from_legal (pile. a (suc. b)) w l)
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      ap (n ↦ suc. (suc. (suc. n)))
        (cat Nat (suc. (nat_add a (double b)))
           (nat_add (suc. a) (double b))
           (nat_add (weight_b (endpoint (pile. (suc. a) b) w))
              (triple (count vb. w)))
           (inv Nat (nat_add (suc. a) (double b))
              (suc. (nat_add a (double b))) (nat_add_suc_left a (double b)))
           (weight_b_from_legal (pile. (suc. a) b) w l))]]

{` A weight that drops by three per toppling, and is the same at both
ends, counts the topplings. `}
def count_eq_from_weight (wt : Config → Nat) (c s0 s1 : Config)
  (k0 k1 : Nat) (p0 : Id Nat (wt c) (nat_add (wt s0) (triple k0)))
  (p1 : Id Nat (wt c) (nat_add (wt s1) (triple k1))) (q : Id Config s0 s1)
  : Id Nat k0 k1
  ≔ triple_injective k0 k1
      (nat_add_cancel_left (wt s0) (triple k0) (triple k1)
         (calc
            nat_add (wt s0) (triple k0)
            = wt c
                by ← p0
            = nat_add (wt s1) (triple k1)
                by p1
            = nat_add (wt s0) (triple k1)
                by ← ap (x ↦ nat_add (wt x) (triple k1)) q ∎))

{` Every legal sequence that ends in a stable configuration topples each
vertex the same number of times. `}
def count_eq_from_legal_stable (v : Vertex) (c : Config) (w0 w1 : Word)
  (l0 : Legal c w0) (h0 : Stable (endpoint c w0)) (l1 : Legal c w1)
  (h1 : Stable (endpoint c w1))
  : Id Nat (count v w0) (count v w1)
  ≔ match v [
| va. ↦
    count_eq_from_weight weight_a c (endpoint c w0) (endpoint c w1)
      (count va. w0) (count va. w1) (weight_a_from_legal c w0 l0)
      (weight_a_from_legal c w1 l1)
      (endpoint_eq_from_legal_stable c w0 w1 l0 h0 l1 h1)
| vb. ↦
    count_eq_from_weight weight_b c (endpoint c w0) (endpoint c w1)
      (count vb. w0) (count vb. w1) (weight_b_from_legal c w0 l0)
      (weight_b_from_legal c w1 l1)
      (endpoint_eq_from_legal_stable c w0 w1 l0 h0 l1 h1)]

{` Recurrence, as in the Markov chain that adds grains and stabilises:
every configuration can be brought to c by adding grains. `}
def IsRecurrent (c : Config) : Type
  ≔ (d : Config) → Pair Config (x ↦ Id Config (stab (pile_add d x)) c)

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
  : Id Z3 (z3_add x (z3_succ (mod3 (offset t x)))) t
  ≔ match t, x [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def classify_residue (r : Recurrent)
  : Id Recurrent (classify (residue (represent r))) r
  ≔ match r [ neutral. ↦ refl _ | first. ↦ refl _ | second. ↦ refl _ ]

def recurrent_represent (r : Recurrent) : IsRecurrent (represent r)
  ≔ d ↦ match d [
| pile. a b ↦
    let t : Z3 ≔ residue (represent r) in
    let o : Nat ≔ offset t (residue (pile. a b)) in
    (pile. (suc. o) 0,
     ap represent
       (calc
          classify (residue (pile. (suc. (nat_add a o)) b))
          = classify t
              by ap classify
                   (calc
                      residue (pile. (suc. (nat_add a o)) b)
                      = z3_add (residue (pile. a b)) (z3_succ (mod3 o))
                          by residue_add (pile. a b) (pile. (suc. o) 0)
                      = t
                          by offset_reaches t (residue (pile. a b)) ∎)
          = r
              by classify_residue r ∎))]

def represent_from_added (x c : Config)
  (p : Id Config (stab (pile_add (pile. 1 0) x)) c)
  : Pair Recurrent (r ↦ Id Config c (represent r))
  ≔ match x [
| pile. zero. y ↦
    let r : Recurrent ≔ classify (residue (pile. 1 (nat_add 0 y))) in
    (r, inv Config (represent r) c p)
| pile. (suc. x) y ↦
    let r : Recurrent
      ≔ classify (residue (pile. (suc. (nat_add 1 x)) (nat_add 0 y))) in
    (r, inv Config (represent r) c p)]

def represent_from_recurrent (c : Config) (h : IsRecurrent c)
  : Pair Recurrent (r ↦ Id Config c (represent r))
  ≔ represent_from_added (h (pile. 1 0) .fst) c (h (pile. 1 0) .snd)

def EmptyPileCode (c : Config) : Type ≔ match c [
| pile. zero. zero. ↦ Unit
| pile. zero. (suc. _) ↦ Empty
| pile. (suc. _) _ ↦ Empty]

def no_empty_represent (r : Recurrent)
  (p : Id Config (pile. 0 0) (represent r))
  : Empty
  ≔ match r [
| neutral. ↦ tr Config EmptyPileCode (pile. 0 0) (pile. 1 1) p ()
| first. ↦ tr Config EmptyPileCode (pile. 0 0) (pile. 1 0) p ()
| second. ↦ tr Config EmptyPileCode (pile. 0 0) (pile. 0 1) p ()]

def no_recurrent_empty (h : IsRecurrent (pile. 0 0)) : Empty
  ≔ no_empty_represent (represent_from_recurrent (pile. 0 0) h .fst)
      (represent_from_recurrent (pile. 0 0) h .snd)

{` The residue turns sandpile addition into addition in ℤ/3, for all
configurations, and on the three representatives it is a bijection onto
ℤ/3. So the recurrent group is ℤ/3, and triangle.ny's table is its
addition. `}
def residue_classify (t : Z3) : Id Z3 (residue (represent (classify t))) t
  ≔ match t [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def residue_stab (c : Config) : Id Z3 (residue (stab c)) (residue c)
  ≔ match c [
| pile. zero. zero. ↦ refl _
| pile. zero. (suc. b) ↦ residue_classify (residue (pile. zero. (suc. b)))
| pile. (suc. a) b ↦ residue_classify (residue (pile. (suc. a) b))]

def residue_oplus (c d : Config)
  : Id Z3 (residue (stab (pile_add c d))) (z3_add (residue c) (residue d))
  ≔ cat Z3 (residue (stab (pile_add c d))) (residue (pile_add c d))
      (z3_add (residue c) (residue d)) (residue_stab (pile_add c d))
      (residue_add c d)

def oplus_represent (x y : Recurrent)
  : Id Config (stab (pile_add (represent x) (represent y)))
      (represent (group_add x y))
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

def residue_group_add (x y : Recurrent)
  : Id Z3 (residue (represent (group_add x y)))
      (z3_add (residue (represent x)) (residue (represent y)))
  ≔ calc
  residue (represent (group_add x y))
  = residue (stab (pile_add (represent x) (represent y)))
      by ← ap residue (oplus_represent x y)
  = z3_add (residue (represent x)) (residue (represent y))
      by residue_oplus (represent x) (represent y) ∎
