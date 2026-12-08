{` The quadratic integers ℤ[φ] = {a + b φ : a, b ∈ ℤ}, and their order.

An element (a, b) of ZPhi stands for a + b φ, now with a and b integers.
Addition is coordinatewise, and as φ² = φ + 1, multiplication is
(a + b φ) (c + d φ) = (a c + b d) + (a d + b c + b d) φ. The other root
of t² = t + 1 is φ* = 1 − φ, and the conjugate of a + b φ is
(a + b φ)* = (a + b) − b φ (zphi_star), a ring homomorphism. Identities
in ℤ[φ] hold when they hold coordinatewise as identities between integer
polynomials, which int_eq decides by computation (zphi_eq); the ring
laws are proved that way.

The order is that of golden.ny, through positive and negative parts.
The parts x⁺ and x⁻ of x have natural coordinates and x = x⁺ − x⁻, so
x < y is the comparison x⁺ + y⁻ < y⁺ + x⁻ of golden.ny, and likewise
x ≤ y. Such a comparison of differences does not depend on how the
differences are written (phi_le_diff, phi_lt_diff), which gives
transitivity and compatibility with addition. The order is total,
decided by Euclid's algorithm (zphi_le_dec), and antisymmetric
(zphi_le_antisym), so any two elements compare in exactly one of three
ways (zphi_trichotomy). 1 and φ are positive.

As in golden.ny, a comparison is a certificate, which is data: ZPhiLe
and ZPhiLt are not propositions (zphi_le_not_prop, zphi_lt_not_prop). `}

import "prelude"
import "id"
import "nat"
import "arith"
import "hlevel"
import "int"
import "golden"

def ZPhi : Type ≔ Prod Int Int

def zphi_zero : ZPhi ≔ (pos. 0, pos. 0)

def zphi_one : ZPhi ≔ (pos. 1, pos. 0)

{` φ itself. `}
def zphi_phi : ZPhi ≔ (pos. 0, pos. 1)

def zphi_add (x y : ZPhi) : ZPhi ≔ (
  int_add (x .fst) (y .fst),
  int_add (x .snd) (y .snd))

def zphi_neg (x : ZPhi) : ZPhi ≔ (int_neg (x .fst), int_neg (x .snd))

def zphi_mul (x y : ZPhi) : ZPhi ≔ (
  int_add (int_mul (x .fst) (y .fst)) (int_mul (x .snd) (y .snd)),
  int_add (int_add (int_mul (x .fst) (y .snd)) (int_mul (x .snd) (y .fst)))
    (int_mul (x .snd) (y .snd)))

def zphi_star (x : ZPhi) : ZPhi ≔ (
  int_add (x .fst) (x .snd),
  int_neg (x .snd))

def phi_squared
  : Id ZPhi (zphi_mul zphi_phi zphi_phi) (zphi_add zphi_phi zphi_one)
  ≔ refl (zphi_add zphi_phi zphi_one)

def phi_star_squared
  : Id ZPhi (zphi_mul (zphi_star zphi_phi) (zphi_star zphi_phi))
      (zphi_add (zphi_star zphi_phi) zphi_one)
  ≔ refl (zphi_add (zphi_star zphi_phi) zphi_one)

{` Identities by computation. An expression for an element of ℤ[φ] is a
pair of integer expressions, one for each coordinate. `}
def ZExpr (n : Nat) : Type ≔ Prod (IExpr n) (IExpr n)

def zeval (n : Nat) (env : IEnv n) (e : ZExpr n) : ZPhi ≔ (
  ieval n env (e .fst),
  ieval n env (e .snd))

{` The element whose coordinates are the variables i and j. `}
def zx (n i j : Nat) : ZExpr (suc. n) ≔ (ix n i, ix n j)

def zx_lit (n : Nat) (x : ZPhi) : ZExpr n ≔ (
  ilit. (x .fst),
  ilit. (x .snd))

def zx_add (n : Nat) (e f : ZExpr n) : ZExpr n ≔ (
  iadd. (e .fst) (f .fst),
  iadd. (e .snd) (f .snd))

def zx_neg (n : Nat) (e : ZExpr n) : ZExpr n ≔ (
  ineg. (e .fst),
  ineg. (e .snd))

def zx_mul (n : Nat) (e f : ZExpr n) : ZExpr n ≔ (
  iadd. (imul. (e .fst) (f .fst)) (imul. (e .snd) (f .snd)),
  iadd. (iadd. (imul. (e .fst) (f .snd)) (imul. (e .snd) (f .fst)))
    (imul. (e .snd) (f .snd)))

def zx_star (n : Nat) (e : ZExpr n) : ZExpr n ≔ (
  iadd. (e .fst) (e .snd),
  ineg. (e .snd))

def zphi_eq (n : Nat) (e f : ZExpr n)
  (h1 : Id Bool (int_check n (e .fst) (f .fst)) true.)
  (h2 : Id Bool (int_check n (e .snd) (f .snd)) true.) (env : IEnv n)
  : Id ZPhi (zeval n env e) (zeval n env f)
  ≔ (int_eq n (e .fst) (f .fst) h1 env, int_eq n (e .snd) (f .snd) h2 env)

{` The ring laws, and the conjugate as a ring homomorphism. `}
def zphi_add_comm (x y : ZPhi) : Id ZPhi (zphi_add x y) (zphi_add y x)
  ≔ zphi_eq 4 (zx_add 4 (zx 3 0 1) (zx 3 2 3))
      (zx_add 4 (zx 3 2 3) (zx 3 0 1)) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, ()))))

def zphi_add_assoc (x y z : ZPhi)
  : Id ZPhi (zphi_add (zphi_add x y) z) (zphi_add x (zphi_add y z))
  ≔ zphi_eq 6 (zx_add 6 (zx_add 6 (zx 5 0 1) (zx 5 2 3)) (zx 5 4 5))
      (zx_add 6 (zx 5 0 1) (zx_add 6 (zx 5 2 3) (zx 5 4 5))) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, (z .fst, (z .snd, ()))))))

def zphi_add_zero (x : ZPhi) : Id ZPhi (zphi_add x zphi_zero) x ≔ (
  sub_nat_parts (x .fst),
  sub_nat_parts (x .snd))

def zphi_add_neg (x : ZPhi) : Id ZPhi (zphi_add x (zphi_neg x)) zphi_zero
  ≔ zphi_eq 2 (zx_add 2 (zx 1 0 1) (zx_neg 2 (zx 1 0 1)))
      (zx_lit 2 zphi_zero) true. true. (x .fst, (x .snd, ()))

def zphi_mul_comm (x y : ZPhi) : Id ZPhi (zphi_mul x y) (zphi_mul y x)
  ≔ zphi_eq 4 (zx_mul 4 (zx 3 0 1) (zx 3 2 3))
      (zx_mul 4 (zx 3 2 3) (zx 3 0 1)) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, ()))))

def zphi_mul_assoc (x y z : ZPhi)
  : Id ZPhi (zphi_mul (zphi_mul x y) z) (zphi_mul x (zphi_mul y z))
  ≔ zphi_eq 6 (zx_mul 6 (zx_mul 6 (zx 5 0 1) (zx 5 2 3)) (zx 5 4 5))
      (zx_mul 6 (zx 5 0 1) (zx_mul 6 (zx 5 2 3) (zx 5 4 5))) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, (z .fst, (z .snd, ()))))))

def zphi_mul_one (x : ZPhi) : Id ZPhi (zphi_mul x zphi_one) x
  ≔ zphi_eq 2 (zx_mul 2 (zx 1 0 1) (zx_lit 2 zphi_one)) (zx 1 0 1) true.
      true. (x .fst, (x .snd, ()))

def zphi_mul_add (x y z : ZPhi)
  : Id ZPhi (zphi_mul x (zphi_add y z))
      (zphi_add (zphi_mul x y) (zphi_mul x z))
  ≔ zphi_eq 6 (zx_mul 6 (zx 5 0 1) (zx_add 6 (zx 5 2 3) (zx 5 4 5)))
      (zx_add 6 (zx_mul 6 (zx 5 0 1) (zx 5 2 3))
         (zx_mul 6 (zx 5 0 1) (zx 5 4 5))) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, (z .fst, (z .snd, ()))))))

def zphi_star_add (x y : ZPhi)
  : Id ZPhi (zphi_star (zphi_add x y))
      (zphi_add (zphi_star x) (zphi_star y))
  ≔ zphi_eq 4 (zx_star 4 (zx_add 4 (zx 3 0 1) (zx 3 2 3)))
      (zx_add 4 (zx_star 4 (zx 3 0 1)) (zx_star 4 (zx 3 2 3))) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, ()))))

def zphi_star_mul (x y : ZPhi)
  : Id ZPhi (zphi_star (zphi_mul x y))
      (zphi_mul (zphi_star x) (zphi_star y))
  ≔ zphi_eq 4 (zx_star 4 (zx_mul 4 (zx 3 0 1) (zx 3 2 3)))
      (zx_mul 4 (zx_star 4 (zx 3 0 1)) (zx_star 4 (zx 3 2 3))) true. true.
      (x .fst, (x .snd, (y .fst, (y .snd, ()))))

def zphi_star_star (x : ZPhi) : Id ZPhi (zphi_star (zphi_star x)) x
  ≔ zphi_eq 2 (zx_star 2 (zx_star 2 (zx 1 0 1))) (zx 1 0 1) true. true.
      (x .fst, (x .snd, ()))

{` Positive and negative parts, and the order: x and y are compared
through zphi_cross x y = x⁺ + y⁻ and zphi_cross y x = y⁺ + x⁻. `}
def zphi_plus (x : ZPhi) : NPhi ≔ (plus_part (x .fst), plus_part (x .snd))

def zphi_minus (x : ZPhi) : NPhi ≔ (
  minus_part (x .fst),
  minus_part (x .snd))

def zphi_cross (x y : ZPhi) : NPhi ≔ np_add (zphi_plus x) (zphi_minus y)

def ZPhiLe (x y : ZPhi) : Type ≔ PhiLe (zphi_cross x y) (zphi_cross y x)

def ZPhiLt (x y : ZPhi) : Type ≔ PhiLt (zphi_cross x y) (zphi_cross y x)

{` Rewriting keeps the exponent of a certificate, as in golden.ny. `}
def zphi_le_rw (x x' y y' : ZPhi) (p : Id ZPhi x x') (q : Id ZPhi y y')
  (h : ZPhiLe x y)
  : ZPhiLe x' y'
  ≔ phi_le_rw (zphi_cross x y) (zphi_cross x' y') (zphi_cross y x)
      (zphi_cross y' x') (refl zphi_cross p q) (refl zphi_cross q p) h

def zphi_lt_rw (x x' y y' : ZPhi) (p : Id ZPhi x x') (q : Id ZPhi y y')
  (h : ZPhiLt x y)
  : ZPhiLt x' y'
  ≔ phi_lt_rw (zphi_cross x y) (zphi_cross x' y') (zphi_cross y x)
      (zphi_cross y' x') (refl zphi_cross p q) (refl zphi_cross q p) h

def zphi_le_refl (x : ZPhi) : ZPhiLe x x ≔ phi_le_refl (zphi_cross x x)

def zphi_lt_irrefl (x : ZPhi) (h : ZPhiLt x x) : Empty
  ≔ phi_lt_irrefl (zphi_cross x x) h

def zphi_lt_weaken (x y : ZPhi) (h : ZPhiLt x y) : ZPhiLe x y
  ≔ phi_lt_weaken (zphi_cross x y) (zphi_cross y x) h

def zphi_lt_le_absurd (x y : ZPhi) (h : ZPhiLt x y) (k : ZPhiLe y x)
  : Empty
  ≔ phi_lt_le_absurd (zphi_cross x y) (zphi_cross y x) h k

def zphi_lt_asym (x y : ZPhi) (h : ZPhiLt x y) (k : ZPhiLt y x) : Empty
  ≔ phi_lt_asym (zphi_cross x y) (zphi_cross y x) h k

def zphi_le_not_prop (x y : ZPhi) (h : ZPhiLe x y)
  (p : IsProp (ZPhiLe x y))
  : Empty
  ≔ phi_le_not_prop (zphi_cross x y) (zphi_cross y x) h p

def zphi_lt_not_prop (x y : ZPhi) (h : ZPhiLt x y)
  (p : IsProp (ZPhiLt x y))
  : Empty
  ≔ phi_lt_not_prop (zphi_cross x y) (zphi_cross y x) h p

{` The order is total, decided by Euclid's algorithm. `}
def zphi_le_dec (x y : ZPhi) : Sum (ZPhiLe x y) (ZPhiLt y x)
  ≔ phi_le_dec (zphi_cross x y) (zphi_cross y x)

def zphi_lt_dec (x y : ZPhi) : Sum (ZPhiLt x y) (ZPhiLe y x)
  ≔ phi_lt_dec (zphi_cross x y) (zphi_cross y x)

{` Antisymmetry, which is the irrationality of φ, and trichotomy. `}
def zphi_le_antisym (x y : ZPhi) (h : ZPhiLe x y) (k : ZPhiLe y x)
  : Id ZPhi x y
  ≔
  let e ≔ phi_le_antisym (zphi_cross x y) (zphi_cross y x) h k in
  (int_id_from_parts (x .fst) (y .fst) (e .fst),
   int_id_from_parts (x .snd) (y .snd) (e .snd))

def zphi_trichotomy (x y : ZPhi)
  : Sum (ZPhiLt x y) (Sum (Id ZPhi x y) (ZPhiLt y x))
  ≔ match zphi_lt_dec x y [
| inl. lt ↦ inl. lt
| inr. ge ↦ match zphi_lt_dec y x [
  | inl. gt ↦ inr. (inr. gt)
  | inr. le ↦ inr. (inl. (zphi_le_antisym x y le ge))]]

{` Transitivity. The comparisons of x with y and of y with z are moved
to x⁺ + y⁻ + z⁻, y⁺ + x⁻ + z⁻ and z⁺ + x⁻ + y⁻, chained in golden.ny,
and y⁻ is cancelled. `}
def zphi_le_trans (x y z : ZPhi) (h : ZPhiLe x y) (k : ZPhiLe y z)
  : ZPhiLe x z
  ≔
  let xp ≔ zphi_plus x in
  let xm ≔ zphi_minus x in
  let yp ≔ zphi_plus y in
  let ym ≔ zphi_minus y in
  let zp ≔ zphi_plus z in
  let zm ≔ zphi_minus z in
  phi_le_cancel (np_add xp zm) (np_add zp xm) ym
    (phi_le_rw (np_add (np_add xp ym) zm) (np_add (np_add xp zm) ym)
       (np_add (np_add zp ym) xm) (np_add (np_add zp xm) ym)
       (np_add_right_comm xp ym zm) (np_add_right_comm zp ym xm)
       (phi_le_trans (np_add (np_add xp ym) zm) (np_add (np_add yp xm) zm)
          (np_add (np_add zp ym) xm)
          (phi_le_add (np_add xp ym) (np_add yp xm) zm zm h
             (phi_le_refl zm))
          (phi_le_rw (np_add (np_add yp zm) xm) (np_add (np_add yp xm) zm)
             (np_add (np_add zp ym) xm) (np_add (np_add zp ym) xm)
             (np_add_right_comm yp zm xm) (refl (np_add (np_add zp ym) xm))
             (phi_le_add (np_add yp zm) (np_add zp ym) xm xm k
                (phi_le_refl xm)))))

def zphi_lt_le_trans (x y z : ZPhi) (h : ZPhiLt x y) (k : ZPhiLe y z)
  : ZPhiLt x z
  ≔
  let xp ≔ zphi_plus x in
  let xm ≔ zphi_minus x in
  let yp ≔ zphi_plus y in
  let ym ≔ zphi_minus y in
  let zp ≔ zphi_plus z in
  let zm ≔ zphi_minus z in
  phi_lt_cancel (np_add xp zm) (np_add zp xm) ym
    (phi_lt_rw (np_add (np_add xp ym) zm) (np_add (np_add xp zm) ym)
       (np_add (np_add zp ym) xm) (np_add (np_add zp xm) ym)
       (np_add_right_comm xp ym zm) (np_add_right_comm zp ym xm)
       (phi_lt_le_trans (np_add (np_add xp ym) zm)
          (np_add (np_add yp xm) zm) (np_add (np_add zp ym) xm)
          (phi_lt_add (np_add xp ym) (np_add yp xm) zm zm h
             (phi_le_refl zm))
          (phi_le_rw (np_add (np_add yp zm) xm) (np_add (np_add yp xm) zm)
             (np_add (np_add zp ym) xm) (np_add (np_add zp ym) xm)
             (np_add_right_comm yp zm xm) (refl (np_add (np_add zp ym) xm))
             (phi_le_add (np_add yp zm) (np_add zp ym) xm xm k
                (phi_le_refl xm)))))

def zphi_le_lt_trans (x y z : ZPhi) (h : ZPhiLe x y) (k : ZPhiLt y z)
  : ZPhiLt x z
  ≔
  let xp ≔ zphi_plus x in
  let xm ≔ zphi_minus x in
  let yp ≔ zphi_plus y in
  let ym ≔ zphi_minus y in
  let zp ≔ zphi_plus z in
  let zm ≔ zphi_minus z in
  phi_lt_cancel (np_add xp zm) (np_add zp xm) ym
    (phi_lt_rw (np_add (np_add xp ym) zm) (np_add (np_add xp zm) ym)
       (np_add (np_add zp ym) xm) (np_add (np_add zp xm) ym)
       (np_add_right_comm xp ym zm) (np_add_right_comm zp ym xm)
       (phi_le_lt_trans (np_add (np_add xp ym) zm)
          (np_add (np_add yp xm) zm) (np_add (np_add zp ym) xm)
          (phi_le_add (np_add xp ym) (np_add yp xm) zm zm h
             (phi_le_refl zm))
          (phi_lt_rw (np_add (np_add yp zm) xm) (np_add (np_add yp xm) zm)
             (np_add (np_add zp ym) xm) (np_add (np_add zp ym) xm)
             (np_add_right_comm yp zm xm) (refl (np_add (np_add zp ym) xm))
             (phi_lt_add (np_add yp zm) (np_add zp ym) xm xm k
                (phi_le_refl xm)))))

def zphi_lt_trans (x y z : ZPhi) (h : ZPhiLt x y) (k : ZPhiLt y z)
  : ZPhiLt x z
  ≔ zphi_lt_le_trans x y z h (zphi_lt_weaken y z k)

{` Addition. The parts of a sum are not the sums of the parts, but they
differ by the same amount on both sides (zphi_add_parts), so the sum of
two comparisons is a comparison of the sums. `}
def zphi_add_parts (x y : ZPhi)
  : Id NPhi
      (np_add (zphi_plus (zphi_add x y))
         (np_add (zphi_minus x) (zphi_minus y)))
      (np_add (np_add (zphi_plus x) (zphi_plus y))
         (zphi_minus (zphi_add x y)))
  ≔ (
  parts_sub_nat (nat_add (plus_part (x .fst)) (plus_part (y .fst)))
    (nat_add (minus_part (x .fst)) (minus_part (y .fst))),
  parts_sub_nat (nat_add (plus_part (x .snd)) (plus_part (y .snd)))
    (nat_add (minus_part (x .snd)) (minus_part (y .snd))))

def zphi_le_add (x y z w : ZPhi) (h : ZPhiLe x y) (k : ZPhiLe z w)
  : ZPhiLe (zphi_add x z) (zphi_add y w)
  ≔
  let xp ≔ zphi_plus x in
  let xm ≔ zphi_minus x in
  let yp ≔ zphi_plus y in
  let ym ≔ zphi_minus y in
  let zp ≔ zphi_plus z in
  let zm ≔ zphi_minus z in
  let wp ≔ zphi_plus w in
  let wm ≔ zphi_minus w in
  phi_le_diff (np_add xp zp) (np_add xm zm) (np_add yp wp) (np_add ym wm)
    (zphi_plus (zphi_add x z)) (zphi_minus (zphi_add x z))
    (zphi_plus (zphi_add y w)) (zphi_minus (zphi_add y w))
    (inv NPhi (np_add (zphi_plus (zphi_add x z)) (np_add xm zm))
       (np_add (np_add xp zp) (zphi_minus (zphi_add x z)))
       (zphi_add_parts x z))
    (inv NPhi (np_add (zphi_plus (zphi_add y w)) (np_add ym wm))
       (np_add (np_add yp wp) (zphi_minus (zphi_add y w)))
       (zphi_add_parts y w))
    (phi_le_rw (np_add (np_add xp ym) (np_add zp wm))
       (np_add (np_add xp zp) (np_add ym wm))
       (np_add (np_add yp xm) (np_add wp zm))
       (np_add (np_add yp wp) (np_add xm zm))
       (np_add_interchange xp ym zp wm) (np_add_interchange yp xm wp zm)
       (phi_le_add (np_add xp ym) (np_add yp xm) (np_add zp wm)
          (np_add wp zm) h k))

def zphi_lt_add (x y z w : ZPhi) (h : ZPhiLt x y) (k : ZPhiLe z w)
  : ZPhiLt (zphi_add x z) (zphi_add y w)
  ≔
  let xp ≔ zphi_plus x in
  let xm ≔ zphi_minus x in
  let yp ≔ zphi_plus y in
  let ym ≔ zphi_minus y in
  let zp ≔ zphi_plus z in
  let zm ≔ zphi_minus z in
  let wp ≔ zphi_plus w in
  let wm ≔ zphi_minus w in
  phi_lt_diff (np_add xp zp) (np_add xm zm) (np_add yp wp) (np_add ym wm)
    (zphi_plus (zphi_add x z)) (zphi_minus (zphi_add x z))
    (zphi_plus (zphi_add y w)) (zphi_minus (zphi_add y w))
    (inv NPhi (np_add (zphi_plus (zphi_add x z)) (np_add xm zm))
       (np_add (np_add xp zp) (zphi_minus (zphi_add x z)))
       (zphi_add_parts x z))
    (inv NPhi (np_add (zphi_plus (zphi_add y w)) (np_add ym wm))
       (np_add (np_add yp wp) (zphi_minus (zphi_add y w)))
       (zphi_add_parts y w))
    (phi_lt_rw (np_add (np_add xp ym) (np_add zp wm))
       (np_add (np_add xp zp) (np_add ym wm))
       (np_add (np_add yp xm) (np_add wp zm))
       (np_add (np_add yp wp) (np_add xm zm))
       (np_add_interchange xp ym zp wm) (np_add_interchange yp xm wp zm)
       (phi_lt_add (np_add xp ym) (np_add yp xm) (np_add zp wm)
          (np_add wp zm) h k))

def zphi_le_lt_add (x y z w : ZPhi) (h : ZPhiLe x y) (k : ZPhiLt z w)
  : ZPhiLt (zphi_add x z) (zphi_add y w)
  ≔ zphi_lt_rw (zphi_add z x) (zphi_add x z) (zphi_add w y) (zphi_add y w)
      (zphi_add_comm z x) (zphi_add_comm w y) (zphi_lt_add z w x y k h)

{` 1 and φ are positive, and adding a positive number moves up. `}
def zphi_zero_lt_one : ZPhiLt zphi_zero zphi_one ≔ (1, ((), ()))

def zphi_zero_lt_phi : ZPhiLt zphi_zero zphi_phi ≔ (0, ((), ()))

def zphi_lt_add_pos (x g : ZPhi) (h : ZPhiLt zphi_zero g)
  : ZPhiLt x (zphi_add x g)
  ≔ zphi_lt_rw (zphi_add x zphi_zero) x (zphi_add x g) (zphi_add x g)
      (zphi_add_zero x) (refl (zphi_add x g))
      (zphi_le_lt_add x x zphi_zero g (zphi_le_refl x) h)
