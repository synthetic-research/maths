{` The crystallographic restriction: a two-dimensional lattice has no
symmetry of order five.

A symmetry of the lattice Z v₁ + Z v₂ is, in the basis v₁, v₂, a 2 × 2
integer matrix M. Its trace does not depend on the basis
(trace_change_of_basis). The rotations of the square and hexagonal
lattices give matrices of orders 1, 2, 3, 4 and 6 (order_one,
order_two, order_three, order_four, order_six), with traces 2, −2, −1,
0 and 1, the values of 2 cos θ.

No integer matrix has order five (no_order_five): if M⁵ = I then
M = I. The proof is algebraic. By the Cayley–Hamilton theorem
M² = t M − d I, where t is the trace and d the determinant, so every
power is a combination M^k = α_k M + β_k I (mpow_comb), with
α_{k+1} = t α_k + β_k and β_{k+1} = −d α_k. If M⁵ = I then α₅ b = 0,
α₅ c = 0 and α₅ a + β₅ = 1. Modulo 2, α₅ = t + d t + d and β₅ = d t, so
α₅ is never even while β₅ is odd: α₅ ≠ 0. Hence b = c = 0, so a⁵ = 1 and
e⁵ = 1, and a = e = 1.

The exploration argues through the trace instead: a rotation by 2π/5
would have trace 2 cos(2π/5) = φ − 1, a root of t² + t − 1, and no
integer is a root of it (no_integer_root, in lib/int.ny, by parity).
That a rotation of the plane has trace 2 cos θ needs the real numbers
and is not formalised here.

Fivefold symmetry exists in four dimensions. Multiplication by a fifth
root of unity ζ on Z[ζ] = Z 1 + Z ζ + Z ζ² + Z ζ³, which in that basis
is the companion matrix of 1 + x + x² + x³ + x⁴, has order five
(zeta_order). The vertices of a Penrose tiling lie in Z[ζ], the module
spanned by the five unit vectors of a regular pentagon, and
multiplication by ζ is the rotation by 2π/5 of that module. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/poly"
import "../../lib/int"

{` 2 × 2 integer matrices [[a, b], [c, e]]. `}
def Mat : Type ≔ sig ( a : Int, b : Int, c : Int, e : Int )

def mmul (X Y : Mat) : Mat ≔ (
  a ≔ int_add (int_mul (X .a) (Y .a)) (int_mul (X .b) (Y .c)),
  b ≔ int_add (int_mul (X .a) (Y .b)) (int_mul (X .b) (Y .e)),
  c ≔ int_add (int_mul (X .c) (Y .a)) (int_mul (X .e) (Y .c)),
  e ≔ int_add (int_mul (X .c) (Y .b)) (int_mul (X .e) (Y .e)))

def mid : Mat ≔ (a ≔ pos. 1, b ≔ pos. 0, c ≔ pos. 0, e ≔ pos. 1)

def mpow (M : Mat) (k : Nat) : Mat ≔ match k [
| zero. ↦ mid
| suc. k ↦ mmul (mpow M k) M]

def mtrace (M : Mat) : Int ≔ int_add (M .a) (M .e)

def mdet (M : Mat) : Int
  ≔ int_sub (int_mul (M .a) (M .e)) (int_mul (M .b) (M .c))

{` x M + y I. `}
def comb (x y : Int) (M : Mat) : Mat ≔ (
  a ≔ int_add (int_mul x (M .a)) y,
  b ≔ int_mul x (M .b),
  c ≔ int_mul x (M .c),
  e ≔ int_add (int_mul x (M .e)) y)

{` The same operations on matrices of expressions. Evaluating commutes
with them by definition, so an identity between matrices is proved by
checking its four entries with int_eq (mat_eq). `}
def EMat (n : Nat) : Type ≔ sig (
  a : IExpr n,
  b : IExpr n,
  c : IExpr n,
  e : IExpr n )

def emul (n : Nat) (X Y : EMat n) : EMat n ≔ (
  a ≔ iadd. (imul. (X .a) (Y .a)) (imul. (X .b) (Y .c)),
  b ≔ iadd. (imul. (X .a) (Y .b)) (imul. (X .b) (Y .e)),
  c ≔ iadd. (imul. (X .c) (Y .a)) (imul. (X .e) (Y .c)),
  e ≔ iadd. (imul. (X .c) (Y .b)) (imul. (X .e) (Y .e)))

def eid (n : Nat) : EMat n ≔ (
  a ≔ ilit. (pos. 1),
  b ≔ ilit. (pos. 0),
  c ≔ ilit. (pos. 0),
  e ≔ ilit. (pos. 1))

def epow (n : Nat) (M : EMat n) (k : Nat) : EMat n ≔ match k [
| zero. ↦ eid n
| suc. k ↦ emul n (epow n M k) M]

def etrace (n : Nat) (M : EMat n) : IExpr n ≔ iadd. (M .a) (M .e)

def edet (n : Nat) (M : EMat n) : IExpr n
  ≔ isub. (imul. (M .a) (M .e)) (imul. (M .b) (M .c))

def ecomb (n : Nat) (x y : IExpr n) (M : EMat n) : EMat n ≔ (
  a ≔ iadd. (imul. x (M .a)) y,
  b ≔ imul. x (M .b),
  c ≔ imul. x (M .c),
  e ≔ iadd. (imul. x (M .e)) y)

def emat_eval (n : Nat) (env : IEnv n) (X : EMat n) : Mat ≔ (
  a ≔ ieval n env (X .a),
  b ≔ ieval n env (X .b),
  c ≔ ieval n env (X .c),
  e ≔ ieval n env (X .e))

def mat_eq (n : Nat) (X Y : EMat n)
  (ha : Id Bool (int_check n (X .a) (Y .a)) true.)
  (hb : Id Bool (int_check n (X .b) (Y .b)) true.)
  (hc : Id Bool (int_check n (X .c) (Y .c)) true.)
  (he : Id Bool (int_check n (X .e) (Y .e)) true.) (env : IEnv n)
  : Id Mat (emat_eval n env X) (emat_eval n env Y)
  ≔ (
  int_eq n (X .a) (Y .a) ha env,
  int_eq n (X .b) (Y .b) hb env,
  int_eq n (X .c) (Y .c) hc env,
  int_eq n (X .e) (Y .e) he env)

{` The matrix of the variables number k, …, k + 3 among n + 1. `}
def evars (n k : Nat) : EMat (suc. n) ≔ (
  a ≔ ix n k,
  b ≔ ix n (suc. k),
  c ≔ ix n (suc. (suc. k)),
  e ≔ ix n (suc. (suc. (suc. k))))

{` The trace does not depend on the basis: if Q P = I, then P M Q has the
trace of M. `}
def trace_change_of_basis (P Q M : Mat) (h : Id Mat (mmul Q P) mid)
  : Id Int (mtrace (mmul (mmul P M) Q)) (mtrace M)
  ≔
  let env : IEnv 12 ≔ (
    P .a,
    (P .b,
     (P .c,
      (P .e,
       (M .a, (M .b, (M .c, (M .e, (Q .a, (Q .b, (Q .c, (Q .e, ()))))))))))))
  in
  let EP ≔ evars 11 0 in
  let EM ≔ evars 11 4 in
  let EQ ≔ evars 11 8 in
  calc
    mtrace (mmul (mmul P M) Q)
    = mtrace (mmul (mmul Q P) M)
        by int_eq 12 (etrace 12 (emul 12 (emul 12 EP EM) EQ))
             (etrace 12 (emul 12 (emul 12 EQ EP) EM)) true. env
    = mtrace (mmul mid M)
        by ap (X ↦ mtrace (mmul X M)) h
    = mtrace M
        by int_eq 4 (etrace 4 (emul 4 (eid 4) (evars 3 0)))
             (etrace 4 (evars 3 0)) true.
             (M .a, (M .b, (M .c, (M .e, ())))) ∎

{` Cayley–Hamilton: (x M + y I) M = (t x + y) M − d x I. `}
def ch_step (x y : Int) (M : Mat)
  : Id Mat (mmul (comb x y M) M)
      (comb (int_add (int_mul (mtrace M) x) y)
         (int_neg (int_mul (mdet M) x)) M)
  ≔
  let EM ≔ evars 5 2 in
  mat_eq 6 (emul 6 (ecomb 6 (ix 5 0) (ix 5 1) EM) EM)
    (ecomb 6 (iadd. (imul. (etrace 6 EM) (ix 5 0)) (ix 5 1))
       (ineg. (imul. (edet 6 EM) (ix 5 0))) EM) true. true. true. true.
    (x, (y, (M .a, (M .b, (M .c, (M .e, ()))))))

def comb_base (M : Mat) : Id Mat mid (comb (pos. 0) (pos. 1) M)
  ≔ mat_eq 4 (eid 4)
      (ecomb 4 (ilit. (pos. 0)) (ilit. (pos. 1)) (evars 3 0)) true. true.
      true. true. (M .a, (M .b, (M .c, (M .e, ()))))

{` The coefficients of M^k = α_k M + β_k I, for a matrix of trace t and
determinant d. `}
def coeff (t d : Int) (k : Nat) : Prod Int Int ≔ match k [
| zero. ↦ (pos. 0, pos. 1)
| suc. k ↦ (
    int_add (int_mul t (coeff t d k .fst)) (coeff t d k .snd),
    int_neg (int_mul d (coeff t d k .fst)))]

def mpow_comb (M : Mat) (k : Nat)
  : Id Mat (mpow M k)
      (comb (coeff (mtrace M) (mdet M) k .fst)
         (coeff (mtrace M) (mdet M) k .snd) M)
  ≔ match k [
| zero. ↦ comb_base M
| suc. k ↦
    cat Mat (mmul (mpow M k) M)
      (mmul
         (comb (coeff (mtrace M) (mdet M) k .fst)
            (coeff (mtrace M) (mdet M) k .snd) M) M)
      (comb (coeff (mtrace M) (mdet M) (suc. k) .fst)
         (coeff (mtrace M) (mdet M) (suc. k) .snd) M)
      (ap (X ↦ mmul X M) (mpow_comb M k))
      (ch_step (coeff (mtrace M) (mdet M) k .fst)
         (coeff (mtrace M) (mdet M) k .snd) M)]

{` The coefficients modulo 2. `}
def bcoeff (pt pd : Bool) (k : Nat) : Prod Bool Bool ≔ match k [
| zero. ↦ (false., true.)
| suc. k ↦ (
    bxor (band pt (bcoeff pt pd k .fst)) (bcoeff pt pd k .snd),
    band pd (bcoeff pt pd k .fst))]

def ipar_coeff (t d : Int) (k : Nat)
  : Prod
      (Id Bool (ipar (coeff t d k .fst)) (bcoeff (ipar t) (ipar d) k .fst))
      (Id Bool (ipar (coeff t d k .snd)) (bcoeff (ipar t) (ipar d) k .snd))
  ≔ match k [
| zero. ↦ (false., true.)
| suc. k ↦
    let al ≔ coeff t d k .fst in
    let be ≔ coeff t d k .snd in
    let ih ≔ ipar_coeff t d k in
    (calc
       ipar (int_add (int_mul t al) be)
       = bxor (ipar (int_mul t al)) (ipar be)
           by ipar_add (int_mul t al) be
       = bxor (band (ipar t) (ipar al)) (ipar be)
           by ap (x ↦ bxor x (ipar be)) (ipar_mul t al)
       = bxor (band (ipar t) (bcoeff (ipar t) (ipar d) k .fst))
           (bcoeff (ipar t) (ipar d) k .snd)
           by refl bxor (refl (band (ipar t)) (ih .fst)) (ih .snd) ∎,
     calc
       ipar (int_neg (int_mul d al))
       = ipar (int_mul d al)
           by ipar_neg (int_mul d al)
       = band (ipar d) (ipar al)
           by ipar_mul d al
       = band (ipar d) (bcoeff (ipar t) (ipar d) k .fst)
           by refl (band (ipar d)) (ih .fst) ∎)]

{` α₅ = t + d t + d and β₅ = d t modulo 2. `}
def bcoeff_five (pt pd : Bool) (h1 : Id Bool (bcoeff pt pd 5 .fst) false.)
  (h2 : Id Bool (bcoeff pt pd 5 .snd) true.)
  : Empty
  ≔ match pt, pd [
| true., true. ↦ no_true_eq_false h1
| true., false. ↦ no_true_eq_false h1
| false., true. ↦ no_true_eq_false h1
| false., false. ↦ no_false_eq_true h2]

def alpha_five_nonzero (M : Mat)
  (H : Id Mat
         (comb (coeff (mtrace M) (mdet M) 5 .fst)
            (coeff (mtrace M) (mdet M) 5 .snd) M) mid)
  (z : Id Int (coeff (mtrace M) (mdet M) 5 .fst) (pos. 0))
  : Empty
  ≔
  let t ≔ mtrace M in
  let d ≔ mdet M in
  let al ≔ coeff t d 5 .fst in
  let be ≔ coeff t d 5 .snd in
  let za : Id Bool (ipar al) false. ≔ ap ipar z in
  let hb : Id Bool (ipar be) true. ≔ calc
    ipar be
    = bxor (band (ipar al) (ipar (M .a))) (ipar be)
        by ap (x ↦ bxor (band x (ipar (M .a))) (ipar be))
             (inv Bool (ipar al) false. za)
    = bxor (ipar (int_mul al (M .a))) (ipar be)
        by ← ap (x ↦ bxor x (ipar be)) (ipar_mul al (M .a))
    = ipar (int_add (int_mul al (M .a)) be)
        by ← ipar_add (int_mul al (M .a)) be
    = true.
        by ap ipar (H .a) ∎ in
  bcoeff_five (ipar t) (ipar d)
    (cat Bool (bcoeff (ipar t) (ipar d) 5 .fst) (ipar al) false.
       (inv Bool (ipar al) (bcoeff (ipar t) (ipar d) 5 .fst)
          (ipar_coeff t d 5 .fst)) za)
    (cat Bool (bcoeff (ipar t) (ipar d) 5 .snd) (ipar be) true.
       (inv Bool (ipar be) (bcoeff (ipar t) (ipar d) 5 .snd)
          (ipar_coeff t d 5 .snd)) hb)

{` A diagonal matrix of order five is the identity. `}
def diag (x y : Int) : Mat ≔ (a ≔ x, b ≔ pos. 0, c ≔ pos. 0, e ≔ y)

def ediag (n : Nat) (x y : IExpr n) : EMat n ≔ (
  a ≔ x,
  b ≔ ilit. (pos. 0),
  c ≔ ilit. (pos. 0),
  e ≔ y)

def diag_step (x y a e : Int)
  : Id Mat (mmul (diag x y) (diag a e)) (diag (int_mul x a) (int_mul y e))
  ≔ mat_eq 4
      (emul 4 (ediag 4 (ix 3 0) (ix 3 1)) (ediag 4 (ix 3 2) (ix 3 3)))
      (ediag 4 (imul. (ix 3 0) (ix 3 2)) (imul. (ix 3 1) (ix 3 3))) true.
      true. true. true. (x, (y, (a, (e, ()))))

def mpow_diag (a e : Int) (k : Nat)
  : Id Mat (mpow (diag a e) k) (diag (ipow a k) (ipow e k))
  ≔ match k [
| zero. ↦ refl mid
| suc. k ↦
    cat Mat (mmul (mpow (diag a e) k) (diag a e))
      (mmul (diag (ipow a k) (ipow e k)) (diag a e))
      (diag (int_mul (ipow a k) a) (int_mul (ipow e k) e))
      (ap (X ↦ mmul X (diag a e)) (mpow_diag a e k))
      (diag_step (ipow a k) (ipow e k) a e)]

def diagonal_five (M : Mat) (hb : Id Int (M .b) (pos. 0))
  (hc : Id Int (M .c) (pos. 0)) (h : Id Mat (mpow M 5) mid)
  : Id Mat M mid
  ≔
  let D ≔ diag (M .a) (M .e) in
  let q : Id Mat M D ≔ (refl (M .a), hb, hc, refl (M .e)) in
  let hD : Id Mat (diag (ipow (M .a) 5) (ipow (M .e) 5)) mid
    ≔ cat Mat (diag (ipow (M .a) 5) (ipow (M .e) 5)) (mpow D 5) mid
        (inv Mat (mpow D 5) (diag (ipow (M .a) 5) (ipow (M .e) 5))
           (mpow_diag (M .a) (M .e) 5))
        (cat Mat (mpow D 5) (mpow M 5) mid
           (inv Mat (mpow M 5) (mpow D 5) (ap (X ↦ mpow X 5) q)) h) in
  (fifth_root_one (M .a) (hD .a), hb, hc, fifth_root_one (M .e) (hD .e))

{` No 2 × 2 integer matrix has order five. `}
def no_order_five (M : Mat) (h : Id Mat (mpow M 5) mid) : Id Mat M mid ≔
  let t ≔ mtrace M in
  let d ≔ mdet M in
  let al ≔ coeff t d 5 .fst in
  let be ≔ coeff t d 5 .snd in
  let H : Id Mat (comb al be M) mid
    ≔ cat Mat (comb al be M) (mpow M 5) mid
        (inv Mat (mpow M 5) (comb al be M) (mpow_comb M 5)) h in
  match int_mul_eq_zero al (M .b) (H .b) [
  | inl. z ↦ absurd (Id Mat M mid) (alpha_five_nonzero M H z)
  | inr. hb ↦ match int_mul_eq_zero al (M .c) (H .c) [
    | inl. z ↦ absurd (Id Mat M mid) (alpha_five_nonzero M H z)
    | inr. hc ↦ diagonal_five M hb hc h]]

{` Orders. M has order n if M^n = I and M^j ≠ I for 0 < j < n. Inequality
of matrices is decided by computation (mat_eqb), so for a given matrix
the conditions are checked by evaluation (order_from_check). `}
def HasOrder (M : Mat) (n : Nat) : Type ≔ sig (
  power : Id Mat (mpow M n) mid,
  least : (k : Nat) → Le (suc. (suc. k)) n
          → Not (Id Mat (mpow M (suc. k)) mid) )

def mat_eqb (X Y : Mat) : Bool
  ≔ band (int_eqb (X .a) (Y .a))
      (band (int_eqb (X .b) (Y .b))
         (band (int_eqb (X .c) (Y .c)) (int_eqb (X .e) (Y .e))))

def mat_eqb_complete (X Y : Mat) (p : Id Mat X Y)
  : Id Bool (mat_eqb X Y) true.
  ≔ refl band (int_eqb_complete (X .a) (Y .a) (p .a))
      (refl band (int_eqb_complete (X .b) (Y .b) (p .b))
         (refl band (int_eqb_complete (X .c) (Y .c) (p .c))
            (int_eqb_complete (X .e) (Y .e) (p .e))))

{` all_below f n is true when f k is true for every k < n. `}
def all_below (f : Nat → Bool) (n : Nat) : Bool ≔ match n [
| zero. ↦ true.
| suc. n ↦ band (f zero.) (all_below (k ↦ f (suc. k)) n)]

def all_below_sound (f : Nat → Bool) (n : Nat)
  (h : Id Bool (all_below f n) true.) (k : Nat) (lt : Le (suc. k) n)
  : Id Bool (f k) true.
  ≔ match n [
| zero. ↦ match lt [ ]
| suc. n ↦ match k [
  | zero. ↦ band_fst (f zero.) (all_below (k ↦ f (suc. k)) n) h
  | suc. k ↦
      all_below_sound (k ↦ f (suc. k)) n
        (band_snd (f zero.) (all_below (k ↦ f (suc. k)) n) h) k lt]]

def least_from_check (M : Mat) (n : Nat)
  (check : Id Bool
             (all_below (k ↦ bnot (mat_eqb (mpow M (suc. k)) mid))
                (nat_pred n)) true.) (k : Nat) (lt : Le (suc. (suc. k)) n)
  (p : Id Mat (mpow M (suc. k)) mid)
  : Empty
  ≔ match n [
| zero. ↦ match lt [ ]
| suc. n ↦
    not_and_bnot (mat_eqb (mpow M (suc. k)) mid)
      (mat_eqb_complete (mpow M (suc. k)) mid p)
      (all_below_sound (k ↦ bnot (mat_eqb (mpow M (suc. k)) mid)) n check k
         lt)]

def order_from_check (M : Mat) (n : Nat) (power : Id Mat (mpow M n) mid)
  (check : Id Bool
             (all_below (k ↦ bnot (mat_eqb (mpow M (suc. k)) mid))
                (nat_pred n)) true.)
  : HasOrder M n
  ≔ (power ≔ power, least ≔ least_from_check M n check)

{` Rotations of the square lattice Z², by π and π / 2, and of the
hexagonal lattice Z + Z ω, ω = e^{2πi/3}, by 2π / 3 and π / 3, in the
lattice bases. `}
def rot2 : Mat ≔ (a ≔ negsuc. 0, b ≔ pos. 0, c ≔ pos. 0, e ≔ negsuc. 0)

def rot3 : Mat ≔ (a ≔ pos. 0, b ≔ negsuc. 0, c ≔ pos. 1, e ≔ negsuc. 0)

def rot4 : Mat ≔ (a ≔ pos. 0, b ≔ negsuc. 0, c ≔ pos. 1, e ≔ pos. 0)

def rot6 : Mat ≔ (a ≔ pos. 0, b ≔ negsuc. 0, c ≔ pos. 1, e ≔ pos. 1)

def order_one : HasOrder mid 1 ≔ order_from_check mid 1 (refl mid) true.

def order_two : HasOrder rot2 2 ≔ order_from_check rot2 2 (refl mid) true.

def order_three : HasOrder rot3 3
  ≔ order_from_check rot3 3 (refl mid) true.

def order_four : HasOrder rot4 4 ≔ order_from_check rot4 4 (refl mid) true.

def order_six : HasOrder rot6 6 ≔ order_from_check rot6 6 (refl mid) true.

{` Their traces 2, −2, −1, 0 and 1 are 2 cos θ for θ = 0, π, 2π / 3,
π / 2 and π / 3. `}
def traces
  : Prod (Id Int (mtrace mid) (pos. 2))
      (Prod (Id Int (mtrace rot2) (negsuc. 1))
         (Prod (Id Int (mtrace rot3) (negsuc. 0))
            (Prod (Id Int (mtrace rot4) (pos. 0))
               (Id Int (mtrace rot6) (pos. 1)))))
  ≔ (pos. 2, (negsuc. 1, (negsuc. 0, (pos. 0, pos. 1))))

{` Multiplication by ζ on Z[ζ], ζ⁵ = 1, in the basis 1, ζ, ζ², ζ³, where
ζ⁴ = −1 − ζ − ζ² − ζ³. `}
def Vec4 : Type ≔ sig ( x0 : Int, x1 : Int, x2 : Int, x3 : Int )

def zeta_mul (v : Vec4) : Vec4 ≔ (
  x0 ≔ int_neg (v .x3),
  x1 ≔ int_sub (v .x0) (v .x3),
  x2 ≔ int_sub (v .x1) (v .x3),
  x3 ≔ int_sub (v .x2) (v .x3))

def iterate (A : Type) (f : A → A) (k : Nat) (x : A) : A ≔ match k [
| zero. ↦ x
| suc. k ↦ f (iterate A f k x)]

def EVec4 (n : Nat) : Type ≔ sig (
  x0 : IExpr n,
  x1 : IExpr n,
  x2 : IExpr n,
  x3 : IExpr n )

def ezeta_mul (n : Nat) (v : EVec4 n) : EVec4 n ≔ (
  x0 ≔ ineg. (v .x3),
  x1 ≔ isub. (v .x0) (v .x3),
  x2 ≔ isub. (v .x1) (v .x3),
  x3 ≔ isub. (v .x2) (v .x3))

def zeta_five (v : Vec4) : Id Vec4 (iterate Vec4 zeta_mul 5 v) v ≔
  let ev : EVec4 4 ≔ (x0 ≔ ix 3 0, x1 ≔ ix 3 1, x2 ≔ ix 3 2, x3 ≔ ix 3 3)
  in
  let w ≔ iterate (EVec4 4) (ezeta_mul 4) 5 ev in
  let env : IEnv 4 ≔ (v .x0, (v .x1, (v .x2, (v .x3, ())))) in
  (int_eq 4 (w .x0) (ev .x0) true. env,
   int_eq 4 (w .x1) (ev .x1) true. env,
   int_eq 4 (w .x2) (ev .x2) true. env,
   int_eq 4 (w .x3) (ev .x3) true. env)

def vec_eqb (v w : Vec4) : Bool
  ≔ band (int_eqb (v .x0) (w .x0))
      (band (int_eqb (v .x1) (w .x1))
         (band (int_eqb (v .x2) (w .x2)) (int_eqb (v .x3) (w .x3))))

def vec_eqb_complete (v w : Vec4) (p : Id Vec4 v w)
  : Id Bool (vec_eqb v w) true.
  ≔ refl band (int_eqb_complete (v .x0) (w .x0) (p .x0))
      (refl band (int_eqb_complete (v .x1) (w .x1) (p .x1))
         (refl band (int_eqb_complete (v .x2) (w .x2) (p .x2))
            (int_eqb_complete (v .x3) (w .x3) (p .x3))))

def unit0 : Vec4 ≔ (x0 ≔ pos. 1, x1 ≔ pos. 0, x2 ≔ pos. 0, x3 ≔ pos. 0)

{` ζ has order five: ζ⁵ = 1, and ζ^j 1 ≠ 1 for 0 < j < 5. `}
def zeta_order
  : Prod ((v : Vec4) → Id Vec4 (iterate Vec4 zeta_mul 5 v) v)
      ((k : Nat) → Le (suc. (suc. k)) 5
       → Not (Id Vec4 (iterate Vec4 zeta_mul (suc. k) unit0) unit0))
  ≔ (
  zeta_five,
  k lt p ↦
    not_and_bnot (vec_eqb (iterate Vec4 zeta_mul (suc. k) unit0) unit0)
      (vec_eqb_complete (iterate Vec4 zeta_mul (suc. k) unit0) unit0 p)
      (all_below_sound
         (j ↦ bnot (vec_eqb (iterate Vec4 zeta_mul (suc. j) unit0) unit0))
         4 true. k lt))
