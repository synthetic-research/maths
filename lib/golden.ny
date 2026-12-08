{` The golden ratio without real numbers.

An element (a, b) of NPhi stands for a + b φ, with a and b natural
numbers and φ the golden ratio. As φ² = φ + 1, multiplying by φ sends
(a, b) to (b, a + b): this is np_phi. Such numbers are compared as the
real numbers they stand for would be, but without real numbers: x ≤ y
when φᵏ x ≤ φᵏ y coordinatewise for some k, and x < y when moreover
the second coordinates differ. For real numbers this is the usual
order: if y − x is positive, the coordinates of φᵏ (y − x) are
eventually both positive. That is an argument, not a proof, as the
library has no real numbers. What is proved, in zphi_ring.ny, is that
the order of ℤ[φ] built from this one is the order of the values
a + b r in every ordered commutative ring with an element r > 1 such
that r² = r + 1: evaluation at r preserves and reflects it. The real
numbers with r = φ would be such a ring.

The order is preserved and reflected by multiplication by φ and by
adding a number to both sides. Comparing a natural number n with m φ
is Euclid's algorithm on n and m, which is phi_compare: it always
finds n < m φ or m φ < n, never equality. That is the irrationality
of φ.

A certificate of a comparison is data, not a proof of a proposition:
its exponent k is part of it, and where k works so does k + 1, which
gives a different certificate. So PhiLe x y and PhiLt x y are not
propositions (phi_le_not_prop, phi_lt_not_prop). The computations use
this: rewriting a comparison keeps its exponent, so that indices
computed from comparisons evaluate. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "hlevel"

def NPhi : Type ≔ Prod Nat Nat

def np_add (x y : NPhi) : NPhi ≔ (
  nat_add (x .fst) (y .fst),
  nat_add (x .snd) (y .snd))

def np_phi (x : NPhi) : NPhi ≔ (x .snd, nat_add (x .fst) (x .snd))

def np_phi_pow (k : Nat) (x : NPhi) : NPhi ≔ match k [
| zero. ↦ x
| suc. k ↦ np_phi (np_phi_pow k x)]

{` Coordinatewise comparisons. `}
def CLe (x y : NPhi) : Type
  ≔ Prod (Le (x .fst) (y .fst)) (Le (x .snd) (y .snd))

def CLt (x y : NPhi) : Type
  ≔ Prod (Le (x .fst) (y .fst)) (Le (suc. (x .snd)) (y .snd))

{` The order. `}
def PhiLe (x y : NPhi) : Type
  ≔ Pair Nat (k ↦ CLe (np_phi_pow k x) (np_phi_pow k y))

def PhiLt (x y : NPhi) : Type
  ≔ Pair Nat (k ↦ CLt (np_phi_pow k x) (np_phi_pow k y))

{` Two facts about Le that keep a strict inequality strict. `}
def le_suc_add_right (a b c : Nat) (h : Le (suc. a) b)
  : Le (suc. (nat_add a c)) (nat_add b c)
  ≔ match c [ zero. ↦ h | suc. c ↦ le_suc_add_right a b c h ]

def le_suc_cancel_right (a b c : Nat)
  (h : Le (suc. (nat_add a c)) (nat_add b c))
  : Le (suc. a) b
  ≔ match c [ zero. ↦ h | suc. c ↦ le_suc_cancel_right a b c h ]

{` Coordinatewise comparisons: transitivity, addition, cancellation and
multiplication by φ. `}
def cle_refl (x : NPhi) : CLe x x ≔ (le_refl (x .fst), le_refl (x .snd))

def clt_weaken (x y : NPhi) (h : CLt x y) : CLe x y ≔ (
  h .fst,
  le_trans (x .snd) (suc. (x .snd)) (y .snd) (le_suc (x .snd)) (h .snd))

def cle_trans (x y z : NPhi) (h : CLe x y) (k : CLe y z) : CLe x z ≔ (
  le_trans (x .fst) (y .fst) (z .fst) (h .fst) (k .fst),
  le_trans (x .snd) (y .snd) (z .snd) (h .snd) (k .snd))

def clt_cle_trans (x y z : NPhi) (h : CLt x y) (k : CLe y z) : CLt x z ≔ (
  le_trans (x .fst) (y .fst) (z .fst) (h .fst) (k .fst),
  le_trans (suc. (x .snd)) (y .snd) (z .snd) (h .snd) (k .snd))

def cle_clt_trans (x y z : NPhi) (h : CLe x y) (k : CLt y z) : CLt x z ≔ (
  le_trans (x .fst) (y .fst) (z .fst) (h .fst) (k .fst),
  le_trans (suc. (x .snd)) (suc. (y .snd)) (z .snd) (h .snd) (k .snd))

def cle_phi (x y : NPhi) (h : CLe x y) : CLe (np_phi x) (np_phi y) ≔ (
  h .snd,
  add_le_add (x .fst) (y .fst) (x .snd) (y .snd) (h .fst) (h .snd))

def clt_phi (x y : NPhi) (h : CLt x y) : CLt (np_phi x) (np_phi y) ≔ (
  clt_weaken x y h .snd,
  add_le_add (x .fst) (y .fst) (suc. (x .snd)) (y .snd) (h .fst) (h .snd))

def cle_add (x y z w : NPhi) (h : CLe x y) (k : CLe z w)
  : CLe (np_add x z) (np_add y w)
  ≔ (
  add_le_add (x .fst) (y .fst) (z .fst) (w .fst) (h .fst) (k .fst),
  add_le_add (x .snd) (y .snd) (z .snd) (w .snd) (h .snd) (k .snd))

def clt_add (x y z w : NPhi) (h : CLt x y) (k : CLe z w)
  : CLt (np_add x z) (np_add y w)
  ≔ (
  add_le_add (x .fst) (y .fst) (z .fst) (w .fst) (h .fst) (k .fst),
  le_trans (suc. (nat_add (x .snd) (z .snd))) (nat_add (y .snd) (z .snd))
    (nat_add (y .snd) (w .snd))
    (le_suc_add_right (x .snd) (y .snd) (z .snd) (h .snd))
    (add_le_add_left (z .snd) (w .snd) (y .snd) (k .snd)))

def cle_cancel (x y z : NPhi) (h : CLe (np_add x z) (np_add y z)) : CLe x y
  ≔ (
  le_from_add_le_add_right (z .fst) (x .fst) (y .fst) (h .fst),
  le_from_add_le_add_right (z .snd) (x .snd) (y .snd) (h .snd))

def clt_cancel (x y z : NPhi) (h : CLt (np_add x z) (np_add y z)) : CLt x y
  ≔ (
  le_from_add_le_add_right (z .fst) (x .fst) (y .fst) (h .fst),
  le_suc_cancel_right (x .snd) (y .snd) (z .snd) (h .snd))

{` Multiplication by φ is additive and commutes with its powers. `}
def np_phi_add (x y : NPhi)
  : Id NPhi (np_phi (np_add x y)) (np_add (np_phi x) (np_phi y))
  ≔ (
  refl (nat_add (x .snd) (y .snd)),
  nat_add_interchange (x .fst) (y .fst) (x .snd) (y .snd))

def np_phi_pow_add (k : Nat) (x y : NPhi)
  : Id NPhi (np_phi_pow k (np_add x y))
      (np_add (np_phi_pow k x) (np_phi_pow k y))
  ≔ match k [
| zero. ↦ refl (np_add x y)
| suc. k ↦
    cat NPhi (np_phi (np_phi_pow k (np_add x y)))
      (np_phi (np_add (np_phi_pow k x) (np_phi_pow k y)))
      (np_add (np_phi (np_phi_pow k x)) (np_phi (np_phi_pow k y)))
      (ap np_phi (np_phi_pow_add k x y))
      (np_phi_add (np_phi_pow k x) (np_phi_pow k y))]

def np_phi_pow_phi (k : Nat) (x : NPhi)
  : Id NPhi (np_phi_pow k (np_phi x)) (np_phi (np_phi_pow k x))
  ≔ match k [
| zero. ↦ refl (np_phi x)
| suc. k ↦ ap np_phi (np_phi_pow_phi k x)]

{` A coordinatewise comparison at level k persists at every higher
level, and two levels have a common one above them. `}
def raise (R : NPhi → NPhi → Type)
  (pres : (x y : NPhi) → R x y → R (np_phi x) (np_phi y)) (m k : Nat)
  (x y : NPhi) (h : R (np_phi_pow k x) (np_phi_pow k y))
  : R (np_phi_pow (nat_add k m) x) (np_phi_pow (nat_add k m) y)
  ≔ match m [
| zero. ↦ h
| suc. m ↦
    pres (np_phi_pow (nat_add k m) x) (np_phi_pow (nat_add k m) y)
      (raise R pres m k x y h)]

def level (R : NPhi → NPhi → Type) (n n' : Nat) (e : Id Nat n n')
  (x y : NPhi) (h : R (np_phi_pow n x) (np_phi_pow n y))
  : R (np_phi_pow n' x) (np_phi_pow n' y)
  ≔ tr Nat (j ↦ R (np_phi_pow j x) (np_phi_pow j y)) n n' e h

def lift_left (R : NPhi → NPhi → Type)
  (pres : (x y : NPhi) → R x y → R (np_phi x) (np_phi y)) (k m : Nat)
  (x y : NPhi) (h : R (np_phi_pow k x) (np_phi_pow k y))
  : R (np_phi_pow (nat_add k m) x) (np_phi_pow (nat_add k m) y)
  ≔ raise R pres m k x y h

def lift_right (R : NPhi → NPhi → Type)
  (pres : (x y : NPhi) → R x y → R (np_phi x) (np_phi y)) (k m : Nat)
  (x y : NPhi) (h : R (np_phi_pow m x) (np_phi_pow m y))
  : R (np_phi_pow (nat_add k m) x) (np_phi_pow (nat_add k m) y)
  ≔ level R (nat_add m k) (nat_add k m) (nat_add_comm m k) x y
      (raise R pres k m x y h)

{` The order: rewriting, transitivity, addition, cancellation, and
multiplication by φ in both directions. `}
def phi_le_of_cle (x y : NPhi) (h : CLe x y) : PhiLe x y ≔ (zero., h)

def phi_lt_of_clt (x y : NPhi) (h : CLt x y) : PhiLt x y ≔ (zero., h)

{` Certificates are data: raising the exponent by one gives another
certificate of the same comparison, which differs from the first. `}
def phi_le_next (x y : NPhi) (h : PhiLe x y) : PhiLe x y ≔ (
  suc. (h .fst),
  cle_phi (np_phi_pow (h .fst) x) (np_phi_pow (h .fst) y) (h .snd))

def phi_lt_next (x y : NPhi) (h : PhiLt x y) : PhiLt x y ≔ (
  suc. (h .fst),
  clt_phi (np_phi_pow (h .fst) x) (np_phi_pow (h .fst) y) (h .snd))

def phi_le_next_differs (x y : NPhi) (h : PhiLe x y)
  (e : Id (PhiLe x y) h (phi_le_next x y h))
  : Empty
  ≔ nat_neq_suc (h .fst) (e .fst)

def phi_lt_next_differs (x y : NPhi) (h : PhiLt x y)
  (e : Id (PhiLt x y) h (phi_lt_next x y h))
  : Empty
  ≔ nat_neq_suc (h .fst) (e .fst)

def phi_le_not_prop (x y : NPhi) (h : PhiLe x y) (p : IsProp (PhiLe x y))
  : Empty
  ≔ phi_le_next_differs x y h (p h (phi_le_next x y h))

def phi_lt_not_prop (x y : NPhi) (h : PhiLt x y) (p : IsProp (PhiLt x y))
  : Empty
  ≔ phi_lt_next_differs x y h (p h (phi_lt_next x y h))

def phi_lt_weaken (x y : NPhi) (h : PhiLt x y) : PhiLe x y ≔ (
  h .fst,
  clt_weaken (np_phi_pow (h .fst) x) (np_phi_pow (h .fst) y) (h .snd))

{` Rewriting the two sides keeps the exponent k as it is, so that numbers
computed from a comparison, such as the index of phi_archimedes, still
evaluate. `}
def phi_le_rw (x x' y y' : NPhi) (p : Id NPhi x x') (q : Id NPhi y y')
  (h : PhiLe x y)
  : PhiLe x' y'
  ≔ (
  h .fst,
  tr NPhi (z ↦ CLe (np_phi_pow (h .fst) x') (np_phi_pow (h .fst) z)) y y' q
    (tr NPhi (z ↦ CLe (np_phi_pow (h .fst) z) (np_phi_pow (h .fst) y)) x x'
       p (h .snd)))

def phi_lt_rw (x x' y y' : NPhi) (p : Id NPhi x x') (q : Id NPhi y y')
  (h : PhiLt x y)
  : PhiLt x' y'
  ≔ (
  h .fst,
  tr NPhi (z ↦ CLt (np_phi_pow (h .fst) x') (np_phi_pow (h .fst) z)) y y' q
    (tr NPhi (z ↦ CLt (np_phi_pow (h .fst) z) (np_phi_pow (h .fst) y)) x x'
       p (h .snd)))

def phi_le_trans (x y z : NPhi) (h : PhiLe x y) (k : PhiLe y z) : PhiLe x z
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  (n,
   cle_trans (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
     (lift_left CLe cle_phi (h .fst) (k .fst) x y (h .snd))
     (lift_right CLe cle_phi (h .fst) (k .fst) y z (k .snd)))

def phi_lt_le_trans (x y z : NPhi) (h : PhiLt x y) (k : PhiLe y z)
  : PhiLt x z
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  (n,
   clt_cle_trans (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
     (lift_left CLt clt_phi (h .fst) (k .fst) x y (h .snd))
     (lift_right CLe cle_phi (h .fst) (k .fst) y z (k .snd)))

def phi_le_lt_trans (x y z : NPhi) (h : PhiLe x y) (k : PhiLt y z)
  : PhiLt x z
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  (n,
   cle_clt_trans (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
     (lift_left CLe cle_phi (h .fst) (k .fst) x y (h .snd))
     (lift_right CLt clt_phi (h .fst) (k .fst) y z (k .snd)))

def phi_lt_trans (x y z : NPhi) (h : PhiLt x y) (k : PhiLt y z) : PhiLt x z
  ≔ phi_lt_le_trans x y z h (phi_lt_weaken y z k)

{` Adding to both sides. The sums are rewritten through the additivity
of the powers of φ. `}
def phi_le_add (x y z w : NPhi) (h : PhiLe x y) (k : PhiLe z w)
  : PhiLe (np_add x z) (np_add y w)
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  (n,
   tr NPhi (u ↦ CLe u (np_phi_pow n (np_add y w)))
     (np_add (np_phi_pow n x) (np_phi_pow n z)) (np_phi_pow n (np_add x z))
     (inv NPhi (np_phi_pow n (np_add x z))
        (np_add (np_phi_pow n x) (np_phi_pow n z)) (np_phi_pow_add n x z))
     (tr NPhi (u ↦ CLe (np_add (np_phi_pow n x) (np_phi_pow n z)) u)
        (np_add (np_phi_pow n y) (np_phi_pow n w))
        (np_phi_pow n (np_add y w))
        (inv NPhi (np_phi_pow n (np_add y w))
           (np_add (np_phi_pow n y) (np_phi_pow n w))
           (np_phi_pow_add n y w))
        (cle_add (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
           (np_phi_pow n w)
           (lift_left CLe cle_phi (h .fst) (k .fst) x y (h .snd))
           (lift_right CLe cle_phi (h .fst) (k .fst) z w (k .snd)))))

def phi_lt_add (x y z w : NPhi) (h : PhiLt x y) (k : PhiLe z w)
  : PhiLt (np_add x z) (np_add y w)
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  (n,
   tr NPhi (u ↦ CLt u (np_phi_pow n (np_add y w)))
     (np_add (np_phi_pow n x) (np_phi_pow n z)) (np_phi_pow n (np_add x z))
     (inv NPhi (np_phi_pow n (np_add x z))
        (np_add (np_phi_pow n x) (np_phi_pow n z)) (np_phi_pow_add n x z))
     (tr NPhi (u ↦ CLt (np_add (np_phi_pow n x) (np_phi_pow n z)) u)
        (np_add (np_phi_pow n y) (np_phi_pow n w))
        (np_phi_pow n (np_add y w))
        (inv NPhi (np_phi_pow n (np_add y w))
           (np_add (np_phi_pow n y) (np_phi_pow n w))
           (np_phi_pow_add n y w))
        (clt_add (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
           (np_phi_pow n w)
           (lift_left CLt clt_phi (h .fst) (k .fst) x y (h .snd))
           (lift_right CLe cle_phi (h .fst) (k .fst) z w (k .snd)))))

def phi_le_cancel (x y z : NPhi) (h : PhiLe (np_add x z) (np_add y z))
  : PhiLe x y
  ≔
  let n ≔ h .fst in
  (n,
   cle_cancel (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
     (tr NPhi (u ↦ CLe (np_add (np_phi_pow n x) (np_phi_pow n z)) u)
        (np_phi_pow n (np_add y z))
        (np_add (np_phi_pow n y) (np_phi_pow n z)) (np_phi_pow_add n y z)
        (tr NPhi (u ↦ CLe u (np_phi_pow n (np_add y z)))
           (np_phi_pow n (np_add x z))
           (np_add (np_phi_pow n x) (np_phi_pow n z))
           (np_phi_pow_add n x z) (h .snd))))

def phi_lt_cancel (x y z : NPhi) (h : PhiLt (np_add x z) (np_add y z))
  : PhiLt x y
  ≔
  let n ≔ h .fst in
  (n,
   clt_cancel (np_phi_pow n x) (np_phi_pow n y) (np_phi_pow n z)
     (tr NPhi (u ↦ CLt (np_add (np_phi_pow n x) (np_phi_pow n z)) u)
        (np_phi_pow n (np_add y z))
        (np_add (np_phi_pow n y) (np_phi_pow n z)) (np_phi_pow_add n y z)
        (tr NPhi (u ↦ CLt u (np_phi_pow n (np_add y z)))
           (np_phi_pow n (np_add x z))
           (np_add (np_phi_pow n x) (np_phi_pow n z))
           (np_phi_pow_add n x z) (h .snd))))

def phi_lt_phi (x y : NPhi) (h : PhiLt x y) : PhiLt (np_phi x) (np_phi y)
  ≔
  let n ≔ h .fst in
  (n,
   tr NPhi (u ↦ CLt u (np_phi_pow n (np_phi y))) (np_phi (np_phi_pow n x))
     (np_phi_pow n (np_phi x))
     (inv NPhi (np_phi_pow n (np_phi x)) (np_phi (np_phi_pow n x))
        (np_phi_pow_phi n x))
     (tr NPhi (u ↦ CLt (np_phi (np_phi_pow n x)) u)
        (np_phi (np_phi_pow n y)) (np_phi_pow n (np_phi y))
        (inv NPhi (np_phi_pow n (np_phi y)) (np_phi (np_phi_pow n y))
           (np_phi_pow_phi n y))
        (clt_phi (np_phi_pow n x) (np_phi_pow n y) (h .snd))))

def phi_lt_unphi (x y : NPhi) (h : PhiLt (np_phi x) (np_phi y)) : PhiLt x y
  ≔
  let n ≔ h .fst in
  (suc. n,
   tr NPhi (u ↦ CLt (np_phi (np_phi_pow n x)) u) (np_phi_pow n (np_phi y))
     (np_phi (np_phi_pow n y)) (np_phi_pow_phi n y)
     (tr NPhi (u ↦ CLt u (np_phi_pow n (np_phi y)))
        (np_phi_pow n (np_phi x)) (np_phi (np_phi_pow n x))
        (np_phi_pow_phi n x) (h .snd)))

def phi_le_unphi (x y : NPhi) (h : PhiLe (np_phi x) (np_phi y)) : PhiLe x y
  ≔
  let n ≔ h .fst in
  (suc. n,
   tr NPhi (u ↦ CLe (np_phi (np_phi_pow n x)) u) (np_phi_pow n (np_phi y))
     (np_phi (np_phi_pow n y)) (np_phi_pow_phi n y)
     (tr NPhi (u ↦ CLe u (np_phi_pow n (np_phi y)))
        (np_phi_pow n (np_phi x)) (np_phi (np_phi_pow n x))
        (np_phi_pow_phi n x) (h .snd)))

def phi_le_refl (x : NPhi) : PhiLe x x ≔ (zero., cle_refl x)

def phi_le_phi (x y : NPhi) (h : PhiLe x y) : PhiLe (np_phi x) (np_phi y)
  ≔
  let n ≔ h .fst in
  (n,
   tr NPhi (u ↦ CLe u (np_phi_pow n (np_phi y))) (np_phi (np_phi_pow n x))
     (np_phi_pow n (np_phi x))
     (inv NPhi (np_phi_pow n (np_phi x)) (np_phi (np_phi_pow n x))
        (np_phi_pow_phi n x))
     (tr NPhi (u ↦ CLe (np_phi (np_phi_pow n x)) u)
        (np_phi (np_phi_pow n y)) (np_phi_pow n (np_phi y))
        (inv NPhi (np_phi_pow n (np_phi y)) (np_phi (np_phi_pow n y))
           (np_phi_pow_phi n y))
        (cle_phi (np_phi_pow n x) (np_phi_pow n y) (h .snd))))

{` Nothing is below itself, so < and ≥ exclude each other. `}
def phi_lt_irrefl (x : NPhi) (h : PhiLt x x) : Empty
  ≔ no_suc_le_self (np_phi_pow (h .fst) x .snd) (h .snd .snd)

def phi_lt_le_absurd (x y : NPhi) (h : PhiLt x y) (k : PhiLe y x) : Empty
  ≔ phi_lt_irrefl x (phi_lt_le_trans x y x h k)

def phi_lt_asym (x y : NPhi) (h : PhiLt x y) (k : PhiLt y x) : Empty
  ≔ phi_lt_irrefl x (phi_lt_trans x y x h k)

{` Comparing a natural number n with m φ. `}
def BelowPhi (n m : Nat) : Type ≔ PhiLt (n, zero.) (zero., m)

def AbovePhi (n m : Nat) : Type ≔ PhiLt (zero., m) (n, zero.)

def one_lt_phi : BelowPhi 1 1 ≔ (2, ((), ()))

def phi_lt_two : AbovePhi 2 1 ≔ (3, ((), ()))

def above_phi_zero (n : Nat) : AbovePhi (suc. n) zero. ≔ (1, ((), ()))

def below_phi_zero (m : Nat) : BelowPhi zero. (suc. m) ≔ (zero., ((), ()))

{` Raising n or m keeps the comparison. `}
def above_phi_suc (n m : Nat) (h : AbovePhi n m) : AbovePhi (suc. n) m
  ≔ phi_lt_le_trans (zero., m) (n, zero.) (suc. n, zero.) h
      (phi_le_of_cle (n, zero.) (suc. n, zero.) (le_suc n, ()))

def below_phi_suc (n m : Nat) (h : BelowPhi n m) : BelowPhi n (suc. m)
  ≔ phi_lt_le_trans (n, zero.) (zero., m) (zero., suc. m) h
      (phi_le_of_cle (zero., m) (zero., suc. m) ((), le_suc m))

{` n < n φ for n ≥ 1, by adding 1 < φ to itself. `}
def nat_below_phi (n : Nat) : BelowPhi (suc. n) (suc. n) ≔ match n [
| zero. ↦ one_lt_phi
| suc. n ↦
    phi_lt_add (suc. n, zero.) (zero., suc. n) (1, zero.) (zero., 1)
      (nat_below_phi n) (phi_lt_weaken (1, zero.) (zero., 1) one_lt_phi)]

{` Euclid's algorithm. If n ≤ m + 1 then n < (m + 1) φ. Otherwise
n = (m + 1) + (r + 1), and comparing m + 1 with (r + 1) φ decides the
comparison of n with (m + 1) φ, the other way round: multiply both
sides by φ and use φ² = φ + 1. The first argument decreases. `}
def euclid_below (m r : Nat) (h : AbovePhi (suc. m) (suc. r))
  : BelowPhi (nat_add (suc. r) (suc. m)) (suc. m)
  ≔ phi_lt_unphi (nat_add (suc. r) (suc. m), zero.) (zero., suc. m)
      (phi_lt_add (zero., suc. r) (suc. m, zero.) (zero., suc. m)
         (zero., suc. m) h
         (phi_le_of_cle (zero., suc. m) (zero., suc. m)
            (cle_refl (zero., suc. m))))

def euclid_above (m r : Nat) (h : BelowPhi (suc. m) (suc. r))
  : AbovePhi (nat_add (suc. r) (suc. m)) (suc. m)
  ≔ phi_lt_unphi (zero., suc. m) (nat_add (suc. r) (suc. m), zero.)
      (phi_lt_add (suc. m, zero.) (zero., suc. r) (zero., suc. m)
         (zero., suc. m) h
         (phi_le_of_cle (zero., suc. m) (zero., suc. m)
            (cle_refl (zero., suc. m))))

def phi_compare_fuel (f n m : Nat) (h : Le n f)
  : Sum (BelowPhi n (suc. m)) (AbovePhi n (suc. m))
  ≔ match le_dec n (suc. m) [
| inl. le ↦
    inl.
      (phi_le_lt_trans (n, zero.) (suc. m, zero.) (zero., suc. m)
         (phi_le_of_cle (n, zero.) (suc. m, zero.) (le, ()))
         (nat_below_phi m))
| inr. gt ↦ match f [
  | zero. ↦
      absurd (Sum (BelowPhi n (suc. m)) (AbovePhi n (suc. m)))
        (gt (le_trans n zero. (suc. m) h ()))
  | suc. f ↦
      let r ≔ nat_sub n (suc. (suc. m)) in
      let e : Id Nat (nat_add (suc. r) (suc. m)) n
        ≔ cat Nat (nat_add (suc. r) (suc. m)) (nat_add r (suc. (suc. m))) n
            (nat_add_suc_left r (suc. m))
            (sub_add_from_le n (suc. (suc. m))
               (lt_from_not_le n (suc. m) gt)) in
      let small : Le (suc. m) f
        ≔ le_trans (suc. (suc. m)) n (suc. f)
            (lt_from_not_le n (suc. m) gt) h in
      match phi_compare_fuel f (suc. m) r small [
      | inl. below ↦
          inr.
            (phi_lt_rw (zero., suc. m) (zero., suc. m)
               (nat_add (suc. r) (suc. m), zero.) (n, zero.)
               (zero., suc. (refl m)) (e, zero.) (euclid_above m r below))
      | inr. above ↦
          inl.
            (phi_lt_rw (nat_add (suc. r) (suc. m), zero.) (n, zero.)
               (zero., suc. m) (zero., suc. m) (e, zero.)
               (zero., suc. (refl m)) (euclid_below m r above))]]]

def phi_compare (n m : Nat)
  : Sum (BelowPhi n (suc. m)) (AbovePhi n (suc. m))
  ≔ phi_compare_fuel n n m (le_refl n)

{` Any two numbers compare: x ≤ y or y < x. Comparing n with m φ is
phi_compare when m ≥ 1. In general, the coordinatewise smaller parts of
x and y are added to both sides of such a comparison, unless one of x
and y is coordinatewise below the other. `}
def phi_nat_le_dec (n m : Nat)
  : Sum (PhiLe (n, zero.) (zero., m)) (PhiLt (zero., m) (n, zero.))
  ≔ match m [
| zero. ↦ match n [
  | zero. ↦ inl. (phi_le_refl (zero., zero.))
  | suc. n ↦ inr. (above_phi_zero n)]
| suc. m ↦ match phi_compare n m [
  | inl. below ↦ inl. (phi_lt_weaken (n, zero.) (zero., suc. m) below)
  | inr. above ↦ inr. above]]

def phi_nat_ge_dec (n m : Nat)
  : Sum (PhiLe (zero., m) (n, zero.)) (PhiLt (n, zero.) (zero., m))
  ≔ match m [
| zero. ↦ inl. (phi_le_of_cle (zero., zero.) (n, zero.) ((), ()))
| suc. m ↦ match phi_compare n m [
  | inl. below ↦ inr. below
  | inr. above ↦ inl. (phi_lt_weaken (zero., suc. m) (n, zero.) above)]]

def le_from_not_le (m n : Nat) (h : Not (Le m n)) : Le n m
  ≔ le_trans n (suc. n) m (le_suc n) (lt_from_not_le m n h)

def phi_le_dec (x y : NPhi) : Sum (PhiLe x y) (PhiLt y x)
  ≔ match le_dec (x .snd) (y .snd) [
| inl. bd ↦ match le_dec (y .fst) (x .fst) [
  | inl. ca ↦
      let n ≔ nat_sub (x .fst) (y .fst) in
      let m ≔ nat_sub (y .snd) (x .snd) in
      let z : NPhi ≔ (y .fst, x .snd) in
      let ex : Id NPhi (np_add (n, zero.) z) x ≔ (
        sub_add_from_le (x .fst) (y .fst) ca,
        nat_add_zero_left (x .snd)) in
      let ey : Id NPhi (np_add (zero., m) z) y ≔ (
        nat_add_zero_left (y .fst),
        sub_add_from_le (y .snd) (x .snd) bd) in
      match phi_nat_le_dec n m [
      | inl. le ↦
          inl.
            (phi_le_rw (np_add (n, zero.) z) x (np_add (zero., m) z) y ex
               ey (phi_le_add (n, zero.) (zero., m) z z le (phi_le_refl z)))
      | inr. lt ↦
          inr.
            (phi_lt_rw (np_add (zero., m) z) y (np_add (n, zero.) z) x ey
               ex (phi_lt_add (zero., m) (n, zero.) z z lt (phi_le_refl z)))]
  | inr. ac ↦
      inl. (phi_le_of_cle x y (le_from_not_le (y .fst) (x .fst) ac, bd))]
| inr. db ↦ match le_dec (x .fst) (y .fst) [
  | inl. ac ↦
      let n ≔ nat_sub (y .fst) (x .fst) in
      let m ≔ nat_sub (x .snd) (y .snd) in
      let z : NPhi ≔ (x .fst, y .snd) in
      let ex : Id NPhi (np_add (zero., m) z) x ≔ (
        nat_add_zero_left (x .fst),
        sub_add_from_le (x .snd) (y .snd)
          (le_from_not_le (x .snd) (y .snd) db)) in
      let ey : Id NPhi (np_add (n, zero.) z) y ≔ (
        sub_add_from_le (y .fst) (x .fst) ac,
        nat_add_zero_left (y .snd)) in
      match phi_nat_ge_dec n m [
      | inl. le ↦
          inl.
            (phi_le_rw (np_add (zero., m) z) x (np_add (n, zero.) z) y ex
               ey (phi_le_add (zero., m) (n, zero.) z z le (phi_le_refl z)))
      | inr. lt ↦
          inr.
            (phi_lt_rw (np_add (n, zero.) z) y (np_add (zero., m) z) x ey
               ex (phi_lt_add (n, zero.) (zero., m) z z lt (phi_le_refl z)))]
  | inr. ca ↦
      inr.
        (phi_lt_of_clt y x
           (le_from_not_le (x .fst) (y .fst) ca,
            lt_from_not_le (x .snd) (y .snd) db))]]

def phi_lt_dec (x y : NPhi) : Sum (PhiLt x y) (PhiLe y x)
  ≔ match phi_le_dec y x [ inl. le ↦ inr. le | inr. lt ↦ inl. lt ]

{` Scaling by a natural number commutes with multiplication by φ. `}
def np_scale (i : Nat) (x : NPhi) : NPhi ≔ (
  nat_mul (x .fst) i,
  nat_mul (x .snd) i)

def np_phi_scale (i : Nat) (x : NPhi)
  : Id NPhi (np_phi (np_scale i x)) (np_scale i (np_phi x))
  ≔ (
  refl (nat_mul (x .snd) i),
  inv Nat (nat_mul (nat_add (x .fst) (x .snd)) i)
    (nat_add (nat_mul (x .fst) i) (nat_mul (x .snd) i))
    (nat_mul_add_right (x .fst) (x .snd) i))

def np_phi_pow_scale (k i : Nat) (x : NPhi)
  : Id NPhi (np_phi_pow k (np_scale i x)) (np_scale i (np_phi_pow k x))
  ≔ match k [
| zero. ↦ refl (np_scale i x)
| suc. k ↦
    cat NPhi (np_phi (np_phi_pow k (np_scale i x)))
      (np_phi (np_scale i (np_phi_pow k x)))
      (np_scale i (np_phi (np_phi_pow k x)))
      (ap np_phi (np_phi_pow_scale k i x))
      (np_phi_scale i (np_phi_pow k x))]

def mul_suc_left (a i : Nat)
  : Id Nat (nat_mul (suc. a) i) (nat_add (nat_mul a i) i)
  ≔ cat Nat (nat_mul (suc. a) i) (nat_add (nat_mul a i) (nat_mul 1 i))
      (nat_add (nat_mul a i) i) (nat_mul_add_right a 1 i)
      (ap (nat_add (nat_mul a i)) (nat_mul_one_left i))

def nat_add_shuffle (a b c d : Nat)
  : Id Nat (nat_add a (nat_add c (nat_add b d)))
      (nat_add (nat_add a b) (nat_add c d))
  ≔ inv Nat (nat_add (nat_add a b) (nat_add c d))
      (nat_add a (nat_add c (nat_add b d)))
      (cat Nat (nat_add (nat_add a b) (nat_add c d))
         (nat_add (nat_add a c) (nat_add b d))
         (nat_add a (nat_add c (nat_add b d)))
         (nat_add_interchange a b c d) (nat_add_assoc a c (nat_add b d)))

{` The Archimedean property: if x < y then i x + z ≤ i y for some i.
Below, X < Y coordinatewise with the second coordinates at least 1
apart, and i is the sum of the coordinates of Z; then one
multiplication by φ gives i X + Z ≤ i Y coordinatewise. `}
def archimedes_step (X Y Z : NPhi) (h : CLt X Y)
  : CLe (np_phi (np_add (np_scale (nat_add (Z .fst) (Z .snd)) X) Z))
      (np_phi (np_scale (nat_add (Z .fst) (Z .snd)) Y))
  ≔
  let i ≔ nat_add (Z .fst) (Z .snd) in
  let gap : Le (nat_add (nat_mul (X .snd) i) i) (nat_mul (Y .snd) i)
    ≔ le_from_id (nat_mul (suc. (X .snd)) i)
        (nat_add (nat_mul (X .snd) i) i) (nat_mul (Y .snd) i)
        (mul_suc_left (X .snd) i)
        (mul_le_mul_right (suc. (X .snd)) (Y .snd) i (h .snd)) in
  (le_trans (nat_add (nat_mul (X .snd) i) (Z .snd))
     (nat_add (nat_mul (X .snd) i) i) (nat_mul (Y .snd) i)
     (add_le_add_left (Z .snd) i (nat_mul (X .snd) i)
        (le_add_left (Z .fst) (Z .snd))) gap,
   le_from_id
     (nat_add (nat_mul (X .fst) i) (nat_add (nat_mul (X .snd) i) i))
     (nat_add (nat_add (nat_mul (X .fst) i) (Z .fst))
        (nat_add (nat_mul (X .snd) i) (Z .snd)))
     (nat_add (nat_mul (Y .fst) i) (nat_mul (Y .snd) i))
     (nat_add_shuffle (nat_mul (X .fst) i) (Z .fst) (nat_mul (X .snd) i)
        (Z .snd))
     (add_le_add (nat_mul (X .fst) i) (nat_mul (Y .fst) i)
        (nat_add (nat_mul (X .snd) i) i) (nat_mul (Y .snd) i)
        (mul_le_mul_right (X .fst) (Y .fst) i (h .fst)) gap))

def phi_archimedes (x y z : NPhi) (h : PhiLt x y)
  : Pair Nat (i ↦ PhiLe (np_add (np_scale i x) z) (np_scale i y))
  ≔
  let k ≔ h .fst in
  let Z ≔ np_phi_pow k z in
  let i ≔ nat_add (Z .fst) (Z .snd) in
  let left
    : Id NPhi (np_add (np_scale i (np_phi_pow k x)) Z)
        (np_phi_pow k (np_add (np_scale i x) z))
    ≔ inv NPhi (np_phi_pow k (np_add (np_scale i x) z))
        (np_add (np_scale i (np_phi_pow k x)) Z)
        (cat NPhi (np_phi_pow k (np_add (np_scale i x) z))
           (np_add (np_phi_pow k (np_scale i x)) Z)
           (np_add (np_scale i (np_phi_pow k x)) Z)
           (np_phi_pow_add k (np_scale i x) z)
           (ap (u ↦ np_add u Z) (np_phi_pow_scale k i x))) in
  (i,
   (suc. k,
    tr NPhi (u ↦ CLe (np_phi u) (np_phi (np_phi_pow k (np_scale i y))))
      (np_add (np_scale i (np_phi_pow k x)) Z)
      (np_phi_pow k (np_add (np_scale i x) z)) left
      (tr NPhi
         (u ↦
          CLe (np_phi (np_add (np_scale i (np_phi_pow k x)) Z)) (np_phi u))
         (np_scale i (np_phi_pow k y)) (np_phi_pow k (np_scale i y))
         (inv NPhi (np_phi_pow k (np_scale i y))
            (np_scale i (np_phi_pow k y)) (np_phi_pow_scale k i y))
         (archimedes_step (np_phi_pow k x) (np_phi_pow k y) Z (h .snd)))))

{` Scaling by a natural number preserves the order, strictly when the
factor is positive. `}
def cle_scale (i : Nat) (x y : NPhi) (h : CLe x y)
  : CLe (np_scale i x) (np_scale i y)
  ≔ (
  mul_le_mul_right (x .fst) (y .fst) i (h .fst),
  mul_le_mul_right (x .snd) (y .snd) i (h .snd))

def clt_scale (i : Nat) (x y : NPhi) (h : CLt x y)
  : CLt (np_scale (suc. i) x) (np_scale (suc. i) y)
  ≔ (
  mul_le_mul_right (x .fst) (y .fst) (suc. i) (h .fst),
  add_le_add (nat_mul (x .snd) i) (nat_mul (y .snd) i) (suc. (x .snd))
    (y .snd) (mul_le_mul_right (x .snd) (y .snd) i (clt_weaken x y h .snd))
    (h .snd))

def phi_le_scale (i : Nat) (x y : NPhi) (h : PhiLe x y)
  : PhiLe (np_scale i x) (np_scale i y)
  ≔
  let n ≔ h .fst in
  (n,
   tr NPhi (u ↦ CLe u (np_phi_pow n (np_scale i y)))
     (np_scale i (np_phi_pow n x)) (np_phi_pow n (np_scale i x))
     (inv NPhi (np_phi_pow n (np_scale i x)) (np_scale i (np_phi_pow n x))
        (np_phi_pow_scale n i x))
     (tr NPhi (u ↦ CLe (np_scale i (np_phi_pow n x)) u)
        (np_scale i (np_phi_pow n y)) (np_phi_pow n (np_scale i y))
        (inv NPhi (np_phi_pow n (np_scale i y))
           (np_scale i (np_phi_pow n y)) (np_phi_pow_scale n i y))
        (cle_scale i (np_phi_pow n x) (np_phi_pow n y) (h .snd))))

def phi_lt_scale (i : Nat) (x y : NPhi) (h : PhiLt x y)
  : PhiLt (np_scale (suc. i) x) (np_scale (suc. i) y)
  ≔
  let n ≔ h .fst in
  (n,
   tr NPhi (u ↦ CLt u (np_phi_pow n (np_scale (suc. i) y)))
     (np_scale (suc. i) (np_phi_pow n x))
     (np_phi_pow n (np_scale (suc. i) x))
     (inv NPhi (np_phi_pow n (np_scale (suc. i) x))
        (np_scale (suc. i) (np_phi_pow n x))
        (np_phi_pow_scale n (suc. i) x))
     (tr NPhi (u ↦ CLt (np_scale (suc. i) (np_phi_pow n x)) u)
        (np_scale (suc. i) (np_phi_pow n y))
        (np_phi_pow n (np_scale (suc. i) y))
        (inv NPhi (np_phi_pow n (np_scale (suc. i) y))
           (np_scale (suc. i) (np_phi_pow n y))
           (np_phi_pow_scale n (suc. i) y))
        (clt_scale i (np_phi_pow n x) (np_phi_pow n y) (h .snd))))

{` On numbers without φ the order is that of ℕ. `}
def nat_lt_from_phi_lt (a b : Nat) (h : PhiLt (a, zero.) (b, zero.))
  : Le (suc. a) b
  ≔ match le_dec (suc. a) b [
| inl. ok ↦ ok
| inr. n ↦
    absurd (Le (suc. a) b)
      (phi_lt_le_absurd (a, zero.) (b, zero.) h
         (phi_le_of_cle (b, zero.) (a, zero.)
            (lt_from_not_le (suc. a) b n, ())))]

{` l φ ≤ n + 1 is strict, as φ is irrational. `}
def above_phi_from_le (n l : Nat) (h : PhiLe (zero., l) (suc. n, zero.))
  : AbovePhi (suc. n) l
  ≔ match l [
| zero. ↦ above_phi_zero n
| suc. l ↦ match phi_compare (suc. n) l [
  | inl. b ↦
      absurd (AbovePhi (suc. n) (suc. l))
        (phi_lt_le_absurd (suc. n, zero.) (zero., suc. l) b h)
  | inr. a ↦ a]]

{` n φ < 2 n for n ≥ 1. `}
def phi_mul_lt_double (n : Nat)
  : AbovePhi (nat_add (suc. n) (suc. n)) (suc. n)
  ≔ match n [
| zero. ↦ phi_lt_two
| suc. n ↦
    phi_lt_rw (zero., suc. (suc. n)) (zero., suc. (suc. n))
      (suc. (suc. (suc. (nat_add (suc. n) n))), zero.)
      (suc. (suc. (nat_add (suc. (suc. n)) n)), zero.)
      (refl (zero., suc. (suc. n)))
      (suc.
         (suc.
            (inv Nat (nat_add (suc. (suc. n)) n)
               (suc. (nat_add (suc. n) n)) (nat_add_suc_left (suc. n) n))),
       refl (zero. : Nat))
      (phi_lt_add (zero., suc. n) (nat_add (suc. n) (suc. n), zero.)
         (zero., 1) (2, zero.) (phi_mul_lt_double n)
         (phi_lt_weaken (zero., 1) (2, zero.) phi_lt_two))]

{` Addition is commutative, so a sum can also be cancelled on the left. `}
def np_add_comm (x y : NPhi) : Id NPhi (np_add x y) (np_add y x) ≔ (
  nat_add_comm (x .fst) (y .fst),
  nat_add_comm (x .snd) (y .snd))

def phi_lt_cancel_left (x y z : NPhi) (h : PhiLt (np_add z x) (np_add z y))
  : PhiLt x y
  ≔ phi_lt_cancel x y z
      (phi_lt_rw (np_add z x) (np_add x z) (np_add z y) (np_add y z)
         (np_add_comm z x) (np_add_comm z y) h)

{` Rearranging sums. `}
def np_add_right_comm (x y z : NPhi)
  : Id NPhi (np_add (np_add x y) z) (np_add (np_add x z) y)
  ≔ (
  nat_add_right_comm (x .fst) (y .fst) (z .fst),
  nat_add_right_comm (x .snd) (y .snd) (z .snd))

def np_add_interchange (x y z w : NPhi)
  : Id NPhi (np_add (np_add x y) (np_add z w))
      (np_add (np_add x z) (np_add y w))
  ≔ (
  nat_add_interchange (x .fst) (y .fst) (z .fst) (w .fst),
  nat_add_interchange (x .snd) (y .snd) (z .snd) (w .snd))

{` Comparing differences. Read PhiLe (np_add a d) (np_add c b) as
a − b ≤ c − d: it carries over to any other way a' − b' and c' − d' of
writing the two differences, that is with a + b' = a' + b and
c + d' = c' + d (phi_le_diff, phi_lt_diff). In particular L ≤ M gives
L' ≤ M' when M − L = M' − L' (phi_le_shift, phi_lt_shift). `}
def diff_shift (a b d a' b' d' : NPhi)
  (e : Id NPhi (np_add a b') (np_add a' b))
  : Id NPhi (np_add (np_add a d) (np_add b' d'))
      (np_add (np_add a' d') (np_add b d))
  ≔ calc
  np_add (np_add a d) (np_add b' d')
  = np_add (np_add a b') (np_add d d')
      by np_add_interchange a d b' d'
  = np_add (np_add a' b) (np_add d d')
      by ap (u ↦ np_add u (np_add d d')) e
  = np_add (np_add a' b) (np_add d' d)
      by ap (np_add (np_add a' b)) (np_add_comm d d')
  = np_add (np_add a' d') (np_add b d)
      by np_add_interchange a' b d' d ∎

def diff_shift_right (c b d c' b' d' : NPhi)
  (f : Id NPhi (np_add c d') (np_add c' d))
  : Id NPhi (np_add (np_add c b) (np_add b' d'))
      (np_add (np_add c' b') (np_add b d))
  ≔ calc
  np_add (np_add c b) (np_add b' d')
  = np_add (np_add c b) (np_add d' b')
      by ap (np_add (np_add c b)) (np_add_comm b' d')
  = np_add (np_add c' b') (np_add d b)
      by diff_shift c d b c' d' b' f
  = np_add (np_add c' b') (np_add b d)
      by ap (np_add (np_add c' b')) (np_add_comm d b) ∎

def phi_le_diff (a b c d a' b' c' d' : NPhi)
  (e : Id NPhi (np_add a b') (np_add a' b))
  (f : Id NPhi (np_add c d') (np_add c' d))
  (h : PhiLe (np_add a d) (np_add c b))
  : PhiLe (np_add a' d') (np_add c' b')
  ≔ phi_le_cancel (np_add a' d') (np_add c' b') (np_add b d)
      (phi_le_rw (np_add (np_add a d) (np_add b' d'))
         (np_add (np_add a' d') (np_add b d))
         (np_add (np_add c b) (np_add b' d'))
         (np_add (np_add c' b') (np_add b d)) (diff_shift a b d a' b' d' e)
         (diff_shift_right c b d c' b' d' f)
         (phi_le_add (np_add a d) (np_add c b) (np_add b' d')
            (np_add b' d') h (phi_le_refl (np_add b' d'))))

def phi_lt_diff (a b c d a' b' c' d' : NPhi)
  (e : Id NPhi (np_add a b') (np_add a' b))
  (f : Id NPhi (np_add c d') (np_add c' d))
  (h : PhiLt (np_add a d) (np_add c b))
  : PhiLt (np_add a' d') (np_add c' b')
  ≔ phi_lt_cancel (np_add a' d') (np_add c' b') (np_add b d)
      (phi_lt_rw (np_add (np_add a d) (np_add b' d'))
         (np_add (np_add a' d') (np_add b d))
         (np_add (np_add c b) (np_add b' d'))
         (np_add (np_add c' b') (np_add b d)) (diff_shift a b d a' b' d' e)
         (diff_shift_right c b d c' b' d' f)
         (phi_lt_add (np_add a d) (np_add c b) (np_add b' d')
            (np_add b' d') h (phi_le_refl (np_add b' d'))))

def phi_le_shift (L M L' M' : NPhi)
  (e : Id NPhi (np_add M L') (np_add M' L)) (h : PhiLe L M)
  : PhiLe L' M'
  ≔ phi_le_cancel L' M' L
      (phi_le_rw (np_add L L') (np_add L' L) (np_add M L') (np_add M' L)
         (np_add_comm L L') e (phi_le_add L M L' L' h (phi_le_refl L')))

def phi_lt_shift (L M L' M' : NPhi)
  (e : Id NPhi (np_add M L') (np_add M' L)) (h : PhiLt L M)
  : PhiLt L' M'
  ≔ phi_lt_cancel L' M' L
      (phi_lt_rw (np_add L L') (np_add L' L) (np_add M L') (np_add M' L)
         (np_add_comm L L') e (phi_lt_add L M L' L' h (phi_le_refl L')))

{` Antisymmetry: x ≤ y ≤ x only when x and y are the same pair. Read as
real numbers, a + b φ determines a and b, which is the irrationality of
φ once more. `}
def np_phi_injective (x y : NPhi) (e : Id NPhi (np_phi x) (np_phi y))
  : Id NPhi x y
  ≔ (
  nat_add_cancel_right (x .snd) (x .fst) (y .fst)
    (cat Nat (nat_add (x .fst) (x .snd)) (nat_add (y .fst) (y .snd))
       (nat_add (y .fst) (x .snd)) (e .snd)
       (ap (nat_add (y .fst)) (inv Nat (x .snd) (y .snd) (e .fst)))),
  e .fst)

def np_phi_pow_injective (k : Nat) (x y : NPhi)
  (e : Id NPhi (np_phi_pow k x) (np_phi_pow k y))
  : Id NPhi x y
  ≔ match k [
| zero. ↦ e
| suc. k ↦
    np_phi_pow_injective k x y
      (np_phi_injective (np_phi_pow k x) (np_phi_pow k y) e)]

def cle_antisym (x y : NPhi) (h : CLe x y) (k : CLe y x) : Id NPhi x y ≔ (
  le_antisym (x .fst) (y .fst) (h .fst) (k .fst),
  le_antisym (x .snd) (y .snd) (h .snd) (k .snd))

def phi_le_antisym (x y : NPhi) (h : PhiLe x y) (k : PhiLe y x)
  : Id NPhi x y
  ≔
  let n ≔ nat_add (h .fst) (k .fst) in
  np_phi_pow_injective n x y
    (cle_antisym (np_phi_pow n x) (np_phi_pow n y)
       (lift_left CLe cle_phi (h .fst) (k .fst) x y (h .snd))
       (lift_right CLe cle_phi (h .fst) (k .fst) y x (k .snd)))
