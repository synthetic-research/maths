{` Bijections and permutations. A bijective map has an inverse, made of
the preimages that Surjective provides (bij_inv), and the inverse is
bijective (bijective_inv). A map with a two-sided inverse is bijective
(bijective_from_inverse), and identities and composites of bijections
are bijective (bijective_id, bijective_comp).

The permutations of Fin n are its bijections to itself (Perm). They form
a set, two of them are identified as soon as their maps agree at every
element (perm_ext), and they form a group under composition
(perm_group): the symmetric group.

Finite sums are invariant under bijections (fin_sum_bij), by double
counting. Each term h (s r) is the sum over y of δ(s r, y) h y, where
δ(x, y) is point n x 1 y. The two sums can be exchanged (fin_sum_comm),
and for each y the sum over r of δ(s r, y) is δ summed over its first
argument at the preimage of y, which is 1 (point_iff,
fin_sum_point_left). `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "hlevel"
import "group"

{` Inverses and composites of bijections. `}
def bij_inv (A B : Type) (f : A → B) (b : Bijective A B f) (y : B) : A
  ≔ b .snd y .fst

def bij_inv_right (A B : Type) (f : A → B) (b : Bijective A B f) (y : B)
  : Id B (f (bij_inv A B f b y)) y
  ≔ b .snd y .snd

def bij_inv_left (A B : Type) (f : A → B) (b : Bijective A B f) (x : A)
  : Id A (bij_inv A B f b (f x)) x
  ≔ b .fst (bij_inv A B f b (f x)) x (bij_inv_right A B f b (f x))

def bijective_from_inverse (A B : Type) (f : A → B) (g : B → A)
  (gf : (x : A) → Id A (g (f x)) x) (fg : (y : B) → Id B (f (g y)) y)
  : Bijective A B f
  ≔ (
  x y e ↦
    cat A x (g (f x)) y (inv A (g (f x)) x (gf x))
      (cat A (g (f x)) (g (f y)) y (ap g e) (gf y)),
  y ↦ (g y, fg y))

def bijective_inv (A B : Type) (f : A → B) (b : Bijective A B f)
  : Bijective B A (bij_inv A B f b)
  ≔ bijective_from_inverse B A (bij_inv A B f b) f (bij_inv_right A B f b)
      (bij_inv_left A B f b)

def bijective_id (A : Type) : Bijective A A (x ↦ x)
  ≔ bijective_from_inverse A A (x ↦ x) (x ↦ x) (x ↦ refl x) (x ↦ refl x)

def bijective_comp (A B C : Type) (f : A → B) (g : B → C)
  (bf : Bijective A B f) (bg : Bijective B C g)
  : Bijective A C (x ↦ g (f x))
  ≔ bijective_from_inverse A C (x ↦ g (f x))
      (z ↦ bij_inv A B f bf (bij_inv B C g bg z))
      (x ↦
       cat A (bij_inv A B f bf (bij_inv B C g bg (g (f x))))
         (bij_inv A B f bf (f x)) x
         (ap (bij_inv A B f bf) (bij_inv_left B C g bg (f x)))
         (bij_inv_left A B f bf x))
      (z ↦
       cat C (g (f (bij_inv A B f bf (bij_inv B C g bg z))))
         (g (bij_inv B C g bg z)) z
         (ap g (bij_inv_right A B f bf (bij_inv B C g bg z)))
         (bij_inv_right B C g bg z))

{` Permutations of Fin n, and the symmetric group. `}
def Perm (n : Nat) : Type
  ≔ Pair (Fin n → Fin n) (f ↦ Bijective (Fin n) (Fin n) f)

def perm_bijective_is_prop (n : Nat) (f : Fin n → Fin n)
  : IsProp (Bijective (Fin n) (Fin n) f)
  ≔ bijective_is_prop (Fin n) (Fin n) (fin_is_set n) (fin_is_set n) f

def perm_ext (n : Nat) (s t : Perm n)
  (e : (i : Fin n) → Id (Fin n) (s .fst i) (t .fst i))
  : Id (Perm n) s t
  ≔ pair_id_from_fst (Fin n → Fin n) (f ↦ Bijective (Fin n) (Fin n) f)
      (perm_bijective_is_prop n) s t
      (funext (Fin n) (Fin n) (s .fst) (t .fst) e)

def perm_is_set (n : Nat) : IsSet (Perm n)
  ≔ pair_is_set (Fin n → Fin n) (fun_is_set (Fin n) (Fin n) (fin_is_set n))
      (f ↦ Bijective (Fin n) (Fin n) f) (perm_bijective_is_prop n)

def perm_id (n : Nat) : Perm n ≔ (i ↦ i, bijective_id (Fin n))

def perm_comp (n : Nat) (s t : Perm n) : Perm n ≔ (
  i ↦ s .fst (t .fst i),
  bijective_comp (Fin n) (Fin n) (Fin n) (t .fst) (s .fst) (t .snd)
    (s .snd))

def perm_inv (n : Nat) (s : Perm n) : Perm n ≔ (
  bij_inv (Fin n) (Fin n) (s .fst) (s .snd),
  bijective_inv (Fin n) (Fin n) (s .fst) (s .snd))

def perm_group (n : Nat) : Group (Perm n) ≔ (
  is_set ≔ perm_is_set n,
  mul ≔ perm_comp n,
  unit ≔ perm_id n,
  inv ≔ perm_inv n,
  unit_left ≔ s ↦
    perm_ext n (perm_comp n (perm_id n) s) s (i ↦ refl (s .fst i)),
  unit_right ≔ s ↦
    perm_ext n (perm_comp n s (perm_id n)) s (i ↦ refl (s .fst i)),
  inverse_left ≔ s ↦
    perm_ext n (perm_comp n (perm_inv n s) s) (perm_id n)
      (i ↦ bij_inv_left (Fin n) (Fin n) (s .fst) (s .snd) i),
  inverse_right ≔ s ↦
    perm_ext n (perm_comp n s (perm_inv n s)) (perm_id n)
      (i ↦ bij_inv_right (Fin n) (Fin n) (s .fst) (s .snd) i),
  assoc ≔ s t u ↦
    perm_ext n (perm_comp n (perm_comp n s t) u)
      (perm_comp n s (perm_comp n t u))
      (i ↦ refl (s .fst (t .fst (u .fst i)))))

{` Exchanging two finite sums, and taking a constant factor out. `}
def fin_sum_comm (n k : Nat) (f : Fin n → Fin k → Nat)
  : Id Nat (fin_sum n (i ↦ fin_sum k (j ↦ f i j)))
      (fin_sum k (j ↦ fin_sum n (i ↦ f i j)))
  ≔ match n [
| zero. ↦ inv Nat (fin_sum k (vzero k)) zero. (fin_sum_zero k)
| suc. n ↦ calc
    nat_add (fin_sum k (j ↦ f none. j))
      (fin_sum n (i ↦ fin_sum k (j ↦ f (some. i) j)))
    = nat_add (fin_sum k (j ↦ f none. j))
        (fin_sum k (j ↦ fin_sum n (i ↦ f (some. i) j)))
        by ap (nat_add (fin_sum k (j ↦ f none. j)))
             (fin_sum_comm n k (i j ↦ f (some. i) j))
    = fin_sum k (j ↦ nat_add (f none. j) (fin_sum n (i ↦ f (some. i) j)))
        by ← fin_sum_add k (j ↦ f none. j)
               (j ↦ fin_sum n (i ↦ f (some. i) j)) ∎]

def fin_sum_mul_right (n : Nat) (f : Fin n → Nat) (c : Nat)
  : Id Nat (fin_sum n (i ↦ nat_mul (f i) c)) (nat_mul (fin_sum n f) c)
  ≔ match n [
| zero. ↦ inv Nat (nat_mul zero. c) zero. (nat_mul_zero_left c)
| suc. n ↦ calc
    nat_add (nat_mul (f none.) c) (fin_sum n (i ↦ nat_mul (f (some. i)) c))
    = nat_add (nat_mul (f none.) c)
        (nat_mul (fin_sum n (i ↦ f (some. i))) c)
        by ap (nat_add (nat_mul (f none.) c))
             (fin_sum_mul_right n (i ↦ f (some. i)) c)
    = nat_mul (nat_add (f none.) (fin_sum n (i ↦ f (some. i)))) c
        by ← nat_mul_add_right (f none.) (fin_sum n (i ↦ f (some. i))) c ∎]

def fin_sum_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat)
  : Id Nat (fin_sum n (i ↦ nat_mul c (f i))) (nat_mul c (fin_sum n f))
  ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦ calc
    nat_add (nat_mul c (f none.)) (fin_sum n (i ↦ nat_mul c (f (some. i))))
    = nat_add (nat_mul c (f none.))
        (nat_mul c (fin_sum n (i ↦ f (some. i))))
        by ap (nat_add (nat_mul c (f none.)))
             (fin_sum_mul_left n c (i ↦ f (some. i)))
    = nat_mul c (nat_add (f none.) (fin_sum n (i ↦ f (some. i))))
        by ← nat_mul_add_left c (f none.) (fin_sum n (i ↦ f (some. i))) ∎]

{` The Kronecker delta on Fin n: point n i 1 k is 1 at k = i and 0
elsewhere. It is equal at two pairs whose equalities imply each other,
and summed over its first argument it is 1. `}
def point_self (n : Nat) (i : Fin n) (x : Nat) : Id Nat (point n i x i) x
  ≔ update_at Nat n i x (_ ↦ zero.)

def point_away (n : Nat) (i k : Fin n) (x : Nat) (q : Not (Id (Fin n) i k))
  : Id Nat (point n i x k) zero.
  ≔ update_away Nat n i k x (_ ↦ zero.) q

def point_iff (n : Nat) (i k i' k' : Fin n)
  (to : Id (Fin n) i k → Id (Fin n) i' k')
  (fro : Id (Fin n) i' k' → Id (Fin n) i k)
  : Id Nat (point n i 1 k) (point n i' 1 k')
  ≔ match fin_dec n i k [
| inl. e ↦ calc
    point n i 1 k
    = point n k 1 k
        by ap (j ↦ point n j 1 k) e
    = 1
        by point_self n k 1
    = point n k' 1 k'
        by ← point_self n k' 1
    = point n i' 1 k'
        by ← ap (j ↦ point n j 1 k') (to e) ∎
| inr. q ↦
    cat Nat (point n i 1 k) zero. (point n i' 1 k') (point_away n i k 1 q)
      (inv Nat (point n i' 1 k') zero.
         (point_away n i' k' 1 (e ↦ q (fro e))))]

def fin_sum_point_left (n : Nat) (k : Fin n)
  : Id Nat (fin_sum n (r ↦ point n r 1 k)) 1
  ≔ match n [
| zero. ↦ match k [ ]
| suc. n ↦ match k [
  | none. ↦ ap (nat_add 1) (fin_sum_zero n)
  | some. k ↦ ap (nat_add zero.) (fin_sum_point_left n k)]]

{` Finite sums are invariant under bijections. `}
def fin_sum_bij (n : Nat) (s : Fin n → Fin n)
  (b : Bijective (Fin n) (Fin n) s) (h : Fin n → Nat)
  : Id Nat (fin_sum n (r ↦ h (s r))) (fin_sum n h)
  ≔
  let t ≔ bij_inv (Fin n) (Fin n) s b in
  calc
    fin_sum n (r ↦ h (s r))
    = fin_sum n (r ↦ fin_sum n (y ↦ nat_mul (point n (s r) 1 y) (h y)))
        by fin_sum_ext n (r ↦ h (s r))
             (r ↦ fin_sum n (y ↦ nat_mul (point n (s r) 1 y) (h y)))
             (r ↦
              inv Nat (fin_sum n (y ↦ nat_mul (point n (s r) 1 y) (h y)))
                (h (s r)) (fin_sum_point_mul n (s r) h))
    = fin_sum n (y ↦ fin_sum n (r ↦ nat_mul (point n (s r) 1 y) (h y)))
        by fin_sum_comm n n (r y ↦ nat_mul (point n (s r) 1 y) (h y))
    = fin_sum n (y ↦ nat_mul (fin_sum n (r ↦ point n (s r) 1 y)) (h y))
        by fin_sum_ext n
             (y ↦ fin_sum n (r ↦ nat_mul (point n (s r) 1 y) (h y)))
             (y ↦ nat_mul (fin_sum n (r ↦ point n (s r) 1 y)) (h y))
             (y ↦ fin_sum_mul_right n (r ↦ point n (s r) 1 y) (h y))
    = fin_sum n (y ↦ nat_mul (fin_sum n (r ↦ point n r 1 (t y))) (h y))
        by fin_sum_ext n
             (y ↦ nat_mul (fin_sum n (r ↦ point n (s r) 1 y)) (h y))
             (y ↦ nat_mul (fin_sum n (r ↦ point n r 1 (t y))) (h y))
             (y ↦
              ap (x ↦ nat_mul x (h y))
                (fin_sum_ext n (r ↦ point n (s r) 1 y)
                   (r ↦ point n r 1 (t y))
                   (r ↦
                    point_iff n (s r) y r (t y)
                      (e ↦
                       cat (Fin n) r (t (s r)) (t y)
                         (inv (Fin n) (t (s r)) r
                            (bij_inv_left (Fin n) (Fin n) s b r)) (ap t e))
                      (e ↦
                       cat (Fin n) (s r) (s (t y)) y (ap s e)
                         (bij_inv_right (Fin n) (Fin n) s b y)))))
    = fin_sum n (y ↦ nat_mul 1 (h y))
        by fin_sum_ext n
             (y ↦ nat_mul (fin_sum n (r ↦ point n r 1 (t y))) (h y))
             (y ↦ nat_mul 1 (h y))
             (y ↦ ap (x ↦ nat_mul x (h y)) (fin_sum_point_left n (t y)))
    = fin_sum n h
        by fin_sum_ext n (y ↦ nat_mul 1 (h y)) h
             (y ↦ nat_mul_one_left (h y)) ∎

def fin_sum_perm (n : Nat) (s : Perm n) (h : Fin n → Nat)
  : Id Nat (fin_sum n (r ↦ h (s .fst r))) (fin_sum n h)
  ≔ fin_sum_bij n (s .fst) (s .snd) h
