{` Integers modulo m + 1, and Euclidean division of integers by m + 1.
The reduction zmod_of_int sends pos. k to the reduction of k, and
negsuc. k, which is −(k + 1), to the reduction of (k + 1) m, which
differs from it by (k + 1)(m + 1). It turns differences of natural
numbers into differences in ℤ/(m + 1) (zmod_of_int_sub_nat), and so sums
into sums (zmod_of_int_add), and it sends multiples of m + 1 to 0
(zmod_of_int_mul). The quotient int_div makes z the value of its
reduction plus m + 1 times its quotient (int_div_mod), and both are
unique: the reduction of r + (m + 1) q is r, and its quotient is q
(zmod_of_int_euclid, int_div_euclid). Adding a multiple of m + 1 leaves
the reduction alone and adds to the quotient (zmod_of_int_shift,
int_div_shift).

Integer sums are invariant under bijections (int_sum_bij): split each
term into its positive and negative parts, which are natural numbers. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "hlevel"
import "group"
import "zmod"
import "int"
import "perm"

def zmod_of_int (m : Nat) (z : Int) : Fin (suc. m) ≔ match z [
| pos. k ↦ zmod_of_nat m k
| negsuc. k ↦ zmod_of_nat m (nat_mul (suc. k) m)]

def int_div (m : Nat) (z : Int) : Int ≔ match z [
| pos. k ↦ pos. (nat_div m k)
| negsuc. k ↦
    int_sub (pos. (nat_div m (nat_mul (suc. k) m))) (pos. (suc. k))]

{` Reduction of differences, sums and multiples. `}
def zmod_of_nat_mul (m k : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (nat_mul (suc. m) k)) none.
  ≔ zmod_iter_mul m k none.

def zmod_of_int_sub_nat (m a b : Nat)
  : Id (Fin (suc. m)) (zmod_of_int m (sub_nat a b))
      (zmod_add m (zmod_of_nat m a) (zmod_neg m (zmod_of_nat m b)))
  ≔ match b [
| zero. ↦ refl (zmod_of_nat m a)
| suc. b ↦ match a [
  | zero. ↦ calc
      zmod_of_nat m (nat_mul (suc. b) m)
      = zmod_neg m (zmod_of_nat m (suc. b))
          by group_neg_unique (Fin (suc. m)) (zmod_group m)
               (zmod_of_nat m (nat_mul (suc. b) m))
               (zmod_of_nat m (suc. b))
               (calc
                  zmod_add m (zmod_of_nat m (nat_mul (suc. b) m))
                    (zmod_of_nat m (suc. b))
                  = zmod_of_nat m (nat_add (nat_mul (suc. b) m) (suc. b))
                      by ← zmod_of_nat_add m (nat_mul (suc. b) m) (suc. b)
                  = zmod_of_nat m (nat_mul (suc. m) (suc. b))
                      by ap (zmod_of_nat m)
                           (nat_mul_comm (suc. b) (suc. m))
                  = none.
                      by zmod_of_nat_mul m (suc. b) ∎)
      = zmod_add m none. (zmod_neg m (zmod_of_nat m (suc. b)))
          by ← zmod_add_zero_left m (zmod_neg m (zmod_of_nat m (suc. b))) ∎
  | suc. a ↦ calc
      zmod_of_int m (sub_nat a b)
      = zmod_add m (zmod_of_nat m a) (zmod_neg m (zmod_of_nat m b))
          by zmod_of_int_sub_nat m a b
      = zmod_add m (zmod_add m (zmod_of_nat m a) (zmod_of_nat m 1))
          (zmod_neg m (zmod_add m (zmod_of_nat m b) (zmod_of_nat m 1)))
          by ← group_add_sub_cancel_right (Fin (suc. m)) (zmod_group m)
                 (zmod_of_nat m a) (zmod_of_nat m b) (zmod_of_nat m 1)
      = zmod_add m (zmod_of_nat m (suc. a))
          (zmod_neg m (zmod_add m (zmod_of_nat m b) (zmod_of_nat m 1)))
          by ← ap
                 (u ↦
                  zmod_add m u
                    (zmod_neg m
                       (zmod_add m (zmod_of_nat m b) (zmod_of_nat m 1))))
                 (zmod_of_nat_add m a 1)
      = zmod_add m (zmod_of_nat m (suc. a))
          (zmod_neg m (zmod_of_nat m (suc. b)))
          by ← ap (v ↦ zmod_add m (zmod_of_nat m (suc. a)) (zmod_neg m v))
                 (zmod_of_nat_add m b 1) ∎]]

def zmod_of_int_parts (m : Nat) (z : Int)
  : Id (Fin (suc. m)) (zmod_of_int m z)
      (zmod_add m (zmod_of_nat m (plus_part z))
         (zmod_neg m (zmod_of_nat m (minus_part z))))
  ≔ cat (Fin (suc. m)) (zmod_of_int m z)
      (zmod_of_int m (sub_nat (plus_part z) (minus_part z)))
      (zmod_add m (zmod_of_nat m (plus_part z))
         (zmod_neg m (zmod_of_nat m (minus_part z))))
      (ap (zmod_of_int m)
         (inv Int (sub_nat (plus_part z) (minus_part z)) z
            (sub_nat_parts z)))
      (zmod_of_int_sub_nat m (plus_part z) (minus_part z))

def zmod_of_int_add (m : Nat) (z w : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (int_add z w))
      (zmod_add m (zmod_of_int m z) (zmod_of_int m w))
  ≔ calc
  zmod_of_int m (int_add z w)
  = zmod_add m (zmod_of_nat m (nat_add (plus_part z) (plus_part w)))
      (zmod_neg m (zmod_of_nat m (nat_add (minus_part z) (minus_part w))))
      by zmod_of_int_sub_nat m (nat_add (plus_part z) (plus_part w))
           (nat_add (minus_part z) (minus_part w))
  = zmod_add m
      (zmod_add m (zmod_of_nat m (plus_part z))
         (zmod_of_nat m (plus_part w)))
      (zmod_neg m (zmod_of_nat m (nat_add (minus_part z) (minus_part w))))
      by ap
           (u ↦
            zmod_add m u
              (zmod_neg m
                 (zmod_of_nat m (nat_add (minus_part z) (minus_part w)))))
           (zmod_of_nat_add m (plus_part z) (plus_part w))
  = zmod_add m
      (zmod_add m (zmod_of_nat m (plus_part z))
         (zmod_of_nat m (plus_part w)))
      (zmod_neg m
         (zmod_add m (zmod_of_nat m (minus_part z))
            (zmod_of_nat m (minus_part w))))
      by ap
           (v ↦
            zmod_add m
              (zmod_add m (zmod_of_nat m (plus_part z))
                 (zmod_of_nat m (plus_part w))) (zmod_neg m v))
           (zmod_of_nat_add m (minus_part z) (minus_part w))
  = zmod_add m
      (zmod_add m (zmod_of_nat m (plus_part z))
         (zmod_neg m (zmod_of_nat m (minus_part z))))
      (zmod_add m (zmod_of_nat m (plus_part w))
         (zmod_neg m (zmod_of_nat m (minus_part w))))
      by group_add_sub_interchange (Fin (suc. m)) (zmod_group m)
           (zmod_of_nat m (plus_part z)) (zmod_of_nat m (plus_part w))
           (zmod_of_nat m (minus_part z)) (zmod_of_nat m (minus_part w))
  = zmod_add m (zmod_of_int m z) (zmod_of_int m w)
      by ← refl (zmod_add m) (zmod_of_int_parts m z)
             (zmod_of_int_parts m w) ∎

def zmod_of_int_mul (m : Nat) (k : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (int_mul (pos. (suc. m)) k)) none.
  ≔ calc
  zmod_of_int m (int_mul (pos. (suc. m)) k)
  = zmod_add m
      (zmod_of_nat m
         (nat_add (nat_mul (suc. m) (plus_part k))
            (nat_mul zero. (minus_part k))))
      (zmod_neg m
         (zmod_of_nat m
            (nat_add (nat_mul (suc. m) (minus_part k))
               (nat_mul zero. (plus_part k)))))
      by zmod_of_int_sub_nat m
           (nat_add (nat_mul (suc. m) (plus_part k))
              (nat_mul zero. (minus_part k)))
           (nat_add (nat_mul (suc. m) (minus_part k))
              (nat_mul zero. (plus_part k)))
  = zmod_add m (zmod_of_nat m (nat_mul (suc. m) (plus_part k)))
      (zmod_neg m
         (zmod_of_nat m
            (nat_add (nat_mul (suc. m) (minus_part k))
               (nat_mul zero. (plus_part k)))))
      by ap
           (x ↦
            zmod_add m
              (zmod_of_nat m (nat_add (nat_mul (suc. m) (plus_part k)) x))
              (zmod_neg m
                 (zmod_of_nat m
                    (nat_add (nat_mul (suc. m) (minus_part k))
                       (nat_mul zero. (plus_part k))))))
           (nat_mul_zero_left (minus_part k))
  = zmod_add m (zmod_of_nat m (nat_mul (suc. m) (plus_part k)))
      (zmod_neg m (zmod_of_nat m (nat_mul (suc. m) (minus_part k))))
      by ap
           (x ↦
            zmod_add m (zmod_of_nat m (nat_mul (suc. m) (plus_part k)))
              (zmod_neg m
                 (zmod_of_nat m
                    (nat_add (nat_mul (suc. m) (minus_part k)) x))))
           (nat_mul_zero_left (plus_part k))
  = none.
      by refl (zmod_add m) (zmod_of_nat_mul m (plus_part k))
           (ap (zmod_neg m) (zmod_of_nat_mul m (minus_part k))) ∎

{` Euclidean division. `}
def int_div_mod (m : Nat) (z : Int)
  : Id Int
      (int_add (pos. (fin_val (suc. m) (zmod_of_int m z)))
         (int_mul (pos. (suc. m)) (int_div m z))) z
  ≔ match z [
| pos. k ↦
    cat Int
      (int_add (pos. (fin_val (suc. m) (zmod_of_nat m k)))
         (int_mul (pos. (suc. m)) (pos. (nat_div m k))))
      (pos.
         (nat_add (fin_val (suc. m) (zmod_of_nat m k))
            (nat_mul (suc. m) (nat_div m k)))) (pos. k)
      (ap (int_add (pos. (fin_val (suc. m) (zmod_of_nat m k))))
         (int_mul_pos_pos (suc. m) (nat_div m k)))
      (ap (x ↦ pos. x) (nat_div_mod m k))
| negsuc. k ↦
    let A ≔ nat_mul (suc. k) m in
    let v ≔ fin_val (suc. m) (zmod_of_nat m A) in
    let D ≔ nat_div m A in
    calc
      int_add (pos. v)
        (int_mul (pos. (suc. m)) (int_sub (pos. D) (pos. (suc. k))))
      = int_sub (int_add (pos. v) (int_mul (pos. (suc. m)) (pos. D)))
          (int_mul (pos. (suc. m)) (pos. (suc. k)))
          by int_eq 4
               (iadd. (ix 3 0) (imul. (ix 3 1) (isub. (ix 3 2) (ix 3 3))))
               (isub. (iadd. (ix 3 0) (imul. (ix 3 1) (ix 3 2)))
                  (imul. (ix 3 1) (ix 3 3))) true.
               (pos. v, (pos. (suc. m), (pos. D, (pos. (suc. k), ()))))
      = int_sub (pos. A) (int_mul (pos. (suc. m)) (pos. (suc. k)))
          by ap (u ↦ int_sub u (int_mul (pos. (suc. m)) (pos. (suc. k))))
               (cat Int
                  (int_add (pos. v) (int_mul (pos. (suc. m)) (pos. D)))
                  (pos. (nat_add v (nat_mul (suc. m) D))) (pos. A)
                  (ap (int_add (pos. v)) (int_mul_pos_pos (suc. m) D))
                  (ap (x ↦ pos. x) (nat_div_mod m A)))
      = int_sub (int_mul (pos. (suc. k)) (pos. m))
          (int_mul (int_add (pos. m) (pos. 1)) (pos. (suc. k)))
          by ap (u ↦ int_sub u (int_mul (pos. (suc. m)) (pos. (suc. k))))
               (inv Int (int_mul (pos. (suc. k)) (pos. m)) (pos. A)
                  (int_mul_pos_pos (suc. k) m))
      = int_neg (pos. (suc. k))
          by int_eq 2
               (isub. (imul. (ix 1 0) (ix 1 1))
                  (imul. (iadd. (ix 1 1) (ilit. (pos. 1))) (ix 1 0)))
               (ineg. (ix 1 0)) true. (pos. (suc. k), (pos. m, ())) ∎]

def zmod_of_int_euclid (m : Nat) (r : Fin (suc. m)) (q : Int)
  : Id (Fin (suc. m))
      (zmod_of_int m
         (int_add (pos. (fin_val (suc. m) r)) (int_mul (pos. (suc. m)) q)))
      r
  ≔ calc
  zmod_of_int m
    (int_add (pos. (fin_val (suc. m) r)) (int_mul (pos. (suc. m)) q))
  = zmod_add m (zmod_of_nat m (fin_val (suc. m) r))
      (zmod_of_int m (int_mul (pos. (suc. m)) q))
      by zmod_of_int_add m (pos. (fin_val (suc. m) r))
           (int_mul (pos. (suc. m)) q)
  = zmod_of_nat m (fin_val (suc. m) r)
      by ap (zmod_add m (zmod_of_nat m (fin_val (suc. m) r)))
           (zmod_of_int_mul m q)
  = r
      by zmod_section m r ∎

{` Multiplication by m + 1 cancels. `}
def int_mul_cancel_left_pos (m : Nat) (x y : Int)
  (e : Id Int (int_mul (pos. (suc. m)) x) (int_mul (pos. (suc. m)) y))
  : Id Int x y
  ≔ match
      int_mul_eq_zero (pos. (suc. m)) (int_sub x y)
        (calc
           int_mul (pos. (suc. m)) (int_sub x y)
           = int_sub (int_mul (pos. (suc. m)) x)
               (int_mul (pos. (suc. m)) y)
               by int_eq 3 (imul. (ix 2 0) (isub. (ix 2 1) (ix 2 2)))
                    (isub. (imul. (ix 2 0) (ix 2 1))
                       (imul. (ix 2 0) (ix 2 2))) true.
                    (pos. (suc. m), (x, (y, ())))
           = int_sub (int_mul (pos. (suc. m)) y)
               (int_mul (pos. (suc. m)) y)
               by ap (u ↦ int_sub u (int_mul (pos. (suc. m)) y)) e
           = pos. zero.
               by int_eq 1 (isub. (ix 0 0) (ix 0 0)) (ilit. (pos. zero.))
                    true. (int_mul (pos. (suc. m)) y, ()) ∎) [
| inl. h ↦ match no_suc_eq_zero m (ap plus_part h) [ ]
| inr. h ↦ calc
    x
    = int_add (int_sub x y) y
        by int_eq 2 (ix 1 0) (iadd. (isub. (ix 1 0) (ix 1 1)) (ix 1 1))
             true. (x, (y, ()))
    = int_add (pos. zero.) y
        by ap (u ↦ int_add u y) h
    = y
        by int_add_zero_left y ∎]

def int_div_euclid (m : Nat) (r : Fin (suc. m)) (q : Int)
  : Id Int
      (int_div m
         (int_add (pos. (fin_val (suc. m) r)) (int_mul (pos. (suc. m)) q)))
      q
  ≔
  let z
    ≔ int_add (pos. (fin_val (suc. m) r)) (int_mul (pos. (suc. m)) q) in
  int_mul_cancel_left_pos m (int_div m z) q
    (int_add_cancel_left (pos. (fin_val (suc. m) r))
       (int_mul (pos. (suc. m)) (int_div m z)) (int_mul (pos. (suc. m)) q)
       (calc
          int_add (pos. (fin_val (suc. m) r))
            (int_mul (pos. (suc. m)) (int_div m z))
          = int_add (pos. (fin_val (suc. m) (zmod_of_int m z)))
              (int_mul (pos. (suc. m)) (int_div m z))
              by ← ap
                     (x ↦
                      int_add (pos. (fin_val (suc. m) x))
                        (int_mul (pos. (suc. m)) (int_div m z)))
                     (zmod_of_int_euclid m r q)
          = z
              by int_div_mod m z ∎))

{` Adding a multiple of m + 1. `}
def zmod_of_int_shift (m : Nat) (z k : Int)
  : Id (Fin (suc. m))
      (zmod_of_int m (int_add z (int_mul (pos. (suc. m)) k)))
      (zmod_of_int m z)
  ≔ cat (Fin (suc. m))
      (zmod_of_int m (int_add z (int_mul (pos. (suc. m)) k)))
      (zmod_add m (zmod_of_int m z)
         (zmod_of_int m (int_mul (pos. (suc. m)) k))) (zmod_of_int m z)
      (zmod_of_int_add m z (int_mul (pos. (suc. m)) k))
      (ap (zmod_add m (zmod_of_int m z)) (zmod_of_int_mul m k))

def int_div_shift (m : Nat) (z k : Int)
  : Id Int (int_div m (int_add z (int_mul (pos. (suc. m)) k)))
      (int_add (int_div m z) k)
  ≔
  let v : Int ≔ pos. (fin_val (suc. m) (zmod_of_int m z)) in
  let d ≔ int_div m z in
  calc
    int_div m (int_add z (int_mul (pos. (suc. m)) k))
    = int_div m (int_add v (int_mul (pos. (suc. m)) (int_add d k)))
        by ap (int_div m)
             (calc
                int_add z (int_mul (pos. (suc. m)) k)
                = int_add (int_add v (int_mul (pos. (suc. m)) d))
                    (int_mul (pos. (suc. m)) k)
                    by ← ap (u ↦ int_add u (int_mul (pos. (suc. m)) k))
                           (int_div_mod m z)
                = int_add v (int_mul (pos. (suc. m)) (int_add d k))
                    by int_eq 4
                         (iadd. (iadd. (ix 3 0) (imul. (ix 3 1) (ix 3 2)))
                            (imul. (ix 3 1) (ix 3 3)))
                         (iadd. (ix 3 0)
                            (imul. (ix 3 1) (iadd. (ix 3 2) (ix 3 3))))
                         true. (v, (pos. (suc. m), (d, (k, ())))) ∎)
    = int_add d k
        by int_div_euclid m (zmod_of_int m z) (int_add d k) ∎

{` The value of a residue has quotient 0. `}
def int_div_val (m : Nat) (r : Fin (suc. m))
  : Id Int (int_div m (pos. (fin_val (suc. m) r))) (pos. zero.)
  ≔ int_div_euclid m r (pos. zero.)

{` Integer sums are invariant under bijections. `}
def int_sum_bij (n : Nat) (s : Fin n → Fin n)
  (b : Bijective (Fin n) (Fin n) s) (f : Fin n → Int)
  : Id Int (int_sum n (r ↦ f (s r))) (int_sum n f)
  ≔ calc
  int_sum n (r ↦ f (s r))
  = int_sum n (r ↦ sub_nat (plus_part (f (s r))) (minus_part (f (s r))))
      by ← int_sum_ext n
             (r ↦ sub_nat (plus_part (f (s r))) (minus_part (f (s r))))
             (r ↦ f (s r)) (r ↦ sub_nat_parts (f (s r)))
  = sub_nat (fin_sum n (r ↦ plus_part (f (s r))))
      (fin_sum n (r ↦ minus_part (f (s r))))
      by int_sum_sub_nat n (r ↦ plus_part (f (s r)))
           (r ↦ minus_part (f (s r)))
  = sub_nat (fin_sum n (r ↦ plus_part (f r)))
      (fin_sum n (r ↦ minus_part (f r)))
      by refl sub_nat (fin_sum_bij n s b (r ↦ plus_part (f r)))
           (fin_sum_bij n s b (r ↦ minus_part (f r)))
  = int_sum n (r ↦ sub_nat (plus_part (f r)) (minus_part (f r)))
      by ← int_sum_sub_nat n (r ↦ plus_part (f r)) (r ↦ minus_part (f r))
  = int_sum n f
      by int_sum_ext n (r ↦ sub_nat (plus_part (f r)) (minus_part (f r))) f
           (r ↦ sub_nat_parts (f r)) ∎
