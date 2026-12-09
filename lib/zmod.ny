{` The integers modulo m + 1, on Fin (suc. m) of fin.ny: none. is 0 and
some. i is i + 1. The successor wraps the last element round to 0, and
addition iterates the successor. The laws hold for every m, by
induction rather than by tables, and zmod_group packages them as an
abelian group. The file ends with the predecessor, Euclidean division
by m + 1, and the cancellation of iterated successors: k steps fix an
element only when m + 1 divides k. `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "group"

{` The successor, its iterates, and the element k mod (m + 1). `}
def zmod_succ (m : Nat) (i : Fin (suc. m)) : Fin (suc. m) ≔ match m [
| zero. ↦ none.
| suc. m ↦ match i [
  | none. ↦ some. none.
  | some. j ↦
      bool_case (Fin (suc. (suc. m))) (fin_is_last m j) none.
        (some. (zmod_succ m j))]]

def zmod_iter (m k : Nat) (i : Fin (suc. m)) : Fin (suc. m) ≔ match k [
| zero. ↦ i
| suc. k ↦ zmod_succ m (zmod_iter m k i)]

def zmod_iter_iter (m a b : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m a (zmod_iter m b x))
      (zmod_iter m (nat_add b a) x)
  ≔ match a [
| zero. ↦ refl (zmod_iter m b x)
| suc. a ↦ ap (zmod_succ m) (zmod_iter_iter m a b x)]

def zmod_iter_succ (m k : Nat) (r : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m k (zmod_succ m r))
      (zmod_iter m (suc. k) r)
  ≔ match k [
| zero. ↦ refl (zmod_succ m r)
| suc. k ↦ ap (zmod_succ m) (zmod_iter_succ m k r)]

def zmod_of_nat (m k : Nat) : Fin (suc. m) ≔ zmod_iter m k none.

{` Reduction below the modulus. For k ≤ m, k + 1 mod (m + 2) is some. of
k mod (m + 1); for k < m, k mod (m + 1) is not the last element. The two
are proved together, by induction on k. `}
def ZmodShift (k m : Nat) : Type
  ≔ Prod
      (Le k m
       → Id (Fin (suc. (suc. m))) (zmod_of_nat (suc. m) (suc. k))
           (some. (zmod_of_nat m k)))
      (Le (suc. k) m → Id Bool (fin_is_last m (zmod_of_nat m k)) false.)

def zmod_shift (k m : Nat) : ZmodShift k m ≔ match k [
| zero. ↦ (
    _ ↦ refl (some. (none. : Fin (suc. m))),
    e ↦ match m [ zero. ↦ match e [ ] | suc. _ ↦ refl false. ])
| suc. k ↦ (
    e ↦
      cat (Fin (suc. (suc. m)))
        (zmod_succ (suc. m) (zmod_of_nat (suc. m) (suc. k)))
        (zmod_succ (suc. m) (some. (zmod_of_nat m k)))
        (some. (zmod_of_nat m (suc. k)))
        (ap (zmod_succ (suc. m))
           (zmod_shift k m .fst (le_trans k (suc. k) m (le_suc k) e)))
        (ap
           (b ↦
            bool_case (Fin (suc. (suc. m))) b none.
              (some. (zmod_succ m (zmod_of_nat m k))))
           (zmod_shift k m .snd e)),
    e ↦ match m [
    | zero. ↦ match e [ ]
    | suc. m ↦
        cat Bool (fin_is_last (suc. m) (zmod_of_nat (suc. m) (suc. k)))
          (fin_is_last (suc. m) (some. (zmod_of_nat m k))) false.
          (ap (fin_is_last (suc. m))
             (zmod_shift k m .fst (le_trans k (suc. k) m (le_suc k) e)))
          (zmod_shift k m .snd e)])]

{` Every element is its own value mod (m + 1). `}
def zmod_section (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_of_nat m (fin_val (suc. m) x)) x
  ≔ match m [
| zero. ↦ match x [ none. ↦ refl none. | some. e ↦ match e [ ] ]
| suc. m ↦ match x [
  | none. ↦ refl none.
  | some. j ↦
      cat (Fin (suc. (suc. m)))
        (zmod_of_nat (suc. m) (suc. (fin_val (suc. m) j)))
        (some. (zmod_of_nat m (fin_val (suc. m) j))) (some. j)
        (zmod_shift (fin_val (suc. m) j) m .fst (fin_val_le m j))
        (some. (zmod_section m j))]]

{` The successor has order m + 1. `}
def zmod_of_nat_last (m : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m m) (fin_last m)
  ≔ match m [
| zero. ↦ refl none.
| suc. m ↦
    cat (Fin (suc. (suc. m))) (zmod_of_nat (suc. m) (suc. m))
      (some. (zmod_of_nat m m)) (some. (fin_last m))
      (zmod_shift m m .fst (le_refl m)) (some. (zmod_of_nat_last m))]

def zmod_succ_last (m : Nat)
  : Id (Fin (suc. m)) (zmod_succ m (fin_last m)) none.
  ≔ match m [
| zero. ↦ refl none.
| suc. m ↦
    ap
      (b ↦
       bool_case (Fin (suc. (suc. m))) b none.
         (some. (zmod_succ m (fin_last m)))) (fin_is_last_last m)]

def zmod_order (m : Nat) : Id (Fin (suc. m)) (zmod_of_nat m (suc. m)) none.
  ≔ cat (Fin (suc. m)) (zmod_succ m (zmod_of_nat m m))
      (zmod_succ m (fin_last m)) none.
      (ap (zmod_succ m) (zmod_of_nat_last m)) (zmod_succ_last m)

{` Addition: x + y applies the successor to x as many times as the value
of y. `}
def zmod_add (m : Nat) (x y : Fin (suc. m)) : Fin (suc. m)
  ≔ zmod_iter m (fin_val (suc. m) y) x

def zmod_add_zero_right (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m x none.) x
  ≔ refl x

def zmod_add_zero_left (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m none. x) x
  ≔ zmod_section m x

def zmod_add_comm (m : Nat) (x y : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m x y) (zmod_add m y x)
  ≔ calc
  zmod_iter m (fin_val (suc. m) y) x
  = zmod_iter m (fin_val (suc. m) y) (zmod_of_nat m (fin_val (suc. m) x))
      by ← ap (zmod_iter m (fin_val (suc. m) y)) (zmod_section m x)
  = zmod_iter m (nat_add (fin_val (suc. m) x) (fin_val (suc. m) y)) none.
      by zmod_iter_iter m (fin_val (suc. m) y) (fin_val (suc. m) x) none.
  = zmod_iter m (nat_add (fin_val (suc. m) y) (fin_val (suc. m) x)) none.
      by ap (k ↦ zmod_iter m k none.)
           (nat_add_comm (fin_val (suc. m) x) (fin_val (suc. m) y))
  = zmod_iter m (fin_val (suc. m) x) (zmod_of_nat m (fin_val (suc. m) y))
      by ← zmod_iter_iter m (fin_val (suc. m) x) (fin_val (suc. m) y) none.
  = zmod_iter m (fin_val (suc. m) x) y
      by ap (zmod_iter m (fin_val (suc. m) x)) (zmod_section m y) ∎

def zmod_add_iter (m k : Nat) (x y : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m x (zmod_iter m k y))
      (zmod_iter m k (zmod_add m x y))
  ≔ calc
  zmod_add m x (zmod_iter m k y)
  = zmod_add m (zmod_iter m k y) x
      by zmod_add_comm m x (zmod_iter m k y)
  = zmod_iter m (nat_add k (fin_val (suc. m) x)) y
      by zmod_iter_iter m (fin_val (suc. m) x) k y
  = zmod_iter m (nat_add (fin_val (suc. m) x) k) y
      by ap (j ↦ zmod_iter m j y) (nat_add_comm k (fin_val (suc. m) x))
  = zmod_iter m k (zmod_add m y x)
      by ← zmod_iter_iter m k (fin_val (suc. m) x) y
  = zmod_iter m k (zmod_add m x y)
      by ap (zmod_iter m k) (zmod_add_comm m y x) ∎

def zmod_add_assoc (m : Nat) (x y z : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m (zmod_add m x y) z)
      (zmod_add m x (zmod_add m y z))
  ≔ inv (Fin (suc. m)) (zmod_add m x (zmod_add m y z))
      (zmod_add m (zmod_add m x y) z)
      (zmod_add_iter m (fin_val (suc. m) z) x y)

{` Negation applies the successor m times for each unit of the value, so
-x + x is m + 1 applications of the successor, x times over. `}
def zmod_neg_count (m k : Nat) : Fin (suc. m) ≔ match k [
| zero. ↦ none.
| suc. k ↦ zmod_iter m m (zmod_neg_count m k)]

def zmod_neg (m : Nat) (x : Fin (suc. m)) : Fin (suc. m)
  ≔ zmod_neg_count m (fin_val (suc. m) x)

def zmod_iter_neg_count (m k : Nat)
  : Id (Fin (suc. m)) (zmod_iter m k (zmod_neg_count m k)) none.
  ≔ match k [
| zero. ↦ refl none.
| suc. k ↦ calc
    zmod_iter m (suc. k) (zmod_iter m m (zmod_neg_count m k))
    = zmod_iter m (nat_add m (suc. k)) (zmod_neg_count m k)
        by zmod_iter_iter m (suc. k) m (zmod_neg_count m k)
    = zmod_iter m (nat_add k (suc. m)) (zmod_neg_count m k)
        by ap (j ↦ zmod_iter m j (zmod_neg_count m k))
             (suc. (nat_add_comm m k)
              : Id Nat (suc. (nat_add m k)) (suc. (nat_add k m)))
    = zmod_iter m (suc. m) (zmod_iter m k (zmod_neg_count m k))
        by ← zmod_iter_iter m (suc. m) k (zmod_neg_count m k)
    = zmod_iter m (suc. m) none.
        by ap (zmod_iter m (suc. m)) (zmod_iter_neg_count m k)
    = none.
        by zmod_order m ∎]

def zmod_neg_add (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m (zmod_neg m x) x) none.
  ≔ zmod_iter_neg_count m (fin_val (suc. m) x)

def zmod_add_neg (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m x (zmod_neg m x)) none.
  ≔ cat (Fin (suc. m)) (zmod_add m x (zmod_neg m x))
      (zmod_add m (zmod_neg m x) x) none.
      (zmod_add_comm m x (zmod_neg m x)) (zmod_neg_add m x)

def zmod_group (m : Nat) : AbelianGroup (Fin (suc. m)) ≔ (
  is_set ≔ fin_is_set (suc. m),
  add ≔ zmod_add m,
  zero ≔ none.,
  neg ≔ zmod_neg m,
  unit_left ≔ zmod_add_zero_left m,
  inverse_left ≔ zmod_neg_add m,
  assoc ≔ zmod_add_assoc m,
  comm ≔ zmod_add_comm m)

{` Reduction mod (m + 1) turns addition of natural numbers into addition. `}
def zmod_of_nat_add (m a b : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (nat_add a b))
      (zmod_add m (zmod_of_nat m a) (zmod_of_nat m b))
  ≔ inv (Fin (suc. m)) (zmod_add m (zmod_of_nat m a) (zmod_of_nat m b))
      (zmod_of_nat m (nat_add a b))
      (cat (Fin (suc. m)) (zmod_add m (zmod_of_nat m a) (zmod_of_nat m b))
         (zmod_iter m b (zmod_of_nat m a)) (zmod_of_nat m (nat_add a b))
         (zmod_add_iter m b (zmod_of_nat m a) none.)
         (zmod_iter_iter m b a none.))

{` Reducing t + k applies the successor k times to the reduction of t,
and reducing the value of x plus k applies it k times to x. m + 1
successors, and so any multiple of m + 1 of them, are the identity, and
reduction has period m + 1. The predecessor is m successors. `}
def zmod_of_nat_add_iter (m t k : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (nat_add t k))
      (zmod_iter m k (zmod_of_nat m t))
  ≔ inv (Fin (suc. m)) (zmod_iter m k (zmod_of_nat m t))
      (zmod_of_nat m (nat_add t k)) (zmod_iter_iter m k t none.)

def zmod_of_nat_shift (m : Nat) (x : Fin (suc. m)) (k : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (nat_add (fin_val (suc. m) x) k))
      (zmod_iter m k x)
  ≔ cat (Fin (suc. m)) (zmod_of_nat m (nat_add (fin_val (suc. m) x) k))
      (zmod_iter m k (zmod_of_nat m (fin_val (suc. m) x)))
      (zmod_iter m k x) (zmod_of_nat_add_iter m (fin_val (suc. m) x) k)
      (ap (zmod_iter m k) (zmod_section m x))

def zmod_iter_order (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m (suc. m) x) x
  ≔ cat (Fin (suc. m)) (zmod_iter m (suc. m) x)
      (zmod_add m x (zmod_iter m (suc. m) none.)) x
      (inv (Fin (suc. m)) (zmod_add m x (zmod_iter m (suc. m) none.))
         (zmod_iter m (suc. m) x) (zmod_add_iter m (suc. m) x none.))
      (ap (zmod_add m x) (zmod_order m))

def zmod_iter_mul (m k : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m (nat_mul (suc. m) k) x) x
  ≔ match k [
| zero. ↦ refl x
| suc. k ↦ calc
    zmod_iter m (nat_add (nat_mul (suc. m) k) (suc. m)) x
    = zmod_iter m (suc. m) (zmod_iter m (nat_mul (suc. m) k) x)
        by ← zmod_iter_iter m (suc. m) (nat_mul (suc. m) k) x
    = zmod_iter m (nat_mul (suc. m) k) x
        by zmod_iter_order m (zmod_iter m (nat_mul (suc. m) k) x)
    = x
        by zmod_iter_mul m k x ∎]

def zmod_of_nat_period (m t : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (nat_add t (suc. m)))
      (zmod_of_nat m t)
  ≔ cat (Fin (suc. m)) (zmod_of_nat m (nat_add t (suc. m)))
      (zmod_iter m (suc. m) (zmod_of_nat m t)) (zmod_of_nat m t)
      (zmod_of_nat_add_iter m t (suc. m))
      (zmod_iter_order m (zmod_of_nat m t))

def zmod_pred (m : Nat) (x : Fin (suc. m)) : Fin (suc. m) ≔ zmod_iter m m x

def zmod_succ_pred (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_succ m (zmod_pred m x)) x
  ≔ zmod_iter_order m x

def zmod_pred_succ (m : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_pred m (zmod_succ m x)) x
  ≔ calc
  zmod_iter m m (zmod_succ m x)
  = zmod_iter m (nat_add 1 m) x
      by zmod_iter_iter m m 1 x
  = zmod_iter m (suc. m) x
      by ap (k ↦ zmod_iter m k x) (nat_add_comm 1 m)
  = x
      by zmod_iter_order m x ∎

{` Euclidean division by m + 1. The successor either wraps the last
element, whose value is m, round to 0, or adds one to the value
(zmod_succ_case). The quotient nat_div m t counts the wraps on the way
to t, and t is the value of its reduction plus m + 1 times its quotient
(nat_div_mod). Both are unique: the reduction of r + (m + 1) k is r, and
its quotient is k (zmod_of_nat_euclid, nat_div_euclid). `}
def ZmodSuccCase (m : Nat) (x : Fin (suc. m)) : Type
  ≔ Sum
      (Prod (Id Bool (fin_is_last m x) true.)
         (Prod (Id Nat (fin_val (suc. m) x) m)
            (Id (Fin (suc. m)) (zmod_succ m x) none.)))
      (Prod (Id Bool (fin_is_last m x) false.)
         (Id Nat (fin_val (suc. m) (zmod_succ m x))
            (suc. (fin_val (suc. m) x))))

def zmod_succ_case (m : Nat) (x : Fin (suc. m)) : ZmodSuccCase m x
  ≔ match m [
| zero. ↦ match x [
  | none. ↦ inl. (refl true., (refl zero., refl (none. : Fin 1)))
  | some. e ↦ match e [ ]]
| suc. m ↦ match x [
  | none. ↦ inr. (refl false., refl (1 : Nat))
  | some. j ↦ match zmod_succ_case m j [
    | inl. c ↦
        inl.
          (c .fst,
           (suc. (c .snd .fst),
            ap
              (b ↦
               bool_case (Fin (suc. (suc. m))) b none.
                 (some. (zmod_succ m j))) (c .fst)))
    | inr. c ↦
        inr.
          (c .fst,
           cat Nat
             (fin_val (suc. (suc. m))
                (bool_case (Fin (suc. (suc. m))) (fin_is_last m j) none.
                   (some. (zmod_succ m j))))
             (suc. (fin_val (suc. m) (zmod_succ m j)))
             (suc. (suc. (fin_val (suc. m) j)))
             (ap
                (b ↦
                 fin_val (suc. (suc. m))
                   (bool_case (Fin (suc. (suc. m))) b none.
                      (some. (zmod_succ m j)))) (c .fst)) (suc. (c .snd)))]]]

def nat_div (m t : Nat) : Nat ≔ match t [
| zero. ↦ zero.
| suc. t ↦
    nat_add (nat_div m t)
      (bool_case Nat (fin_is_last m (zmod_of_nat m t)) 1 zero.)]

def nat_div_mod_step (m t k : Nat) (x : Fin (suc. m))
  (ih : Id Nat (nat_add (fin_val (suc. m) x) (nat_mul (suc. m) k)) t)
  (c : ZmodSuccCase m x)
  : Id Nat
      (nat_add (fin_val (suc. m) (zmod_succ m x))
         (nat_mul (suc. m)
            (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.))))
      (suc. t)
  ≔ match c [
| inl. c ↦ calc
    nat_add (fin_val (suc. m) (zmod_succ m x))
      (nat_mul (suc. m)
         (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.)))
    = nat_add (fin_val (suc. m) (none. : Fin (suc. m)))
        (nat_mul (suc. m)
           (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.)))
        by ap
             (y ↦
              nat_add (fin_val (suc. m) y)
                (nat_mul (suc. m)
                   (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.))))
             (c .snd .snd)
    = nat_add zero.
        (nat_mul (suc. m) (nat_add k (bool_case Nat true. 1 zero.)))
        by ap
             (b ↦
              nat_add zero.
                (nat_mul (suc. m) (nat_add k (bool_case Nat b 1 zero.))))
             (c .fst)
    = nat_add (nat_mul (suc. m) k) (suc. m)
        by nat_add_zero_left (nat_add (nat_mul (suc. m) k) (suc. m))
    = suc. (nat_add m (nat_mul (suc. m) k))
        by suc. (nat_add_comm (nat_mul (suc. m) k) m)
    = suc. (nat_add (fin_val (suc. m) x) (nat_mul (suc. m) k))
        by ← suc. (ap (v ↦ nat_add v (nat_mul (suc. m) k)) (c .snd .fst))
    = suc. t
        by suc. ih ∎
| inr. c ↦ calc
    nat_add (fin_val (suc. m) (zmod_succ m x))
      (nat_mul (suc. m)
         (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.)))
    = nat_add (suc. (fin_val (suc. m) x))
        (nat_mul (suc. m)
           (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.)))
        by ap
             (v ↦
              nat_add v
                (nat_mul (suc. m)
                   (nat_add k (bool_case Nat (fin_is_last m x) 1 zero.))))
             (c .snd)
    = nat_add (suc. (fin_val (suc. m) x))
        (nat_mul (suc. m) (nat_add k (bool_case Nat false. 1 zero.)))
        by ap
             (b ↦
              nat_add (suc. (fin_val (suc. m) x))
                (nat_mul (suc. m) (nat_add k (bool_case Nat b 1 zero.))))
             (c .fst)
    = suc. (nat_add (fin_val (suc. m) x) (nat_mul (suc. m) k))
        by nat_add_suc_left (fin_val (suc. m) x) (nat_mul (suc. m) k)
    = suc. t
        by suc. ih ∎]

def nat_div_mod (m t : Nat)
  : Id Nat
      (nat_add (fin_val (suc. m) (zmod_of_nat m t))
         (nat_mul (suc. m) (nat_div m t))) t
  ≔ match t [
| zero. ↦ refl zero.
| suc. t ↦
    nat_div_mod_step m t (nat_div m t) (zmod_of_nat m t) (nat_div_mod m t)
      (zmod_succ_case m (zmod_of_nat m t))]

def zmod_of_nat_euclid (m : Nat) (r : Fin (suc. m)) (k : Nat)
  : Id (Fin (suc. m))
      (zmod_of_nat m (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k))) r
  ≔ cat (Fin (suc. m))
      (zmod_of_nat m (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)))
      (zmod_iter m (nat_mul (suc. m) k) r) r
      (zmod_of_nat_shift m r (nat_mul (suc. m) k)) (zmod_iter_mul m k r)

def nat_div_euclid (m : Nat) (r : Fin (suc. m)) (k : Nat)
  : Id Nat (nat_div m (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)))
      k
  ≔
  let t ≔ nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k) in
  nat_mul_cancel_left m (nat_div m t) k
    (nat_add_cancel_left (fin_val (suc. m) r)
       (nat_mul (suc. m) (nat_div m t)) (nat_mul (suc. m) k)
       (cat Nat
          (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) (nat_div m t)))
          (nat_add (fin_val (suc. m) (zmod_of_nat m t))
             (nat_mul (suc. m) (nat_div m t))) t
          (ap
             (x ↦
              nat_add (fin_val (suc. m) x) (nat_mul (suc. m) (nat_div m t)))
             (inv (Fin (suc. m)) (zmod_of_nat m t) r
                (zmod_of_nat_euclid m r k))) (nat_div_mod m t)))

{` A number below the modulus is its own value mod (m + 1). `}
def zmod_of_nat_val (m k : Nat) (h : Le k m)
  : Id Nat (fin_val (suc. m) (zmod_of_nat m k)) k
  ≔ match k [
| zero. ↦ refl zero.
| suc. k ↦
    let ih ≔ zmod_of_nat_val m k (le_trans k (suc. k) m (le_suc k) h) in
    match zmod_succ_case m (zmod_of_nat m k) [
    | inl. c ↦
      match
        no_suc_le_self k
          (le_from_id_upper (suc. k) m k
             (cat Nat m (fin_val (suc. m) (zmod_of_nat m k)) k
                (inv Nat (fin_val (suc. m) (zmod_of_nat m k)) m
                   (c .snd .fst)) ih) h) [ ]
    | inr. c ↦
        cat Nat (fin_val (suc. m) (zmod_succ m (zmod_of_nat m k)))
          (suc. (fin_val (suc. m) (zmod_of_nat m k))) (suc. k) (c .snd)
          (ap (x ↦ suc. x) ih)]]

{` Subtracting and adding back. `}
def zmod_add_sub_cancel (m : Nat) (z r : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m (zmod_add m z r) (zmod_neg m r)) z
  ≔ calc
  zmod_add m (zmod_add m z r) (zmod_neg m r)
  = zmod_add m z (zmod_add m r (zmod_neg m r))
      by zmod_add_assoc m z r (zmod_neg m r)
  = zmod_add m z none.
      by ap (zmod_add m z) (zmod_add_neg m r)
  = z
      by zmod_add_zero_right m z ∎

def zmod_add_sub (m : Nat) (r x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_add m r (zmod_add m x (zmod_neg m r))) x
  ≔ calc
  zmod_add m r (zmod_add m x (zmod_neg m r))
  = zmod_add m (zmod_add m x (zmod_neg m r)) r
      by zmod_add_comm m r (zmod_add m x (zmod_neg m r))
  = zmod_add m x (zmod_add m (zmod_neg m r) r)
      by zmod_add_assoc m x (zmod_neg m r) r
  = zmod_add m x none.
      by ap (zmod_add m x) (zmod_neg_add m r)
  = x
      by zmod_add_zero_right m x ∎

{` Iterated successors cancel: m k further steps undo k steps
(zmod_iter_undo), so each iterate is injective (zmod_iter_injective). If
k steps fix an element, then k is 0 mod (m + 1)
(zmod_of_nat_zero_from_iter), and m + 1 divides k
(dvd_from_zmod_of_nat_zero). `}
def zmod_iter_undo (m k : Nat) (x : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m (nat_mul m k) (zmod_iter m k x)) x
  ≔ calc
  zmod_iter m (nat_mul m k) (zmod_iter m k x)
  = zmod_iter m (nat_add k (nat_mul m k)) x
      by zmod_iter_iter m (nat_mul m k) k x
  = zmod_iter m (nat_mul (suc. m) k) x
      by ap (j ↦ zmod_iter m j x)
           (cat Nat (nat_add k (nat_mul m k)) (nat_add (nat_mul m k) k)
              (nat_mul (suc. m) k) (nat_add_comm k (nat_mul m k))
              (inv Nat (nat_mul (suc. m) k) (nat_add (nat_mul m k) k)
                 (nat_mul_suc_left m k)))
  = x
      by zmod_iter_mul m k x ∎

def zmod_iter_injective (m k : Nat) (x y : Fin (suc. m))
  (e : Id (Fin (suc. m)) (zmod_iter m k x) (zmod_iter m k y))
  : Id (Fin (suc. m)) x y
  ≔ calc
  x
  = zmod_iter m (nat_mul m k) (zmod_iter m k x)
      by ← zmod_iter_undo m k x
  = zmod_iter m (nat_mul m k) (zmod_iter m k y)
      by ap (zmod_iter m (nat_mul m k)) e
  = y
      by zmod_iter_undo m k y ∎

def zmod_of_nat_zero_from_iter (m k : Nat) (x : Fin (suc. m))
  (e : Id (Fin (suc. m)) (zmod_iter m k x) x)
  : Id (Fin (suc. m)) (zmod_of_nat m k) none.
  ≔ zmod_iter_injective m (fin_val (suc. m) x) (zmod_of_nat m k) none.
      (calc
         zmod_iter m (fin_val (suc. m) x) (zmod_of_nat m k)
         = zmod_iter m (nat_add k (fin_val (suc. m) x)) none.
             by zmod_iter_iter m (fin_val (suc. m) x) k none.
         = zmod_iter m (nat_add (fin_val (suc. m) x) k) none.
             by ap (j ↦ zmod_iter m j none.)
                  (nat_add_comm k (fin_val (suc. m) x))
         = zmod_iter m k (zmod_of_nat m (fin_val (suc. m) x))
             by ← zmod_iter_iter m k (fin_val (suc. m) x) none.
         = zmod_iter m k x
             by ap (zmod_iter m k) (zmod_section m x)
         = x
             by e
         = zmod_of_nat m (fin_val (suc. m) x)
             by ← zmod_section m x ∎)

def dvd_from_zmod_of_nat_zero (m k : Nat)
  (e : Id (Fin (suc. m)) (zmod_of_nat m k) none.)
  : Id Nat k (nat_mul (suc. m) (nat_div m k))
  ≔ calc
  k
  = nat_add (fin_val (suc. m) (zmod_of_nat m k))
      (nat_mul (suc. m) (nat_div m k))
      by ← nat_div_mod m k
  = nat_add zero. (nat_mul (suc. m) (nat_div m k))
      by ap
           (x ↦
            nat_add (fin_val (suc. m) x) (nat_mul (suc. m) (nat_div m k)))
           e
  = nat_mul (suc. m) (nat_div m k)
      by nat_add_zero_left (nat_mul (suc. m) (nat_div m k)) ∎
