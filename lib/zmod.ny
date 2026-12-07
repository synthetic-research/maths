{` The integers modulo m + 1, on Fin (suc. m) of fin.ny: none. is 0 and
some. i is i + 1. The successor wraps the last element round to 0, and
addition iterates the successor. The laws hold for every m, by
induction rather than by tables, and zmod_group packages them as an
abelian group. `}

import "prelude"
import "id"
import "nat"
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
