{` Subsets of Fin n, as vectors of Booleans: r is in A when A r is
true. The size of A counts its elements (fin_count, through bool_nat).
A is contained in B when every element of A is in B (Sub), a
proposition (sub_is_prop).

Inserting and removing an element (set_insert, set_remove) change the
vector at one place (set_insert_self, set_insert_other, set_remove_self,
set_remove_other, set_insert_true, set_remove_true, remove_false_true).
Inserting keeps the elements, and inserting an element already there
changes nothing (insert_keeps, insert_absorb). Two subsets that contain
each other are equal (set_ext). A subset with j inserted is contained
in every subset that contains the subset and j (sub_insert), and a
subset is contained in another with r removed when r is not in the
first (sub_remove).

Sizes. Containment bounds the size (fin_count_le). If B is larger than
A, some element of B is not in A (fin_count_gap), by induction on n. If
A and B differ only at t, which is in A but not in B, then A has one
element more (fin_count_drop): removing an element takes one away, and
inserting a new one adds one (fin_count_remove, fin_count_insert). So a
subset contained in another of at most its size contains it
(sub_from_count). The empty subset has 0 elements and the full one n
(fin_count_false, fin_count_true), and they are the only subsets of
those sizes (false_from_count_zero, true_from_count_full).

Deciding. Containment is decidable (sub_dec), by deciding a statement
about every element of Fin n (fin_forall_dec, through fin_search of
fin.ny) and implications (dec_imp). `}

import "prelude"
import "id"
import "nat"
import "arith"
import "bool"
import "fin"
import "hlevel"

{` Elements, containment, insertion and removal. `}
def bool_nat (b : Bool) : Nat ≔ match b [ false. ↦ zero. | true. ↦ 1 ]

def fin_count (n : Nat) (A : Fin n → Bool) : Nat
  ≔ fin_sum n (r ↦ bool_nat (A r))

def Sub (n : Nat) (A B : Fin n → Bool) : Type
  ≔ (r : Fin n) → Id Bool (A r) true. → Id Bool (B r) true.

def set_insert_at (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (d : Dec (Id (Fin n) r j))
  : Bool
  ≔ match d [ inl. _ ↦ true. | inr. _ ↦ A r ]

def set_insert (n : Nat) (j : Fin n) (A : Fin n → Bool) : Fin n → Bool
  ≔ r ↦ set_insert_at n j r A (fin_dec n r j)

def set_remove_at (n : Nat) (t r : Fin n) (A : Fin n → Bool)
  (d : Dec (Id (Fin n) r t))
  : Bool
  ≔ match d [ inl. _ ↦ false. | inr. _ ↦ A r ]

def set_remove (n : Nat) (t : Fin n) (A : Fin n → Bool) : Fin n → Bool
  ≔ r ↦ set_remove_at n t r A (fin_dec n r t)

def set_insert_at_self (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (p : Id (Fin n) r j) (d : Dec (Id (Fin n) r j))
  : Id Bool (set_insert_at n j r A d) true.
  ≔ match d [ inl. _ ↦ refl true. | inr. q ↦ match q p [ ] ]

def set_insert_at_other (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (q : Not (Id (Fin n) r j)) (d : Dec (Id (Fin n) r j))
  : Id Bool (set_insert_at n j r A d) (A r)
  ≔ match d [ inl. p ↦ match q p [ ] | inr. _ ↦ refl (A r) ]

def set_remove_at_self (n : Nat) (t r : Fin n) (A : Fin n → Bool)
  (p : Id (Fin n) r t) (d : Dec (Id (Fin n) r t))
  : Id Bool (set_remove_at n t r A d) false.
  ≔ match d [ inl. _ ↦ refl false. | inr. q ↦ match q p [ ] ]

def set_remove_at_other (n : Nat) (t r : Fin n) (A : Fin n → Bool)
  (q : Not (Id (Fin n) r t)) (d : Dec (Id (Fin n) r t))
  : Id Bool (set_remove_at n t r A d) (A r)
  ≔ match d [ inl. p ↦ match q p [ ] | inr. _ ↦ refl (A r) ]

def set_insert_self (n : Nat) (j : Fin n) (A : Fin n → Bool)
  : Id Bool (set_insert n j A j) true.
  ≔ set_insert_at_self n j j A (refl j) (fin_dec n j j)

def set_insert_other (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (q : Not (Id (Fin n) r j))
  : Id Bool (set_insert n j A r) (A r)
  ≔ set_insert_at_other n j r A q (fin_dec n r j)

def set_remove_self (n : Nat) (t : Fin n) (A : Fin n → Bool)
  : Id Bool (set_remove n t A t) false.
  ≔ set_remove_at_self n t t A (refl t) (fin_dec n t t)

def set_remove_other (n : Nat) (t r : Fin n) (A : Fin n → Bool)
  (q : Not (Id (Fin n) r t))
  : Id Bool (set_remove n t A r) (A r)
  ≔ set_remove_at_other n t r A q (fin_dec n r t)

def bool_id_from_imp (x y : Bool) (h : Id Bool x true. → Id Bool y true.)
  (h' : Id Bool y true. → Id Bool x true.)
  : Id Bool x y
  ≔ match x, y [
| false., false. ↦ refl false.
| false., true. ↦ match no_false_eq_true (h' (refl true.)) [ ]
| true., false. ↦ match no_false_eq_true (h (refl true.)) [ ]
| true., true. ↦ refl true.]

def set_ext (n : Nat) (A B : Fin n → Bool) (h : Sub n A B) (h' : Sub n B A)
  : Id (Fin n → Bool) A B
  ≔ funext (Fin n) Bool A B (r ↦ bool_id_from_imp (A r) (B r) (h r) (h' r))

def set_remove_true_at (n : Nat) (t r : Fin n) (A : Fin n → Bool)
  (d : Dec (Id (Fin n) r t)) (h : Id Bool (set_remove_at n t r A d) true.)
  : Prod (Not (Id (Fin n) r t)) (Id Bool (A r) true.)
  ≔ match d [ inl. _ ↦ match no_false_eq_true h [ ] | inr. q ↦ (q, h) ]

def set_remove_true (n : Nat) (t : Fin n) (A : Fin n → Bool) (r : Fin n)
  (h : Id Bool (set_remove n t A r) true.)
  : Prod (Not (Id (Fin n) r t)) (Id Bool (A r) true.)
  ≔ set_remove_true_at n t r A (fin_dec n r t) h

def set_insert_true_at (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (q : Id Bool (A r) false.) (d : Dec (Id (Fin n) r j))
  (h : Id Bool (set_insert_at n j r A d) true.)
  : Id (Fin n) r j
  ≔ match d [
| inl. e ↦ e
| inr. _ ↦
  match
    no_false_eq_true
      (cat Bool false. (A r) true. (inv Bool (A r) false. q) h) [ ]]

def set_insert_true (n : Nat) (j r : Fin n) (A : Fin n → Bool)
  (h : Id Bool (set_insert n j A r) true.) (q : Id Bool (A r) false.)
  : Id (Fin n) r j
  ≔ set_insert_true_at n j r A q (fin_dec n r j) h

def remove_false_true (n : Nat) (t : Fin n) (A : Fin n → Bool) (j : Fin n)
  (q : Id Bool (set_remove n t A j) false.) (a : Id Bool (A j) true.)
  : Id (Fin n) j t
  ≔ match fin_dec n j t [
| inl. e ↦ e
| inr. ne ↦
  match
    no_true_eq_false
      (cat Bool true. (A j) false. (inv Bool (A j) true. a)
         (cat Bool (A j) (set_remove n t A j) false.
            (inv Bool (set_remove n t A j) (A j)
               (set_remove_other n t j A ne)) q)) [ ]]

def insert_keeps (n : Nat) (j : Fin n) (A : Fin n → Bool) (r : Fin n)
  (a : Id Bool (A r) true.)
  : Id Bool (set_insert n j A r) true.
  ≔ match fin_dec n r j [
| inl. e ↦
    tr (Fin n) (y ↦ Id Bool (set_insert n j A y) true.) j r
      (inv (Fin n) r j e) (set_insert_self n j A)
| inr. ne ↦
    cat Bool (set_insert n j A r) (A r) true. (set_insert_other n j r A ne)
      a]

def insert_absorb (n : Nat) (j : Fin n) (A : Fin n → Bool)
  (a : Id Bool (A j) true.)
  : Id (Fin n → Bool) (set_insert n j A) A
  ≔ set_ext n (set_insert n j A) A
      (r h ↦
       match fin_dec n r j [
       | inl. e ↦
           tr (Fin n) (y ↦ Id Bool (A y) true.) j r (inv (Fin n) r j e) a
       | inr. ne ↦
           cat Bool (A r) (set_insert n j A r) true.
             (inv Bool (set_insert n j A r) (A r)
                (set_insert_other n j r A ne)) h])
      (r h ↦ insert_keeps n j A r h)

def sub_insert_at (n : Nat) (A B : Fin n → Bool) (h : Sub n A B)
  (j r : Fin n) (hj : Id Bool (B j) true.) (d : Dec (Id (Fin n) r j))
  (a : Id Bool (set_insert_at n j r A d) true.)
  : Id Bool (B r) true.
  ≔ match d [
| inl. e ↦ tr (Fin n) (y ↦ Id Bool (B y) true.) j r (inv (Fin n) r j e) hj
| inr. _ ↦ h r a]

def sub_insert (n : Nat) (A B : Fin n → Bool) (h : Sub n A B) (j : Fin n)
  (hj : Id Bool (B j) true.)
  : Sub n (set_insert n j A) B
  ≔ r a ↦ sub_insert_at n A B h j r hj (fin_dec n r j) a

def sub_remove_at (n : Nat) (A B : Fin n → Bool) (h : Sub n A B)
  (r s : Fin n) (p : Id Bool (A r) false.) (a : Id Bool (A s) true.)
  (d : Dec (Id (Fin n) s r))
  : Id Bool (set_remove_at n r s B d) true.
  ≔ match d [
| inl. e ↦
  match
    no_true_eq_false
      (cat Bool true. (A r) false.
         (cat Bool true. (A s) (A r) (inv Bool (A s) true. a) (ap A e)) p) [ ]
| inr. _ ↦ h s a]

def sub_remove (n : Nat) (A B : Fin n → Bool) (h : Sub n A B) (r : Fin n)
  (p : Id Bool (A r) false.)
  : Sub n A (set_remove n r B)
  ≔ s a ↦ sub_remove_at n A B h r s p a (fin_dec n s r)

def sub_is_prop (n : Nat) (A B : Fin n → Bool) : IsProp (Sub n A B)
  ≔ pi_is_prop (Fin n) (r ↦ Id Bool (A r) true. → Id Bool (B r) true.)
      (r ↦
       pi_is_prop (Id Bool (A r) true.) (_ ↦ Id Bool (B r) true.)
         (_ ↦ bool_is_set (B r) true.))

def bnot_true (b : Bool) (h : Id Bool (bnot b) true.) : Id Bool b false.
  ≔ match b [ false. ↦ refl false. | true. ↦ match no_false_eq_true h [ ] ]

def bool_false_from_not_true (b : Bool) (h : Not (Id Bool b true.))
  : Id Bool b false.
  ≔ match b [ false. ↦ refl false. | true. ↦ match h (refl true.) [ ] ]

def bool_true_dec (b : Bool) : Dec (Id Bool b true.) ≔ match b [
| false. ↦ inr. (h ↦ no_false_eq_true h)
| true. ↦ inl. (refl true.)]

{` Sizes. `}
def nat_add_one_left (c : Nat) : Id Nat (nat_add 1 c) (suc. c)
  ≔ cat Nat (nat_add 1 c) (suc. (nat_add zero. c)) (suc. c)
      (nat_add_suc_left zero. c) (ap (x ↦ suc. x) (nat_add_zero_left c))

def bool_nat_le (x y : Bool) (h : Id Bool x true. → Id Bool y true.)
  : Le (bool_nat x) (bool_nat y)
  ≔ match x, y [
| false., _ ↦ ()
| true., false. ↦ match no_false_eq_true (h (refl true.)) [ ]
| true., true. ↦ ()]

def fin_count_le (n : Nat) (A B : Fin n → Bool) (h : Sub n A B)
  : Le (fin_count n A) (fin_count n B)
  ≔ fin_sum_le n (r ↦ bool_nat (A r)) (r ↦ bool_nat (B r))
      (r ↦ bool_nat_le (A r) (B r) (h r))

def fin_count_gap_cons (n : Nat) (A B : Fin n → Bool) (x y : Bool)
  (h : Le (suc. (nat_add (bool_nat x) (fin_count n A)))
         (nat_add (bool_nat y) (fin_count n B)))
  (gap : Le (suc. (fin_count n A)) (fin_count n B)
         → Pair (Fin n)
             (r ↦ Prod (Id Bool (B r) true.) (Id Bool (A r) false.)))
  : Sum (Prod (Id Bool y true.) (Id Bool x false.))
      (Pair (Fin n) (r ↦ Prod (Id Bool (B r) true.) (Id Bool (A r) false.)))
  ≔ match x, y [
| false., true. ↦ inl. (refl true., refl false.)
| false., false. ↦
    inr.
      (gap
         (le_from_id (suc. (nat_add zero. (fin_count n A)))
            (suc. (fin_count n A)) (fin_count n B)
            (ap (c ↦ suc. c) (nat_add_zero_left (fin_count n A)))
            (le_from_id_upper (suc. (nat_add zero. (fin_count n A)))
               (nat_add zero. (fin_count n B)) (fin_count n B)
               (nat_add_zero_left (fin_count n B)) h)))
| true., true. ↦
    inr.
      (gap
         (le_from_id (suc. (nat_add 1 (fin_count n A)))
            (suc. (suc. (fin_count n A))) (suc. (fin_count n B))
            (ap (c ↦ suc. c) (nat_add_one_left (fin_count n A)))
            (le_from_id_upper (suc. (nat_add 1 (fin_count n A)))
               (nat_add 1 (fin_count n B)) (suc. (fin_count n B))
               (nat_add_one_left (fin_count n B)) h)))
| true., false. ↦
    inr.
      (gap
         (le_trans (suc. (fin_count n A)) (suc. (suc. (fin_count n A)))
            (fin_count n B) (le_suc (suc. (fin_count n A)))
            (le_from_id (suc. (nat_add 1 (fin_count n A)))
               (suc. (suc. (fin_count n A))) (fin_count n B)
               (ap (c ↦ suc. c) (nat_add_one_left (fin_count n A)))
               (le_from_id_upper (suc. (nat_add 1 (fin_count n A)))
                  (nat_add zero. (fin_count n B)) (fin_count n B)
                  (nat_add_zero_left (fin_count n B)) h))))]

def fin_count_gap (n : Nat) (A B : Fin n → Bool)
  (h : Le (suc. (fin_count n A)) (fin_count n B))
  : Pair (Fin n) (r ↦ Prod (Id Bool (B r) true.) (Id Bool (A r) false.))
  ≔ match n [
| zero. ↦ match h [ ]
| suc. n ↦
  match
    fin_count_gap_cons n (r ↦ A (some. r)) (r ↦ B (some. r)) (A none.)
      (B none.) h
      (h' ↦ fin_count_gap n (r ↦ A (some. r)) (r ↦ B (some. r)) h') [
  | inl. u ↦ (none., u)
  | inr. w ↦ (some. (w .fst), w .snd)]]

def fin_count_drop (n : Nat) (A B : Fin n → Bool) (t : Fin n)
  (a : Id Bool (A t) true.) (b : Id Bool (B t) false.)
  (h : (r : Fin n) → Not (Id (Fin n) r t) → Id Bool (A r) (B r))
  : Id Nat (fin_count n A) (suc. (fin_count n B))
  ≔ match n [
| zero. ↦ match t [ ]
| suc. n ↦ match t [
  | none. ↦ calc
      fin_count (suc. n) A
      = nat_add 1 (fin_count n (r ↦ A (some. r)))
          by ap (x ↦ nat_add (bool_nat x) (fin_count n (r ↦ A (some. r))))
               a
      = nat_add 1 (fin_count n (r ↦ B (some. r)))
          by ap (c ↦ nat_add 1 c)
               (fin_sum_ext n (r ↦ bool_nat (A (some. r)))
                  (r ↦ bool_nat (B (some. r)))
                  (r ↦
                   ap bool_nat
                     (h (some. r) (q ↦ no_some_eq_none (Fin n) r q))))
      = suc. (fin_count n (r ↦ B (some. r)))
          by nat_add_one_left (fin_count n (r ↦ B (some. r)))
      = suc. (nat_add zero. (fin_count n (r ↦ B (some. r))))
          by ap (c ↦ suc. c)
               (inv Nat (nat_add zero. (fin_count n (r ↦ B (some. r))))
                  (fin_count n (r ↦ B (some. r)))
                  (nat_add_zero_left (fin_count n (r ↦ B (some. r)))))
      = suc. (fin_count (suc. n) B)
          by ap
               (x ↦
                suc. (nat_add (bool_nat x) (fin_count n (r ↦ B (some. r)))))
               (inv Bool (B none.) false. b) ∎
  | some. t ↦ calc
      fin_count (suc. n) A
      = suc. (nat_add (bool_nat (A none.)) (fin_count n (r ↦ B (some. r))))
          by ap (c ↦ nat_add (bool_nat (A none.)) c)
               (fin_count_drop n (r ↦ A (some. r)) (r ↦ B (some. r)) t a b
                  (r q ↦ h (some. r) (e ↦ q (some_injective (Fin n) r t e))))
      = suc. (fin_count (suc. n) B)
          by ap
               (x ↦
                suc. (nat_add (bool_nat x) (fin_count n (r ↦ B (some. r)))))
               (h none. (e ↦ no_none_eq_some (Fin n) t e)) ∎]]

def fin_count_remove (n : Nat) (A : Fin n → Bool) (t : Fin n)
  (a : Id Bool (A t) true.)
  : Id Nat (fin_count n A) (suc. (fin_count n (set_remove n t A)))
  ≔ fin_count_drop n A (set_remove n t A) t a (set_remove_self n t A)
      (r q ↦
       inv Bool (set_remove n t A r) (A r) (set_remove_other n t r A q))

def fin_count_insert (n : Nat) (A : Fin n → Bool) (j : Fin n)
  (b : Id Bool (A j) false.)
  : Id Nat (fin_count n (set_insert n j A)) (suc. (fin_count n A))
  ≔ fin_count_drop n (set_insert n j A) A j (set_insert_self n j A) b
      (r q ↦ set_insert_other n j r A q)

def sub_from_count_at (n : Nat) (A B : Fin n → Bool) (h : Sub n A B)
  (c : Le (fin_count n B) (fin_count n A)) (r : Fin n)
  (q : Id Bool (B r) true.) (x : Bool) (p : Id Bool (A r) x)
  : Id Bool (A r) true.
  ≔ match x [
| true. ↦ p
| false. ↦
  match
    no_suc_le_self (fin_count n A)
      (le_trans (suc. (fin_count n A)) (fin_count n B) (fin_count n A)
         (le_from_id_upper (suc. (fin_count n A))
            (suc. (fin_count n (set_remove n r B))) (fin_count n B)
            (inv Nat (fin_count n B)
               (suc. (fin_count n (set_remove n r B)))
               (fin_count_remove n B r q))
            (fin_count_le n A (set_remove n r B) (sub_remove n A B h r p)))
         c) [ ]]

def sub_from_count (n : Nat) (A B : Fin n → Bool) (h : Sub n A B)
  (c : Le (fin_count n B) (fin_count n A))
  : Sub n B A
  ≔ r q ↦ sub_from_count_at n A B h c r q (A r) (refl (A r))

def fin_count_false (n : Nat) : Id Nat (fin_count n (_ ↦ false.)) zero.
  ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦ ap (c ↦ nat_add zero. c) (fin_count_false n)]

def fin_count_true (n : Nat) : Id Nat (fin_count n (_ ↦ true.)) n
  ≔ match n [
| zero. ↦ refl zero.
| suc. n ↦
    cat Nat (nat_add 1 (fin_count n (_ ↦ true.))) (nat_add 1 n) (suc. n)
      (ap (c ↦ nat_add 1 c) (fin_count_true n)) (nat_add_one_left n)]

def bool_false_from_le (x : Bool) (h : Le (bool_nat x) zero.)
  : Id Bool x false.
  ≔ match x [ false. ↦ refl false. | true. ↦ match h [ ] ]

def false_from_count_zero (n : Nat) (A : Fin n → Bool)
  (h : Id Nat (fin_count n A) zero.) (r : Fin n)
  : Id Bool (A r) false.
  ≔ bool_false_from_le (A r)
      (le_from_id_upper (bool_nat (A r)) (fin_count n A) zero. h
         (le_fin_sum n (s ↦ bool_nat (A s)) r))

def true_from_count_full (n : Nat) (A : Fin n → Bool)
  (h : Id Nat (fin_count n A) n) (r : Fin n)
  : Id Bool (A r) true.
  ≔ sub_from_count n A (_ ↦ true.) (s _ ↦ refl true.)
      (le_from_id_upper (fin_count n (_ ↦ true.)) n (fin_count n A)
         (inv Nat (fin_count n A) n h)
         (le_from_id n (fin_count n (_ ↦ true.)) n
            (inv Nat (fin_count n (_ ↦ true.)) n (fin_count_true n))
            (le_refl n))) r (refl true.)

{` Deciding statements about all elements of Fin n. `}
def dec_imp (A B : Type) (a : Dec A) (b : Dec B) : Dec (A → B) ≔ match a [
| inl. x ↦ match b [ inl. y ↦ inl. (_ ↦ y) | inr. g ↦ inr. (f ↦ g (f x)) ]
| inr. f ↦ inl. (x ↦ match f x [ ])]

def fin_forall_dec (n : Nat) (Q : Fin n → Type)
  (d : (i : Fin n) → Dec (Q i))
  : Dec ((i : Fin n) → Q i)
  ≔ match fin_search n (i ↦ Not (Q i)) (i ↦ dec_not (Q i) (d i)) [
| inl. w ↦ inr. (h ↦ w .snd (h (w .fst)))
| inr. g ↦ inl. (i ↦ dec_not_not_elim (Q i) (d i) (g i))]

def sub_dec (n : Nat) (A B : Fin n → Bool) : Dec (Sub n A B)
  ≔ fin_forall_dec n (r ↦ Id Bool (A r) true. → Id Bool (B r) true.)
      (r ↦
       dec_imp (Id Bool (A r) true.) (Id Bool (B r) true.)
         (bool_true_dec (A r)) (bool_true_dec (B r)))
