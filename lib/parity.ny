{` Involutions of finite sets, and parity.

An involution t of Fin n moves an even number of points
(moved_count_even). The ordered pairs (x, t x) with t x ≠ x form a
symmetric relation with no loops, and such a relation has an even number
of ordered pairs (pair_count_even), by induction on n: the pairs that
involve the first point come in twos.

So two involutions t and r of a finite set fix numbers of points of the
same parity. If every point fixed by r is fixed by t, a point fixed by t
and moved by r comes with a second one (another_fixed_point_fin, and
another_fixed_point for a type with a number of elements). This is the
parity argument behind path-following proofs, such as that of the
octahedral Tucker lemma in tucker.ny. `}

import "prelude"
import "id"
import "nat"
import "bool"
import "fin"
import "subsets"
import "cardinality"
import "perm"

{` Parity. `}
def nat_odd (n : Nat) : Bool ≔ match n [
| zero. ↦ false.
| suc. n ↦ bnot (nat_odd n)]

def nat_odd_add (m n : Nat)
  : Id Bool (nat_odd (nat_add m n)) (bxor (nat_odd m) (nat_odd n))
  ≔ match n [
| zero. ↦
    inv Bool (bxor (nat_odd m) false.) (nat_odd m)
      (bxor_false_right (nat_odd m))
| suc. n ↦ calc
    bnot (nat_odd (nat_add m n))
    = bnot (bxor (nat_odd m) (nat_odd n))
        by ap bnot (nat_odd_add m n)
    = bxor (nat_odd m) (bnot (nat_odd n))
        by ← bxor_bnot_right (nat_odd m) (nat_odd n) ∎]

def bxor_self (a : Bool) : Id Bool (bxor a a) false. ≔ match a [
| true. ↦ false.
| false. ↦ false.]

def odd_pair_cancel (a x y z : Nat) (ha : Id Bool (nat_odd a) false.)
  (hy : Id Nat y x) (hz : Id Bool (nat_odd z) false.)
  : Id Bool (nat_odd (nat_add (nat_add a x) (nat_add y z))) false.
  ≔ calc
  nat_odd (nat_add (nat_add a x) (nat_add y z))
  = bxor (nat_odd (nat_add a x)) (nat_odd (nat_add y z))
      by nat_odd_add (nat_add a x) (nat_add y z)
  = bxor (bxor (nat_odd a) (nat_odd x)) (bxor (nat_odd y) (nat_odd z))
      by refl bxor (nat_odd_add a x) (nat_odd_add y z)
  = bxor (bxor false. (nat_odd x)) (bxor (nat_odd x) false.)
      by refl bxor (refl bxor ha (refl (nat_odd x)))
           (refl bxor (ap nat_odd hy) hz)
  = bxor (nat_odd x) (nat_odd x)
      by refl (bxor (nat_odd x)) (bxor_false_right (nat_odd x))
  = false.
      by bxor_self (nat_odd x) ∎

{` Deciding equality in Fin n as a boolean. `}
def fin_eqb (n : Nat) (i j : Fin n) : Bool
  ≔ decide (Id (Fin n) i j) (Not (Id (Fin n) i j)) (fin_dec n i j)

def decide_yes (A : Type) (d : Dec A) (a : A)
  : Id Bool (decide A (Not A) d) true.
  ≔ match d [ inl. _ ↦ true. | inr. na ↦ match na a [ ] ]

def decide_no (A : Type) (d : Dec A) (na : Not A)
  : Id Bool (decide A (Not A) d) false.
  ≔ match d [ inl. a ↦ match na a [ ] | inr. _ ↦ false. ]

def fin_eqb_from_id (n : Nat) (i j : Fin n) (e : Id (Fin n) i j)
  : Id Bool (fin_eqb n i j) true.
  ≔ decide_yes (Id (Fin n) i j) (fin_dec n i j) e

def fin_eqb_from_ne (n : Nat) (i j : Fin n) (ne : Not (Id (Fin n) i j))
  : Id Bool (fin_eqb n i j) false.
  ≔ decide_no (Id (Fin n) i j) (fin_dec n i j) ne

def id_from_fin_eqb (n : Nat) (i j : Fin n)
  (h : Id Bool (fin_eqb n i j) true.)
  : Id (Fin n) i j
  ≔ decide_sound (Id (Fin n) i j) (Not (Id (Fin n) i j)) (fin_dec n i j)
      (is_true_from_id (fin_eqb n i j) h)

def ne_from_fin_eqb (n : Nat) (i j : Fin n)
  (h : Id Bool (fin_eqb n i j) false.)
  : Not (Id (Fin n) i j)
  ≔ e ↦
    no_true_eq_false
      (cat Bool true. (fin_eqb n i j) false.
         (inv Bool (fin_eqb n i j) true. (fin_eqb_from_id n i j e)) h)

def fin_eqb_iff (n : Nat) (i j i' j' : Fin n)
  (to : Id (Fin n) i j → Id (Fin n) i' j')
  (fro : Id (Fin n) i' j' → Id (Fin n) i j)
  : Id Bool (fin_eqb n i j) (fin_eqb n i' j')
  ≔ match fin_dec n i j [
| inl. e ↦ calc
    fin_eqb n i j
    = true.
        by fin_eqb_from_id n i j e
    = fin_eqb n i' j'
        by ← fin_eqb_from_id n i' j' (to e) ∎
| inr. ne ↦ calc
    fin_eqb n i j
    = false.
        by fin_eqb_from_ne n i j ne
    = fin_eqb n i' j'
        by ← fin_eqb_from_ne n i' j' (e ↦ ne (fro e)) ∎]

{` Symmetric relations with no loops have an even number of ordered
pairs. `}
def pair_count (n : Nat) (E : Fin n → Fin n → Bool) : Nat
  ≔ fin_sum n (x ↦ fin_sum n (y ↦ bool_nat (E x y)))

def pair_count_even (n : Nat) (E : Fin n → Fin n → Bool)
  (symm : (x y : Fin n) → Id Bool (E x y) (E y x))
  (irr : (x : Fin n) → Id Bool (E x x) false.)
  : Id Bool (nat_odd (pair_count n E)) false.
  ≔ match n [
| zero. ↦ false.
| suc. n ↦ calc
    nat_odd (pair_count (suc. n) E)
    = nat_odd
        (nat_add
           (nat_add (bool_nat (E none. none.))
              (fin_sum n (y ↦ bool_nat (E none. (some. y)))))
           (nat_add (fin_sum n (x ↦ bool_nat (E (some. x) none.)))
              (pair_count n (x y ↦ E (some. x) (some. y)))))
        by ap
             (s ↦
              nat_odd
                (nat_add
                   (nat_add (bool_nat (E none. none.))
                      (fin_sum n (y ↦ bool_nat (E none. (some. y))))) s))
             (fin_sum_add n (x ↦ bool_nat (E (some. x) none.))
                (x ↦ fin_sum n (y ↦ bool_nat (E (some. x) (some. y)))))
    = false.
        by odd_pair_cancel (bool_nat (E none. none.))
             (fin_sum n (y ↦ bool_nat (E none. (some. y))))
             (fin_sum n (x ↦ bool_nat (E (some. x) none.)))
             (pair_count n (x y ↦ E (some. x) (some. y)))
             (ap (b ↦ nat_odd (bool_nat b)) (irr none.))
             (fin_sum_ext n (x ↦ bool_nat (E (some. x) none.))
                (y ↦ bool_nat (E none. (some. y)))
                (x ↦ ap bool_nat (symm (some. x) none.)))
             (pair_count_even n (x y ↦ E (some. x) (some. y))
                (x y ↦ symm (some. x) (some. y)) (x ↦ irr (some. x))) ∎]

{` An involution moves an even number of points. `}
def moved (n : Nat) (t : Fin n → Fin n) (x : Fin n) : Bool
  ≔ bnot (fin_eqb n (t x) x)

def moved_count (n : Nat) (t : Fin n → Fin n) : Nat
  ≔ fin_count n (moved n t)

def step_pair (n : Nat) (t : Fin n → Fin n) (x y : Fin n) : Bool
  ≔ band (fin_eqb n (t x) y) (moved n t x)

def step_pair_irr (n : Nat) (t : Fin n → Fin n) (x : Fin n)
  : Id Bool (step_pair n t x x) false.
  ≔ match fin_dec n (t x) x [
| inl. e ↦ calc
    band (fin_eqb n (t x) x) (bnot (fin_eqb n (t x) x))
    = band true. (bnot true.)
        by refl band (fin_eqb_from_id n (t x) x e)
             (ap bnot (fin_eqb_from_id n (t x) x e))
    = false.
        by refl (false. : Bool) ∎
| inr. ne ↦ ap (b ↦ band b (moved n t x)) (fin_eqb_from_ne n (t x) x ne)]

def step_pair_symm (n : Nat) (t : Fin n → Fin n)
  (tt : (x : Fin n) → Id (Fin n) (t (t x)) x) (x y : Fin n)
  : Id Bool (step_pair n t x y) (step_pair n t y x)
  ≔
  let back : Id (Fin n) (t x) y → Id (Fin n) (t y) x
    ≔ e ↦
      cat (Fin n) (t y) (t (t x)) x (ap t (inv (Fin n) (t x) y e)) (tt x)
    in
  let forth : Id (Fin n) (t y) x → Id (Fin n) (t x) y
    ≔ e ↦
      cat (Fin n) (t x) (t (t y)) y (ap t (inv (Fin n) (t y) x e)) (tt y)
    in
  match fin_dec n (t x) y [
  | inl. e ↦ calc
      band (fin_eqb n (t x) y) (bnot (fin_eqb n (t x) x))
      = band true. (bnot (fin_eqb n (t y) y))
          by refl band (fin_eqb_from_id n (t x) y e)
               (ap bnot
                  (fin_eqb_iff n (t x) x (t y) y
                     (h ↦
                      cat (Fin n) (t y) x y (back e)
                        (cat (Fin n) x (t x) y (inv (Fin n) (t x) x h) e))
                     (h ↦
                      cat (Fin n) (t x) y x e
                        (cat (Fin n) y (t y) x (inv (Fin n) (t y) y h)
                           (back e)))))
      = band (fin_eqb n (t y) x) (bnot (fin_eqb n (t y) y))
          by ap (b ↦ band b (bnot (fin_eqb n (t y) y)))
               (inv Bool (fin_eqb n (t y) x) true.
                  (fin_eqb_from_id n (t y) x (back e))) ∎
  | inr. ne ↦ calc
      band (fin_eqb n (t x) y) (bnot (fin_eqb n (t x) x))
      = false.
          by ap (b ↦ band b (bnot (fin_eqb n (t x) x)))
               (fin_eqb_from_ne n (t x) y ne)
      = band (fin_eqb n (t y) x) (bnot (fin_eqb n (t y) y))
          by ← ap (b ↦ band b (bnot (fin_eqb n (t y) y)))
                 (fin_eqb_from_ne n (t y) x (e ↦ ne (forth e))) ∎]

def step_pair_row (n : Nat) (t : Fin n → Fin n) (x y : Fin n)
  : Id Nat (bool_nat (step_pair n t x y))
      (point n (t x) (bool_nat (moved n t x)) y)
  ≔ match fin_dec n (t x) y [
| inl. e ↦ calc
    bool_nat (band (fin_eqb n (t x) y) (moved n t x))
    = bool_nat (moved n t x)
        by ap (b ↦ bool_nat (band b (moved n t x)))
             (fin_eqb_from_id n (t x) y e)
    = point n (t x) (bool_nat (moved n t x)) (t x)
        by ← point_self n (t x) (bool_nat (moved n t x))
    = point n (t x) (bool_nat (moved n t x)) y
        by ap (point n (t x) (bool_nat (moved n t x))) e ∎
| inr. ne ↦ calc
    bool_nat (band (fin_eqb n (t x) y) (moved n t x))
    = zero.
        by ap (b ↦ bool_nat (band b (moved n t x)))
             (fin_eqb_from_ne n (t x) y ne)
    = point n (t x) (bool_nat (moved n t x)) y
        by ← point_away n (t x) y (bool_nat (moved n t x)) ne ∎]

def moved_count_pairs (n : Nat) (t : Fin n → Fin n)
  : Id Nat (moved_count n t) (pair_count n (step_pair n t))
  ≔ fin_sum_ext n (x ↦ bool_nat (moved n t x))
      (x ↦ fin_sum n (y ↦ bool_nat (step_pair n t x y)))
      (x ↦
       calc
         bool_nat (moved n t x)
         = fin_sum n (point n (t x) (bool_nat (moved n t x)))
             by ← fin_sum_point n (t x) (bool_nat (moved n t x))
         = fin_sum n (y ↦ bool_nat (step_pair n t x y))
             by ← fin_sum_ext n (y ↦ bool_nat (step_pair n t x y))
                    (point n (t x) (bool_nat (moved n t x)))
                    (step_pair_row n t x) ∎)

def moved_count_even (n : Nat) (t : Fin n → Fin n)
  (tt : (x : Fin n) → Id (Fin n) (t (t x)) x)
  : Id Bool (nat_odd (moved_count n t)) false.
  ≔ cat Bool (nat_odd (moved_count n t))
      (nat_odd (pair_count n (step_pair n t))) false.
      (ap nat_odd (moved_count_pairs n t))
      (pair_count_even n (step_pair n t) (step_pair_symm n t tt)
         (step_pair_irr n t))

{` Two involutions. The points fixed by t and moved by r are counted by
fixed_moved; there is an even number of them when every point fixed by r
is fixed by t. `}
def fixed_moved (n : Nat) (t r : Fin n → Fin n) (x : Fin n) : Bool
  ≔ band (fin_eqb n (t x) x) (moved n r x)

def moved_split (n : Nat) (t r : Fin n → Fin n)
  (sub : (x : Fin n) → Id (Fin n) (r x) x → Id (Fin n) (t x) x) (x : Fin n)
  : Id Nat (bool_nat (moved n r x))
      (nat_add (bool_nat (moved n t x)) (bool_nat (fixed_moved n t r x)))
  ≔ match fin_dec n (r x) x [
| inl. e ↦ calc
    bool_nat (bnot (fin_eqb n (r x) x))
    = zero.
        by ap (b ↦ bool_nat (bnot b)) (fin_eqb_from_id n (r x) x e)
    = nat_add (bool_nat (bnot (fin_eqb n (t x) x)))
        (bool_nat (band (fin_eqb n (t x) x) (bnot (fin_eqb n (r x) x))))
        by ← refl
               (b c ↦
                nat_add (bool_nat (bnot b)) (bool_nat (band b (bnot c))))
               (fin_eqb_from_id n (t x) x (sub x e))
               (fin_eqb_from_id n (r x) x e) ∎
| inr. ne ↦ match fin_dec n (t x) x [
  | inl. e ↦ calc
      bool_nat (bnot (fin_eqb n (r x) x))
      = 1
          by ap (b ↦ bool_nat (bnot b)) (fin_eqb_from_ne n (r x) x ne)
      = nat_add (bool_nat (bnot (fin_eqb n (t x) x)))
          (bool_nat (band (fin_eqb n (t x) x) (bnot (fin_eqb n (r x) x))))
          by ← refl
                 (b c ↦
                  nat_add (bool_nat (bnot b)) (bool_nat (band b (bnot c))))
                 (fin_eqb_from_id n (t x) x e)
                 (fin_eqb_from_ne n (r x) x ne) ∎
  | inr. nt ↦ calc
      bool_nat (bnot (fin_eqb n (r x) x))
      = 1
          by ap (b ↦ bool_nat (bnot b)) (fin_eqb_from_ne n (r x) x ne)
      = nat_add (bool_nat (bnot (fin_eqb n (t x) x)))
          (bool_nat (band (fin_eqb n (t x) x) (bnot (fin_eqb n (r x) x))))
          by ← refl
                 (b c ↦
                  nat_add (bool_nat (bnot b)) (bool_nat (band b (bnot c))))
                 (fin_eqb_from_ne n (t x) x nt)
                 (fin_eqb_from_ne n (r x) x ne) ∎]]

def fixed_moved_even (n : Nat) (t r : Fin n → Fin n)
  (tt : (x : Fin n) → Id (Fin n) (t (t x)) x)
  (rr : (x : Fin n) → Id (Fin n) (r (r x)) x)
  (sub : (x : Fin n) → Id (Fin n) (r x) x → Id (Fin n) (t x) x)
  : Id Bool (nat_odd (fin_count n (fixed_moved n t r))) false.
  ≔
  let c ≔ fin_count n (fixed_moved n t r) in
  let mt ≔ moved_count n t in
  calc
    nat_odd c
    = bxor (nat_odd mt) (nat_odd c)
        by ← ap (b ↦ bxor b (nat_odd c)) (moved_count_even n t tt)
    = nat_odd (nat_add mt c)
        by ← nat_odd_add mt c
    = nat_odd (moved_count n r)
        by ← ap nat_odd
               (cat Nat (moved_count n r)
                  (fin_sum n
                     (vadd n (x ↦ bool_nat (moved n t x))
                        (x ↦ bool_nat (fixed_moved n t r x))))
                  (nat_add mt c)
                  (fin_sum_ext n (x ↦ bool_nat (moved n r x))
                     (vadd n (x ↦ bool_nat (moved n t x))
                        (x ↦ bool_nat (fixed_moved n t r x)))
                     (moved_split n t r sub))
                  (fin_sum_add n (x ↦ bool_nat (moved n t x))
                     (x ↦ bool_nat (fixed_moved n t r x))))
    = false.
        by moved_count_even n r rr ∎

{` A point fixed by t and moved by r comes with another. `}
def fixed_moved_from_true (n : Nat) (t r : Fin n → Fin n) (x : Fin n)
  (h : Id Bool (fixed_moved n t r x) true.)
  : Prod (Id (Fin n) (t x) x) (Not (Id (Fin n) (r x) x))
  ≔ (
  id_from_fin_eqb n (t x) x (band_fst (fin_eqb n (t x) x) (moved n r x) h),
  ne_from_fin_eqb n (r x) x
    (bnot_true (fin_eqb n (r x) x)
       (band_snd (fin_eqb n (t x) x) (moved n r x) h)))

def fixed_moved_true (n : Nat) (t r : Fin n → Fin n) (x : Fin n)
  (tx : Id (Fin n) (t x) x) (rx : Not (Id (Fin n) (r x) x))
  : Id Bool (fixed_moved n t r x) true.
  ≔ refl (b c ↦ band b (bnot c)) (fin_eqb_from_id n (t x) x tx)
      (fin_eqb_from_ne n (r x) x rx)

def fixed_moved_point (n : Nat) (t r : Fin n → Fin n) (x0 : Fin n)
  (g0 : Id Bool (fixed_moved n t r x0) true.)
  (others : (x : Fin n) → Not (Id (Fin n) x x0)
            → Not (Id Bool (fixed_moved n t r x) true.)) (x : Fin n)
  : Id Nat (bool_nat (fixed_moved n t r x)) (point n x0 1 x)
  ≔ match fin_dec n x0 x [
| inl. e ↦ calc
    bool_nat (fixed_moved n t r x)
    = bool_nat (fixed_moved n t r x0)
        by ← ap (y ↦ bool_nat (fixed_moved n t r y)) e
    = 1
        by ap bool_nat g0
    = point n x0 1 x0
        by ← point_self n x0 1
    = point n x0 1 x
        by ap (point n x0 1) e ∎
| inr. ne ↦ calc
    bool_nat (fixed_moved n t r x)
    = zero.
        by ap bool_nat
             (bool_false_from_not_true (fixed_moved n t r x)
                (others x (e ↦ ne (inv (Fin n) x x0 e))))
    = point n x0 1 x
        by ← point_away n x0 x 1 ne ∎]

def another_fixed_point_fin (n : Nat) (t r : Fin n → Fin n)
  (tt : (x : Fin n) → Id (Fin n) (t (t x)) x)
  (rr : (x : Fin n) → Id (Fin n) (r (r x)) x)
  (sub : (x : Fin n) → Id (Fin n) (r x) x → Id (Fin n) (t x) x)
  (x0 : Fin n) (t0 : Id (Fin n) (t x0) x0)
  (r0 : Not (Id (Fin n) (r x0) x0))
  : Pair (Fin n)
      (x1 ↦
       Prod (Not (Id (Fin n) x1 x0))
         (Prod (Id (Fin n) (t x1) x1) (Not (Id (Fin n) (r x1) x1))))
  ≔ match
      fin_search n
        (x ↦
         Prod (Not (Id (Fin n) x x0)) (Id Bool (fixed_moved n t r x) true.))
        (x ↦
         dec_prod (Not (Id (Fin n) x x0))
           (Id Bool (fixed_moved n t r x) true.)
           (dec_not (Id (Fin n) x x0) (fin_dec n x x0))
           (bool_true_dec (fixed_moved n t r x))) [
| inl. found ↦ (
    found .fst,
    (found .snd .fst,
     fixed_moved_from_true n t r (found .fst) (found .snd .snd)))
| inr. nothing ↦
    absurd
      (Pair (Fin n)
         (x1 ↦
          Prod (Not (Id (Fin n) x1 x0))
            (Prod (Id (Fin n) (t x1) x1) (Not (Id (Fin n) (r x1) x1)))))
      (no_true_eq_false
         (calc
            (true. : Bool)
            = nat_odd (fin_sum n (point n x0 1))
                by ← ap nat_odd (fin_sum_point n x0 1)
            = nat_odd (fin_count n (fixed_moved n t r))
                by ← ap nat_odd
                       (fin_sum_ext n (x ↦ bool_nat (fixed_moved n t r x))
                          (point n x0 1)
                          (fixed_moved_point n t r x0
                             (fixed_moved_true n t r x0 t0 r0)
                             (x ne g ↦ nothing x (ne, g))))
            = false.
                by fixed_moved_even n t r tt rr sub ∎))]

{` The same for a type with n elements. `}
def another_fixed_point (X : Type) (n : Nat) (card : Card X n)
  (t r : X → X) (tt : (x : X) → Id X (t (t x)) x)
  (rr : (x : X) → Id X (r (r x)) x)
  (sub : (x : X) → Id X (r x) x → Id X (t x) x) (x0 : X)
  (t0 : Id X (t x0) x0) (r0 : Not (Id X (r x0) x0))
  : Pair X
      (x1 ↦
       Prod (Not (Id X x1 x0))
         (Prod (Id X (t x1) x1) (Not (Id X (r x1) x1))))
  ≔
  let e ≔ card .fst in
  let be ≔ card .snd in
  let d ≔ bij_inv X (Fin n) e be in
  let conj : (X → X) → Fin n → Fin n ≔ f i ↦ e (f (d i)) in
  let back : (f : X → X) (x : X) → Id X (d (conj f (e x))) (f x)
    ≔ f x ↦
      cat X (d (e (f (d (e x))))) (f (d (e x))) (f x)
        (bij_inv_left X (Fin n) e be (f (d (e x))))
        (ap f (bij_inv_left X (Fin n) e be x)) in
  let fixed_from
    : (f : X → X) (i : Fin n) → Id (Fin n) (conj f i) i
      → Id X (f (d i)) (d i)
    ≔ f i h ↦
      cat X (f (d i)) (d (e (f (d i)))) (d i)
        (inv X (d (e (f (d i)))) (f (d i))
           (bij_inv_left X (Fin n) e be (f (d i)))) (ap d h) in
  let fixed_to
    : (f : X → X) (i : Fin n) → Id X (f (d i)) (d i)
      → Id (Fin n) (conj f i) i
    ≔ f i h ↦
      cat (Fin n) (e (f (d i))) (e (d i)) i (ap e h)
        (bij_inv_right X (Fin n) e be i) in
  let inv_conj
    : (f : X → X) → ((x : X) → Id X (f (f x)) x) → (i : Fin n)
      → Id (Fin n) (conj f (conj f i)) i
    ≔ f ff i ↦
      cat (Fin n) (e (f (d (e (f (d i)))))) (e (d i)) i
        (ap e
           (cat X (f (d (e (f (d i))))) (f (f (d i))) (d i)
              (ap f (bij_inv_left X (Fin n) e be (f (d i)))) (ff (d i))))
        (bij_inv_right X (Fin n) e be i) in
  let found
    ≔ another_fixed_point_fin n (conj t) (conj r) (inv_conj t tt)
        (inv_conj r rr) (i h ↦ fixed_to t i (sub (d i) (fixed_from r i h)))
        (e x0)
        (fixed_to t (e x0)
           (cat X (t (d (e x0))) (t x0) (d (e x0))
              (ap t (bij_inv_left X (Fin n) e be x0))
              (cat X (t x0) x0 (d (e x0)) t0
                 (inv X (d (e x0)) x0 (bij_inv_left X (Fin n) e be x0)))))
        (h ↦
         r0
           (cat X (r x0) (d (conj r (e x0))) x0
              (inv X (d (conj r (e x0))) (r x0) (back r x0))
              (cat X (d (conj r (e x0))) (d (e x0)) x0 (ap d h)
                 (bij_inv_left X (Fin n) e be x0)))) in
  let i1 ≔ found .fst in
  (d i1,
   (h ↦
      found
        .snd
        .fst
          (cat (Fin n) i1 (e (d i1)) (e x0)
             (inv (Fin n) (e (d i1)) i1 (bij_inv_right X (Fin n) e be i1))
             (ap e h)),
    (fixed_from t i1 (found .snd .snd .fst),
     h ↦ found .snd .snd .snd (fixed_to r i1 h))))
