{` Iterates of a map, and the cycles of a permutation of Fin n.

Iterates. iter A f k x applies f to x k times. Iterating k + l times is
iterating k times and then l times (iter_add), so iterates commute
(iter_iter_comm), the first step can be
taken last (iter_succ_right), and iterating L c times is iterating the
L-th iterate c times (iter_mul). A fixed point of f is fixed by its
iterates (iter_fixed). A map h with h (f x) = g (h x) carries the
iterates of f to those of g (iter_comm), and the iterates of an
injective map are injective (iter_injective).

The length of a cycle. Let s be a permutation of Fin n and r an
element. The n + 1 elements r, s r, …, sⁿ r of Fin n are not all
different, by the pigeonhole principle, and s is injective, so some
iterate s^(k + 1) fixes r (period). The least such k + 1 is the length
of the cycle of r (cycle_length): s^L r = r for L the length
(iter_cycle_length), no iterate s^j with 0 < j < L fixes r
(no_fix_below_length), and s^k r = r exactly when k is a multiple of L
(iter_mul_cycle_length, dvd_from_iter_fixes): dividing k by L leaves a
remainder below L whose iterate also fixes r (iter_mod_cycle_length).

The cycle of r. r' lies on the cycle of r when r' is s^j r for some j
below the length (SameCycle). This is a proposition
(same_cycle_is_prop), since the iterates below the length are different
(iter_below_injective). Every iterate of r lies on the cycle
(same_cycle_iter), so lying on the same cycle is an equivalence relation
(same_cycle_refl, same_cycle_sym, same_cycle_trans), and it is decidable
(same_cycle_dec). The cycle of r has as many elements as its length
(card_cycle).

The cycles. The elements of a cycle are ordered by their values, and
search finds the least one (cycle_min). The cycles are represented by
the elements that are least on their cycle (Cycle), and cycle_of sends
each element to the least element of its cycle. Two elements have the
same image exactly when they lie on the same cycle
(cycle_of_id_from_same_cycle, same_cycle_from_cycle_of_id), and cycle_of
fixes the representatives (cycle_of_cycle). An element represents its
cycle when cycle_of sends it to itself (IsCycleRep), which is decidable
(cycle_rep_dec) and holds exactly when it is least on its cycle
(cycle_min_from_rep, rep_from_cycle_min); the least element of each cycle
represents it (cycle_rep_cycle_of). So Cycle is the quotient of
Fin n by lying on the same cycle: a map out of Fin n into a set that is
constant on cycles factors through cycle_of in one way only
(cycle_universal). `}

import "prelude"
import "id"
import "nat"
import "arith"
import "fin"
import "hlevel"
import "perm"
import "zmod"
import "cardinality"

{` Iterates. `}
def iter (A : Type) (f : A → A) (k : Nat) (x : A) : A ≔ match k [
| zero. ↦ x
| suc. k ↦ f (iter A f k x)]

def iter_add (A : Type) (f : A → A) (k l : Nat) (x : A)
  : Id A (iter A f (nat_add k l) x) (iter A f l (iter A f k x))
  ≔ match l [
| zero. ↦ refl (iter A f k x)
| suc. l ↦ ap f (iter_add A f k l x)]

def iter_iter_comm (A : Type) (f : A → A) (k l : Nat) (x : A)
  : Id A (iter A f k (iter A f l x)) (iter A f l (iter A f k x))
  ≔ calc
  iter A f k (iter A f l x)
  = iter A f (nat_add l k) x
      by ← iter_add A f l k x
  = iter A f (nat_add k l) x
      by ap (j ↦ iter A f j x) (nat_add_comm l k)
  = iter A f l (iter A f k x)
      by iter_add A f k l x ∎

def iter_succ_right (A : Type) (f : A → A) (k : Nat) (x : A)
  : Id A (iter A f (suc. k) x) (iter A f k (f x))
  ≔ match k [
| zero. ↦ refl (f x)
| suc. k ↦ ap f (iter_succ_right A f k x)]

def iter_mul (A : Type) (f : A → A) (L c : Nat) (x : A)
  : Id A (iter A f (nat_mul L c) x) (iter A (iter A f L) c x)
  ≔ match c [
| zero. ↦ refl x
| suc. c ↦
    cat A (iter A f (nat_add (nat_mul L c) L) x)
      (iter A f L (iter A f (nat_mul L c) x))
      (iter A f L (iter A (iter A f L) c x))
      (iter_add A f (nat_mul L c) L x)
      (ap (iter A f L) (iter_mul A f L c x))]

def iter_fixed (A : Type) (f : A → A) (x : A) (e : Id A (f x) x) (c : Nat)
  : Id A (iter A f c x) x
  ≔ match c [
| zero. ↦ refl x
| suc. c ↦ cat A (f (iter A f c x)) (f x) x (ap f (iter_fixed A f x e c)) e]

def iter_comm (A B : Type) (f : A → A) (g : B → B) (h : A → B)
  (e : (x : A) → Id B (h (f x)) (g (h x))) (k : Nat) (x : A)
  : Id B (h (iter A f k x)) (iter B g k (h x))
  ≔ match k [
| zero. ↦ refl (h x)
| suc. k ↦
    cat B (h (f (iter A f k x))) (g (h (iter A f k x)))
      (g (iter B g k (h x))) (e (iter A f k x))
      (ap g (iter_comm A B f g h e k x))]

def iter_injective (A : Type) (f : A → A) (i : Injective A A f) (k : Nat)
  : Injective A A (iter A f k)
  ≔ match k [
| zero. ↦ x y e ↦ e
| suc. k ↦ x y e ↦
    iter_injective A f i k x y (i (iter A f k x) (iter A f k y) e)]

{` The length of a cycle. Fixes n s r k says that s^(k + 1) fixes r. `}
def Fixes (n : Nat) (s : Perm n) (r : Fin n) (k : Nat) : Type
  ≔ Id (Fin n) (iter (Fin n) (s .fst) (suc. k) r) r

def fixes_dec (n : Nat) (s : Perm n) (r : Fin n) (k : Nat)
  : Dec (Fixes n s r k)
  ≔ fin_dec n (iter (Fin n) (s .fst) (suc. k) r) r

def fixes_from_collision (n : Nat) (s : Perm n) (r : Fin n) (k l : Nat)
  (ne : Not (Id Nat k l))
  (e : Id (Fin n) (iter (Fin n) (s .fst) k r) (iter (Fin n) (s .fst) l r))
  : Pair Nat (Fixes n s r)
  ≔ match k [
| zero. ↦ match l [
  | zero. ↦ absurd (Pair Nat (Fixes n s r)) (ne (refl zero.))
  | suc. l ↦ (l, inv (Fin n) r (iter (Fin n) (s .fst) (suc. l) r) e)]
| suc. k ↦ match l [
  | zero. ↦ (k, e)
  | suc. l ↦
      fixes_from_collision n s r k l (p ↦ ne (suc. p))
        (s
         .snd
         .fst (iter (Fin n) (s .fst) k r) (iter (Fin n) (s .fst) l r) e)]]

def period (n : Nat) (s : Perm n) (r : Fin n) : Pair Nat (Fixes n s r) ≔
  let c
    ≔ collision_from_pigeonhole n
        (j ↦ iter (Fin n) (s .fst) (fin_val (suc. n) j) r) in
  fixes_from_collision n s r (fin_val (suc. n) (c .fst))
    (fin_val (suc. n) (c .snd .fst))
    (p ↦
     c .snd .snd .snd (fin_val_injective (suc. n) (c .fst) (c .snd .fst) p))
    (c .snd .snd .fst)

def least_fixes (n : Nat) (s : Perm n) (r : Fin n)
  : Pair Nat (NatLeast (Fixes n s r))
  ≔ nat_least (Fixes n s r) (fixes_dec n s r) (period n s r .fst)
      (period n s r .snd)

def cycle_length (n : Nat) (s : Perm n) (r : Fin n) : Nat
  ≔ suc. (least_fixes n s r .fst)

def iter_cycle_length (n : Nat) (s : Perm n) (r : Fin n)
  : Id (Fin n) (iter (Fin n) (s .fst) (cycle_length n s r) r) r
  ≔ least_fixes n s r .snd .fst

def no_fix_below_length (n : Nat) (s : Perm n) (r : Fin n) (j : Nat)
  (l : Le (suc. (suc. j)) (cycle_length n s r))
  : Not (Id (Fin n) (iter (Fin n) (s .fst) (suc. j) r) r)
  ≔ least_fixes n s r .snd .snd j l

def iter_mul_cycle_length (n : Nat) (s : Perm n) (r : Fin n) (c : Nat)
  : Id (Fin n) (iter (Fin n) (s .fst) (nat_mul (cycle_length n s r) c) r) r
  ≔ cat (Fin n) (iter (Fin n) (s .fst) (nat_mul (cycle_length n s r) c) r)
      (iter (Fin n) (iter (Fin n) (s .fst) (cycle_length n s r)) c r) r
      (iter_mul (Fin n) (s .fst) (cycle_length n s r) c r)
      (iter_fixed (Fin n) (iter (Fin n) (s .fst) (cycle_length n s r)) r
         (iter_cycle_length n s r) c)

{` Division by the length: k is its remainder plus the length times its
quotient. `}
def cycle_rem (n : Nat) (s : Perm n) (r : Fin n) (k : Nat) : Nat
  ≔ fin_val (cycle_length n s r) (zmod_of_nat (least_fixes n s r .fst) k)

def cycle_quot (n : Nat) (s : Perm n) (r : Fin n) (k : Nat) : Nat
  ≔ nat_div (least_fixes n s r .fst) k

def iter_mod_cycle_length (n : Nat) (s : Perm n) (r : Fin n) (k : Nat)
  : Id (Fin n) (iter (Fin n) (s .fst) k r)
      (iter (Fin n) (s .fst) (cycle_rem n s r k) r)
  ≔
  let f ≔ s .fst in
  let L ≔ cycle_length n s r in
  let d ≔ cycle_rem n s r k in
  let q ≔ cycle_quot n s r k in
  calc
    iter (Fin n) f k r
    = iter (Fin n) f (nat_add (nat_mul L q) d) r
        by ← ap (j ↦ iter (Fin n) f j r)
               (cat Nat (nat_add (nat_mul L q) d) (nat_add d (nat_mul L q))
                  k (nat_add_comm (nat_mul L q) d)
                  (nat_div_mod (least_fixes n s r .fst) k))
    = iter (Fin n) f d (iter (Fin n) f (nat_mul L q) r)
        by iter_add (Fin n) f (nat_mul L q) d r
    = iter (Fin n) f d r
        by ap (iter (Fin n) f d) (iter_mul_cycle_length n s r q) ∎

def remainder_zero (n : Nat) (s : Perm n) (r : Fin n) (d : Nat)
  (l : Le (suc. d) (cycle_length n s r))
  (e : Id (Fin n) (iter (Fin n) (s .fst) d r) r)
  : Id Nat d zero.
  ≔ match d [
| zero. ↦ refl zero.
| suc. d ↦ absurd (Id Nat (suc. d) zero.) (no_fix_below_length n s r d l e)]

def dvd_from_iter_fixes (n : Nat) (s : Perm n) (r : Fin n) (k : Nat)
  (e : Id (Fin n) (iter (Fin n) (s .fst) k r) r)
  : Id Nat k (nat_mul (cycle_length n s r) (cycle_quot n s r k))
  ≔
  let L ≔ cycle_length n s r in
  let d ≔ cycle_rem n s r k in
  let q ≔ cycle_quot n s r k in
  let z : Id Nat d zero.
    ≔ remainder_zero n s r d
        (fin_val_lt L (zmod_of_nat (least_fixes n s r .fst) k))
        (cat (Fin n) (iter (Fin n) (s .fst) d r)
           (iter (Fin n) (s .fst) k r) r
           (inv (Fin n) (iter (Fin n) (s .fst) k r)
              (iter (Fin n) (s .fst) d r) (iter_mod_cycle_length n s r k))
           e) in
  calc
    k
    = nat_add d (nat_mul L q)
        by ← nat_div_mod (least_fixes n s r .fst) k
    = nat_add zero. (nat_mul L q)
        by ap (x ↦ nat_add x (nat_mul L q)) z
    = nat_mul L q
        by nat_add_zero_left (nat_mul L q) ∎

{` The cycle of r. `}
def SameCycle (n : Nat) (s : Perm n) (r r' : Fin n) : Type
  ≔ Pair Nat
      (j ↦
       Prod (Le (suc. j) (cycle_length n s r))
         (Id (Fin n) (iter (Fin n) (s .fst) j r) r'))

def iter_below_injective (n : Nat) (s : Perm n) (r : Fin n) (j j' : Nat)
  (l : Le (suc. j) (cycle_length n s r))
  (l' : Le (suc. j') (cycle_length n s r))
  (e : Id (Fin n) (iter (Fin n) (s .fst) j r) (iter (Fin n) (s .fst) j' r))
  : Id Nat j j'
  ≔ match j [
| zero. ↦ match j' [
  | zero. ↦ refl zero.
  | suc. j' ↦
      absurd (Id Nat zero. (suc. j'))
        (no_fix_below_length n s r j' l'
           (inv (Fin n) r (iter (Fin n) (s .fst) (suc. j') r) e))]
| suc. j ↦ match j' [
  | zero. ↦
      absurd (Id Nat (suc. j) zero.) (no_fix_below_length n s r j l e)
  | suc. j' ↦
      suc.
        (iter_below_injective n s r j j'
           (le_trans (suc. j) (suc. (suc. j)) (cycle_length n s r)
              (le_suc (suc. j)) l)
           (le_trans (suc. j') (suc. (suc. j')) (cycle_length n s r)
              (le_suc (suc. j')) l')
           (s
            .snd
            .fst (iter (Fin n) (s .fst) j r) (iter (Fin n) (s .fst) j' r) e))]]

def same_cycle_is_prop (n : Nat) (s : Perm n) (r r' : Fin n)
  : IsProp (SameCycle n s r r')
  ≔ u v ↦
    pair_id_from_fst Nat
      (j ↦
       Prod (Le (suc. j) (cycle_length n s r))
         (Id (Fin n) (iter (Fin n) (s .fst) j r) r'))
      (j ↦
       prod_is_prop (Le (suc. j) (cycle_length n s r))
         (Id (Fin n) (iter (Fin n) (s .fst) j r) r')
         (le_is_prop (suc. j) (cycle_length n s r))
         (fin_is_set n (iter (Fin n) (s .fst) j r) r')) u v
      (iter_below_injective n s r (u .fst) (v .fst) (u .snd .fst)
         (v .snd .fst)
         (cat (Fin n) (iter (Fin n) (s .fst) (u .fst) r) r'
            (iter (Fin n) (s .fst) (v .fst) r) (u .snd .snd)
            (inv (Fin n) (iter (Fin n) (s .fst) (v .fst) r) r'
               (v .snd .snd))))

def same_cycle_iter (n : Nat) (s : Perm n) (r : Fin n) (k : Nat)
  : SameCycle n s r (iter (Fin n) (s .fst) k r)
  ≔ (
  cycle_rem n s r k,
  (fin_val_lt (cycle_length n s r) (zmod_of_nat (least_fixes n s r .fst) k),
   inv (Fin n) (iter (Fin n) (s .fst) k r)
     (iter (Fin n) (s .fst) (cycle_rem n s r k) r)
     (iter_mod_cycle_length n s r k)))

def same_cycle_refl (n : Nat) (s : Perm n) (r : Fin n) : SameCycle n s r r
  ≔ (zero., ((), refl r))

def same_cycle_sym (n : Nat) (s : Perm n) (r r' : Fin n)
  (h : SameCycle n s r r')
  : SameCycle n s r' r
  ≔
  let f ≔ s .fst in
  let K ≔ least_fixes n s r .fst in
  let j ≔ h .fst in
  let e : Id (Fin n) (iter (Fin n) f (nat_mul K j) r') r ≔ calc
    iter (Fin n) f (nat_mul K j) r'
    = iter (Fin n) f (nat_mul K j) (iter (Fin n) f j r)
        by ← ap (iter (Fin n) f (nat_mul K j)) (h .snd .snd)
    = iter (Fin n) f (nat_add j (nat_mul K j)) r
        by ← iter_add (Fin n) f j (nat_mul K j) r
    = iter (Fin n) f (nat_mul (suc. K) j) r
        by ap (k ↦ iter (Fin n) f k r)
             (cat Nat (nat_add j (nat_mul K j)) (nat_add (nat_mul K j) j)
                (nat_mul (suc. K) j) (nat_add_comm j (nat_mul K j))
                (inv Nat (nat_mul (suc. K) j) (nat_add (nat_mul K j) j)
                   (nat_mul_suc_left K j)))
    = r
        by iter_mul_cycle_length n s r j ∎ in
  tr (Fin n) (x ↦ SameCycle n s r' x) (iter (Fin n) f (nat_mul K j) r') r e
    (same_cycle_iter n s r' (nat_mul K j))

def same_cycle_trans (n : Nat) (s : Perm n) (r r' r'' : Fin n)
  (h : SameCycle n s r r') (h' : SameCycle n s r' r'')
  : SameCycle n s r r''
  ≔
  let f ≔ s .fst in
  let e : Id (Fin n) (iter (Fin n) f (nat_add (h .fst) (h' .fst)) r) r''
    ≔ calc
    iter (Fin n) f (nat_add (h .fst) (h' .fst)) r
    = iter (Fin n) f (h' .fst) (iter (Fin n) f (h .fst) r)
        by iter_add (Fin n) f (h .fst) (h' .fst) r
    = iter (Fin n) f (h' .fst) r'
        by ap (iter (Fin n) f (h' .fst)) (h .snd .snd)
    = r''
        by h' .snd .snd ∎ in
  tr (Fin n) (x ↦ SameCycle n s r x)
    (iter (Fin n) f (nat_add (h .fst) (h' .fst)) r) r'' e
    (same_cycle_iter n s r (nat_add (h .fst) (h' .fst)))

def same_cycle_dec (n : Nat) (s : Perm n) (r r' : Fin n)
  : Dec (SameCycle n s r r')
  ≔ match
      nat_least_below (j ↦ Id (Fin n) (iter (Fin n) (s .fst) j r) r')
        (j ↦ fin_dec n (iter (Fin n) (s .fst) j r) r') (cycle_length n s r) [
| inl. w ↦ inl. (w .fst, (w .snd .fst, w .snd .snd .fst))
| inr. g ↦ inr. (h ↦ g (h .fst) (h .snd .fst) (h .snd .snd))]

def cycle_elem (n : Nat) (s : Perm n) (r : Fin n)
  (j : Fin (cycle_length n s r))
  : Pair (Fin n) (SameCycle n s r)
  ≔ (
  iter (Fin n) (s .fst) (fin_val (cycle_length n s r) j) r,
  (fin_val (cycle_length n s r) j,
   (fin_val_lt (cycle_length n s r) j,
    refl (iter (Fin n) (s .fst) (fin_val (cycle_length n s r) j) r))))

def cycle_elem_bijective (n : Nat) (s : Perm n) (r : Fin n)
  : Bijective (Fin (cycle_length n s r)) (Pair (Fin n) (SameCycle n s r))
      (cycle_elem n s r)
  ≔
  let L ≔ cycle_length n s r in
  (j j' e ↦
     fin_val_injective L j j'
       (iter_below_injective n s r (fin_val L j) (fin_val L j')
          (fin_val_lt L j) (fin_val_lt L j') (e .fst)),
   x ↦
     let j ≔ fin_of_lt L (x .snd .fst) (x .snd .snd .fst) in
     (j,
      pair_id_from_fst (Fin n) (SameCycle n s r) (same_cycle_is_prop n s r)
        (cycle_elem n s r j) x
        (cat (Fin n) (iter (Fin n) (s .fst) (fin_val L j) r)
           (iter (Fin n) (s .fst) (x .snd .fst) r) (x .fst)
           (ap (k ↦ iter (Fin n) (s .fst) k r)
              (fin_val_of_lt L (x .snd .fst) (x .snd .snd .fst)))
           (x .snd .snd .snd))))

def card_cycle (n : Nat) (s : Perm n) (r : Fin n)
  : Card (Pair (Fin n) (SameCycle n s r)) (cycle_length n s r)
  ≔ (
  bij_inv (Fin (cycle_length n s r)) (Pair (Fin n) (SameCycle n s r))
    (cycle_elem n s r) (cycle_elem_bijective n s r),
  bijective_inv (Fin (cycle_length n s r)) (Pair (Fin n) (SameCycle n s r))
    (cycle_elem n s r) (cycle_elem_bijective n s r))

{` The cycles. `}
def cycle_min (n : Nat) (s : Perm n) (r : Fin n)
  : Pair (Fin n) (FinLeast n (SameCycle n s r))
  ≔ match fin_least n (SameCycle n s r) (same_cycle_dec n s r) [
| inl. w ↦ w
| inr. g ↦
    absurd (Pair (Fin n) (FinLeast n (SameCycle n s r)))
      (g r (same_cycle_refl n s r))]

def cycle_min_le (n : Nat) (s : Perm n) (r x : Fin n)
  (h : SameCycle n s r x)
  : Le (fin_val n (cycle_min n s r .fst)) (fin_val n x)
  ≔ match le_dec (suc. (fin_val n x)) (fin_val n (cycle_min n s r .fst)) [
| inl. l ↦
    absurd (Le (fin_val n (cycle_min n s r .fst)) (fin_val n x))
      (cycle_min n s r .snd .snd x l h)
| inr. nl ↦
    lt_from_not_le (suc. (fin_val n x)) (fin_val n (cycle_min n s r .fst))
      nl]

def CycleMin (n : Nat) (s : Perm n) (r : Fin n) : Type
  ≔ (r' : Fin n) → SameCycle n s r r' → Le (fin_val n r) (fin_val n r')

def cycle_min_is_prop (n : Nat) (s : Perm n) (r : Fin n)
  : IsProp (CycleMin n s r)
  ≔ pi_is_prop (Fin n)
      (r' ↦ SameCycle n s r r' → Le (fin_val n r) (fin_val n r'))
      (r' ↦
       pi_is_prop (SameCycle n s r r')
         (_ ↦ Le (fin_val n r) (fin_val n r'))
         (_ ↦ le_is_prop (fin_val n r) (fin_val n r')))

def Cycle (n : Nat) (s : Perm n) : Type ≔ Pair (Fin n) (CycleMin n s)

def cycle_min_least (n : Nat) (s : Perm n) (r : Fin n)
  : CycleMin n s (cycle_min n s r .fst)
  ≔ r' h ↦
    cycle_min_le n s r r'
      (same_cycle_trans n s r (cycle_min n s r .fst) r'
         (cycle_min n s r .snd .fst) h)

def cycle_of (n : Nat) (s : Perm n) (r : Fin n) : Cycle n s ≔ (
  cycle_min n s r .fst,
  cycle_min_least n s r)

def same_cycle_cycle_of (n : Nat) (s : Perm n) (r : Fin n)
  : SameCycle n s r (cycle_of n s r .fst)
  ≔ cycle_min n s r .snd .fst

def cycle_id_from_fst (n : Nat) (s : Perm n) (c c' : Cycle n s)
  (e : Id (Fin n) (c .fst) (c' .fst))
  : Id (Cycle n s) c c'
  ≔ pair_id_from_fst (Fin n) (CycleMin n s) (cycle_min_is_prop n s) c c' e

def cycle_of_id_from_same_cycle (n : Nat) (s : Perm n) (r r' : Fin n)
  (h : SameCycle n s r r')
  : Id (Cycle n s) (cycle_of n s r) (cycle_of n s r')
  ≔
  let x ≔ cycle_of n s r .fst in
  let x' ≔ cycle_of n s r' .fst in
  cycle_id_from_fst n s (cycle_of n s r) (cycle_of n s r')
    (fin_val_injective n x x'
       (le_antisym (fin_val n x) (fin_val n x')
          (cycle_min_le n s r x'
             (same_cycle_trans n s r r' x' h (same_cycle_cycle_of n s r')))
          (cycle_min_le n s r' x
             (same_cycle_trans n s r' r x (same_cycle_sym n s r r' h)
                (same_cycle_cycle_of n s r)))))

def same_cycle_from_cycle_of_id (n : Nat) (s : Perm n) (r r' : Fin n)
  (e : Id (Cycle n s) (cycle_of n s r) (cycle_of n s r'))
  : SameCycle n s r r'
  ≔ same_cycle_trans n s r (cycle_of n s r' .fst) r'
      (tr (Fin n) (x ↦ SameCycle n s r x) (cycle_of n s r .fst)
         (cycle_of n s r' .fst) (e .fst) (same_cycle_cycle_of n s r))
      (same_cycle_sym n s r' (cycle_of n s r' .fst)
         (same_cycle_cycle_of n s r'))

def cycle_of_cycle (n : Nat) (s : Perm n) (c : Cycle n s)
  : Id (Cycle n s) (cycle_of n s (c .fst)) c
  ≔ cycle_id_from_fst n s (cycle_of n s (c .fst)) c
      (fin_val_injective n (cycle_of n s (c .fst) .fst) (c .fst)
         (le_antisym (fin_val n (cycle_of n s (c .fst) .fst))
            (fin_val n (c .fst))
            (cycle_min_le n s (c .fst) (c .fst)
               (same_cycle_refl n s (c .fst)))
            (c .snd (cycle_of n s (c .fst) .fst)
               (same_cycle_cycle_of n s (c .fst)))))

def IsCycleRep (n : Nat) (s : Perm n) (r : Fin n) : Type
  ≔ Id (Fin n) (cycle_of n s r .fst) r

def cycle_rep_dec (n : Nat) (s : Perm n) (r : Fin n)
  : Dec (IsCycleRep n s r)
  ≔ fin_dec n (cycle_of n s r .fst) r

def cycle_rep_cycle_of (n : Nat) (s : Perm n) (r : Fin n)
  : IsCycleRep n s (cycle_of n s r .fst)
  ≔ cycle_of_cycle n s (cycle_of n s r) .fst

def cycle_min_from_rep (n : Nat) (s : Perm n) (r : Fin n)
  (e : IsCycleRep n s r)
  : CycleMin n s r
  ≔ tr (Fin n) (CycleMin n s) (cycle_of n s r .fst) r e
      (cycle_min_least n s r)

def rep_from_cycle_min (n : Nat) (s : Perm n) (r : Fin n)
  (h : CycleMin n s r)
  : IsCycleRep n s r
  ≔ cycle_of_cycle n s (r, h) .fst

def RespectsCycles (n : Nat) (s : Perm n) (X : Type) (f : Fin n → X) : Type
  ≔ (r r' : Fin n) → SameCycle n s r r' → Id X (f r) (f r')

def cycle_universal (n : Nat) (s : Perm n) (X : Type) (sx : IsSet X)
  (f : Fin n → X) (h : RespectsCycles n s X f)
  : Contr (Factorisation (Fin n) (Cycle n s) X (cycle_of n s) f)
  ≔ section_universal (Fin n) (Cycle n s) X sx (cycle_of n s) (c ↦ c .fst)
      (cycle_of_cycle n s) f
      (r ↦ h r (cycle_of n s r .fst) (same_cycle_cycle_of n s r))
