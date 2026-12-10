{` Necklace splitting: recipients, allocations and fairness.

Bead strings. A string of N beads in k colours is a colouring
c : Fin N → Fin k (BeadString), and colour j has a_j beads
(colour_count). Colours are compared by fin_eqb, an equality test on
Fin k computed by recursion, which is true exactly when its arguments
are identified (fin_id_from_eqb).

Recipients. A recipient structure on a type T is a swap T → T and an
equality test T → T → Bool (Recipients). It names no recipient and does
not list the elements of T, since either would break the symmetry
between the recipients. Bool, with negation and its equality test, is
the instance (bool_recipients). The notions below, shares, fairness,
cuts and fair splits, and the alternating allocation, are written for an
arbitrary recipient structure; the proofs are at Bool, where they are
ordinary combinatorics.

Allocations. An allocation gives each bead a recipient, x : Fin N → T
(Allocation). Recipient t gets share(j, t) beads of colour j (share),
counted with the two equality tests, and the allocation is fair when
every recipient gets ⌊a_j/2⌋ or ⌈a_j/2⌉ beads of each colour j (Fair).
Fair states this with no division: 2·share(j, t) ≤ a_j + 1 and
a_j ≤ 2·share(j, t) + 1 (Balanced). With ⌊a/2⌋ and ⌈a/2⌉ computed by
recursion (half, half_up), the two forms say the same
(halves_from_balanced, balanced_from_halves). A cut is a pair of
adjacent beads with different recipients (cuts, and cuts_after for a
string with a bead in front). A string of N beads has N − 1 pairs of
adjacent beads, so at most N − 1 cuts (cuts_le).

The question is, for given colour counts, how few cuts a fair
allocation needs. A fair allocation with at most k cuts is packaged as
FairSplit. Two cases are immediate.

No beads. For N = 0 the empty allocation is fair, with no cuts, for
every recipient structure (fair_split_empty).

Many cuts. Give the beads of each colour alternately to a recipient and
its swap (alternate). This needs a recipient to start from, for each
colour: a state st : Fin k → T, which the bead of colour j reads and
then swaps at j (flip_at). At Bool, the recipient st j has received as
many beads of colour j as its swap, or one more (alternate_level), so
the colour count is the sum of the two shares (colour_count_shares) and
both shares are balanced (balanced_from_level, alternate_fair). With at
most N − 1 cuts, this is a fair allocation with at most k cuts whenever
k ≥ N − 1 (fair_split_from_le).

Examples. A fair split of the string 0 0 1 1 1 0 with one cut
(example_split, example_shares), some halves (halves_examples), and the
alternating allocation of 0 1 0 2, which is true true false true, with
two cuts (alternate_example). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"

{` Recipient structures. `}
def Recipients (T : Type) : Type ≔ sig (
  swap : T → T,
  same : T → T → Bool )

def bool_recipients : Recipients Bool ≔ (bnot, beq)

{` Counting, and the equality test on colours. `}
def tally (b : Bool) (r : Nat) : Nat ≔ match b [
| true. ↦ suc. r
| false. ↦ r]

def fin_eqb (k : Nat) (i j : Fin k) : Bool ≔ match k [
| zero. ↦ match i [ ]
| suc. k ↦ match i, j [
  | none., none. ↦ true.
  | none., some. _ ↦ false.
  | some. _, none. ↦ false.
  | some. i, some. j ↦ fin_eqb k i j]]

def fin_id_from_eqb (k : Nat) (i j : Fin k) (h : IsTrue (fin_eqb k i j))
  : Id (Fin k) i j
  ≔ match k [
| zero. ↦ match i [ ]
| suc. k ↦ match i, j [
  | none., none. ↦ none.
  | none., some. _ ↦ match h [ ]
  | some. _, none. ↦ match h [ ]
  | some. i, some. j ↦ some. (fin_id_from_eqb k i j h)]]

{` Bead strings, allocations, fairness and cuts. `}
def BeadString (N k : Nat) : Type ≔ Fin N → Fin k

def Allocation (N : Nat) (T : Type) : Type ≔ Fin N → T

def colour_count (N k : Nat) (c : BeadString N k) (j : Fin k) : Nat
  ≔ match N [
| zero. ↦ zero.
| suc. N ↦
    tally (fin_eqb k (c none.) j) (colour_count N k (i ↦ c (some. i)) j)]

def share (T : Type) (R : Recipients T) (N k : Nat) (c : BeadString N k)
  (x : Allocation N T) (j : Fin k) (t : T)
  : Nat
  ≔ match N [
| zero. ↦ zero.
| suc. N ↦
    tally (band (fin_eqb k (c none.) j) (R .same (x none.) t))
      (share T R N k (i ↦ c (some. i)) (i ↦ x (some. i)) j t)]

def Balanced (m a : Nat) : Type
  ≔ Prod (Le (nat_add m m) (suc. a)) (Le a (suc. (nat_add m m)))

def Fair (T : Type) (R : Recipients T) (N k : Nat) (c : BeadString N k)
  (x : Allocation N T)
  : Type
  ≔ (j : Fin k) (t : T)
    → Balanced (share T R N k c x j t) (colour_count N k c j)

{` Halves. ⌊a/2⌋ and ⌈a/2⌉, computed together by recursion, and the
doubling form of fairness against them. `}
def half (a : Nat) : Nat ≔ match a [ zero. ↦ zero. | suc. a ↦ half_up a ]

and half_up (a : Nat) : Nat ≔ match a [
| zero. ↦ zero.
| suc. a ↦ suc. (half a)]

def half_bounds (a : Nat)
  : Prod
      (Prod (Le (nat_add (half a) (half a)) a)
         (Le a (suc. (nat_add (half a) (half a)))))
      (Prod (Le a (nat_add (half_up a) (half_up a)))
         (Le (nat_add (half_up a) (half_up a)) (suc. a)))
  ≔ match a [
| zero. ↦ (((), ()), ((), ()))
| suc. a ↦
    let ih ≔ half_bounds a in
    let e
      : Id Nat (suc. (nat_add (half a) (half a)))
          (nat_add (suc. (half a)) (half a))
      ≔ inv Nat (nat_add (suc. (half a)) (half a))
          (suc. (nat_add (half a) (half a)))
          (nat_add_suc_left (half a) (half a)) in
    ((ih .snd .snd, ih .snd .fst),
     (tr Nat (y ↦ Le a y) (suc. (nat_add (half a) (half a)))
        (nat_add (suc. (half a)) (half a)) e (ih .fst .snd),
      tr Nat (y ↦ Le y (suc. a)) (suc. (nat_add (half a) (half a)))
        (nat_add (suc. (half a)) (half a)) e (ih .fst .fst)))]

def balanced_half (a : Nat) : Balanced (half a) a ≔ (
  le_trans (nat_add (half a) (half a)) a (suc. a) (half_bounds a .fst .fst)
    (le_suc a),
  half_bounds a .fst .snd)

def balanced_half_up (a : Nat) : Balanced (half_up a) a ≔ (
  half_bounds a .snd .snd,
  le_trans a (nat_add (half_up a) (half_up a))
    (suc. (nat_add (half_up a) (half_up a))) (half_bounds a .snd .fst)
    (le_suc (nat_add (half_up a) (half_up a))))

def balanced_from_halves (m a : Nat)
  (h : Sum (Id Nat m (half a)) (Id Nat m (half_up a)))
  : Balanced m a
  ≔ match h [
| inl. e ↦
    tr Nat (y ↦ Balanced y a) (half a) m (inv Nat m (half a) e)
      (balanced_half a)
| inr. e ↦
    tr Nat (y ↦ Balanced y a) (half_up a) m (inv Nat m (half_up a) e)
      (balanced_half_up a)]

def half_from_bounds (m a : Nat) (l : Le (nat_add m m) a)
  (u : Le a (suc. (nat_add m m)))
  : Id Nat m (half a)
  ≔ match m [
| zero. ↦ match a [
  | zero. ↦ zero.
  | suc. a ↦ match a [ zero. ↦ zero. | suc. _ ↦ match u [ ] ]]
| suc. m ↦ match a [
  | zero. ↦ match l [ ]
  | suc. a ↦ match a [
    | zero. ↦
      match
        tr Nat (y ↦ Le y zero.) (nat_add (suc. m) m) (suc. (nat_add m m))
          (nat_add_suc_left m m) l [ ]
    | suc. a ↦
        suc.
          (half_from_bounds m a
             (tr Nat (y ↦ Le y (suc. a)) (nat_add (suc. m) m)
                (suc. (nat_add m m)) (nat_add_suc_left m m) l)
             (tr Nat (y ↦ Le a y) (nat_add (suc. m) m) (suc. (nat_add m m))
                (nat_add_suc_left m m) u))]]]

def half_up_from_bounds (m a : Nat) (l : Le a (nat_add m m))
  (u : Le (nat_add m m) (suc. a))
  : Id Nat m (half_up a)
  ≔ match m [
| zero. ↦ match a [ zero. ↦ zero. | suc. _ ↦ match l [ ] ]
| suc. m ↦ match a [
  | zero. ↦
    match
      tr Nat (y ↦ Le y zero.) (nat_add (suc. m) m) (suc. (nat_add m m))
        (nat_add_suc_left m m) u [ ]
  | suc. a ↦
      suc.
        (half_from_bounds m a
           (tr Nat (y ↦ Le y (suc. a)) (nat_add (suc. m) m)
              (suc. (nat_add m m)) (nat_add_suc_left m m) u)
           (tr Nat (y ↦ Le a y) (nat_add (suc. m) m) (suc. (nat_add m m))
              (nat_add_suc_left m m) l))]]

def halves_from_balanced (m a : Nat) (h : Balanced m a)
  : Sum (Id Nat m (half a)) (Id Nat m (half_up a))
  ≔ match le_dec (nat_add m m) a [
| inl. l ↦ inl. (half_from_bounds m a l (h .snd))
| inr. n ↦
    inr.
      (half_up_from_bounds m a
         (le_trans a (suc. a) (nat_add m m) (le_suc a)
            (lt_from_not_le (nat_add m m) a n)) (h .fst))]

def cuts_after (T : Type) (R : Recipients T) (n : Nat) (u : T)
  (x : Fin n → T)
  : Nat
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦
    tally (bnot (R .same u (x none.)))
      (cuts_after T R n (x none.) (i ↦ x (some. i)))]

def cuts (T : Type) (R : Recipients T) (N : Nat) (x : Allocation N T) : Nat
  ≔ match N [
| zero. ↦ zero.
| suc. n ↦ cuts_after T R n (x none.) (i ↦ x (some. i))]

def tally_le (b : Bool) (r n : Nat) (h : Le r n) : Le (tally b r) (suc. n)
  ≔ match b [ true. ↦ h | false. ↦ le_trans r n (suc. n) h (le_suc n) ]

def cuts_after_le (T : Type) (R : Recipients T) (n : Nat) (u : T)
  (x : Fin n → T)
  : Le (cuts_after T R n u x) n
  ≔ match n [
| zero. ↦ ()
| suc. n ↦
    tally_le (bnot (R .same u (x none.)))
      (cuts_after T R n (x none.) (i ↦ x (some. i))) n
      (cuts_after_le T R n (x none.) (i ↦ x (some. i)))]

def cuts_le (T : Type) (R : Recipients T) (N : Nat) (x : Allocation N T)
  : Le (cuts T R N x) (nat_pred N)
  ≔ match N [
| zero. ↦ ()
| suc. n ↦ cuts_after_le T R n (x none.) (i ↦ x (some. i))]

{` A fair allocation with at most b cuts. `}
def FairSplit (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (b : Nat)
  : Type
  ≔ sig (
  alloc : Allocation N T,
  fair : Fair T R N k c alloc,
  few_cuts : Le (cuts T R N alloc) b )

{` No beads. `}
def empty_allocation (T : Type) : Allocation zero. T ≔ i ↦ match i [ ]

def fair_split_empty (T : Type) (R : Recipients T) (k : Nat)
  (c : BeadString zero. k) (b : Nat)
  : FairSplit T R zero. k c b
  ≔ (empty_allocation T, j t ↦ ((), ()), ())

{` Many cuts: the beads of each colour alternately. `}
def flip_at (T : Type) (R : Recipients T) (k : Nat) (j0 : Fin k)
  (st : Fin k → T)
  : Fin k → T
  ≔ j ↦ bool_case T (fin_eqb k j0 j) (R .swap (st j)) (st j)

def alternate (T : Type) (R : Recipients T) (N k : Nat) (st : Fin k → T)
  (c : BeadString N k)
  : Allocation N T
  ≔ match N [
| zero. ↦ i ↦ match i [ ]
| suc. N ↦ i ↦ match i [
  | none. ↦ st (c none.)
  | some. i ↦
      alternate T R N k (flip_at T R k (c none.) st) (i ↦ c (some. i)) i]]

{` p is q or q + 1. `}
def Level (p q : Nat) : Type ≔ Sum (Id Nat p q) (Id Nat p (suc. q))

def alternate_step (e v x0 : Bool) (hx : IsTrue e → Id Bool x0 v)
  (S : Bool → Nat)
  (ih : Level (S (bool_case Bool e (bnot v) v))
          (S (bnot (bool_case Bool e (bnot v) v))))
  : Level (tally (band e (beq x0 v)) (S v))
      (tally (band e (beq x0 (bnot v))) (S (bnot v)))
  ≔ match e [
| false. ↦ ih
| true. ↦ match v, x0 [
  | true., true. ↦ match ih [
    | inl. p ↦ inr. (suc. (inv Nat (S false.) (S true.) p))
    | inr. p ↦ inl. (inv Nat (S false.) (suc. (S true.)) p)]
  | false., false. ↦ match ih [
    | inl. p ↦ inr. (suc. (inv Nat (S true.) (S false.) p))
    | inr. p ↦ inl. (inv Nat (S true.) (suc. (S false.)) p)]
  | true., false. ↦ match no_false_eq_true (hx ()) [ ]
  | false., true. ↦ match no_true_eq_false (hx ()) [ ]]]

def alternate_level (N k : Nat) (st : Fin k → Bool) (c : BeadString N k)
  (j : Fin k)
  : Level
      (share Bool bool_recipients N k c
         (alternate Bool bool_recipients N k st c) j (st j))
      (share Bool bool_recipients N k c
         (alternate Bool bool_recipients N k st c) j (bnot (st j)))
  ≔ match N [
| zero. ↦ inl. zero.
| suc. N ↦
    alternate_step (fin_eqb k (c none.) j) (st j) (st (c none.))
      (h ↦ ap st (fin_id_from_eqb k (c none.) j h))
      (u ↦
       share Bool bool_recipients N k (i ↦ c (some. i))
         (alternate Bool bool_recipients N k
            (flip_at Bool bool_recipients k (c none.) st) (i ↦ c (some. i)))
         j u)
      (alternate_level N k (flip_at Bool bool_recipients k (c none.) st)
         (i ↦ c (some. i)) j)]

def colour_count_step (e x0 u : Bool) (A B C : Nat)
  (ih : Id Nat C (nat_add A B))
  : Id Nat (tally e C)
      (nat_add (tally (band e (beq x0 u)) A)
         (tally (band e (beq x0 (bnot u))) B))
  ≔ match e [
| false. ↦ ih
| true. ↦ match x0, u [
  | true., true. ↦
      cat Nat (suc. C) (suc. (nat_add A B)) (nat_add (suc. A) B) (suc. ih)
        (inv Nat (nat_add (suc. A) B) (suc. (nat_add A B))
           (nat_add_suc_left A B))
  | false., false. ↦
      cat Nat (suc. C) (suc. (nat_add A B)) (nat_add (suc. A) B) (suc. ih)
        (inv Nat (nat_add (suc. A) B) (suc. (nat_add A B))
           (nat_add_suc_left A B))
  | true., false. ↦ suc. ih
  | false., true. ↦ suc. ih]]

def colour_count_shares (N k : Nat) (c : BeadString N k)
  (x : Allocation N Bool) (j : Fin k) (u : Bool)
  : Id Nat (colour_count N k c j)
      (nat_add (share Bool bool_recipients N k c x j u)
         (share Bool bool_recipients N k c x j (bnot u)))
  ≔ match N [
| zero. ↦ zero.
| suc. N ↦
    colour_count_step (fin_eqb k (c none.) j) (x none.) u
      (share Bool bool_recipients N k (i ↦ c (some. i)) (i ↦ x (some. i)) j
         u)
      (share Bool bool_recipients N k (i ↦ c (some. i)) (i ↦ x (some. i)) j
         (bnot u)) (colour_count N k (i ↦ c (some. i)) j)
      (colour_count_shares N k (i ↦ c (some. i)) (i ↦ x (some. i)) j u)]

def balanced_from_level (p q : Nat) (h : Level p q)
  : Prod (Balanced p (nat_add p q)) (Balanced q (nat_add q p))
  ≔ match h [
| inl. e ↦
    tr Nat (r ↦ Prod (Balanced r (nat_add r q)) (Balanced q (nat_add q r)))
      q p (inv Nat p q e)
      ((le_suc (nat_add q q), le_suc (nat_add q q)),
       (le_suc (nat_add q q), le_suc (nat_add q q)))
| inr. e ↦
    tr Nat (r ↦ Prod (Balanced r (nat_add r q)) (Balanced q (nat_add q r)))
      (suc. q) p (inv Nat p (suc. q) e)
      ((le_refl (nat_add (suc. q) q),
        le_trans (nat_add (suc. q) q) (suc. (nat_add (suc. q) q))
          (suc. (suc. (nat_add (suc. q) q))) (le_suc (nat_add (suc. q) q))
          (le_suc (suc. (nat_add (suc. q) q)))),
       (le_trans (nat_add q q) (suc. (nat_add q q))
          (suc. (suc. (nat_add q q))) (le_suc (nat_add q q))
          (le_suc (suc. (nat_add q q))),
        le_refl (nat_add q q)))]

def balanced_at (v t : Bool) (S : Bool → Nat)
  (h : Level (S v) (S (bnot v)))
  : Balanced (S t) (nat_add (S t) (S (bnot t)))
  ≔ match v, t [
| true., true. ↦ balanced_from_level (S true.) (S false.) h .fst
| true., false. ↦ balanced_from_level (S true.) (S false.) h .snd
| false., false. ↦ balanced_from_level (S false.) (S true.) h .fst
| false., true. ↦ balanced_from_level (S false.) (S true.) h .snd]

def alternate_fair (N k : Nat) (st : Fin k → Bool) (c : BeadString N k)
  : Fair Bool bool_recipients N k c
      (alternate Bool bool_recipients N k st c)
  ≔ j t ↦
    tr Nat
      (a ↦
       Balanced
         (share Bool bool_recipients N k c
            (alternate Bool bool_recipients N k st c) j t) a)
      (nat_add
         (share Bool bool_recipients N k c
            (alternate Bool bool_recipients N k st c) j t)
         (share Bool bool_recipients N k c
            (alternate Bool bool_recipients N k st c) j (bnot t)))
      (colour_count N k c j)
      (inv Nat (colour_count N k c j)
         (nat_add
            (share Bool bool_recipients N k c
               (alternate Bool bool_recipients N k st c) j t)
            (share Bool bool_recipients N k c
               (alternate Bool bool_recipients N k st c) j (bnot t)))
         (colour_count_shares N k c
            (alternate Bool bool_recipients N k st c) j t))
      (balanced_at (st j) t
         (u ↦
          share Bool bool_recipients N k c
            (alternate Bool bool_recipients N k st c) j u)
         (alternate_level N k st c j))

def fair_split_from_le (N k : Nat) (c : BeadString N k)
  (h : Le (nat_pred N) k)
  : FairSplit Bool bool_recipients N k c k
  ≔ (
  alternate Bool bool_recipients N k (_ ↦ true.) c,
  alternate_fair N k (_ ↦ true.) c,
  le_trans
    (cuts Bool bool_recipients N
       (alternate Bool bool_recipients N k (_ ↦ true.) c)) (nat_pred N) k
    (cuts_le Bool bool_recipients N
       (alternate Bool bool_recipients N k (_ ↦ true.) c)) h)

{` Examples. `}
def vec (A : Type) (l : List A) : Fin (length A l) → A ≔ match l [
| nil. ↦ i ↦ match i [ ]
| cons. a l ↦ i ↦ match i [ none. ↦ a | some. i ↦ vec A l i ]]

def to_list (A : Type) (n : Nat) (f : Fin n → A) : List A ≔ match n [
| zero. ↦ nil.
| suc. n ↦ cons. (f none.) (to_list A n (i ↦ f (some. i)))]

def colour (k n : Nat) : Fin (suc. k) ≔ match n [
| zero. ↦ none.
| suc. n ↦ match k [ zero. ↦ none. | suc. k ↦ some. (colour k n) ]]

def beads (k : Nat) (l : List Nat) : BeadString (length Nat l) (suc. k)
  ≔ i ↦ colour k (vec Nat l i)

def example_string : BeadString 6 2
  ≔ beads 1
      (cons. 0 (cons. 0 (cons. 1 (cons. 1 (cons. 1 (cons. 0 nil.))))))

def example_allocation : Allocation 6 Bool
  ≔ vec Bool
      (cons. true.
         (cons. true.
            (cons. true. (cons. false. (cons. false. (cons. false. nil.))))))

def example_fair
  : Fair Bool bool_recipients 6 2 example_string example_allocation
  ≔ j t ↦ match j, t [
| none., true. ↦ ((), ())
| none., false. ↦ ((), ())
| some. none., true. ↦ ((), ())
| some. none., false. ↦ ((), ())
| some. (some. j), _ ↦ match j [ ]]

def example_split : FairSplit Bool bool_recipients 6 2 example_string 2 ≔ (
  example_allocation,
  example_fair,
  ())

def example_shares
  : Prod (Id Nat (colour_count 6 2 example_string none.) 3)
      (Prod
         (Id Nat
            (share Bool bool_recipients 6 2 example_string
               example_allocation none. true.) 2)
         (Id Nat (cuts Bool bool_recipients 6 example_allocation) 1))
  ≔ (refl _, (refl _, refl _))

def halves_examples
  : Prod (Id Nat (half 7) 3)
      (Prod (Id Nat (half_up 7) 4) (Id Nat (half_up 8) 4))
  ≔ (refl _, (refl _, refl _))

def alternate_example
  : Prod
      (Id (List Bool)
         (to_list Bool 4
            (fair_split_from_le 4 3
               (beads 2 (cons. 0 (cons. 1 (cons. 0 (cons. 2 nil.))))) ()
               .alloc))
         (cons. true. (cons. true. (cons. false. (cons. true. nil.)))))
      (Id Nat
         (cuts Bool bool_recipients 4
            (fair_split_from_le 4 3
               (beads 2 (cons. 0 (cons. 1 (cons. 0 (cons. 2 nil.))))) ()
               .alloc)) 2)
  ≔ (refl _, refl _)
