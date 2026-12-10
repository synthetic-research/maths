{` Necklace splitting: the cut bound is optimal.

The block string. Put the two beads of each colour together,
0 0 1 1 … (k − 1) (k − 1): a string of 2k beads in k colours (block).
Each colour has two beads, so a fair allocation gives one to each
recipient, and the two beads of a colour are adjacent, so a fair
allocation cuts between them. At Bool every fair allocation of the
block string has at least k cuts (block_needs_k_cuts), so it has no
fair split with fewer than k cuts (no_fair_split_below). And k cuts are
enough for it: the allocation t ¬t ¬t t t ¬t … is fair
(block_split_fair) with exactly k cuts (block_split_cuts,
block_fair_split).

The proof reads the first pair. Its beads have colour 0, and the other
beads have the colours of the block string with one colour fewer,
shifted by one, so at colour 0 they count for nothing
(share_shift_none, colour_count_shift_none) and at the other colours
they count as in the shorter string (share_shift_some,
colour_count_shift_some). Fairness at colour 0 then gives the two beads
of the pair different recipients (first_pair_cut), and fairness at the
other colours passes to the rest of the string (fair_rest), which has
at least k − 1 cuts by induction. A bead in front of a string can only
add a cut (cuts_le_cuts_after).

Examples. The block string and the allocation with k cuts, for k = 3,
and the alternating allocation of Part I, which is fair with 5 cuts
(block_examples). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/int"
import "allocations"

{` The block string. `}
def block (k : Nat) : BeadString (double k) k ≔ match k [
| zero. ↦ i ↦ match i [ ]
| suc. k ↦ i ↦ match i [
  | none. ↦ none.
  | some. i ↦ match i [ none. ↦ none. | some. i ↦ some. (block k i) ]]]

{` Shifting the colours by one. `}
def share_shift_none (d k : Nat) (c : BeadString d k)
  (x : Allocation d Bool) (t : Bool)
  : Id Nat
      (share Bool bool_recipients d (suc. k) (i ↦ some. (c i)) x none. t)
      zero.
  ≔ match d [
| zero. ↦ zero.
| suc. d ↦ share_shift_none d k (i ↦ c (some. i)) (i ↦ x (some. i)) t]

def colour_count_shift_none (d k : Nat) (c : BeadString d k)
  : Id Nat (colour_count d (suc. k) (i ↦ some. (c i)) none.) zero.
  ≔ match d [
| zero. ↦ zero.
| suc. d ↦ colour_count_shift_none d k (i ↦ c (some. i))]

def share_shift_some (d k : Nat) (c : BeadString d k)
  (x : Allocation d Bool) (j : Fin k) (t : Bool)
  : Id Nat
      (share Bool bool_recipients d (suc. k) (i ↦ some. (c i)) x (some. j)
         t) (share Bool bool_recipients d k c x j t)
  ≔ match d [
| zero. ↦ zero.
| suc. d ↦
    ap (r ↦ tally (band (fin_eqb k (c none.) j) (beq (x none.) t)) r)
      (share_shift_some d k (i ↦ c (some. i)) (i ↦ x (some. i)) j t)]

def colour_count_shift_some (d k : Nat) (c : BeadString d k) (j : Fin k)
  : Id Nat (colour_count d (suc. k) (i ↦ some. (c i)) (some. j))
      (colour_count d k c j)
  ≔ match d [
| zero. ↦ zero.
| suc. d ↦
    ap (r ↦ tally (fin_eqb k (c none.) j) r)
      (colour_count_shift_some d k (i ↦ c (some. i)) j)]

def balanced_tr (m m' a a' : Nat) (p : Id Nat m m') (q : Id Nat a a')
  (h : Balanced m a)
  : Balanced m' a'
  ≔ tr Nat (y ↦ Balanced m' y) a a' q (tr Nat (y ↦ Balanced y a) m m' p h)

{` Every fair allocation has at least k cuts. `}
def first_pair_cut (k D : Nat) (x0 x1 : Bool) (S C : Nat)
  (hS : Id Nat S zero.) (hC : Id Nat C zero.)
  (h : Balanced (tally (beq x0 x0) (tally (beq x1 x0) S)) (suc. (suc. C)))
  (ih : Le k D)
  : Le (suc. k) (tally (bnot (beq x0 x1)) D)
  ≔ match x0, x1 [
| true., false. ↦ ih
| false., true. ↦ ih
| true., true. ↦
  match
    balanced_tr (suc. (suc. S)) 2 (suc. (suc. C)) 2 (suc. (suc. hS))
      (suc. (suc. hC)) h .fst [ ]
| false., false. ↦
  match
    balanced_tr (suc. (suc. S)) 2 (suc. (suc. C)) 2 (suc. (suc. hS))
      (suc. (suc. hC)) h .fst [ ]]

def fair_rest (k : Nat) (x : Allocation (double (suc. k)) Bool)
  (h : Fair Bool bool_recipients (double (suc. k)) (suc. k)
         (block (suc. k)) x)
  : Fair Bool bool_recipients (double k) k (block k)
      (i ↦ x (some. (some. i)))
  ≔ j t ↦
    balanced_tr
      (share Bool bool_recipients (double k) (suc. k)
         (i ↦ some. (block k i)) (i ↦ x (some. (some. i))) (some. j) t)
      (share Bool bool_recipients (double k) k (block k)
         (i ↦ x (some. (some. i))) j t)
      (colour_count (double k) (suc. k) (i ↦ some. (block k i)) (some. j))
      (colour_count (double k) k (block k) j)
      (share_shift_some (double k) k (block k) (i ↦ x (some. (some. i))) j
         t) (colour_count_shift_some (double k) k (block k) j)
      (h (some. j) t)

def le_tally_self (b : Bool) (r : Nat) : Le r (tally b r) ≔ match b [
| true. ↦ le_suc r
| false. ↦ le_refl r]

def cuts_le_cuts_after (T : Type) (R : Recipients T) (n : Nat) (u : T)
  (z : Fin n → T)
  : Le (cuts T R n z) (cuts_after T R n u z)
  ≔ match n [
| zero. ↦ ()
| suc. n ↦
    le_tally_self (bnot (R .same u (z none.)))
      (cuts_after T R n (z none.) (i ↦ z (some. i)))]

def block_needs_k_cuts (k : Nat) (x : Allocation (double k) Bool)
  (h : Fair Bool bool_recipients (double k) k (block k) x)
  : Le k (cuts Bool bool_recipients (double k) x)
  ≔ match k [
| zero. ↦ ()
| suc. k ↦
    first_pair_cut k
      (cuts_after Bool bool_recipients (double k) (x (some. none.))
         (i ↦ x (some. (some. i)))) (x none.) (x (some. none.))
      (share Bool bool_recipients (double k) (suc. k)
         (i ↦ some. (block k i)) (i ↦ x (some. (some. i))) none. (x none.))
      (colour_count (double k) (suc. k) (i ↦ some. (block k i)) none.)
      (share_shift_none (double k) k (block k) (i ↦ x (some. (some. i)))
         (x none.)) (colour_count_shift_none (double k) k (block k))
      (h none. (x none.))
      (le_trans k
         (cuts Bool bool_recipients (double k) (i ↦ x (some. (some. i))))
         (cuts_after Bool bool_recipients (double k) (x (some. none.))
            (i ↦ x (some. (some. i))))
         (block_needs_k_cuts k (i ↦ x (some. (some. i))) (fair_rest k x h))
         (cuts_le_cuts_after Bool bool_recipients (double k)
            (x (some. none.)) (i ↦ x (some. (some. i)))))]

def no_fair_split_below (k b : Nat) (lt : Le (suc. b) k)
  (s : FairSplit Bool bool_recipients (double k) k (block k) b)
  : Empty
  ≔ no_suc_le_self b
      (le_trans (suc. b) k b lt
         (le_trans k (cuts Bool bool_recipients (double k) (s .alloc)) b
            (block_needs_k_cuts k (s .alloc) (s .fair)) (s .few_cuts)))

{` k cuts are enough for the block string. `}
def block_split (k : Nat) (a : Bool) : Allocation (double k) Bool
  ≔ match k [
| zero. ↦ i ↦ match i [ ]
| suc. k ↦ i ↦ match i [
  | none. ↦ a
  | some. i ↦ match i [
    | none. ↦ bnot a
    | some. i ↦ block_split k (bnot a) i]]]

def one_of_two (S C : Nat) (hS : Id Nat S zero.) (hC : Id Nat C zero.)
  : Balanced (suc. S) (suc. (suc. C))
  ≔ balanced_tr 1 (suc. S) 2 (suc. (suc. C)) (suc. (inv Nat S zero. hS))
      (suc. (suc. (inv Nat C zero. hC))) ((), ())

def first_pair_fair (a t : Bool) (S C : Nat) (hS : Id Nat S zero.)
  (hC : Id Nat C zero.)
  : Balanced (tally (beq a t) (tally (beq (bnot a) t) S)) (suc. (suc. C))
  ≔ match a, t [
| true., true. ↦ one_of_two S C hS hC
| true., false. ↦ one_of_two S C hS hC
| false., true. ↦ one_of_two S C hS hC
| false., false. ↦ one_of_two S C hS hC]

def block_split_fair (k : Nat) (a : Bool)
  : Fair Bool bool_recipients (double k) k (block k) (block_split k a)
  ≔ match k [
| zero. ↦ j t ↦ match j [ ]
| suc. k ↦ j t ↦ match j [
  | none. ↦
      first_pair_fair a t
        (share Bool bool_recipients (double k) (suc. k)
           (i ↦ some. (block k i)) (block_split k (bnot a)) none. t)
        (colour_count (double k) (suc. k) (i ↦ some. (block k i)) none.)
        (share_shift_none (double k) k (block k) (block_split k (bnot a)) t)
        (colour_count_shift_none (double k) k (block k))
  | some. j ↦
      balanced_tr
        (share Bool bool_recipients (double k) k (block k)
           (block_split k (bnot a)) j t)
        (share Bool bool_recipients (double k) (suc. k)
           (i ↦ some. (block k i)) (block_split k (bnot a)) (some. j) t)
        (colour_count (double k) k (block k) j)
        (colour_count (double k) (suc. k) (i ↦ some. (block k i)) (some. j))
        (inv Nat
           (share Bool bool_recipients (double k) (suc. k)
              (i ↦ some. (block k i)) (block_split k (bnot a)) (some. j) t)
           (share Bool bool_recipients (double k) k (block k)
              (block_split k (bnot a)) j t)
           (share_shift_some (double k) k (block k)
              (block_split k (bnot a)) j t))
        (inv Nat
           (colour_count (double k) (suc. k) (i ↦ some. (block k i))
              (some. j)) (colour_count (double k) k (block k) j)
           (colour_count_shift_some (double k) k (block k) j))
        (block_split_fair k (bnot a) j t)]]

def block_split_head (k : Nat) (b : Bool)
  : Id Nat (cuts_after Bool bool_recipients (double k) b (block_split k b))
      (cuts Bool bool_recipients (double k) (block_split k b))
  ≔ match k [
| zero. ↦ zero.
| suc. k ↦ match b [ true. ↦ refl _ | false. ↦ refl _ ]]

def block_split_cuts (k : Nat) (a : Bool)
  : Id Nat (cuts Bool bool_recipients (double k) (block_split k a)) k
  ≔ match k [
| zero. ↦ zero.
| suc. k ↦ match a [
  | true. ↦
      suc.
        (cat Nat
           (cuts_after Bool bool_recipients (double k) false.
              (block_split k false.))
           (cuts Bool bool_recipients (double k) (block_split k false.)) k
           (block_split_head k false.) (block_split_cuts k false.))
  | false. ↦
      suc.
        (cat Nat
           (cuts_after Bool bool_recipients (double k) true.
              (block_split k true.))
           (cuts Bool bool_recipients (double k) (block_split k true.)) k
           (block_split_head k true.) (block_split_cuts k true.))]]

def block_fair_split (k : Nat)
  : FairSplit Bool bool_recipients (double k) k (block k) k
  ≔ (
  block_split k true.,
  block_split_fair k true.,
  le_from_id k (cuts Bool bool_recipients (double k) (block_split k true.))
    k
    (inv Nat (cuts Bool bool_recipients (double k) (block_split k true.)) k
       (block_split_cuts k true.)) (le_refl k))

{` Examples. `}
def block_examples
  : Prod
      (Id (List (Fin 3)) (to_list (Fin 3) 6 (block 3))
         (cons. none.
            (cons. none.
               (cons. (some. none.)
                  (cons. (some. none.)
                     (cons. (some. (some. none.))
                        (cons. (some. (some. none.)) nil.)))))))
      (Prod
         (Id (List Bool) (to_list Bool 6 (block_split 3 true.))
            (cons. true.
               (cons. false.
                  (cons. false.
                     (cons. true. (cons. true. (cons. false. nil.)))))))
         (Prod
            (Id Nat (cuts Bool bool_recipients 6 (block_split 3 true.)) 3)
            (Id Nat
               (cuts Bool bool_recipients 6
                  (alternate Bool bool_recipients 6 3 (_ ↦ true.) (block 3)))
               5)))
  ≔ (refl _, (refl _, (refl _, refl _)))
