{` Necklace splitting: the colour labels and Pálvölgyi's labelling.

Pálvölgyi's proof of his Theorem 2.2 labels a partial allocation x of a
string in k colours with a sign and a number from 1 to N − 1. Here the
sign is a recipient, and the labels are written for an arbitrary
recipient structure, so that equivariance.ny gets their equivariance
from the swap of the booleans as an identification.

Shares. The share of a recipient t in colour j counts the beads of
colour j that x gives to t (partial_share). A recipient holds more than
half of colour j when twice its share exceeds the number a_j of beads
of colour j (more_than_half).

The colour label. For the first colour j of which some recipient holds
more than half the beads, the label is j together with that recipient
(colour_label). The recipient is found at the first bead of colour j
whose recipient holds more than half (excess_holder).

Pálvölgyi's labelling. A partial allocation with a colour label (j, t)
gets the value j + 1 with t. Otherwise, one with M(x) ≥ k + 1 gets M(x)
with σ(x), and the others get no label (palvolgyi_label). The values
from colours, 1 to k, and from cuts, k + 1 to N − 1, do not overlap.
Pálvölgyi checks M first; both orders leave the same partial
allocations unlabelled.

Examples. On the string 0 0 1 1, with k = 2: giving both beads of
colour 0 to true gives the colour label 1 with true; giving bead 0 alone
to true gives the cut label 3 with true; giving beads 0 and 3 to true
gives no label, since nobody holds more than half of a colour and
M = 2 (label_examples). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "allocations"
import "max_cuts"

{` Shares in a partial allocation. `}
def holds (T : Type) (R : Recipients T) (o : Option T) (t : T) : Bool
  ≔ match o [ none. ↦ false. | some. u ↦ R .same u t ]

def partial_share (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (x : PartialAllocation N T) (j : Fin k) (t : T)
  : Nat
  ≔ match N [
| zero. ↦ zero.
| suc. N ↦
    tally (band (fin_eqb k (c none.) j) (holds T R (x none.) t))
      (partial_share T R N k (i ↦ c (some. i)) (i ↦ x (some. i)) j t)]

{` More than half: 2·s > a. `}
def more_than_half (s a : Nat) : Bool
  ≔ decide (Le (suc. a) (nat_add s s)) (Not (Le (suc. a) (nat_add s s)))
      (le_dec (suc. a) (nat_add s s))

{` The first value of a finite family of options. `}
def first_some (A : Type) (n : Nat) (f : Fin n → Option A) : Option A
  ≔ match n [
| zero. ↦ none.
| suc. n ↦ first_some_step A n (f none.) (i ↦ f (some. i))]

and first_some_step (A : Type) (n : Nat) (o : Option A)
  (fs : Fin n → Option A)
  : Option A
  ≔ match o [ none. ↦ first_some A n fs | some. a ↦ some. a ]

def keep (A : Type) (b : Bool) (a : A) : Option A ≔ match b [
| true. ↦ some. a
| false. ↦ none.]

{` The colour label: the first colour j of which one recipient holds more
than half the beads, with that recipient. It is found at the first bead
of colour j whose recipient holds more than half. `}
def excess_at_step (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (x : PartialAllocation N T) (j : Fin k) (b : Bool)
  (o : Option T)
  : Option T
  ≔ match o [
| none. ↦ none.
| some. u ↦
    keep T
      (band b
         (more_than_half (partial_share T R N k c x j u)
            (colour_count N k c j))) u]

def excess_holder (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (x : PartialAllocation N T) (j : Fin k)
  : Option T
  ≔ first_some T N
      (i ↦ excess_at_step T R N k c x j (fin_eqb k (c i) j) (x i))

def colour_label (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (x : PartialAllocation N T)
  : Option (Prod (Fin k) T)
  ≔ first_some (Prod (Fin k) T) k
      (j ↦
       option_map T (Prod (Fin k) T) (t ↦ (j, t))
         (excess_holder T R N k c x j))

{` Pálvölgyi's labelling, with values j + 1 for the colours j and M for
the cuts: the colour label when there is one, and otherwise M with σ when
M ≥ k + 1. `}
def cut_label_step (T : Type) (b : Bool) (m : Nat) (s : Option T)
  : Option (Prod Nat T)
  ≔ match b [
| false. ↦ none.
| true. ↦ option_map T (Prod Nat T) (t ↦ (m, t)) s]

def cut_label (T : Type) (R : Recipients T) (N k : Nat)
  (x : PartialAllocation N T)
  : Option (Prod Nat T)
  ≔ cut_label_step T
      (decide (Le (suc. k) (max_cuts T R N x))
         (Not (Le (suc. k) (max_cuts T R N x)))
         (le_dec (suc. k) (max_cuts T R N x))) (max_cuts T R N x)
      (first_sign T R N x)

def palvolgyi_label_step (T : Type) (R : Recipients T) (N k : Nat)
  (x : PartialAllocation N T) (l : Option (Prod (Fin k) T))
  : Option (Prod Nat T)
  ≔ match l [
| some. l ↦ some. (suc. (fin_val k (l .fst)), l .snd)
| none. ↦ cut_label T R N k x]

def palvolgyi_label (T : Type) (R : Recipients T) (N k : Nat)
  (c : BeadString N k) (x : PartialAllocation N T)
  : Option (Prod Nat T)
  ≔ palvolgyi_label_step T R N k x (colour_label T R N k c x)

{` Examples on the string 0 0 1 1, with k = 2. `}
def two_pairs : BeadString 4 2
  ≔ beads 1 (cons. 0 (cons. 0 (cons. 1 (cons. 1 nil.))))

def pair_given : PartialAllocation 4 Bool
  ≔ vec (Option Bool)
      (cons. (some. true.)
         (cons. (some. true.) (cons. none. (cons. none. nil.))))

def first_given : PartialAllocation 4 Bool
  ≔ vec (Option Bool)
      (cons. (some. true.) (cons. none. (cons. none. (cons. none. nil.))))

def ends_given : PartialAllocation 4 Bool
  ≔ vec (Option Bool)
      (cons. (some. true.)
         (cons. none. (cons. none. (cons. (some. true.) nil.))))

def label_examples
  : Prod
      (Id (Option (Prod Nat Bool))
         (palvolgyi_label Bool bool_recipients 4 2 two_pairs pair_given)
         (some. (1, true.)))
      (Prod
         (Id (Option (Prod Nat Bool))
            (palvolgyi_label Bool bool_recipients 4 2 two_pairs first_given)
            (some. (3, true.)))
         (Id (Option (Prod Nat Bool))
            (palvolgyi_label Bool bool_recipients 4 2 two_pairs ends_given)
            none.))
  ≔ (refl _, (refl _, refl _))
