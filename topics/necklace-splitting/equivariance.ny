{` Necklace splitting: equivariance through identity.

M and σ (max_cuts.ny), the second algorithm for M (pairs.ny), and the
colour labels and Pálvölgyi's labelling (labels.ny) are written for an
arbitrary type T of recipients, with a recipient structure: a swap and an
equality test. lib/swap.ny builds the swap of the booleans as an
identification bool_swap : Id Type Bool Bool, by glue. Applying refl to
such a function along bool_swap gives its symmetry at Bool:
invariant_from_swap when its output does not involve T, and
equivariant_from_swap when it does.

What each use needs. The recipient structure of Bool is related to
itself over bool_swap (recipients_over), because negation and the
equality test are (bnot_over, beq_over). Each partial allocation is
related over bool_swap to its swap, as defined in max_cuts.ny
(swap_partial_over). An identification over bool_swap in the output
then reads as a statement at Bool: in Option Bool, that the output is
negated (option_map_from_over), and in Option (Y × Bool), that the sign
of the label is negated (option_label_from_over).

Results. M is invariant under the swap (max_cuts_invariant), and σ, the
colour labels and Pálvölgyi's labelling are equivariant
(first_sign_equivariant, colour_label_equivariant,
palvolgyi_label_equivariant). So is the second algorithm for M
(max_cuts_pairs_invariant). None of these needs a lemma about the
function: each is one application of the bridge. That is guaranteed,
since refl F type-checks for every well-typed F. What is measured is the
cost, against the two other versions in controls.ny.

Computation. Transport along bool_swap computes, and so do these
identifications: on closed partial allocations, those for σ, M and
Pálvölgyi's labelling are refl (sign_closed_is_refl,
max_cuts_closed_is_refl, label_closed_is_refl). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/swap"
import "allocations"
import "max_cuts"
import "pairs"
import "labels"

{` The recipient structure of Bool, related to itself over the swap. `}
def recipients_over
  : refl Recipients bool_swap bool_recipients bool_recipients
  ≔ (bnot_over, beq_over)

{` The swap of partial allocations from Part II, over the swap, and
identifications over the swap in Option Bool, read at Bool. `}
def option_map_bnot_over (o o' : Option Bool) (e : Id (Option Bool) o o')
  : refl Option bool_swap o (option_map Bool Bool bnot o')
  ≔ match e [ none. ⤇ none. | some. q ⤇ some. (ap bnot q.2,) ]

def swap_partial_over (N : Nat) (x : PartialAllocation N Bool)
  : refl (PartialMapTo (Fin N)) bool_swap x
      (swap_partial Bool bool_recipients N x)
  ≔ i ⤇ option_map_bnot_over (x i.0) (x i.1) (refl x i.2)

def option_map_from_over (o o' : Option Bool)
  (e : refl Option bool_swap o o')
  : Id (Option Bool) (option_map Bool Bool bnot o) o'
  ≔ match e [
| none. ⤇ refl (none. : Option Bool)
| some. g ⤇
    (some. (g.2 .unglue) : Id (Option Bool) (some. (bnot g.0)) (some. g.1))]

{` M and σ. `}
def max_cuts_invariant (N : Nat) (x : PartialAllocation N Bool)
  : Id Nat (max_cuts Bool bool_recipients N x)
      (max_cuts Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ invariant_from_swap Recipients (PartialAllocation N) Nat
      bool_recipients recipients_over (T R y ↦ max_cuts T R N y) x
      (swap_partial Bool bool_recipients N x) (swap_partial_over N x)

def first_sign_equivariant (N : Nat) (x : PartialAllocation N Bool)
  : Id (Option Bool)
      (option_map Bool Bool bnot (first_sign Bool bool_recipients N x))
      (first_sign Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ option_map_from_over (first_sign Bool bool_recipients N x)
      (first_sign Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
      (equivariant_from_swap Recipients (PartialAllocation N) Option
         bool_recipients recipients_over (T R y ↦ first_sign T R N y) x
         (swap_partial Bool bool_recipients N x) (swap_partial_over N x))

{` The second algorithm for M, from pairs.ny: its symmetry needs no new
proof. `}
def max_cuts_pairs_invariant (N : Nat) (x : PartialAllocation N Bool)
  : Id Nat (max_cuts_pairs Bool bool_recipients N x)
      (max_cuts_pairs Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ invariant_from_swap Recipients (PartialAllocation N) Nat
      bool_recipients recipients_over (T R y ↦ max_cuts_pairs T R N y) x
      (swap_partial Bool bool_recipients N x) (swap_partial_over N x)

{` The colour labels and Pálvölgyi's labelling. `}
def OptionLabelled (Y T : Type) : Type ≔ Option (Labelled Y T)

def label_bnot (Y : Type) (l : Prod Y Bool) : Prod Y Bool ≔ (
  l .fst,
  bnot (l .snd))

def option_label_bnot (Y : Type) (o : Option (Prod Y Bool))
  : Option (Prod Y Bool)
  ≔ option_map (Prod Y Bool) (Prod Y Bool) (label_bnot Y) o

def option_label_from_over (Y : Type) (o o' : Option (Prod Y Bool))
  (e : refl (OptionLabelled Y) bool_swap o o')
  : Id (Option (Prod Y Bool)) (option_label_bnot Y o) o'
  ≔ match e [
| none. ⤇ refl (none. : Option (Prod Y Bool))
| some. g ⤇
    (some.
       (label_from_over Y g.0 g.1 g.2 .fst,
        label_from_over Y g.0 g.1 g.2 .snd)
     : Id (Option (Prod Y Bool)) (some. (label_bnot Y g.0)) (some. g.1))]

def colour_label_equivariant (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool)
  : Id (Option (Prod (Fin k) Bool))
      (option_label_bnot (Fin k)
         (colour_label Bool bool_recipients N k c x))
      (colour_label Bool bool_recipients N k c
         (swap_partial Bool bool_recipients N x))
  ≔ option_label_from_over (Fin k)
      (colour_label Bool bool_recipients N k c x)
      (colour_label Bool bool_recipients N k c
         (swap_partial Bool bool_recipients N x))
      (equivariant_from_swap Recipients (PartialAllocation N)
         (OptionLabelled (Fin k)) bool_recipients recipients_over
         (T R y ↦ colour_label T R N k c y) x
         (swap_partial Bool bool_recipients N x) (swap_partial_over N x))

def palvolgyi_label_equivariant (N k : Nat) (c : BeadString N k)
  (x : PartialAllocation N Bool)
  : Id (Option (Prod Nat Bool))
      (option_label_bnot Nat (palvolgyi_label Bool bool_recipients N k c x))
      (palvolgyi_label Bool bool_recipients N k c
         (swap_partial Bool bool_recipients N x))
  ≔ option_label_from_over Nat
      (palvolgyi_label Bool bool_recipients N k c x)
      (palvolgyi_label Bool bool_recipients N k c
         (swap_partial Bool bool_recipients N x))
      (equivariant_from_swap Recipients (PartialAllocation N)
         (OptionLabelled Nat) bool_recipients recipients_over
         (T R y ↦ palvolgyi_label T R N k c y) x
         (swap_partial Bool bool_recipients N x) (swap_partial_over N x))

{` Closed instances compute to refl. `}
def closed_x : PartialAllocation 3 Bool
  ≔ vec (Option Bool)
      (cons. none. (cons. (some. false.) (cons. none. nil.)))

def sign_closed_is_refl
  : Id (Id (Option Bool) (some. false.) (some. false.))
      (first_sign_equivariant 3 closed_x) (refl (some. false.))
  ≔ refl _

def max_cuts_closed_is_refl
  : Id (Id Nat 2 2) (max_cuts_invariant 3 closed_x) (refl (2 : Nat))
  ≔ refl _

def label_closed_is_refl
  : Id
      (Id (Option (Prod Nat Bool)) (some. (1, false.)) (some. (1, false.)))
      (palvolgyi_label_equivariant 4 2 two_pairs pair_given)
      (refl (some. (1, false.) : Option (Prod Nat Bool)))
  ≔ refl _
