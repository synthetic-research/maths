{` Necklace splitting: unlabelled recipients.

A foundational experiment, independent of the proof of the bound: two
recipients, with neither of them chosen.

Recipient types. A recipient type is a type T with a swap s whose laws
are propositions (TwoLaws, two_laws_is_prop): T is a set, s has no fixed
point, every element is a given one or its swap, and T is not empty, by
double negation (RecipientType). Bool with negation is one
(bool_recipient_type). There is no truncation and no impredicative
encoding, and the type is not claimed to be the classifying type BZ/2:
double negation stands in for the truncation.

The swap loop. bool_swap, with negation and the laws over it, is a loop
at Bool in the type of recipient types (swap_loop). It is not refl
(no_swap_loop_eq_refl), so the type of recipient types is not a set
(recipient_type_not_set). No function chooses a recipient in every
recipient type (no_recipient_choice): at Bool, the choice would have to
equal its own negation.

Splits. A split of n beads is a recipient type together with an
allocation of the beads to it (Split). An allocation at Bool and its
swap are identified as splits, over the swap loop (swap_split). With no
beads, the swap loop lifts to a loop of splits (empty_split_loop), so
the splits of the empty string do not form a set (empty_splits_not_set).
With at least one bead it does not lift: a loop of splits over the swap
loop would make the recipient of bead 0 equal to its own swap
(no_lift_from_bead). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/bool"
import "../../lib/hlevel"
import "../../lib/fin"
import "../../lib/swap"

{` The laws of a recipient type, which are propositions. `}
def TwoLaws (T : Type) (s : T → T) : Type ≔ sig (
  set : IsSet T,
  free : (t : T) → Not (Id T (s t) t),
  two : (t u : T) → Sum (Id T u t) (Id T u (s t)),
  nonempty : Not (Not T) )

def two_laws_is_prop (T : Type) (s : T → T) : IsProp (TwoLaws T s)
  ≔ l l' ↦ (
  is_set_is_prop T (l .set) (l' .set),
  pi_is_prop T (t ↦ Not (Id T (s t) t)) (t ↦ not_is_prop (Id T (s t) t))
    (l .free) (l' .free),
  pi_is_prop T (t ↦ (u : T) → Sum (Id T u t) (Id T u (s t)))
    (t ↦
     pi_is_prop T (u ↦ Sum (Id T u t) (Id T u (s t)))
       (u ↦
        sum_is_prop (Id T u t) (Id T u (s t)) (l .set u t) (l .set u (s t))
          (p q ↦ l .free t (cat T (s t) u t (inv T u (s t) q) p))))
    (l .two) (l' .two),
  not_is_prop (Not T) (l .nonempty) (l' .nonempty))

{` Recipient types. `}
def RecipientType : Type ≔ sig (
  carrier : Type,
  swap : carrier → carrier,
  laws : TwoLaws carrier swap )

def bool_two (t u : Bool) : Sum (Id Bool u t) (Id Bool u (bnot t))
  ≔ match t, u [
| true., true. ↦ inl. (refl (true. : Bool))
| true., false. ↦ inr. (refl (false. : Bool))
| false., true. ↦ inr. (refl (true. : Bool))
| false., false. ↦ inl. (refl (false. : Bool))]

def bool_recipient_type : RecipientType ≔ (
  Bool,
  bnot,
  (bool_is_set, no_bnot_eq_self, bool_two, h ↦ h true.))

{` The swap loop. `}
def swap_loop : Id RecipientType bool_recipient_type bool_recipient_type
  ≔ (
  bool_swap,
  bnot_over,
  is_prop_over_type (TwoLaws Bool bnot) (TwoLaws Bool bnot)
    (refl TwoLaws bool_swap bnot_over) (two_laws_is_prop Bool bnot)
    (bool_recipient_type .laws) (bool_recipient_type .laws))

def loop_carrier
  (Y : Id RecipientType bool_recipient_type bool_recipient_type)
  : Id Type Bool Bool
  ≔ Y .carrier

def no_swap_loop_eq_refl
  (e : Id (Id RecipientType bool_recipient_type bool_recipient_type)
         swap_loop (refl bool_recipient_type))
  : Empty
  ≔ no_bool_swap_eq_refl (ap loop_carrier e)

def recipient_type_not_set (s : IsSet RecipientType) : Empty
  ≔ no_swap_loop_eq_refl
      (s bool_recipient_type bool_recipient_type swap_loop
         (refl bool_recipient_type))

{` No recipient can be chosen. `}
def no_recipient_choice (c : (X : RecipientType) → X .carrier) : Empty
  ≔ no_bnot_eq_self (c bool_recipient_type)
      (bool_from_over (c bool_recipient_type) (c bool_recipient_type)
         (refl c swap_loop))

{` Splits. `}
def AllocationOf (n : Nat) (X : RecipientType) : Type ≔ Fin n → X .carrier

def Split (n : Nat) : Type ≔ sig (
  recipients : RecipientType,
  allocation : AllocationOf n recipients )

def bool_split (n : Nat) (a : Fin n → Bool) : Split n ≔ (
  bool_recipient_type,
  a)

def swap_split (n : Nat) (a : Fin n → Bool)
  : Id (Split n) (bool_split n a) (bool_split n (i ↦ bnot (a i)))
  ≔ (swap_loop, map_bnot_over (Fin n) a)

def no_lift_from_bead (n : Nat) (a : Fin (suc. n) → Bool)
  (a2 : refl (AllocationOf (suc. n)) swap_loop a a)
  : Empty
  ≔ no_bnot_eq_self (a none.) (a2 (refl (none. : Fin (suc. n))) .unglue)

def empty_split : Split 0 ≔ (bool_recipient_type, i ↦ match i [ ])

def empty_split_loop : Id (Split 0) empty_split empty_split ≔ (
  swap_loop,
  i ⤇ match i.0 [ ])

def split_recipients (Y : Id (Split 0) empty_split empty_split)
  : Id RecipientType bool_recipient_type bool_recipient_type
  ≔ Y .recipients

def empty_splits_not_set (s : IsSet (Split 0)) : Empty
  ≔ no_swap_loop_eq_refl
      (ap split_recipients
         (s empty_split empty_split empty_split_loop (refl empty_split)))
