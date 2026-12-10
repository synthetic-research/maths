{` The swap of the booleans as an identification of types.

Glue. In Narya's default mode an identification of two types A and B
carries transport both ways, and the built-in glue makes one from a
relation R : A → B → Type and a proof that R is a bisimulation, an
element of the built-in codatatype isBisim A B R: maps both ways (trr,
trl), elements of R from each element to its image (liftr, liftl), and,
one dimension up, for any two related pairs (a0, b0) and (a1, b1), a
bisimulation between a0 = a1 and b0 = b1 (the higher field id).
Transport along the glued identification is the map trr of the
bisimulation, by computation, and an element over it from a to b is an
element of R a b (unglue).

Bisimulations of propositions. A relation between two propositions that
relates every pair of elements, takes values in propositions, and has
maps both ways is a bisimulation (bisim_from_props). Its higher field
asks for the same over identifications of types between propositions,
and there the elements exist and are unique (is_prop_over_type,
is_set_over_type in hlevel.ny). So the higher field is bisim_from_props
again, one dimension up, where each parameter is seen with its two ends
and the identification between them (A.0, A.1 and A.2).

The swap. The graph of negation, a b ↦ bnot a = b, is a bisimulation of
Bool with itself (bnot_graph_bisim). Its maps both ways are negation.
Its higher field, given bnot a0 = b0 and bnot a1 = b1, asks for a
bisimulation between a0 = a1 and b0 = b1. These are propositions, as
Bool is a set, with maps both ways through negation, so bisim_from_props
provides it. Glue makes the graph an identification of types,
bool_swap : Id Type Bool Bool. Transport along it is negation by
computation (bool_swap_trr, bool_swap_trl), and transport along it twice
is the identity (bool_swap_trr_trr).

The swap is not reflexivity (no_bool_swap_eq_refl): an identification
between them would identify their transports at true., which are false.
and, through the lift of refl Bool, true.. So the universe is not a set
(no_type_is_set). The HoTT book proves this (Example 3.1.9) with an
identification that comes from the univalence axiom; here it is built
with glue, and transport along it computes.

Symmetry from identity. Booleans b and b' are related over bool_swap
when bnot b = b', and an identification over bool_swap in Bool, in
Option Bool or in pairs with a boolean component says that the swap of
one end is the other (bool_from_over, option_from_over,
label_from_over). Negation and the equality test beq are related to
themselves over bool_swap (bnot_over, beq_over), and a map into Bool or
into Option Bool is related to its swap (map_bnot_over,
partial_bnot_over). Now let F be a function defined for an arbitrary type
T, given an interface on T such as a swap T → T or an equality test
T → T → Bool. Then refl F, applied to bool_swap, relates its values at
arguments related over bool_swap. So swapping the argument leaves the
value of F unchanged when the type of the value does not mention T
(invariant_from_swap), and swaps the value when it does
(equivariant_from_swap). No lemma about F itself is needed: the symmetry
follows from the way F is written. A function defined only on Bool does
not have this form, so its symmetry needs a proof of its own.

No uniform choice. A function c that chooses an element of every type T
from an interface S T is related to itself over bool_swap by refl. So,
given an element s of S Bool related to itself over bool_swap, the
boolean c Bool s is related to itself over bool_swap, which says that
negation fixes it, and negation fixes no boolean. So there is no such c
(no_choice_from_swap). This says something only when S has no element
at the empty type, since otherwise c itself gives an element of Empty.
Double negation has none, and for it the result is that no function
chooses an element of every type from its double negation
(no_choice_from_double_negation). The HoTT book proves this
(Theorem 3.2.2) from the univalence axiom and function extensionality,
and remarks that no choice operator selects an element of every
nonempty type (Remark 3.2.5). Here the double negation k ↦ k true. of
Bool is related to itself over bool_swap by absurd, since its values are
in the empty type.

Examples. Whether two positions go to different booleans is invariant
under the swap (pair_differs_invariant). The swap of the first position
is equivariant (first_opposite_equivariant), and so is the swap of the
first position when it is assigned (first_opposite_assigned_equivariant).
On closed arguments these proofs compute to refl
(swap_examples_compute). `}

import "prelude"
import "id"
import "hlevel"
import "bool"
import "nat"
import "fin"

def bisim_from_props (A B : Type) (pa : IsProp A) (pb : IsProp B)
  (f : A → B) (g : B → A) (R : A → B → Type)
  (pr : (a : A) (b : B) → IsProp (R a b)) (full : (a : A) (b : B) → R a b)
  : isBisim A B R
  ≔ [
| .trr ↦ f
| .liftr ↦ a ↦ full a (f a)
| .trl ↦ g
| .liftl ↦ b ↦ full (g b) b
| .id.e ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_from_props (A.2 a0 a1) (B.2 b0 b1)
      (is_set_over_type A.0 A.1 A.2 (prop_is_set A.1 pa.1) a0 a1)
      (is_set_over_type B.0 B.1 B.2 (prop_is_set B.1 pb.1) b0 b1)
      (a2 ↦ is_prop_over_type B.0 B.1 B.2 pb.1 b0 b1)
      (b2 ↦ is_prop_over_type A.0 A.1 A.2 pa.1 a0 a1)
      (a2 b2 ↦ R.2 a2 b2 r0 r1)
      (a2 b2 ↦
       is_set_over_type (R.0 a0 b0) (R.1 a1 b1) (R.2 a2 b2)
         (prop_is_set (R.1 a1 b1) (pr.1 a1 b1)) r0 r1)
      (a2 b2 ↦
       is_prop_over_type (R.0 a0 b0) (R.1 a1 b1) (R.2 a2 b2) (pr.1 a1 b1)
         r0 r1)]

{` The graph of negation, and the swap. `}
def BnotGraph (a b : Bool) : Type ≔ Id Bool (bnot a) b

def bnot_graph_bisim : isBisim Bool Bool BnotGraph ≔ [
| .trr ↦ bnot
| .liftr ↦ a ↦ refl (bnot a)
| .trl ↦ bnot
| .liftl ↦ b ↦ bnot_bnot b
| .id.e ↦ a0 b0 r0 a1 b1 r1 ↦
    bisim_from_props (Id Bool a0 a1) (Id Bool b0 b1) (bool_is_set a0 a1)
      (bool_is_set b0 b1)
      (a2 ↦
       cat Bool b0 (bnot a0) b1 (inv Bool (bnot a0) b0 r0)
         (cat Bool (bnot a0) (bnot a1) b1 (ap bnot a2) r1))
      (b2 ↦
       bnot_cancel a0 a1
         (cat Bool (bnot a0) b0 (bnot a1) r0
            (cat Bool b0 b1 (bnot a1) b2 (inv Bool (bnot a1) b1 r1))))
      (a2 b2 ↦ refl BnotGraph a2 b2 r0 r1)
      (a2 b2 ↦
       is_set_over_type (BnotGraph a0 b0) (BnotGraph a1 b1)
         (refl BnotGraph a2 b2)
         (prop_is_set (BnotGraph a1 b1) (bool_is_set (bnot a1) b1)) r0 r1)
      (a2 b2 ↦
       is_prop_over_type (BnotGraph a0 b0) (BnotGraph a1 b1)
         (refl BnotGraph a2 b2) (bool_is_set (bnot a1) b1) r0 r1)]

def bool_swap : Id Type Bool Bool
  ≔ glue Bool Bool BnotGraph bnot_graph_bisim

def bool_swap_trr (b : Bool) : Id Bool (bool_swap .trr b) (bnot b)
  ≔ refl (bnot b)

def bool_swap_trl (b : Bool) : Id Bool (bool_swap .trl b) (bnot b)
  ≔ refl (bnot b)

def bool_swap_trr_trr (b : Bool)
  : Id Bool (bool_swap .trr (bool_swap .trr b)) b
  ≔ bnot_bnot b

{` The swap is not reflexivity, so the universe is not a set. `}
def trr_at_true (X : Id Type Bool Bool) : Bool ≔ X .trr true.

def no_bool_swap_eq_refl (e : Id (Id Type Bool Bool) bool_swap (refl Bool))
  : Empty
  ≔ no_false_eq_true
      (cat Bool false. (refl Bool .trr true.) true. (ap trr_at_true e)
         (inv Bool true. (refl Bool .trr true.) (refl Bool .liftr true.)))

def no_type_is_set (s : IsSet Type) : Empty
  ≔ no_bool_swap_eq_refl (s Bool Bool bool_swap (refl Bool))

{` Identifications over the swap, read at Bool. `}
def option_bnot (o : Option Bool) : Option Bool ≔ match o [
| none. ↦ none.
| some. b ↦ some. (bnot b)]

def bool_from_over (b b' : Bool) (e : bool_swap b b') : Id Bool (bnot b) b'
  ≔ e .unglue

def option_from_over (o o' : Option Bool) (e : refl Option bool_swap o o')
  : Id (Option Bool) (option_bnot o) o'
  ≔ match e [
| none. ⤇ refl (none. : Option Bool)
| some. g ⤇
    (some. (g.2 .unglue) : Id (Option Bool) (some. (bnot g.0)) (some. g.1))]

def Labelled (Y T : Type) : Type ≔ Prod Y T

def label_from_over (Y : Type) (y y' : Prod Y Bool)
  (e : refl (Labelled Y) bool_swap y y')
  : Prod (Id Y (y .fst) (y' .fst)) (Id Bool (bnot (y .snd)) (y' .snd))
  ≔ (e .fst, e .snd .unglue)

{` The interface of Bool, related to itself over the swap. `}
def Endo (T : Type) : Type ≔ T → T

def EqTest (T : Type) : Type ≔ T → T → Bool

def bnot_over : refl Endo bool_swap bnot bnot ≔ x ⤇ (
  ap bnot (x.2 .unglue),)

def beq_over_at (a0 b0 : Bool)
  : (a1 b1 : Bool) (u : Id Bool (bnot a0) a1) (v : Id Bool (bnot b0) b1)
    → Id Bool (beq a0 b0) (beq a1 b1)
  ≔ match a0, b0 [
| true., true. ↦ a1 b1 u v ↦ refl beq u v
| true., false. ↦ a1 b1 u v ↦ refl beq u v
| false., true. ↦ a1 b1 u v ↦ refl beq u v
| false., false. ↦ a1 b1 u v ↦ refl beq u v]

def beq_over : refl EqTest bool_swap beq beq
  ≔ a ⤇ b ⤇ beq_over_at a.0 b.0 a.1 b.1 (a.2 .unglue) (b.2 .unglue)

{` Maps into Bool and into Option Bool, related to their swaps. `}
def MapTo (X T : Type) : Type ≔ X → T

def map_bnot_over (X : Type) (x : X → Bool)
  : refl (MapTo X) bool_swap x (i ↦ bnot (x i))
  ≔ i ⤇ (ap bnot (refl x i.2),)

def option_bnot_over (o o' : Option Bool) (e : Id (Option Bool) o o')
  : refl Option bool_swap o (option_bnot o')
  ≔ match e [ none. ⤇ none. | some. q ⤇ some. (ap bnot q.2,) ]

def PartialMapTo (X T : Type) : Type ≔ X → Option T

def partial_bnot_over (X : Type) (x : X → Option Bool)
  : refl (PartialMapTo X) bool_swap x (i ↦ option_bnot (x i))
  ≔ i ⤇ option_bnot_over (x i.0) (x i.1) (refl x i.2)

{` Symmetry from identity: a function written for an arbitrary type T
with an interface S T, applied to bool_swap by refl. `}
def invariant_from_swap (S D : Type → Type) (B : Type) (s : S Bool)
  (s2 : refl S bool_swap s s) (F : (T : Type) → S T → D T → B)
  (x0 x1 : D Bool) (x2 : refl D bool_swap x0 x1)
  : Id B (F Bool s x0) (F Bool s x1)
  ≔ refl F bool_swap s2 x2

def equivariant_from_swap (S D E : Type → Type) (s : S Bool)
  (s2 : refl S bool_swap s s) (F : (T : Type) → S T → D T → E T)
  (x0 x1 : D Bool) (x2 : refl D bool_swap x0 x1)
  : refl E bool_swap (F Bool s x0) (F Bool s x1)
  ≔ refl F bool_swap s2 x2

{` No uniform choice. `}
def no_choice_from_swap (S : Type → Type) (s : S Bool)
  (s2 : refl S bool_swap s s) (c : (T : Type) → S T → T)
  : Empty
  ≔ no_bnot_eq_self (c Bool s)
      (bool_from_over (c Bool s) (c Bool s) (refl c bool_swap s2))

def no_choice_from_double_negation (c : (T : Type) → Not (Not T) → T)
  : Empty
  ≔ no_choice_from_swap (T ↦ Not (Not T)) (k ↦ k true.)
      (k ⤇ absurd (Id Empty (k.0 true.) (k.1 true.)) (k.0 true.)) c

{` Examples. `}
def pair_differs (T : Type) (r : EqTest T) (x : Fin 2 → T) : Bool
  ≔ bnot (r (x none.) (x (some. none.)))

def pair_differs_invariant (x : Fin 2 → Bool)
  : Id Bool (pair_differs Bool beq x)
      (pair_differs Bool beq (i ↦ bnot (x i)))
  ≔ invariant_from_swap EqTest (MapTo (Fin 2)) Bool beq beq_over
      pair_differs x (i ↦ bnot (x i)) (map_bnot_over (Fin 2) x)

def first_opposite (T : Type) (s : Endo T) (x : Fin 2 → T) : T
  ≔ s (x none.)

def first_opposite_equivariant (x : Fin 2 → Bool)
  : Id Bool (bnot (first_opposite Bool bnot x))
      (first_opposite Bool bnot (i ↦ bnot (x i)))
  ≔ bool_from_over (first_opposite Bool bnot x)
      (first_opposite Bool bnot (i ↦ bnot (x i)))
      (equivariant_from_swap Endo (MapTo (Fin 2)) (T ↦ T) bnot bnot_over
         first_opposite x (i ↦ bnot (x i)) (map_bnot_over (Fin 2) x))

def first_opposite_assigned (T : Type) (s : Endo T) (x : Fin 2 → Option T)
  : Option T
  ≔ match x none. [ none. ↦ none. | some. t ↦ some. (s t) ]

def first_opposite_assigned_equivariant (x : Fin 2 → Option Bool)
  : Id (Option Bool) (option_bnot (first_opposite_assigned Bool bnot x))
      (first_opposite_assigned Bool bnot (i ↦ option_bnot (x i)))
  ≔ option_from_over (first_opposite_assigned Bool bnot x)
      (first_opposite_assigned Bool bnot (i ↦ option_bnot (x i)))
      (equivariant_from_swap Endo (PartialMapTo (Fin 2)) Option bnot
         bnot_over first_opposite_assigned x (i ↦ option_bnot (x i))
         (partial_bnot_over (Fin 2) x))

{` Closed instances compute to refl. `}
def pair_true_false : Fin 2 → Bool ≔ i ↦ match i [
| none. ↦ true.
| some. _ ↦ false.]

def pair_assigned_second : Fin 2 → Option Bool ≔ i ↦ match i [
| none. ↦ some. false.
| some. _ ↦ none.]

def swap_examples_compute
  : Prod
      (Id (Id Bool true. true.) (pair_differs_invariant pair_true_false)
         (refl (true. : Bool)))
      (Prod
         (Id (Id Bool true. true.)
            (first_opposite_equivariant pair_true_false)
            (refl (true. : Bool)))
         (Id (Id (Option Bool) (some. false.) (some. false.))
            (first_opposite_assigned_equivariant pair_assigned_second)
            (refl (some. false. : Option Bool))))
  ≔ (refl _, (refl _, refl _))
