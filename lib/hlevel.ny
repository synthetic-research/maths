{` Truncation levels: propositions and sets. A type is a proposition when
any two of its elements are identified, and a set when each of its
identity types is a proposition.

is_set_from_codes is the encode–decode criterion: if each identity type
Id A x y is a retract of a proposition, its code, then A is a set. In the
instances in this repository, decoding after encoding is the identity by
matching on the identification itself, which Narya's observational Id
allows, so no path induction is used.

In a set every square fills: three sides of a square determine a filler
by transport, and in a set the fourth side of that filler is identified
with any other candidate. In the same way a family of propositions has
an identification over every identification of its index: transport
lifts an element of one fibre over it, and in the other fibre, a
proposition, the end of the lift is identified with any element.

Every proposition is a set (prop_is_set). For identifications p and q
from x to y in a proposition Q, with h : IsProp Q, the square
refl (h x) p has sides refl x, p, h x x and h x y; read the other way
round (sym), it is an identification from refl x to p over h x x and
h x y. Transporting refl (refl x) along it and along the one for q, in
the family IdId Q of identifications between identifications,
identifies p with q. The HoTT book proves this (Lemma 3.3.4) by
computing with paths: transport in the family y ↦ x = y is
concatenation, so p is the composite of the inverse of h x x with
h x y, and so is q. That computation rests on path induction. Here
refl (h x) p is the square itself, and sym, which transposes squares,
takes the place of the computation: no identifications are composed or
inverted.

In a family P of sets the identifications over an identification e
from u to v are unique (is_set_over): two of them, t and t', make a
correspondence refl (IdIn A P) e t t' from the loops at u to the loops
at v. Transporting refl u along it gives a loop at v and a filler; the
loop is identified with refl v, as the fibre is a set, and the filler,
read the other way round, identifies t with t'. In the HoTT book an
identification over e is defined as one in the fibre at the end of e,
from the transport of u to v, so this is immediate there. In Narya the
identifications over e are a type of their own, and is_set_over relates
them to the fibre. Both proofs use only transport and sym, no path
induction.

The same two facts hold over an identification of types A2 from A0 to
A1, in place of refl P e: an element over A2 from a0 to a1 exists when
A1 is a proposition (is_prop_over_type), and it is unique when A1 is a
set (is_set_over_type), with the same proofs. swap.ny uses them to build
bisimulations, the relations that the built-in glue turns into
identifications of types.

Pairs of elements of two sets form a set (prod_is_set), and so do pairs
(a, r) with a in a set A and r in a family Q of propositions
(pair_is_set): an identification of such pairs is one of their first
components, with one over it that is_prop_over provides and is_set_over
makes unique. A map f : A → B into a set with a map g back that is
inverse to it on both sides has contractible fibres
(contr_fibre_from_inverse): the fibre over b is centred at g b, an
element (a, e) of the fibre is identified with it along a = g (f a) = g b,
and the identification of e with the centre over that identification is
one in a family of propositions, as B is a set.

Functions into a set form a set, whatever their domain (fun_is_set). An
identification of two identifications p and q from f to g is a function
from squares in the domain to squares in the codomain: a square x goes
to a square whose sides are ap f and ap g of two sides of x and p and q
of the other two, and every square in a set fills (is_set_square). The
HoTT book proves this (Example 3.1.6) with function extensionality,
which is an axiom there; here it is one use of is_set_square.

In a family of propositions, a pair is determined by its first component
(pair_id_from_fst), so pairs over a proposition form a proposition
(pair_is_prop), and so do functions into the family (pi_is_prop). A sum
of two propositions that exclude each other is a proposition
(sum_is_prop).

A map q : A → B with a section i presents B as a quotient of A: a map
from A into a set that takes the same value at a and at i (q a) factors
through q in one way only (section_universal). `}

import "prelude"
import "id"

def IsProp (A : Type) : Type ≔ (x y : A) → Id A x y

def IsSet (A : Type) : Type ≔ (x y : A) → IsProp (Id A x y)

def is_set_from_codes (A : Type) (Code : A → A → Type)
  (code_prop : (x y : A) → IsProp (Code x y))
  (encode : (x y : A) → Id A x y → Code x y)
  (decode : (x y : A) → Code x y → Id A x y)
  (decode_encode : (x y : A) (p : Id A x y)
                   → Id (Id A x y) (decode x y (encode x y p)) p)
  : IsSet A
  ≔ x y p q ↦
    cat (Id A x y) p (decode x y (encode x y q)) q
      (cat (Id A x y) p (decode x y (encode x y p))
         (decode x y (encode x y q))
         (inv (Id A x y) (decode x y (encode x y p)) p
            (decode_encode x y p))
         (ap (decode x y) (code_prop x y (encode x y p) (encode x y q))))
      (decode_encode x y q)

def is_set_square (X : Type) (s : IsSet X) (a0 a1 b0 b1 : X)
  (a2 : Id X a0 a1) (b2 : Id X b0 b1) (u : Id X a0 b0) (v : Id X a1 b1)
  : refl (Id X) a2 b2 u v
  ≔ tr (Id X a1 b1) (w ↦ refl (Id X) a2 b2 u w) (refl (Id X) a2 b2 .trr u)
      v (s a1 b1 (refl (Id X) a2 b2 .trr u) v) (refl (Id X) a2 b2 .liftr u)

def fun_is_set (A B : Type) (s : IsSet B) : IsSet (A → B)
  ≔ f g p q ↦ x ⤇
    is_set_square B s (f x.00) (f x.01) (g x.10) (g x.11) (refl f x.02)
      (refl g x.12) (p x.20) (q x.21)

def is_prop_over (A : Type) (P : A → Type) (h : (a : A) → IsProp (P a))
  (a0 a1 : A) (a2 : Id A a0 a1) (p0 : P a0) (p1 : P a1)
  : refl P a2 p0 p1
  ≔ tr (P a1) (y ↦ refl P a2 p0 y) (refl P a2 .trr p0) p1
      (h a1 (refl P a2 .trr p0) p1) (refl P a2 .liftr p0)

{` A pair in a family of propositions is determined by its first
component: an identification of first components extends to one of the
pairs (pair_id_from_fst). So the pairs over a proposition form a
proposition (pair_is_prop), and so do the pairs of two propositions
(prod_is_prop). Functions into a family of propositions form one too
(pi_is_prop): an identification of two such functions sends an
identification of arguments to an identification over it, which
is_prop_over provides. `}
def pair_id_from_fst (A : Type) (P : A → Type) (h : (a : A) → IsProp (P a))
  (x y : Pair A P) (e : Id A (x .fst) (y .fst))
  : Id (Pair A P) x y
  ≔ (e, is_prop_over A P h (x .fst) (y .fst) e (x .snd) (y .snd))

def pair_is_prop (A : Type) (ha : IsProp A) (P : A → Type)
  (h : (a : A) → IsProp (P a))
  : IsProp (Pair A P)
  ≔ x y ↦ pair_id_from_fst A P h x y (ha (x .fst) (y .fst))

def prod_is_prop (A B : Type) (pa : IsProp A) (pb : IsProp B)
  : IsProp (Prod A B)
  ≔ x y ↦ (pa (x .fst) (y .fst), pb (x .snd) (y .snd))

def pi_is_prop (A : Type) (P : A → Type) (h : (a : A) → IsProp (P a))
  : IsProp ((a : A) → P a)
  ≔ f g ↦ a ⤇ is_prop_over A P h a.0 a.1 a.2 (f a.0) (g a.1)

def IdId (Q : Type) (a b : Q) (f g : Id Q a b) : Type ≔ Id (Id Q a b) f g

def prop_is_set (Q : Type) (h : IsProp Q) : IsSet Q
  ≔ x y p q ↦
    refl (IdId Q) (h x x) (h x y) (sym (refl (h x) p)) (sym (refl (h x) q))
    .trr (refl (refl x))

def IdIn (A : Type) (P : A → Type) (a : A) (p q : P a) : Type
  ≔ Id (P a) p q

def is_set_over (A : Type) (P : A → Type) (s : (a : A) → IsSet (P a))
  (a0 a1 : A) (a2 : Id A a0 a1) (p0 : P a0) (p1 : P a1)
  : IsProp (refl P a2 p0 p1)
  ≔ t t' ↦
  let D ≔ refl (IdIn A P) a2 t t' in
  let w : D (refl p0) (refl p1)
    ≔ tr (Id (P a1) p1 p1) (y ↦ D (refl p0) y) (D .trr (refl p0)) (refl p1)
        (s a1 p1 p1 (D .trr (refl p0)) (refl p1)) (D .liftr (refl p0)) in
  sym w

def is_prop_over_type (A0 A1 : Type) (A2 : Id Type A0 A1) (h : IsProp A1)
  (a0 : A0) (a1 : A1)
  : A2 a0 a1
  ≔ tr A1 (y ↦ A2 a0 y) (A2 .trr a0) a1 (h (A2 .trr a0) a1) (A2 .liftr a0)

def IdOf (X : Type) (x y : X) : Type ≔ Id X x y

def is_set_over_type (A0 A1 : Type) (A2 : Id Type A0 A1) (s : IsSet A1)
  (a0 : A0) (a1 : A1)
  : IsProp (A2 a0 a1)
  ≔ t t' ↦
  let D ≔ refl IdOf A2 t t' in
  let w : D (refl a0) (refl a1)
    ≔ tr (Id A1 a1 a1) (y ↦ D (refl a0) y) (D .trr (refl a0)) (refl a1)
        (s a1 a1 (D .trr (refl a0)) (refl a1)) (D .liftr (refl a0)) in
  sym w

def prod_is_set (A B : Type) (sa : IsSet A) (sb : IsSet B)
  : IsSet (Prod A B)
  ≔ is_set_from_codes (Prod A B)
      (x y ↦ Prod (Id A (x .fst) (y .fst)) (Id B (x .snd) (y .snd)))
      (x y c d ↦
       (sa (x .fst) (y .fst) (c .fst) (d .fst),
        sb (x .snd) (y .snd) (c .snd) (d .snd))) (x y p ↦ (p .fst, p .snd))
      (x y c ↦ (c .fst, c .snd)) (x y p ↦ refl p)

def pair_is_set (A : Type) (s : IsSet A) (Q : A → Type)
  (qp : (a : A) → IsProp (Q a))
  : IsSet (Pair A Q)
  ≔ is_set_from_codes (Pair A Q) (x y ↦ Id A (x .fst) (y .fst))
      (x y ↦ s (x .fst) (y .fst)) (x y p ↦ p .fst)
      (x y c ↦
       (c, is_prop_over A Q qp (x .fst) (y .fst) c (x .snd) (y .snd)))
      (x y p ↦
       (refl (p .fst),
        is_set_over A Q (a ↦ prop_is_set (Q a) (qp a)) (x .fst) (y .fst)
          (p .fst) (x .snd) (y .snd)
          (is_prop_over A Q qp (x .fst) (y .fst) (p .fst) (x .snd) (y .snd))
          (p .snd)))

def contr_fibre_from_inverse (A B : Type) (s : IsSet B) (f : A → B)
  (g : B → A) (gf : (a : A) → Id A (g (f a)) a)
  (fg : (b : B) → Id B (f (g b)) b) (b : B)
  : Contr (Fibre A B f b)
  ≔ (
  centre ≔ (g b, fg b),
  contract ≔ w ↦
    let e : Id A (w .fst) (g b)
      ≔ cat A (w .fst) (g (f (w .fst))) (g b)
          (inv A (g (f (w .fst))) (w .fst) (gf (w .fst))) (ap g (w .snd))
      in
    (e,
     is_prop_over A (a ↦ Id B (f a) b) (a ↦ s (f a) b) (w .fst) (g b) e
       (w .snd) (fg b)))

{` A sum of two propositions that exclude each other is a proposition
(sum_is_prop). `}
def sum_is_prop (A B : Type) (pa : IsProp A) (pb : IsProp B)
  (d : A → B → Empty)
  : IsProp (Sum A B)
  ≔ x y ↦ match x, y [
| inl. a, inl. a' ↦ inl. (pa a a')
| inl. a, inr. b ↦ absurd (Id (Sum A B) (inl. a) (inr. b)) (d a b)
| inr. b, inl. a ↦ absurd (Id (Sum A B) (inr. b) (inl. a)) (d a b)
| inr. b, inr. b' ↦ inr. (pb b b')]

{` Being a proposition, being a set and being empty are propositions
(is_prop_is_prop, is_set_is_prop, not_is_prop). `}
def is_prop_is_prop (X : Type) : IsProp (IsProp X)
  ≔ f g ↦ x ⤇ y ⤇
    is_set_square X (prop_is_set X f) x.0 x.1 y.0 y.1 x.2 y.2 (f x.0 y.0)
      (g x.1 y.1)

def is_set_is_prop (X : Type) : IsProp (IsSet X)
  ≔ pi_is_prop X (x ↦ (y : X) → IsProp (Id X x y))
      (x ↦
       pi_is_prop X (y ↦ IsProp (Id X x y))
         (y ↦ is_prop_is_prop (Id X x y)))

def not_is_prop (X : Type) : IsProp (Not X) ≔ h h' ↦ x ⤇ match h x.0 [ ]

{` Quotients by a section. Let q : A → B have a section i, so that
q (i b) = b for every b. A map f from A to a set X that agrees at each a
with its value at i (q a) factors through q in one way only: the
factorisations of f through q form a contractible type
(section_universal), centred at the composite of f with i. `}
def Factorisation (A B X : Type) (q : A → B) (f : A → X) : Type
  ≔ Pair (B → X) (g ↦ (a : A) → Id X (f a) (g (q a)))

def section_universal (A B X : Type) (s : IsSet X) (q : A → B) (i : B → A)
  (qi : (b : B) → Id B (q (i b)) b) (f : A → X)
  (h : (a : A) → Id X (f a) (f (i (q a))))
  : Contr (Factorisation A B X q f)
  ≔ (
  centre ≔ (b ↦ f (i b), h),
  contract ≔ v ↦
    let e : Id (B → X) (v .fst) (b ↦ f (i b))
      ≔ funext B X (v .fst) (b ↦ f (i b))
          (b ↦
           cat X (v .fst b) (v .fst (q (i b))) (f (i b))
             (ap (v .fst) (inv B (q (i b)) b (qi b)))
             (inv X (f (i b)) (v .fst (q (i b))) (v .snd (i b)))) in
    (e,
     a ⤇
       is_set_square X s (f a.0) (f a.1) (v .fst (q a.0)) (f (i (q a.1)))
         (refl f a.2) (e (refl q a.2)) (v .snd a.0) (h a.1)))
