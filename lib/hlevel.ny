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

Pairs of elements of two sets form a set (prod_is_set). Pairs (a, r)
with a in a set A and r in a family Q of propositions form a set too
(pair_is_set), if moreover the identifications over each identification
of A in Q are propositions; in homotopy type theory that follows from Q
being a family of propositions, but here it is a hypothesis, which is
checked for each Q. A map f : A → B into a set with a map g back that is
inverse to it on both sides has contractible fibres
(contr_fibre_from_inverse): the fibre over b is centred at g b, an
element (a, e) of the fibre is identified with it along a = g (f a) = g b,
and the identification of e with the centre over that identification is
one in a family of propositions, as B is a set. `}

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

def is_prop_over (A : Type) (P : A → Type) (h : (a : A) → IsProp (P a))
  (a0 a1 : A) (a2 : Id A a0 a1) (p0 : P a0) (p1 : P a1)
  : refl P a2 p0 p1
  ≔ tr (P a1) (y ↦ refl P a2 p0 y) (refl P a2 .trr p0) p1
      (h a1 (refl P a2 .trr p0) p1) (refl P a2 .liftr p0)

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
  (qpp : (a0 a1 : A) (e : Id A a0 a1) (r0 : Q a0) (r1 : Q a1)
         → IsProp (refl Q e r0 r1))
  : IsSet (Pair A Q)
  ≔ is_set_from_codes (Pair A Q) (x y ↦ Id A (x .fst) (y .fst))
      (x y ↦ s (x .fst) (y .fst)) (x y p ↦ p .fst)
      (x y c ↦
       (c, is_prop_over A Q qp (x .fst) (y .fst) c (x .snd) (y .snd)))
      (x y p ↦
       (refl (p .fst),
        qpp (x .fst) (y .fst) (p .fst) (x .snd) (y .snd)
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
