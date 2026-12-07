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
proposition, the end of the lift is identified with any element. `}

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
