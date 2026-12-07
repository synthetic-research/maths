{` Identifications. In Narya's default mode Id is the observational
identity type of higher observational type theory. Id of a datatype is
a datatype of identifications of constructor arguments, Id of a record
is a record of identifications, and Id of a function type is a type of
functions taking identifications to identifications. So function
extensionality holds by definition, and the higher constructors give
congruence for constructors: if p : Id Nat m n then
suc. p : Id Nat (suc. m) (suc. n).

Congruence for functions is built in as ap f p, and transport along
p : Id A x y in a family P is refl P p .trr. In Narya 900e3a0,
transport computes on function types, records and glue types, but not
yet on datatypes. `}

import "prelude"

def tr (A : Type) (P : A → Type) (x y : A) (p : Id A x y) (u : P x) : P y
  ≔ refl P p .trr u

def inv (A : Type) (x y : A) (p : Id A x y) : Id A y x
  ≔ tr A (z ↦ Id A z x) x y p (refl x)

def cat (A : Type) (x y z : A) (p : Id A x y) (q : Id A y z) : Id A x z
  ≔ tr A (w ↦ Id A x w) y z q p

{` Function extensionality: pointwise identifications assemble into an
identification of functions, and every identification of functions
gives pointwise ones. Neither is an axiom. `}
def funext (A B : Type) (f g : A → B) (h : (x : A) → Id B (f x) (g x))
  : Id (A → B) f g
  ≔ x ⤇ cat B (f x.0) (f x.1) (g x.1) (refl f x.2) (h x.1)

def happly (A B : Type) (f g : A → B) (p : Id (A → B) f g) (x : A)
  : Id B (f x) (g x)
  ≔ p (refl x)

def Contr (A : Type) : Type ≔ sig (
  centre : A,
  contract : (a : A) → Id A a centre )

def Fibre (A B : Type) (f : A → B) (b : B) : Type
  ≔ Pair A (a ↦ Id B (f a) b)
