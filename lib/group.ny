{` Abelian groups. In homotopy type theory the carrier of a group is a
set, and the field is_set records that; on a type that is not a set,
the remaining fields would describe only part of a higher structure.
Because the laws are fields, transport along an identification of types
moves a whole group, laws included. `}

import "hlevel"

def AbelianGroup (X : Type) : Type ≔ sig (
  is_set : IsSet X,
  add : X → X → X,
  zero : X,
  neg : X → X,
  unit_left : (x : X) → Id X (add zero x) x,
  inverse_left : (x : X) → Id X (add (neg x) x) zero,
  assoc : (x y z : X) → Id X (add (add x y) z) (add x (add y z)),
  comm : (x y : X) → Id X (add x y) (add y x) )
