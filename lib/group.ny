{` Abelian groups as a structure on a type: addition, zero and negation,
with the laws as fields. Because the laws are fields, transport along an
identification of types moves a whole group, laws included. `}

def AbelianGroup (X : Type) : Type ≔ sig (
  add : X → X → X,
  zero : X,
  neg : X → X,
  unit_left : (x : X) → Id X (add zero x) x,
  inverse_left : (x : X) → Id X (add (neg x) x) zero,
  assoc : (x y z : X) → Id X (add (add x y) z) (add x (add y z)),
  comm : (x y : X) → Id X (add x y) (add y x) )
