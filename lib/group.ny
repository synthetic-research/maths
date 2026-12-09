{` Commutative monoids and abelian groups. In homotopy type theory the
carrier of a group is a set, and the field is_set records that; on a
type that is not a set, the remaining fields would describe only part of
a higher structure. Because the laws are fields, transport along an
identification of types moves a whole group, laws included. A
commutative monoid (CommMonoid) has the same fields as an abelian group
except the negative and its law.

The laws on the other side follow from commutativity (group_unit_right,
group_inverse_right). A summand can be cancelled
(group_add_cancel_left), so an element whose sum with b is zero is the
negative of b (group_neg_unique); from that, the negative of zero is
zero, negation is an involution, and the negative of a sum is the sum of
the negatives (group_neg_zero, group_neg_neg, group_neg_add). Sums of
three or four elements can be rearranged (group_add_right_comm,
group_add_interchange, group_add_swap, group_add_sub_interchange), and
differences cancel (group_add_sub_cancel_right, group_sub_add_cancel). A
map that preserves sums preserves zero and negatives (group_hom_zero,
group_hom_neg), and such a map with that proof is a homomorphism
(GroupHom).

A group that need not be commutative (Group) is written
multiplicatively, with laws on both sides. An abelian group is one
(group_from_abelian), and a map between groups that preserves
multiplication is a MulHom. `}

import "prelude"
import "id"
import "hlevel"

def CommMonoid (X : Type) : Type ≔ sig (
  is_set : IsSet X,
  add : X → X → X,
  zero : X,
  unit_left : (x : X) → Id X (add zero x) x,
  assoc : (x y z : X) → Id X (add (add x y) z) (add x (add y z)),
  comm : (x y : X) → Id X (add x y) (add y x) )

{` In a commutative monoid, an idempotent x, with x + x = x, that has a
negative y, with y + x = 0, is 0: x = (y + x) + x = y + (x + x) =
y + x = 0. So an idempotent other than 0 has no negative, and a monoid
with one is not a group. `}
def comm_monoid_zero_from_idempotent (X : Type) (M : CommMonoid X)
  (x y : X) (e : Id X (M .add x x) x) (h : Id X (M .add y x) (M .zero))
  : Id X x (M .zero)
  ≔ calc
  x
  = M .add (M .zero) x
      by ← M .unit_left x
  = M .add (M .add y x) x
      by ← ap (z ↦ M .add z x) h
  = M .add y (M .add x x)
      by M .assoc y x x
  = M .add y x
      by ap (M .add y) e
  = M .zero
      by h ∎

def AbelianGroup (X : Type) : Type ≔ sig (
  is_set : IsSet X,
  add : X → X → X,
  zero : X,
  neg : X → X,
  unit_left : (x : X) → Id X (add zero x) x,
  inverse_left : (x : X) → Id X (add (neg x) x) zero,
  assoc : (x y z : X) → Id X (add (add x y) z) (add x (add y z)),
  comm : (x y : X) → Id X (add x y) (add y x) )

def group_unit_right (X : Type) (G : AbelianGroup X) (x : X)
  : Id X (G .add x (G .zero)) x
  ≔ calc
  G .add x (G .zero)
  = G .add (G .zero) x
      by G .comm x (G .zero)
  = x
      by G .unit_left x ∎

def group_inverse_right (X : Type) (G : AbelianGroup X) (x : X)
  : Id X (G .add x (G .neg x)) (G .zero)
  ≔ calc
  G .add x (G .neg x)
  = G .add (G .neg x) x
      by G .comm x (G .neg x)
  = G .zero
      by G .inverse_left x ∎

def group_add_cancel_left (X : Type) (G : AbelianGroup X) (a x y : X)
  (e : Id X (G .add a x) (G .add a y))
  : Id X x y
  ≔ calc
  x
  = G .add (G .zero) x
      by ← G .unit_left x
  = G .add (G .add (G .neg a) a) x
      by ← ap (z ↦ G .add z x) (G .inverse_left a)
  = G .add (G .neg a) (G .add a x)
      by G .assoc (G .neg a) a x
  = G .add (G .neg a) (G .add a y)
      by ap (G .add (G .neg a)) e
  = G .add (G .add (G .neg a) a) y
      by ← G .assoc (G .neg a) a y
  = G .add (G .zero) y
      by ap (z ↦ G .add z y) (G .inverse_left a)
  = y
      by G .unit_left y ∎

def group_neg_unique (X : Type) (G : AbelianGroup X) (a b : X)
  (e : Id X (G .add a b) (G .zero))
  : Id X a (G .neg b)
  ≔ calc
  a
  = G .add a (G .zero)
      by ← group_unit_right X G a
  = G .add a (G .add b (G .neg b))
      by ← ap (G .add a) (group_inverse_right X G b)
  = G .add (G .add a b) (G .neg b)
      by ← G .assoc a b (G .neg b)
  = G .add (G .zero) (G .neg b)
      by ap (z ↦ G .add z (G .neg b)) e
  = G .neg b
      by G .unit_left (G .neg b) ∎

def group_neg_zero (X : Type) (G : AbelianGroup X)
  : Id X (G .neg (G .zero)) (G .zero)
  ≔ inv X (G .zero) (G .neg (G .zero))
      (group_neg_unique X G (G .zero) (G .zero) (G .unit_left (G .zero)))

def group_neg_neg (X : Type) (G : AbelianGroup X) (x : X)
  : Id X (G .neg (G .neg x)) x
  ≔ inv X x (G .neg (G .neg x))
      (group_neg_unique X G x (G .neg x) (group_inverse_right X G x))

def group_add_interchange (X : Type) (G : AbelianGroup X) (a b c d : X)
  : Id X (G .add (G .add a b) (G .add c d))
      (G .add (G .add a c) (G .add b d))
  ≔ calc
  G .add (G .add a b) (G .add c d)
  = G .add a (G .add b (G .add c d))
      by G .assoc a b (G .add c d)
  = G .add a (G .add (G .add b c) d)
      by ← ap (G .add a) (G .assoc b c d)
  = G .add a (G .add (G .add c b) d)
      by ap (z ↦ G .add a (G .add z d)) (G .comm b c)
  = G .add a (G .add c (G .add b d))
      by ap (G .add a) (G .assoc c b d)
  = G .add (G .add a c) (G .add b d)
      by ← G .assoc a c (G .add b d) ∎

def group_neg_add (X : Type) (G : AbelianGroup X) (x y : X)
  : Id X (G .neg (G .add x y)) (G .add (G .neg x) (G .neg y))
  ≔ inv X (G .add (G .neg x) (G .neg y)) (G .neg (G .add x y))
      (group_neg_unique X G (G .add (G .neg x) (G .neg y)) (G .add x y)
         (calc
            G .add (G .add (G .neg x) (G .neg y)) (G .add x y)
            = G .add (G .add (G .neg x) x) (G .add (G .neg y) y)
                by group_add_interchange X G (G .neg x) (G .neg y) x y
            = G .add (G .zero) (G .zero)
                by refl (G .add) (G .inverse_left x) (G .inverse_left y)
            = G .zero
                by G .unit_left (G .zero) ∎))

def group_add_sub_interchange (X : Type) (G : AbelianGroup X) (a b c d : X)
  : Id X (G .add (G .add a b) (G .neg (G .add c d)))
      (G .add (G .add a (G .neg c)) (G .add b (G .neg d)))
  ≔ calc
  G .add (G .add a b) (G .neg (G .add c d))
  = G .add (G .add a b) (G .add (G .neg c) (G .neg d))
      by ap (G .add (G .add a b)) (group_neg_add X G c d)
  = G .add (G .add a (G .neg c)) (G .add b (G .neg d))
      by group_add_interchange X G a b (G .neg c) (G .neg d) ∎

def group_hom_zero (X Y : Type) (G : AbelianGroup X) (H : AbelianGroup Y)
  (f : X → Y)
  (f_add : (x y : X) → Id Y (f (G .add x y)) (H .add (f x) (f y)))
  : Id Y (f (G .zero)) (H .zero)
  ≔ inv Y (H .zero) (f (G .zero))
      (group_add_cancel_left Y H (f (G .zero)) (H .zero) (f (G .zero))
         (calc
            H .add (f (G .zero)) (H .zero)
            = f (G .zero)
                by group_unit_right Y H (f (G .zero))
            = f (G .add (G .zero) (G .zero))
                by ← ap f (G .unit_left (G .zero))
            = H .add (f (G .zero)) (f (G .zero))
                by f_add (G .zero) (G .zero) ∎))

def group_hom_neg (X Y : Type) (G : AbelianGroup X) (H : AbelianGroup Y)
  (f : X → Y)
  (f_add : (x y : X) → Id Y (f (G .add x y)) (H .add (f x) (f y))) (x : X)
  : Id Y (f (G .neg x)) (H .neg (f x))
  ≔ group_neg_unique Y H (f (G .neg x)) (f x)
      (calc
         H .add (f (G .neg x)) (f x)
         = f (G .add (G .neg x) x)
             by ← f_add (G .neg x) x
         = f (G .zero)
             by ap f (G .inverse_left x)
         = H .zero
             by group_hom_zero X Y G H f f_add ∎)

{` A homomorphism of abelian groups is a map with the proof that it
preserves sums; it then preserves zero and negatives (group_hom_zero,
group_hom_neg). `}
def GroupHom (X Y : Type) (G : AbelianGroup X) (H : AbelianGroup Y) : Type
  ≔ sig (
  map : X → Y,
  map_add : (x y : X) → Id Y (map (G .add x y)) (H .add (map x) (map y)) )

def group_add_right_comm (X : Type) (G : AbelianGroup X) (a b c : X)
  : Id X (G .add (G .add a b) c) (G .add (G .add a c) b)
  ≔ calc
  G .add (G .add a b) c
  = G .add a (G .add b c)
      by G .assoc a b c
  = G .add a (G .add c b)
      by ap (G .add a) (G .comm b c)
  = G .add (G .add a c) b
      by ← G .assoc a c b ∎

def group_add_swap (X : Type) (G : AbelianGroup X) (a b c d : X)
  : Id X (G .add (G .add a b) (G .add c d))
      (G .add (G .add a d) (G .add c b))
  ≔ calc
  G .add (G .add a b) (G .add c d)
  = G .add (G .add a b) (G .add d c)
      by ap (G .add (G .add a b)) (G .comm c d)
  = G .add (G .add a d) (G .add b c)
      by group_add_interchange X G a b d c
  = G .add (G .add a d) (G .add c b)
      by ap (G .add (G .add a d)) (G .comm b c) ∎

def group_add_sub_cancel_right (X : Type) (G : AbelianGroup X) (a b c : X)
  : Id X (G .add (G .add a c) (G .neg (G .add b c))) (G .add a (G .neg b))
  ≔ calc
  G .add (G .add a c) (G .neg (G .add b c))
  = G .add (G .add a (G .neg b)) (G .add c (G .neg c))
      by group_add_sub_interchange X G a c b c
  = G .add (G .add a (G .neg b)) (G .zero)
      by ap (G .add (G .add a (G .neg b))) (group_inverse_right X G c)
  = G .add a (G .neg b)
      by group_unit_right X G (G .add a (G .neg b)) ∎

def group_sub_add_cancel (X : Type) (G : AbelianGroup X) (y x : X)
  : Id X (G .add (G .add y (G .neg x)) x) y
  ≔ calc
  G .add (G .add y (G .neg x)) x
  = G .add y (G .add (G .neg x) x)
      by G .assoc y (G .neg x) x
  = G .add y (G .zero)
      by ap (G .add y) (G .inverse_left x)
  = y
      by group_unit_right X G y ∎

{` Groups, written multiplicatively, need not be commutative. `}
def Group (X : Type) : Type ≔ sig (
  is_set : IsSet X,
  mul : X → X → X,
  unit : X,
  inv : X → X,
  unit_left : (x : X) → Id X (mul unit x) x,
  unit_right : (x : X) → Id X (mul x unit) x,
  inverse_left : (x : X) → Id X (mul (inv x) x) unit,
  inverse_right : (x : X) → Id X (mul x (inv x)) unit,
  assoc : (x y z : X) → Id X (mul (mul x y) z) (mul x (mul y z)) )

def group_from_abelian (X : Type) (G : AbelianGroup X) : Group X ≔ (
  is_set ≔ G .is_set,
  mul ≔ G .add,
  unit ≔ G .zero,
  inv ≔ G .neg,
  unit_left ≔ G .unit_left,
  unit_right ≔ group_unit_right X G,
  inverse_left ≔ G .inverse_left,
  inverse_right ≔ group_inverse_right X G,
  assoc ≔ G .assoc)

def MulHom (X Y : Type) (G : Group X) (H : Group Y) : Type ≔ sig (
  map : X → Y,
  map_mul : (x y : X) → Id Y (map (G .mul x y)) (H .mul (map x) (map y)) )
