{` Commutative rings and their orders, with the integers as an instance.

A commutative ring (CommRing) is an abelian group under addition with
an associative and commutative product that has a unit and distributes
over sums. The laws on the other side follow (ring_mul_unit_right,
ring_mul_add_right), and so do x · 0 = 0 and x · (−y) = −(x · y)
(ring_mul_zero_right, ring_mul_neg_right), and products of three or four
elements can be rearranged (ring_mul_right_comm, ring_mul_interchange).

An order on a commutative ring (RingOrder) is a family of propositions
lt x y that is irreflexive and transitive, preserved by adding an
element, with 0 < 1 and products of positive elements positive. It is
not assumed to be linear: that is a separate property, trichotomy
(Trichotomous), which ℤ and ℤ[φ] have and the constructive real numbers
do not. An ordered commutative ring (OrderedCommRing) is a commutative
ring with an order. From the axioms: x < y exactly when 0 < y − x
(order_pos_from_lt, order_lt_from_pos); differences can be moved across
(order_lt_sub_swap); and a factor r with a positive s such that r s = 1
cancels (order_lt_from_mul_lt).

The integers form an ordered commutative ring (int_ordered_comm_ring),
with a linear order (int_trichotomous). Into any commutative ring there
are casts from ℕ and ℤ: n ↦ 1 + ⋯ + 1 (nat_cast) and its negatives
(int_cast). They preserve sums and products (nat_cast_add,
nat_cast_mul, int_cast_add, int_cast_mul), and int_cast is the only map
from ℤ that preserves sums and sends 1 to 1 (int_cast_unique). In an
ordered commutative ring the cast of a successor is positive
(order_pos_nat_cast_suc).

A ring homomorphism (RingHom) is a map that preserves sums and products
and sends 1 to 1, with these laws as fields. Two homomorphisms are
identified as soon as their maps are (ring_hom_id_from_map): over an
identification of the maps, the laws are identified by squares in the
target, which fill as it is a set. So the ring homomorphisms from ℤ to
any commutative ring form a contractible type, centred at int_cast
(int_ring_hom_contr): ℤ is initial among commutative rings. `}

import "prelude"
import "id"
import "hlevel"
import "nat"
import "arith"
import "int"
import "group"

def CommRing (X : Type) : Type ≔ sig (
  additive : AbelianGroup X,
  one : X,
  mul : X → X → X,
  mul_assoc : (x y z : X) → Id X (mul (mul x y) z) (mul x (mul y z)),
  mul_comm : (x y : X) → Id X (mul x y) (mul y x),
  mul_unit_left : (x : X) → Id X (mul one x) x,
  mul_add_left : (x y z : X)
                 → Id X (mul x (additive .add y z))
                     (additive .add (mul x y) (mul x z)) )

def ring_mul_unit_right (X : Type) (R : CommRing X) (x : X)
  : Id X (R .mul x (R .one)) x
  ≔ calc
  R .mul x (R .one)
  = R .mul (R .one) x
      by R .mul_comm x (R .one)
  = x
      by R .mul_unit_left x ∎

def ring_mul_add_right (X : Type) (R : CommRing X) (x y z : X)
  : Id X (R .mul (R .additive .add x y) z)
      (R .additive .add (R .mul x z) (R .mul y z))
  ≔ calc
  R .mul (R .additive .add x y) z
  = R .mul z (R .additive .add x y)
      by R .mul_comm (R .additive .add x y) z
  = R .additive .add (R .mul z x) (R .mul z y)
      by R .mul_add_left z x y
  = R .additive .add (R .mul x z) (R .mul y z)
      by refl (R .additive .add) (R .mul_comm z x) (R .mul_comm z y) ∎

def ring_mul_zero_right (X : Type) (R : CommRing X) (x : X)
  : Id X (R .mul x (R .additive .zero)) (R .additive .zero)
  ≔
  let A ≔ R .additive in
  inv X (A .zero) (R .mul x (A .zero))
    (group_add_cancel_left X A (R .mul x (A .zero)) (A .zero)
       (R .mul x (A .zero))
       (calc
          A .add (R .mul x (A .zero)) (A .zero)
          = R .mul x (A .zero)
              by group_unit_right X A (R .mul x (A .zero))
          = R .mul x (A .add (A .zero) (A .zero))
              by ← ap (R .mul x) (A .unit_left (A .zero))
          = A .add (R .mul x (A .zero)) (R .mul x (A .zero))
              by R .mul_add_left x (A .zero) (A .zero) ∎))

def ring_mul_zero_left (X : Type) (R : CommRing X) (x : X)
  : Id X (R .mul (R .additive .zero) x) (R .additive .zero)
  ≔ cat X (R .mul (R .additive .zero) x) (R .mul x (R .additive .zero))
      (R .additive .zero) (R .mul_comm (R .additive .zero) x)
      (ring_mul_zero_right X R x)

def ring_mul_neg_right (X : Type) (R : CommRing X) (x y : X)
  : Id X (R .mul x (R .additive .neg y)) (R .additive .neg (R .mul x y))
  ≔
  let A ≔ R .additive in
  group_neg_unique X A (R .mul x (A .neg y)) (R .mul x y)
    (calc
       A .add (R .mul x (A .neg y)) (R .mul x y)
       = R .mul x (A .add (A .neg y) y)
           by ← R .mul_add_left x (A .neg y) y
       = R .mul x (A .zero)
           by ap (R .mul x) (A .inverse_left y)
       = A .zero
           by ring_mul_zero_right X R x ∎)

def ring_mul_neg_left (X : Type) (R : CommRing X) (x y : X)
  : Id X (R .mul (R .additive .neg x) y) (R .additive .neg (R .mul x y))
  ≔ calc
  R .mul (R .additive .neg x) y
  = R .mul y (R .additive .neg x)
      by R .mul_comm (R .additive .neg x) y
  = R .additive .neg (R .mul y x)
      by ring_mul_neg_right X R y x
  = R .additive .neg (R .mul x y)
      by ap (R .additive .neg) (R .mul_comm y x) ∎

def ring_mul_right_comm (X : Type) (R : CommRing X) (a b c : X)
  : Id X (R .mul (R .mul a b) c) (R .mul (R .mul a c) b)
  ≔ calc
  R .mul (R .mul a b) c
  = R .mul a (R .mul b c)
      by R .mul_assoc a b c
  = R .mul a (R .mul c b)
      by ap (R .mul a) (R .mul_comm b c)
  = R .mul (R .mul a c) b
      by ← R .mul_assoc a c b ∎

def ring_mul_interchange (X : Type) (R : CommRing X) (a b c d : X)
  : Id X (R .mul (R .mul a b) (R .mul c d))
      (R .mul (R .mul a c) (R .mul b d))
  ≔ calc
  R .mul (R .mul a b) (R .mul c d)
  = R .mul a (R .mul b (R .mul c d))
      by R .mul_assoc a b (R .mul c d)
  = R .mul a (R .mul (R .mul b c) d)
      by ← ap (R .mul a) (R .mul_assoc b c d)
  = R .mul a (R .mul (R .mul c b) d)
      by ap (z ↦ R .mul a (R .mul z d)) (R .mul_comm b c)
  = R .mul a (R .mul c (R .mul b d))
      by ap (R .mul a) (R .mul_assoc c b d)
  = R .mul (R .mul a c) (R .mul b d)
      by ← R .mul_assoc a c (R .mul b d) ∎

{` (a − b) c = a c − b c. `}
def ring_mul_sub_right (X : Type) (R : CommRing X) (a b c : X)
  : Id X (R .mul (R .additive .add a (R .additive .neg b)) c)
      (R .additive .add (R .mul a c) (R .additive .neg (R .mul b c)))
  ≔ calc
  R .mul (R .additive .add a (R .additive .neg b)) c
  = R .additive .add (R .mul a c) (R .mul (R .additive .neg b) c)
      by ring_mul_add_right X R a (R .additive .neg b) c
  = R .additive .add (R .mul a c) (R .additive .neg (R .mul b c))
      by ap (R .additive .add (R .mul a c)) (ring_mul_neg_left X R b c) ∎

{` (a − b) (c − d) = (a c + b d) − (a d + b c). `}
def ring_mul_sub_sub (X : Type) (R : CommRing X) (a b c d : X)
  : Id X
      (R .mul (R .additive .add a (R .additive .neg b))
         (R .additive .add c (R .additive .neg d)))
      (R
       .additive
       .add (R .additive .add (R .mul a c) (R .mul b d))
         (R .additive .neg (R .additive .add (R .mul a d) (R .mul b c))))
  ≔
  let A ≔ R .additive in
  let s ≔ A .add a (A .neg b) in
  let p ≔ A .add (R .mul a c) (A .neg (R .mul b c)) in
  calc
    R .mul s (A .add c (A .neg d))
    = A .add (R .mul s c) (R .mul s (A .neg d))
        by R .mul_add_left s c (A .neg d)
    = A .add p (R .mul s (A .neg d))
        by ap (z ↦ A .add z (R .mul s (A .neg d)))
             (ring_mul_sub_right X R a b c)
    = A .add p (A .neg (R .mul s d))
        by ap (A .add p) (ring_mul_neg_right X R s d)
    = A .add p (A .neg (A .add (R .mul a d) (A .neg (R .mul b d))))
        by ap (z ↦ A .add p (A .neg z)) (ring_mul_sub_right X R a b d)
    = A .add p
        (A .add (A .neg (R .mul a d)) (A .neg (A .neg (R .mul b d))))
        by ap (A .add p)
             (group_neg_add X A (R .mul a d) (A .neg (R .mul b d)))
    = A .add p (A .add (A .neg (R .mul a d)) (R .mul b d))
        by ap (z ↦ A .add p (A .add (A .neg (R .mul a d)) z))
             (group_neg_neg X A (R .mul b d))
    = A .add (A .add (R .mul a c) (R .mul b d))
        (A .add (A .neg (R .mul a d)) (A .neg (R .mul b c)))
        by group_add_swap X A (R .mul a c) (A .neg (R .mul b c))
             (A .neg (R .mul a d)) (R .mul b d)
    = A .add (A .add (R .mul a c) (R .mul b d))
        (A .neg (A .add (R .mul a d) (R .mul b c)))
        by ← ap (A .add (A .add (R .mul a c) (R .mul b d)))
               (group_neg_add X A (R .mul a d) (R .mul b c)) ∎

{` Orders. `}
def RingOrder (X : Type) (R : CommRing X) : Type ≔ sig (
  lt : X → X → Type,
  lt_prop : (x y : X) → IsProp (lt x y),
  lt_irrefl : (x : X) → lt x x → Empty,
  lt_trans : (x y z : X) → lt x y → lt y z → lt x z,
  lt_add : (x y z : X) → lt x y
           → lt (R .additive .add x z) (R .additive .add y z),
  zero_lt_one : lt (R .additive .zero) (R .one),
  mul_pos : (x y : X) → lt (R .additive .zero) x → lt (R .additive .zero) y
            → lt (R .additive .zero) (R .mul x y) )

def OrderedCommRing (X : Type) : Type ≔ sig (
  ring : CommRing X,
  order : RingOrder X ring )

def Trichotomous (X : Type) (lt : X → X → Type) : Type
  ≔ (x y : X) → Sum (lt x y) (Sum (Id X x y) (lt y x))

def order_lt_rw (X : Type) (R : CommRing X) (O : RingOrder X R)
  (x x' y y' : X) (ex : Id X x x') (ey : Id X y y') (h : O .lt x y)
  : O .lt x' y'
  ≔ refl (O .lt) ex ey .trr h

def order_lt_add_pos (X : Type) (R : CommRing X) (O : RingOrder X R)
  (x q : X) (h : O .lt (R .additive .zero) q)
  : O .lt x (R .additive .add x q)
  ≔ order_lt_rw X R O (R .additive .add (R .additive .zero) x) x
      (R .additive .add q x) (R .additive .add x q)
      (R .additive .unit_left x) (R .additive .comm q x)
      (O .lt_add (R .additive .zero) q x h)

def order_pos_add (X : Type) (R : CommRing X) (O : RingOrder X R) (a b : X)
  (ha : O .lt (R .additive .zero) a) (hb : O .lt (R .additive .zero) b)
  : O .lt (R .additive .zero) (R .additive .add a b)
  ≔ O .lt_trans (R .additive .zero) a (R .additive .add a b) ha
      (order_lt_add_pos X R O a b hb)

def order_pos_from_lt (X : Type) (R : CommRing X) (O : RingOrder X R)
  (x y : X) (h : O .lt x y)
  : O .lt (R .additive .zero) (R .additive .add y (R .additive .neg x))
  ≔ order_lt_rw X R O (R .additive .add x (R .additive .neg x))
      (R .additive .zero) (R .additive .add y (R .additive .neg x))
      (R .additive .add y (R .additive .neg x))
      (group_inverse_right X (R .additive) x)
      (refl (R .additive .add y (R .additive .neg x)))
      (O .lt_add x y (R .additive .neg x) h)

def order_lt_from_pos (X : Type) (R : CommRing X) (O : RingOrder X R)
  (x y : X)
  (h : O .lt (R .additive .zero) (R .additive .add y (R .additive .neg x)))
  : O .lt x y
  ≔ order_lt_rw X R O (R .additive .add (R .additive .zero) x) x
      (R .additive .add (R .additive .add y (R .additive .neg x)) x) y
      (R .additive .unit_left x) (group_sub_add_cancel X (R .additive) y x)
      (O .lt_add (R .additive .zero)
         (R .additive .add y (R .additive .neg x)) x h)

{` A factor r that has a positive s with r s = 1 cancels: if a r < b r
then 0 < (b − a) r, so 0 < (b − a) r s = b − a. `}
def order_lt_from_mul_lt (X : Type) (R : CommRing X) (O : RingOrder X R)
  (a b r s : X) (rs : Id X (R .mul r s) (R .one))
  (hs : O .lt (R .additive .zero) s) (h : O .lt (R .mul a r) (R .mul b r))
  : O .lt a b
  ≔
  let A ≔ R .additive in
  let d ≔ A .add b (A .neg a) in
  order_lt_from_pos X R O a b
    (order_lt_rw X R O (A .zero) (A .zero) (R .mul (R .mul d r) s) d
       (refl (A .zero))
       (calc
          R .mul (R .mul d r) s
          = R .mul d (R .mul r s)
              by R .mul_assoc d r s
          = R .mul d (R .one)
              by ap (R .mul d) rs
          = d
              by ring_mul_unit_right X R d ∎)
       (O .mul_pos (R .mul d r) s
          (order_lt_rw X R O (A .zero) (A .zero)
             (A .add (R .mul b r) (A .neg (R .mul a r))) (R .mul d r)
             (refl (A .zero))
             (inv X (R .mul d r)
                (A .add (R .mul b r) (A .neg (R .mul a r)))
                (ring_mul_sub_right X R b a r))
             (order_pos_from_lt X R O (R .mul a r) (R .mul b r) h)) hs))

{` If a + d < b + c then a − c < b − d. `}
def order_lt_sub_swap (X : Type) (R : CommRing X) (O : RingOrder X R)
  (a b c d : X) (h : O .lt (R .additive .add a d) (R .additive .add b c))
  : O .lt (R .additive .add a (R .additive .neg c))
      (R .additive .add b (R .additive .neg d))
  ≔
  let A ≔ R .additive in
  let n ≔ A .add (A .neg c) (A .neg d) in
  order_lt_rw X R O (A .add (A .add a d) n) (A .add a (A .neg c))
    (A .add (A .add b c) n) (A .add b (A .neg d))
    (calc
       A .add (A .add a d) n
       = A .add (A .add a (A .neg c)) (A .add d (A .neg d))
           by group_add_interchange X A a d (A .neg c) (A .neg d)
       = A .add (A .add a (A .neg c)) (A .zero)
           by ap (A .add (A .add a (A .neg c))) (group_inverse_right X A d)
       = A .add a (A .neg c)
           by group_unit_right X A (A .add a (A .neg c)) ∎)
    (calc
       A .add (A .add b c) n
       = A .add (A .add b (A .neg d)) (A .add (A .neg c) c)
           by group_add_swap X A b c (A .neg c) (A .neg d)
       = A .add (A .add b (A .neg d)) (A .zero)
           by ap (A .add (A .add b (A .neg d))) (A .inverse_left c)
       = A .add b (A .neg d)
           by group_unit_right X A (A .add b (A .neg d)) ∎)
    (O .lt_add (A .add a d) (A .add b c) n h)

{` The integers. `}
def int_group : AbelianGroup Int ≔ (
  is_set ≔ int_is_set,
  add ≔ int_add,
  zero ≔ pos. 0,
  neg ≔ int_neg,
  unit_left ≔ int_add_zero_left,
  inverse_left ≔ int_add_neg_left,
  assoc ≔ int_add_assoc,
  comm ≔ int_add_comm)

def int_comm_ring : CommRing Int ≔ (
  additive ≔ int_group,
  one ≔ pos. 1,
  mul ≔ int_mul,
  mul_assoc ≔ int_mul_assoc,
  mul_comm ≔ int_mul_comm,
  mul_unit_left ≔ int_mul_one_left,
  mul_add_left ≔ int_mul_add)

def int_ring_order : RingOrder Int int_comm_ring ≔ (
  lt ≔ IntLt,
  lt_prop ≔ int_lt_prop,
  lt_irrefl ≔ int_lt_irrefl,
  lt_trans ≔ int_lt_trans,
  lt_add ≔ int_lt_add,
  zero_lt_one ≔ int_zero_lt_one,
  mul_pos ≔ int_mul_pos)

def int_ordered_comm_ring : OrderedCommRing Int ≔ (
  ring ≔ int_comm_ring,
  order ≔ int_ring_order)

def int_trichotomous : Trichotomous Int IntLt ≔ int_trichotomy

{` Casts from ℕ and ℤ. `}
def nat_cast (X : Type) (R : CommRing X) (n : Nat) : X ≔ match n [
| zero. ↦ R .additive .zero
| suc. n ↦ R .additive .add (nat_cast X R n) (R .one)]

def nat_cast_add (X : Type) (R : CommRing X) (m n : Nat)
  : Id X (nat_cast X R (nat_add m n))
      (R .additive .add (nat_cast X R m) (nat_cast X R n))
  ≔ match n [
| zero. ↦
    inv X (R .additive .add (nat_cast X R m) (R .additive .zero))
      (nat_cast X R m) (group_unit_right X (R .additive) (nat_cast X R m))
| suc. n ↦ calc
    R .additive .add (nat_cast X R (nat_add m n)) (R .one)
    = R
      .additive
      .add (R .additive .add (nat_cast X R m) (nat_cast X R n)) (R .one)
        by ap (z ↦ R .additive .add z (R .one)) (nat_cast_add X R m n)
    = R
      .additive
      .add (nat_cast X R m) (R .additive .add (nat_cast X R n) (R .one))
        by R .additive .assoc (nat_cast X R m) (nat_cast X R n) (R .one) ∎]

def nat_cast_mul (X : Type) (R : CommRing X) (m n : Nat)
  : Id X (nat_cast X R (nat_mul m n))
      (R .mul (nat_cast X R m) (nat_cast X R n))
  ≔ match n [
| zero. ↦
    inv X (R .mul (nat_cast X R m) (R .additive .zero)) (R .additive .zero)
      (ring_mul_zero_right X R (nat_cast X R m))
| suc. n ↦
    let A ≔ R .additive in
    let c ≔ nat_cast X R m in
    calc
      nat_cast X R (nat_add (nat_mul m n) m)
      = A .add (nat_cast X R (nat_mul m n)) c
          by nat_cast_add X R (nat_mul m n) m
      = A .add (R .mul c (nat_cast X R n)) c
          by ap (z ↦ A .add z c) (nat_cast_mul X R m n)
      = A .add (R .mul c (nat_cast X R n)) (R .mul c (R .one))
          by ← ap (A .add (R .mul c (nat_cast X R n)))
                 (ring_mul_unit_right X R c)
      = R .mul c (A .add (nat_cast X R n) (R .one))
          by ← R .mul_add_left c (nat_cast X R n) (R .one) ∎]

def int_cast (X : Type) (R : CommRing X) (z : Int) : X ≔ match z [
| pos. n ↦ nat_cast X R n
| negsuc. n ↦ R .additive .neg (nat_cast X R (suc. n))]

def int_cast_sub_nat (X : Type) (R : CommRing X) (m n : Nat)
  : Id X (int_cast X R (sub_nat m n))
      (R
       .additive
       .add (nat_cast X R m) (R .additive .neg (nat_cast X R n)))
  ≔ match n [
| zero. ↦ calc
    nat_cast X R m
    = R .additive .add (nat_cast X R m) (R .additive .zero)
        by ← group_unit_right X (R .additive) (nat_cast X R m)
    = R
      .additive
      .add (nat_cast X R m) (R .additive .neg (R .additive .zero))
        by ← ap (R .additive .add (nat_cast X R m))
               (group_neg_zero X (R .additive)) ∎
| suc. n ↦ match m [
  | zero. ↦
      inv X
        (R
         .additive
         .add (R .additive .zero)
           (R .additive .neg (nat_cast X R (suc. n))))
        (R .additive .neg (nat_cast X R (suc. n)))
        (R .additive .unit_left (R .additive .neg (nat_cast X R (suc. n))))
  | suc. m ↦ calc
      int_cast X R (sub_nat m n)
      = R
        .additive
        .add (nat_cast X R m) (R .additive .neg (nat_cast X R n))
          by int_cast_sub_nat X R m n
      = R
        .additive
        .add (R .additive .add (nat_cast X R m) (R .one))
          (R .additive .neg (R .additive .add (nat_cast X R n) (R .one)))
          by ← group_add_sub_cancel_right X (R .additive) (nat_cast X R m)
                 (nat_cast X R n) (R .one) ∎]]

def int_cast_parts (X : Type) (R : CommRing X) (z : Int)
  : Id X (int_cast X R z)
      (R
       .additive
       .add (nat_cast X R (plus_part z))
         (R .additive .neg (nat_cast X R (minus_part z))))
  ≔ calc
  int_cast X R z
  = int_cast X R (sub_nat (plus_part z) (minus_part z))
      by ← ap (int_cast X R) (sub_nat_parts z)
  = R
    .additive
    .add (nat_cast X R (plus_part z))
      (R .additive .neg (nat_cast X R (minus_part z)))
      by int_cast_sub_nat X R (plus_part z) (minus_part z) ∎

def int_cast_add (X : Type) (R : CommRing X) (z w : Int)
  : Id X (int_cast X R (int_add z w))
      (R .additive .add (int_cast X R z) (int_cast X R w))
  ≔
  let A ≔ R .additive in
  let c ≔ nat_cast X R in
  calc
    int_cast X R (int_add z w)
    = A .add (c (nat_add (plus_part z) (plus_part w)))
        (A .neg (c (nat_add (minus_part z) (minus_part w))))
        by int_cast_sub_nat X R (nat_add (plus_part z) (plus_part w))
             (nat_add (minus_part z) (minus_part w))
    = A .add (A .add (c (plus_part z)) (c (plus_part w)))
        (A .neg (A .add (c (minus_part z)) (c (minus_part w))))
        by refl (A .add) (nat_cast_add X R (plus_part z) (plus_part w))
             (ap (A .neg) (nat_cast_add X R (minus_part z) (minus_part w)))
    = A .add (A .add (c (plus_part z)) (A .neg (c (minus_part z))))
        (A .add (c (plus_part w)) (A .neg (c (minus_part w))))
        by group_add_sub_interchange X A (c (plus_part z))
             (c (plus_part w)) (c (minus_part z)) (c (minus_part w))
    = A .add (int_cast X R z) (int_cast X R w)
        by ← refl (A .add) (int_cast_parts X R z) (int_cast_parts X R w) ∎

def int_cast_neg (X : Type) (R : CommRing X) (z : Int)
  : Id X (int_cast X R (int_neg z)) (R .additive .neg (int_cast X R z))
  ≔ group_hom_neg Int X int_group (R .additive) (int_cast X R)
      (int_cast_add X R) z

def int_cast_mul (X : Type) (R : CommRing X) (z w : Int)
  : Id X (int_cast X R (int_mul z w))
      (R .mul (int_cast X R z) (int_cast X R w))
  ≔
  let A ≔ R .additive in
  let c ≔ nat_cast X R in
  let zp ≔ plus_part z in
  let zm ≔ minus_part z in
  let wp ≔ plus_part w in
  let wm ≔ minus_part w in
  calc
    int_cast X R (int_mul z w)
    = A .add (c (nat_add (nat_mul zp wp) (nat_mul zm wm)))
        (A .neg (c (nat_add (nat_mul zp wm) (nat_mul zm wp))))
        by int_cast_sub_nat X R (nat_add (nat_mul zp wp) (nat_mul zm wm))
             (nat_add (nat_mul zp wm) (nat_mul zm wp))
    = A .add (A .add (c (nat_mul zp wp)) (c (nat_mul zm wm)))
        (A .neg (A .add (c (nat_mul zp wm)) (c (nat_mul zm wp))))
        by refl (A .add) (nat_cast_add X R (nat_mul zp wp) (nat_mul zm wm))
             (ap (A .neg)
                (nat_cast_add X R (nat_mul zp wm) (nat_mul zm wp)))
    = A .add (A .add (R .mul (c zp) (c wp)) (R .mul (c zm) (c wm)))
        (A .neg (A .add (R .mul (c zp) (c wm)) (R .mul (c zm) (c wp))))
        by refl (A .add)
             (refl (A .add) (nat_cast_mul X R zp wp)
                (nat_cast_mul X R zm wm))
             (ap (A .neg)
                (refl (A .add) (nat_cast_mul X R zp wm)
                   (nat_cast_mul X R zm wp)))
    = R .mul (A .add (c zp) (A .neg (c zm)))
        (A .add (c wp) (A .neg (c wm)))
        by ← ring_mul_sub_sub X R (c zp) (c zm) (c wp) (c wm)
    = R .mul (int_cast X R z) (int_cast X R w)
        by ← refl (R .mul) (int_cast_parts X R z) (int_cast_parts X R w) ∎

def int_cast_one (X : Type) (R : CommRing X)
  : Id X (int_cast X R (pos. 1)) (R .one)
  ≔ R .additive .unit_left (R .one)

{` Uniqueness: a map h from ℤ that preserves sums and sends 1 to 1 sends
n + 1 to h n + 1 and the negatives to negatives, so it is int_cast. `}
def int_cast_unique_pos (X : Type) (R : CommRing X) (h : Int → X)
  (h_add : (z w : Int)
           → Id X (h (int_add z w)) (R .additive .add (h z) (h w)))
  (h_one : Id X (h (pos. 1)) (R .one)) (n : Nat)
  : Id X (h (pos. n)) (nat_cast X R n)
  ≔ match n [
| zero. ↦ group_hom_zero Int X int_group (R .additive) h h_add
| suc. n ↦ calc
    h (pos. (suc. n))
    = R .additive .add (h (pos. n)) (h (pos. 1))
        by h_add (pos. n) (pos. 1)
    = R .additive .add (nat_cast X R n) (R .one)
        by refl (R .additive .add)
             (int_cast_unique_pos X R h h_add h_one n) h_one ∎]

def int_cast_unique (X : Type) (R : CommRing X) (h : Int → X)
  (h_add : (z w : Int)
           → Id X (h (int_add z w)) (R .additive .add (h z) (h w)))
  (h_one : Id X (h (pos. 1)) (R .one)) (z : Int)
  : Id X (h z) (int_cast X R z)
  ≔ match z [
| pos. n ↦ int_cast_unique_pos X R h h_add h_one n
| negsuc. n ↦ calc
    h (int_neg (pos. (suc. n)))
    = R .additive .neg (h (pos. (suc. n)))
        by group_hom_neg Int X int_group (R .additive) h h_add
             (pos. (suc. n))
    = R .additive .neg (nat_cast X R (suc. n))
        by ap (R .additive .neg)
             (int_cast_unique_pos X R h h_add h_one (suc. n)) ∎]

{` Ring homomorphisms: maps that preserve sums and products and send 1
to 1, with these laws as fields. `}
def RingHom (X : Type) (R : CommRing X) (Y : Type) (S : CommRing Y) : Type
  ≔ sig (
  map : X → Y,
  map_add : (x y : X)
            → Id Y (map (R .additive .add x y))
                (S .additive .add (map x) (map y)),
  map_mul : (x y : X) → Id Y (map (R .mul x y)) (S .mul (map x) (map y)),
  map_one : Id Y (map (R .one)) (S .one) )

{` Two homomorphisms are identified as soon as their maps are. An
identification of homomorphisms is one of their maps together with
identifications of the laws over it, and those are squares in the
target, which is a set, so they fill. `}
def ring_hom_id_from_map (X : Type) (R : CommRing X) (Y : Type)
  (S : CommRing Y) (f g : RingHom X R Y S)
  (e : Id (X → Y) (f .map) (g .map))
  : Id (RingHom X R Y S) f g
  ≔
  let s ≔ S .additive .is_set in
  (e,
   x y ⤇
     is_set_square Y s (f .map (R .additive .add x.0 y.0))
       (g .map (R .additive .add x.1 y.1))
       (S .additive .add (f .map x.0) (f .map y.0))
       (S .additive .add (g .map x.1) (g .map y.1))
       (e (refl (R .additive .add) x.2 y.2))
       (refl (S .additive .add) (e x.2) (e y.2)) (f .map_add x.0 y.0)
       (g .map_add x.1 y.1),
   x y ⤇
     is_set_square Y s (f .map (R .mul x.0 y.0)) (g .map (R .mul x.1 y.1))
       (S .mul (f .map x.0) (f .map y.0))
       (S .mul (g .map x.1) (g .map y.1)) (e (refl (R .mul) x.2 y.2))
       (refl (S .mul) (e x.2) (e y.2)) (f .map_mul x.0 y.0)
       (g .map_mul x.1 y.1),
   is_set_square Y s (f .map (R .one)) (g .map (R .one)) (S .one) (S .one)
     (e (refl (R .one))) (refl (S .one)) (f .map_one) (g .map_one))

def ring_hom_identity (X : Type) (R : CommRing X) : RingHom X R X R ≔ (
  map ≔ x ↦ x,
  map_add ≔ x y ↦ refl (R .additive .add x y),
  map_mul ≔ x y ↦ refl (R .mul x y),
  map_one ≔ refl (R .one))

{` ℤ is initial among commutative rings: the ring homomorphisms from ℤ to
any commutative ring form a contractible type, centred at int_cast. Any
other one has the same map, by int_cast_unique and function
extensionality, and so is identified with it. `}
def int_ring_hom (Y : Type) (S : CommRing Y)
  : RingHom Int int_comm_ring Y S
  ≔ (
  map ≔ int_cast Y S,
  map_add ≔ int_cast_add Y S,
  map_mul ≔ int_cast_mul Y S,
  map_one ≔ int_cast_one Y S)

def int_ring_hom_contr (Y : Type) (S : CommRing Y)
  : Contr (RingHom Int int_comm_ring Y S)
  ≔ (
  centre ≔ int_ring_hom Y S,
  contract ≔ f ↦
    ring_hom_id_from_map Int int_comm_ring Y S f (int_ring_hom Y S)
      (funext Int Y (f .map) (int_cast Y S)
         (int_cast_unique Y S (f .map) (f .map_add) (f .map_one))))

{` Casts and the order: the cast of a successor is positive, and so is
the cast of a natural number plus a positive element. `}
def order_pos_nat_cast_suc (X : Type) (R : CommRing X) (O : RingOrder X R)
  (n : Nat)
  : O .lt (R .additive .zero) (nat_cast X R (suc. n))
  ≔ match n [
| zero. ↦
    order_lt_rw X R O (R .additive .zero) (R .additive .zero) (R .one)
      (R .additive .add (R .additive .zero) (R .one))
      (refl (R .additive .zero))
      (inv X (R .additive .add (R .additive .zero) (R .one)) (R .one)
         (R .additive .unit_left (R .one))) (O .zero_lt_one)
| suc. n ↦
    order_pos_add X R O (nat_cast X R (suc. n)) (R .one)
      (order_pos_nat_cast_suc X R O n) (O .zero_lt_one)]

def order_pos_add_nat_cast (X : Type) (R : CommRing X) (O : RingOrder X R)
  (m : Nat) (p : X) (hp : O .lt (R .additive .zero) p)
  : O .lt (R .additive .zero) (R .additive .add (nat_cast X R m) p)
  ≔ match m [
| zero. ↦
    order_lt_rw X R O (R .additive .zero) (R .additive .zero) p
      (R .additive .add (R .additive .zero) p) (refl (R .additive .zero))
      (inv X (R .additive .add (R .additive .zero) p) p
         (R .additive .unit_left p)) hp
| suc. m ↦
    order_lt_rw X R O (R .additive .zero) (R .additive .zero)
      (R .additive .add (R .additive .add (nat_cast X R m) p) (R .one))
      (R .additive .add (R .additive .add (nat_cast X R m) (R .one)) p)
      (refl (R .additive .zero))
      (group_add_right_comm X (R .additive) (nat_cast X R m) p (R .one))
      (order_pos_add X R O (R .additive .add (nat_cast X R m) p) (R .one)
         (order_pos_add_nat_cast X R O m p hp) (O .zero_lt_one))]
