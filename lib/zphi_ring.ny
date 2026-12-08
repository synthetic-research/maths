{` The quadratic integers ℤ[φ] as an ordered commutative ring, and their
embedding into any ordered commutative ring with a root of x² = x + 1
greater than 1.

ℤ[φ] is a commutative ring (zphi_comm_ring) whose carrier is a set, as
pairs of integers are. Its order is decided: zphi_ltb x y is the boolean
of the decision zphi_lt_dec between ZPhiLt x y and ZPhiLe y x, and the
order of the instance is IsTrue (zphi_ltb x y), a proposition with maps
both ways to the certificates ZPhiLt x y (zphi_lt_from_ltb,
zphi_ltb_from_lt). The certificates stay available for computation.
With it ℤ[φ] is an ordered commutative ring (zphi_ordered_comm_ring)
with a linear order (zphi_trichotomous).

Let R be a commutative ring and r an element. The map
a + b φ ↦ a + b r (zphi_eval) preserves sums and sends 1 to 1 and φ to
r; if r² = r + 1 it preserves products too (zphi_eval_add,
zphi_eval_one, zphi_eval_phi, zphi_eval_mul). It is the only map with
these properties (zphi_eval_unique): such a map g sends a + b φ to
g a + g b · r, and g restricted to ℤ is int_cast.

So when r² = r + 1, ℤ[φ] is the commutative ring generated freely by a
root of x² = x + 1: the ring homomorphisms from ℤ[φ] to R paired with
an identification of their value at φ with r form a contractible type,
centred at zphi_eval (zphi_ring_hom_contr). The condition on φ cannot
be dropped: conjugation is a ring homomorphism from ℤ[φ] to itself
besides the identity (zphi_star_ring_hom), so the ring homomorphisms
from ℤ[φ] to itself alone do not form a contractible type
(no_zphi_ring_hom_contr).

If moreover R is ordered and 1 < r, the map preserves and reflects the
order (zphi_eval_lt, zphi_lt_from_eval_lt) and is injective
(zphi_id_from_eval_id). Neither completeness nor the Archimedean
property is assumed, and the order of R need not be linear. A
certificate for x < y is an exponent k with φᵏ u < φᵏ v coordinatewise,
for u and v the natural-number pairs that x⁺ + y⁻ and y⁺ + x⁻ define.
Evaluating at r, a coordinatewise comparison of natural-number pairs
becomes a strict inequality in R (np_eval_lt_from_clt), as natural
numbers are sums of 1 and 0 < r. The factor rᵏ cancels
(np_eval_lt_from_phi_pow), because r (r − 1) = 1 (golden_inverse) and
0 < r − 1. Differences then give ev x < ev y. Reflection and
injectivity use the trichotomy of ℤ[φ], not of R. Under the map the
conjugate a + b φ* = (a + b) − b φ goes to a + b (1 − r)
(zphi_eval_star).

When the order of R is linear, a positive root of x² = x + 1 is greater
than 1 (golden_one_lt_from_pos), so there 0 < r suffices for the order
to be preserved and reflected (zphi_eval_lt_linear,
zphi_lt_from_eval_lt_linear). `}

import "prelude"
import "id"
import "hlevel"
import "nat"
import "arith"
import "bool"
import "int"
import "golden"
import "zphi"
import "group"
import "ring"

def zphi_group : AbelianGroup ZPhi ≔ (
  is_set ≔ prod_is_set Int Int int_is_set int_is_set,
  add ≔ zphi_add,
  zero ≔ zphi_zero,
  neg ≔ zphi_neg,
  unit_left ≔ x ↦
    cat ZPhi (zphi_add zphi_zero x) (zphi_add x zphi_zero) x
      (zphi_add_comm zphi_zero x) (zphi_add_zero x),
  inverse_left ≔ x ↦
    cat ZPhi (zphi_add (zphi_neg x) x) (zphi_add x (zphi_neg x)) zphi_zero
      (zphi_add_comm (zphi_neg x) x) (zphi_add_neg x),
  assoc ≔ zphi_add_assoc,
  comm ≔ zphi_add_comm)

def zphi_comm_ring : CommRing ZPhi ≔ (
  additive ≔ zphi_group,
  one ≔ zphi_one,
  mul ≔ zphi_mul,
  mul_assoc ≔ zphi_mul_assoc,
  mul_comm ≔ zphi_mul_comm,
  mul_unit_left ≔ x ↦
    cat ZPhi (zphi_mul zphi_one x) (zphi_mul x zphi_one) x
      (zphi_mul_comm zphi_one x) (zphi_mul_one x),
  mul_add_left ≔ zphi_mul_add)

{` The decided order. `}
def zphi_ltb (x y : ZPhi) : Bool
  ≔ decide (ZPhiLt x y) (ZPhiLe y x) (zphi_lt_dec x y)

def zphi_lt_from_ltb (x y : ZPhi) (h : IsTrue (zphi_ltb x y)) : ZPhiLt x y
  ≔ decide_sound (ZPhiLt x y) (ZPhiLe y x) (zphi_lt_dec x y) h

def zphi_ltb_from_lt (x y : ZPhi) (h : ZPhiLt x y) : IsTrue (zphi_ltb x y)
  ≔ decide_complete (ZPhiLt x y) (ZPhiLe y x) (zphi_lt_dec x y) h
      (k h' ↦ zphi_lt_le_absurd x y h' k)

def zphi_ring_order : RingOrder ZPhi zphi_comm_ring ≔ (
  lt ≔ x y ↦ IsTrue (zphi_ltb x y),
  lt_prop ≔ x y ↦ is_true_prop (zphi_ltb x y),
  lt_irrefl ≔ x h ↦ zphi_lt_irrefl x (zphi_lt_from_ltb x x h),
  lt_trans ≔ x y z h k ↦
    zphi_ltb_from_lt x z
      (zphi_lt_trans x y z (zphi_lt_from_ltb x y h)
         (zphi_lt_from_ltb y z k)),
  lt_add ≔ x y z h ↦
    zphi_ltb_from_lt (zphi_add x z) (zphi_add y z)
      (zphi_lt_add x y z z (zphi_lt_from_ltb x y h) (zphi_le_refl z)),
  zero_lt_one ≔ zphi_ltb_from_lt zphi_zero zphi_one zphi_zero_lt_one,
  mul_pos ≔ x y hx hy ↦
    zphi_ltb_from_lt zphi_zero (zphi_mul x y)
      (zphi_mul_pos x y (zphi_lt_from_ltb zphi_zero x hx)
         (zphi_lt_from_ltb zphi_zero y hy)))

def zphi_ordered_comm_ring : OrderedCommRing ZPhi ≔ (
  ring ≔ zphi_comm_ring,
  order ≔ zphi_ring_order)

def zphi_trichotomous : Trichotomous ZPhi (x y ↦ IsTrue (zphi_ltb x y))
  ≔ x y ↦ match zphi_trichotomy x y [
| inl. h ↦ inl. (zphi_ltb_from_lt x y h)
| inr. t ↦ match t [
  | inl. e ↦ inr. (inl. e)
  | inr. h ↦ inr. (inr. (zphi_ltb_from_lt y x h))]]

def zphi_le_from_not_lt (x y : ZPhi) (h : Not (ZPhiLt y x)) : ZPhiLe x y
  ≔ match zphi_le_dec x y [
| inl. k ↦ k
| inr. k ↦ absurd (ZPhiLe x y) (h k)]

{` Evaluation at r. `}
def zphi_eval (X : Type) (R : CommRing X) (r : X) (x : ZPhi) : X
  ≔ R
      .additive
      .add (int_cast X R (x .fst)) (R .mul (int_cast X R (x .snd)) r)

def zphi_eval_add (X : Type) (R : CommRing X) (r : X) (x y : ZPhi)
  : Id X (zphi_eval X R r (zphi_add x y))
      (R .additive .add (zphi_eval X R r x) (zphi_eval X R r y))
  ≔
  let A ≔ R .additive in
  let c ≔ int_cast X R in
  calc
    A .add (c (int_add (x .fst) (y .fst)))
      (R .mul (c (int_add (x .snd) (y .snd))) r)
    = A .add (A .add (c (x .fst)) (c (y .fst)))
        (R .mul (A .add (c (x .snd)) (c (y .snd))) r)
        by refl (A .add) (int_cast_add X R (x .fst) (y .fst))
             (refl (R .mul) (int_cast_add X R (x .snd) (y .snd)) (refl r))
    = A .add (A .add (c (x .fst)) (c (y .fst)))
        (A .add (R .mul (c (x .snd)) r) (R .mul (c (y .snd)) r))
        by ap (A .add (A .add (c (x .fst)) (c (y .fst))))
             (ring_mul_add_right X R (c (x .snd)) (c (y .snd)) r)
    = A .add (A .add (c (x .fst)) (R .mul (c (x .snd)) r))
        (A .add (c (y .fst)) (R .mul (c (y .snd)) r))
        by group_add_interchange X A (c (x .fst)) (c (y .fst))
             (R .mul (c (x .snd)) r) (R .mul (c (y .snd)) r) ∎

def zphi_eval_one (X : Type) (R : CommRing X) (r : X)
  : Id X (zphi_eval X R r zphi_one) (R .one)
  ≔
  let A ≔ R .additive in
  calc
    A .add (A .add (A .zero) (R .one)) (R .mul (A .zero) r)
    = A .add (R .one) (A .zero)
        by refl (A .add) (A .unit_left (R .one)) (ring_mul_zero_left X R r)
    = R .one
        by group_unit_right X A (R .one) ∎

def zphi_eval_phi (X : Type) (R : CommRing X) (r : X)
  : Id X (zphi_eval X R r zphi_phi) r
  ≔
  let A ≔ R .additive in
  calc
    A .add (A .zero) (R .mul (A .add (A .zero) (R .one)) r)
    = R .mul (A .add (A .zero) (R .one)) r
        by A .unit_left (R .mul (A .add (A .zero) (R .one)) r)
    = R .mul (R .one) r
        by refl (R .mul) (A .unit_left (R .one)) (refl r)
    = r
        by R .mul_unit_left r ∎

{` (a + b r) (c + d r) = (a c + b d) + ((a d + b c) + b d) r when
r² = r + 1. `}
def golden_mul_expand (X : Type) (R : CommRing X) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one))) (a b c d : X)
  : Id X
      (R .mul (R .additive .add a (R .mul b r))
         (R .additive .add c (R .mul d r)))
      (R
       .additive
       .add (R .additive .add (R .mul a c) (R .mul b d))
         (R .mul
            (R
             .additive
             .add (R .additive .add (R .mul a d) (R .mul b c)) (R .mul b d))
            r))
  ≔
  let A ≔ R .additive in
  let m ≔ R .mul in
  let P ≔ m a c in
  let Q ≔ m b d in
  let U ≔ m (m a d) r in
  let V ≔ m (m b c) r in
  let W ≔ m Q r in
  calc
    m (A .add a (m b r)) (A .add c (m d r))
    = A .add (m (A .add a (m b r)) c) (m (A .add a (m b r)) (m d r))
        by R .mul_add_left (A .add a (m b r)) c (m d r)
    = A .add (A .add P (m (m b r) c))
        (A .add (m a (m d r)) (m (m b r) (m d r)))
        by refl (A .add) (ring_mul_add_right X R a (m b r) c)
             (ring_mul_add_right X R a (m b r) (m d r))
    = A .add (A .add P V) (A .add U (m Q (m r r)))
        by refl (A .add) (ap (A .add P) (ring_mul_right_comm X R b r c))
             (refl (A .add) (inv X U (m a (m d r)) (R .mul_assoc a d r))
                (ring_mul_interchange X R b r d r))
    = A .add (A .add P V) (A .add U (m Q (A .add r (R .one))))
        by ap (z ↦ A .add (A .add P V) (A .add U (m Q z))) r2
    = A .add (A .add P V) (A .add U (A .add W (m Q (R .one))))
        by ap (z ↦ A .add (A .add P V) (A .add U z))
             (R .mul_add_left Q r (R .one))
    = A .add (A .add P V) (A .add U (A .add W Q))
        by ap (z ↦ A .add (A .add P V) (A .add U (A .add W z)))
             (ring_mul_unit_right X R Q)
    = A .add P (A .add V (A .add U (A .add W Q)))
        by A .assoc P V (A .add U (A .add W Q))
    = A .add P (A .add (A .add V U) (A .add W Q))
        by ← ap (A .add P) (A .assoc V U (A .add W Q))
    = A .add P (A .add (A .add U V) (A .add W Q))
        by ap (z ↦ A .add P (A .add z (A .add W Q))) (A .comm V U)
    = A .add P (A .add (A .add (A .add U V) W) Q)
        by ← ap (A .add P) (A .assoc (A .add U V) W Q)
    = A .add P (A .add Q (A .add (A .add U V) W))
        by ap (A .add P) (A .comm (A .add (A .add U V) W) Q)
    = A .add (A .add P Q) (A .add (A .add U V) W)
        by ← A .assoc P Q (A .add (A .add U V) W)
    = A .add (A .add P Q) (A .add (m (A .add (m a d) (m b c)) r) W)
        by ← ap (z ↦ A .add (A .add P Q) (A .add z W))
               (ring_mul_add_right X R (m a d) (m b c) r)
    = A .add (A .add P Q) (m (A .add (A .add (m a d) (m b c)) Q) r)
        by ← ap (A .add (A .add P Q))
               (ring_mul_add_right X R (A .add (m a d) (m b c)) Q r) ∎

def zphi_eval_mul (X : Type) (R : CommRing X) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one))) (x y : ZPhi)
  : Id X (zphi_eval X R r (zphi_mul x y))
      (R .mul (zphi_eval X R r x) (zphi_eval X R r y))
  ≔
  let A ≔ R .additive in
  let m ≔ R .mul in
  let c ≔ int_cast X R in
  let x1 ≔ x .fst in
  let x2 ≔ x .snd in
  let y1 ≔ y .fst in
  let y2 ≔ y .snd in
  calc
    A .add (c (int_add (int_mul x1 y1) (int_mul x2 y2)))
      (m
         (c
            (int_add (int_add (int_mul x1 y2) (int_mul x2 y1))
               (int_mul x2 y2))) r)
    = A .add (A .add (c (int_mul x1 y1)) (c (int_mul x2 y2)))
        (m
           (A .add (c (int_add (int_mul x1 y2) (int_mul x2 y1)))
              (c (int_mul x2 y2))) r)
        by refl (A .add) (int_cast_add X R (int_mul x1 y1) (int_mul x2 y2))
             (refl m
                (int_cast_add X R (int_add (int_mul x1 y2) (int_mul x2 y1))
                   (int_mul x2 y2)) (refl r))
    = A .add (A .add (c (int_mul x1 y1)) (c (int_mul x2 y2)))
        (m
           (A .add (A .add (c (int_mul x1 y2)) (c (int_mul x2 y1)))
              (c (int_mul x2 y2))) r)
        by ap
             (z ↦
              A .add (A .add (c (int_mul x1 y1)) (c (int_mul x2 y2)))
                (m (A .add z (c (int_mul x2 y2))) r))
             (int_cast_add X R (int_mul x1 y2) (int_mul x2 y1))
    = A .add (A .add (m (c x1) (c y1)) (m (c x2) (c y2)))
        (m
           (A .add (A .add (m (c x1) (c y2)) (m (c x2) (c y1)))
              (m (c x2) (c y2))) r)
        by refl (A .add)
             (refl (A .add) (int_cast_mul X R x1 y1)
                (int_cast_mul X R x2 y2))
             (refl m
                (refl (A .add)
                   (refl (A .add) (int_cast_mul X R x1 y2)
                      (int_cast_mul X R x2 y1)) (int_cast_mul X R x2 y2))
                (refl r))
    = m (A .add (c x1) (m (c x2) r)) (A .add (c y1) (m (c y2) r))
        by ← golden_mul_expand X R r r2 (c x1) (c x2) (c y1) (c y2) ∎

{` Uniqueness. A map g that preserves sums and products and sends 1 to
1 and φ to r sends a + b φ = a + b · φ to g a + g b · r, and on the
integers a ↦ g (a, 0) is int_cast. `}
def zphi_eval_unique (X : Type) (R : CommRing X) (r : X) (g : ZPhi → X)
  (g_add : (x y : ZPhi)
           → Id X (g (zphi_add x y)) (R .additive .add (g x) (g y)))
  (g_mul : (x y : ZPhi) → Id X (g (zphi_mul x y)) (R .mul (g x) (g y)))
  (g_one : Id X (g zphi_one) (R .one)) (g_phi : Id X (g zphi_phi) r)
  (x : ZPhi)
  : Id X (g x) (zphi_eval X R r x)
  ≔
  let A ≔ R .additive in
  let h : Int → X ≔ z ↦ g (z, pos. 0) in
  let hc : (z : Int) → Id X (h z) (int_cast X R z)
    ≔ int_cast_unique X R h (z w ↦ g_add (z, pos. 0) (w, pos. 0)) g_one in
  let b : ZPhi ≔ (x .snd, pos. 0) in
  calc
    g x
    = g (zphi_add (x .fst, pos. 0) (zphi_mul b zphi_phi))
        by ap g
             (zphi_eq 2 (zx 1 0 1)
                (zx_add 2 (ix 1 0, ilit. (pos. 0))
                   (zx_mul 2 (ix 1 1, ilit. (pos. 0)) (zx_lit 2 zphi_phi)))
                true. true. (x .fst, (x .snd, ())))
    = A .add (h (x .fst)) (g (zphi_mul b zphi_phi))
        by g_add (x .fst, pos. 0) (zphi_mul b zphi_phi)
    = A .add (h (x .fst)) (R .mul (h (x .snd)) (g zphi_phi))
        by ap (A .add (h (x .fst))) (g_mul b zphi_phi)
    = A .add (int_cast X R (x .fst)) (R .mul (int_cast X R (x .snd)) r)
        by refl (A .add) (hc (x .fst)) (refl (R .mul) (hc (x .snd)) g_phi) ∎

{` When r² = r + 1, ℤ[φ] is the commutative ring generated freely by a
root of x² = x + 1: the ring homomorphisms from ℤ[φ] to R paired with an
identification of their value at φ with r form a contractible type,
centred at zphi_eval. Any other has the same map, by zphi_eval_unique
and function extensionality, and the identification at φ is a square in
R, which fills. `}
def zphi_ring_hom (Y : Type) (S : CommRing Y) (r : Y)
  (r2 : Id Y (S .mul r r) (S .additive .add r (S .one)))
  : RingHom ZPhi zphi_comm_ring Y S
  ≔ (
  map ≔ zphi_eval Y S r,
  map_add ≔ zphi_eval_add Y S r,
  map_mul ≔ zphi_eval_mul Y S r r2,
  map_one ≔ zphi_eval_one Y S r)

def zphi_ring_hom_contr (Y : Type) (S : CommRing Y) (r : Y)
  (r2 : Id Y (S .mul r r) (S .additive .add r (S .one)))
  : Contr
      (Pair (RingHom ZPhi zphi_comm_ring Y S)
         (f ↦ Id Y (f .map zphi_phi) r))
  ≔ (
  centre ≔ (zphi_ring_hom Y S r r2, zphi_eval_phi Y S r),
  contract ≔ v ↦
    let e : Id (ZPhi → Y) (v .fst .map) (zphi_eval Y S r)
      ≔ funext ZPhi Y (v .fst .map) (zphi_eval Y S r)
          (zphi_eval_unique Y S r (v .fst .map) (v .fst .map_add)
             (v .fst .map_mul) (v .fst .map_one) (v .snd)) in
    (ring_hom_id_from_map ZPhi zphi_comm_ring Y S (v .fst)
       (zphi_ring_hom Y S r r2) e,
     is_set_square Y (S .additive .is_set) (v .fst .map zphi_phi)
       (zphi_eval Y S r zphi_phi) r r (e (refl zphi_phi)) (refl r) (v .snd)
       (zphi_eval_phi Y S r)))

{` The condition on φ cannot be dropped. Conjugation is a ring
homomorphism from ℤ[φ] to itself besides the identity, so the ring
homomorphisms from ℤ[φ] to itself do not form a contractible type:
contracting both onto the centre would identify φ with φ* = 1 − φ. `}
def zphi_star_ring_hom : RingHom ZPhi zphi_comm_ring ZPhi zphi_comm_ring
  ≔ (
  map ≔ zphi_star,
  map_add ≔ zphi_star_add,
  map_mul ≔ zphi_star_mul,
  map_one ≔ refl zphi_one)

def no_zphi_ring_hom_contr
  : Not (Contr (RingHom ZPhi zphi_comm_ring ZPhi zphi_comm_ring))
  ≔ c ↦
  let H ≔ RingHom ZPhi zphi_comm_ring ZPhi zphi_comm_ring in
  let i ≔ ring_hom_identity ZPhi zphi_comm_ring in
  let e : Id H i zphi_star_ring_hom
    ≔ cat H i (c .centre) zphi_star_ring_hom (c .contract i)
        (inv H zphi_star_ring_hom (c .centre)
           (c .contract zphi_star_ring_hom)) in
  no_pos_eq_negsuc 1 0 (e .map (refl zphi_phi) .snd)

{` Under evaluation the conjugate goes to a + b (1 − r). `}
def zphi_eval_star (X : Type) (R : CommRing X) (r : X) (x : ZPhi)
  : Id X (zphi_eval X R r (zphi_star x))
      (R
       .additive
       .add (int_cast X R (x .fst))
         (R .mul (int_cast X R (x .snd))
            (R .additive .add (R .one) (R .additive .neg r))))
  ≔
  let A ≔ R .additive in
  let m ≔ R .mul in
  let a ≔ int_cast X R (x .fst) in
  let b ≔ int_cast X R (x .snd) in
  calc
    A .add (int_cast X R (int_add (x .fst) (x .snd)))
      (m (int_cast X R (int_neg (x .snd))) r)
    = A .add (A .add a b) (m (A .neg b) r)
        by refl (A .add) (int_cast_add X R (x .fst) (x .snd))
             (refl m (int_cast_neg X R (x .snd)) (refl r))
    = A .add (A .add a b) (A .neg (m b r))
        by ap (A .add (A .add a b)) (ring_mul_neg_left X R b r)
    = A .add a (A .add b (A .neg (m b r)))
        by A .assoc a b (A .neg (m b r))
    = A .add a (A .add (m b (R .one)) (A .neg (m b r)))
        by ← ap (z ↦ A .add a (A .add z (A .neg (m b r))))
               (ring_mul_unit_right X R b)
    = A .add a (A .add (m b (R .one)) (m b (A .neg r)))
        by ← ap (z ↦ A .add a (A .add (m b (R .one)) z))
               (ring_mul_neg_right X R b r)
    = A .add a (m b (A .add (R .one) (A .neg r)))
        by ← ap (A .add a) (R .mul_add_left b (R .one) (A .neg r)) ∎

{` −1 and φ − 1 go to −1 and r − 1. `}
def zphi_eval_minus_one (X : Type) (R : CommRing X) (r : X)
  : Id X (zphi_eval X R r (negsuc. 0, pos. 0)) (R .additive .neg (R .one))
  ≔
  let A ≔ R .additive in
  calc
    A .add (A .neg (A .add (A .zero) (R .one))) (R .mul (A .zero) r)
    = A .add (A .neg (R .one)) (A .zero)
        by refl (A .add) (ap (A .neg) (A .unit_left (R .one)))
             (ring_mul_zero_left X R r)
    = A .neg (R .one)
        by group_unit_right X A (A .neg (R .one)) ∎

def zphi_eval_phi_minus_one (X : Type) (R : CommRing X) (r : X)
  : Id X (zphi_eval X R r (negsuc. 0, pos. 1))
      (R .additive .add r (R .additive .neg (R .one)))
  ≔
  let A ≔ R .additive in
  calc
    A .add (A .neg (A .add (A .zero) (R .one)))
      (R .mul (A .add (A .zero) (R .one)) r)
    = A .add (A .neg (R .one)) (R .mul (R .one) r)
        by refl (A .add) (ap (A .neg) (A .unit_left (R .one)))
             (refl (R .mul) (A .unit_left (R .one)) (refl r))
    = A .add (A .neg (R .one)) r
        by ap (A .add (A .neg (R .one))) (R .mul_unit_left r)
    = A .add r (A .neg (R .one))
        by A .comm (A .neg (R .one)) r ∎

{` Pairs of natural numbers a + b φ, evaluated at r. `}
def np_eval (X : Type) (R : CommRing X) (r : X) (u : NPhi) : X
  ≔ R
      .additive
      .add (nat_cast X R (u .fst)) (R .mul (nat_cast X R (u .snd)) r)

def np_eval_add (X : Type) (R : CommRing X) (r : X) (u w : NPhi)
  : Id X (np_eval X R r (np_add u w))
      (R .additive .add (np_eval X R r u) (np_eval X R r w))
  ≔
  let A ≔ R .additive in
  let c ≔ nat_cast X R in
  calc
    A .add (c (nat_add (u .fst) (w .fst)))
      (R .mul (c (nat_add (u .snd) (w .snd))) r)
    = A .add (A .add (c (u .fst)) (c (w .fst)))
        (R .mul (A .add (c (u .snd)) (c (w .snd))) r)
        by refl (A .add) (nat_cast_add X R (u .fst) (w .fst))
             (refl (R .mul) (nat_cast_add X R (u .snd) (w .snd)) (refl r))
    = A .add (A .add (c (u .fst)) (c (w .fst)))
        (A .add (R .mul (c (u .snd)) r) (R .mul (c (w .snd)) r))
        by ap (A .add (A .add (c (u .fst)) (c (w .fst))))
             (ring_mul_add_right X R (c (u .snd)) (c (w .snd)) r)
    = A .add (A .add (c (u .fst)) (R .mul (c (u .snd)) r))
        (A .add (c (w .fst)) (R .mul (c (w .snd)) r))
        by group_add_interchange X A (c (u .fst)) (c (w .fst))
             (R .mul (c (u .snd)) r) (R .mul (c (w .snd)) r) ∎

{` Multiplication by φ goes to multiplication by r. `}
def np_eval_phi (X : Type) (R : CommRing X) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one))) (u : NPhi)
  : Id X (np_eval X R r (np_phi u)) (R .mul (np_eval X R r u) r)
  ≔
  let A ≔ R .additive in
  let m ≔ R .mul in
  let a ≔ nat_cast X R (u .fst) in
  let b ≔ nat_cast X R (u .snd) in
  calc
    A .add b (m (nat_cast X R (nat_add (u .fst) (u .snd))) r)
    = A .add b (m (A .add a b) r)
        by ap (z ↦ A .add b (m z r)) (nat_cast_add X R (u .fst) (u .snd))
    = A .add b (A .add (m a r) (m b r))
        by ap (A .add b) (ring_mul_add_right X R a b r)
    = A .add (A .add (m a r) (m b r)) b
        by A .comm b (A .add (m a r) (m b r))
    = A .add (m a r) (A .add (m b r) b)
        by A .assoc (m a r) (m b r) b
    = A .add (m a r) (A .add (m b r) (m b (R .one)))
        by ← ap (z ↦ A .add (m a r) (A .add (m b r) z))
               (ring_mul_unit_right X R b)
    = A .add (m a r) (m b (A .add r (R .one)))
        by ← ap (A .add (m a r)) (R .mul_add_left b r (R .one))
    = A .add (m a r) (m b (m r r))
        by ← ap (z ↦ A .add (m a r) (m b z)) r2
    = A .add (m a r) (m (m b r) r)
        by ← ap (A .add (m a r)) (R .mul_assoc b r r)
    = m (A .add a (m b r)) r
        by ← ring_mul_add_right X R a (m b r) r ∎

{` r (r − 1) = 1. `}
def golden_inverse (X : Type) (R : CommRing X) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  : Id X (R .mul r (R .additive .add r (R .additive .neg (R .one))))
      (R .one)
  ≔
  let A ≔ R .additive in
  calc
    R .mul r (A .add r (A .neg (R .one)))
    = A .add (R .mul r r) (R .mul r (A .neg (R .one)))
        by R .mul_add_left r r (A .neg (R .one))
    = A .add (A .add r (R .one)) (A .neg (R .mul r (R .one)))
        by refl (A .add) r2 (ring_mul_neg_right X R r (R .one))
    = A .add (A .add r (R .one)) (A .neg r)
        by ap (z ↦ A .add (A .add r (R .one)) (A .neg z))
             (ring_mul_unit_right X R r)
    = A .add (A .add (R .one) r) (A .neg r)
        by ap (z ↦ A .add z (A .neg r)) (A .comm r (R .one))
    = A .add (R .one) (A .add r (A .neg r))
        by A .assoc (R .one) r (A .neg r)
    = A .add (R .one) (A .zero)
        by ap (A .add (R .one)) (group_inverse_right X A r)
    = R .one
        by group_unit_right X A (R .one) ∎

{` A coordinatewise comparison u < v becomes u < v at r: v is u plus a
pair (m, n + 1), which evaluates to a positive element. `}
def np_eval_lt_from_clt (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r1 : O .lt (R .one) r) (u v : NPhi) (h : CLt u v)
  : O .lt (np_eval X R r u) (np_eval X R r v)
  ≔
  let A ≔ R .additive in
  let n ≔ nat_sub (v .snd) (suc. (u .snd)) in
  let w : NPhi ≔ (nat_sub (v .fst) (u .fst), suc. n) in
  order_lt_rw X R O (np_eval X R r u) (np_eval X R r u)
    (A .add (np_eval X R r u) (np_eval X R r w)) (np_eval X R r v)
    (refl (np_eval X R r u))
    (calc
       A .add (np_eval X R r u) (np_eval X R r w)
       = np_eval X R r (np_add u w)
           by ← np_eval_add X R r u w
       = np_eval X R r v
           by ap (np_eval X R r) (clt_split u v h) ∎)
    (order_lt_add_pos X R O (np_eval X R r u) (np_eval X R r w)
       (order_pos_add_nat_cast X R O (w .fst)
          (R .mul (nat_cast X R (suc. n)) r)
          (O .mul_pos (nat_cast X R (suc. n)) r
             (order_pos_nat_cast_suc X R O n)
             (O .lt_trans (A .zero) (R .one) r (O .zero_lt_one) r1))))

{` The factor rᵏ cancels. `}
def np_eval_lt_from_phi_pow (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (k : Nat) (u v : NPhi)
  (h : O .lt (np_eval X R r (np_phi_pow k u))
         (np_eval X R r (np_phi_pow k v)))
  : O .lt (np_eval X R r u) (np_eval X R r v)
  ≔ match k [
| zero. ↦ h
| suc. k ↦
    np_eval_lt_from_phi_pow X R O r r2 r1 k u v
      (order_lt_from_mul_lt X R O (np_eval X R r (np_phi_pow k u))
         (np_eval X R r (np_phi_pow k v)) r
         (R .additive .add r (R .additive .neg (R .one)))
         (golden_inverse X R r r2) (order_pos_from_lt X R O (R .one) r r1)
         (order_lt_rw X R O (np_eval X R r (np_phi (np_phi_pow k u)))
            (R .mul (np_eval X R r (np_phi_pow k u)) r)
            (np_eval X R r (np_phi (np_phi_pow k v)))
            (R .mul (np_eval X R r (np_phi_pow k v)) r)
            (np_eval_phi X R r r2 (np_phi_pow k u))
            (np_eval_phi X R r r2 (np_phi_pow k v)) h))]

{` The value at r of x is that of its positive part minus that of its
negative part. `}
def zphi_eval_parts (X : Type) (R : CommRing X) (r : X) (x : ZPhi)
  : Id X (zphi_eval X R r x)
      (R
       .additive
       .add (np_eval X R r (zphi_plus x))
         (R .additive .neg (np_eval X R r (zphi_minus x))))
  ≔
  let A ≔ R .additive in
  let m ≔ R .mul in
  let c ≔ nat_cast X R in
  let p1 ≔ c (plus_part (x .fst)) in
  let m1 ≔ c (minus_part (x .fst)) in
  let p2 ≔ c (plus_part (x .snd)) in
  let m2 ≔ c (minus_part (x .snd)) in
  calc
    A .add (int_cast X R (x .fst)) (m (int_cast X R (x .snd)) r)
    = A .add (A .add p1 (A .neg m1)) (m (A .add p2 (A .neg m2)) r)
        by refl (A .add) (int_cast_parts X R (x .fst))
             (refl m (int_cast_parts X R (x .snd)) (refl r))
    = A .add (A .add p1 (A .neg m1)) (A .add (m p2 r) (A .neg (m m2 r)))
        by ap (A .add (A .add p1 (A .neg m1)))
             (ring_mul_sub_right X R p2 m2 r)
    = A .add (A .add p1 (m p2 r)) (A .neg (A .add m1 (m m2 r)))
        by ← group_add_sub_interchange X A p1 (m p2 r) m1 (m m2 r) ∎

{` The order is preserved. `}
def zphi_eval_lt (X : Type) (R : CommRing X) (O : RingOrder X R) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (x y : ZPhi) (h : ZPhiLt x y)
  : O .lt (zphi_eval X R r x) (zphi_eval X R r y)
  ≔
  let A ≔ R .additive in
  let e ≔ np_eval X R r in
  let u ≔ zphi_cross x y in
  let v ≔ zphi_cross y x in
  let h1 : O .lt (e u) (e v)
    ≔ np_eval_lt_from_phi_pow X R O r r2 r1 (h .fst) u v
        (np_eval_lt_from_clt X R O r r1 (np_phi_pow (h .fst) u)
           (np_phi_pow (h .fst) v) (h .snd)) in
  let h2
    : O .lt (A .add (e (zphi_plus x)) (e (zphi_minus y)))
        (A .add (e (zphi_plus y)) (e (zphi_minus x)))
    ≔ order_lt_rw X R O (e u) (A .add (e (zphi_plus x)) (e (zphi_minus y)))
        (e v) (A .add (e (zphi_plus y)) (e (zphi_minus x)))
        (np_eval_add X R r (zphi_plus x) (zphi_minus y))
        (np_eval_add X R r (zphi_plus y) (zphi_minus x)) h1 in
  order_lt_rw X R O (A .add (e (zphi_plus x)) (A .neg (e (zphi_minus x))))
    (zphi_eval X R r x)
    (A .add (e (zphi_plus y)) (A .neg (e (zphi_minus y))))
    (zphi_eval X R r y)
    (inv X (zphi_eval X R r x)
       (A .add (e (zphi_plus x)) (A .neg (e (zphi_minus x))))
       (zphi_eval_parts X R r x))
    (inv X (zphi_eval X R r y)
       (A .add (e (zphi_plus y)) (A .neg (e (zphi_minus y))))
       (zphi_eval_parts X R r y))
    (order_lt_sub_swap X R O (e (zphi_plus x)) (e (zphi_plus y))
       (e (zphi_minus x)) (e (zphi_minus y)) h2)

{` The order is reflected, and the map is injective, by trichotomy in
ℤ[φ]. `}
def zphi_lt_from_eval_lt (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (x y : ZPhi)
  (h : O .lt (zphi_eval X R r x) (zphi_eval X R r y))
  : ZPhiLt x y
  ≔ match zphi_trichotomy x y [
| inl. l ↦ l
| inr. t ↦ match t [
  | inl. e ↦
      absurd (ZPhiLt x y)
        (O .lt_irrefl (zphi_eval X R r y)
           (order_lt_rw X R O (zphi_eval X R r x) (zphi_eval X R r y)
              (zphi_eval X R r y) (zphi_eval X R r y)
              (ap (zphi_eval X R r) e) (refl (zphi_eval X R r y)) h))
  | inr. l ↦
      absurd (ZPhiLt x y)
        (O .lt_irrefl (zphi_eval X R r x)
           (O .lt_trans (zphi_eval X R r x) (zphi_eval X R r y)
              (zphi_eval X R r x) h (zphi_eval_lt X R O r r2 r1 y x l)))]]

def zphi_id_from_eval_id (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (x y : ZPhi)
  (e : Id X (zphi_eval X R r x) (zphi_eval X R r y))
  : Id ZPhi x y
  ≔ match zphi_trichotomy x y [
| inl. l ↦
    absurd (Id ZPhi x y)
      (O .lt_irrefl (zphi_eval X R r y)
         (order_lt_rw X R O (zphi_eval X R r x) (zphi_eval X R r y)
            (zphi_eval X R r y) (zphi_eval X R r y) e
            (refl (zphi_eval X R r y)) (zphi_eval_lt X R O r r2 r1 x y l)))
| inr. t ↦ match t [
  | inl. p ↦ p
  | inr. l ↦
      absurd (Id ZPhi x y)
        (O .lt_irrefl (zphi_eval X R r x)
           (order_lt_rw X R O (zphi_eval X R r y) (zphi_eval X R r x)
              (zphi_eval X R r x) (zphi_eval X R r x)
              (inv X (zphi_eval X R r x) (zphi_eval X R r y) e)
              (refl (zphi_eval X R r x)) (zphi_eval_lt X R O r r2 r1 y x l)))]]

{` The same for the decided order of the instance. `}
def zphi_eval_lt_from_ltb (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (x y : ZPhi) (h : IsTrue (zphi_ltb x y))
  : O .lt (zphi_eval X R r x) (zphi_eval X R r y)
  ≔ zphi_eval_lt X R O r r2 r1 x y (zphi_lt_from_ltb x y h)

def zphi_ltb_from_eval_lt (X : Type) (R : CommRing X) (O : RingOrder X R)
  (r : X) (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (x y : ZPhi)
  (h : O .lt (zphi_eval X R r x) (zphi_eval X R r y))
  : IsTrue (zphi_ltb x y)
  ≔ zphi_ltb_from_lt x y (zphi_lt_from_eval_lt X R O r r2 r1 x y h)

{` In a linearly ordered ring a positive root of x² = x + 1 is greater
than 1. If r = 1, then 1 · 1 = 1 + 1, so 0 = 1, against 0 < 1. If
r < 1, then 0 < r (1 − r) = r − r² = −1, and adding 1 gives 1 < 0,
against 0 < 1. `}
def golden_one_lt_from_pos (X : Type) (R : CommRing X) (O : RingOrder X R)
  (t : Trichotomous X (O .lt)) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r0 : O .lt (R .additive .zero) r)
  : O .lt (R .one) r
  ≔
  let A ≔ R .additive in
  match t (R .one) r [
  | inl. l ↦ l
  | inr. u ↦ match u [
    | inl. e ↦
        let two
          : Id X (A .add (R .one) (A .zero)) (A .add (R .one) (R .one))
          ≔ calc
          A .add (R .one) (A .zero)
          = R .one
              by group_unit_right X A (R .one)
          = R .mul (R .one) (R .one)
              by ← R .mul_unit_left (R .one)
          = R .mul r r
              by refl (R .mul) e e
          = A .add r (R .one)
              by r2
          = A .add (R .one) (R .one)
              by ← ap (z ↦ A .add z (R .one)) e ∎ in
        absurd (O .lt (R .one) r)
          (O .lt_irrefl (R .one)
             (order_lt_rw X R O (A .zero) (R .one) (R .one) (R .one)
                (group_add_cancel_left X A (R .one) (A .zero) (R .one) two)
                (refl (R .one)) (O .zero_lt_one)))
    | inr. l ↦
        let m
          : Id X (R .mul r (A .add (R .one) (A .neg r))) (A .neg (R .one))
          ≔ calc
          R .mul r (A .add (R .one) (A .neg r))
          = A .add (R .mul r (R .one)) (R .mul r (A .neg r))
              by R .mul_add_left r (R .one) (A .neg r)
          = A .add r (A .neg (R .mul r r))
              by refl (A .add) (ring_mul_unit_right X R r)
                   (ring_mul_neg_right X R r r)
          = A .add r (A .neg (A .add r (R .one)))
              by ap (z ↦ A .add r (A .neg z)) r2
          = A .add r (A .add (A .neg r) (A .neg (R .one)))
              by ap (A .add r) (group_neg_add X A r (R .one))
          = A .add (A .add r (A .neg r)) (A .neg (R .one))
              by ← A .assoc r (A .neg r) (A .neg (R .one))
          = A .add (A .zero) (A .neg (R .one))
              by ap (z ↦ A .add z (A .neg (R .one)))
                   (group_inverse_right X A r)
          = A .neg (R .one)
              by A .unit_left (A .neg (R .one)) ∎ in
        let k : O .lt (A .zero) (A .neg (R .one))
          ≔ order_lt_rw X R O (A .zero) (A .zero)
              (R .mul r (A .add (R .one) (A .neg r))) (A .neg (R .one))
              (refl (A .zero)) m
              (O .mul_pos r (A .add (R .one) (A .neg r)) r0
                 (order_pos_from_lt X R O r (R .one) l)) in
        let k1 : O .lt (R .one) (A .zero)
          ≔ order_lt_rw X R O (A .add (A .zero) (R .one)) (R .one)
              (A .add (A .neg (R .one)) (R .one)) (A .zero)
              (A .unit_left (R .one)) (A .inverse_left (R .one))
              (O .lt_add (A .zero) (A .neg (R .one)) (R .one) k) in
        absurd (O .lt (R .one) r)
          (O .lt_irrefl (A .zero)
             (O .lt_trans (A .zero) (R .one) (A .zero) (O .zero_lt_one) k1))]]

{` So when the order of R is linear, 0 < r can replace 1 < r in
zphi_eval_lt and zphi_lt_from_eval_lt. `}
def zphi_eval_lt_linear (X : Type) (R : CommRing X) (O : RingOrder X R)
  (t : Trichotomous X (O .lt)) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r0 : O .lt (R .additive .zero) r) (x y : ZPhi) (h : ZPhiLt x y)
  : O .lt (zphi_eval X R r x) (zphi_eval X R r y)
  ≔ zphi_eval_lt X R O r r2 (golden_one_lt_from_pos X R O t r r2 r0) x y h

def zphi_lt_from_eval_lt_linear (X : Type) (R : CommRing X)
  (O : RingOrder X R) (t : Trichotomous X (O .lt)) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r0 : O .lt (R .additive .zero) r) (x y : ZPhi)
  (h : O .lt (zphi_eval X R r x) (zphi_eval X R r y))
  : ZPhiLt x y
  ≔ zphi_lt_from_eval_lt X R O r r2
      (golden_one_lt_from_pos X R O t r r2 r0) x y h
