{` The two-sided model set.

The exploration's model set is Λ = {x ∈ ℤ[φ] : x* ∈ [−1, φ − 1)}. With
x = s + l φ for integers l and s, x* = (s + l) − l φ, and the two
conditions are l φ ≤ s + l + 1 and s + l + 1 < (l + 1) φ. Moving the
negative parts of l and s to the other side makes them comparisons of
numbers a + b φ with natural a and b, those of lib/golden.ny (ModelSet).
For natural l and s they are the window of cut_and_project.ny
(right_in, right_out).

The points of Λ are of three kinds (model_set_cases):

- the points (l, s) of the strip in the quadrant, which are the points
of the walk;
- the point (0, −1), at x = −1 (middle_in);
- the points (−1 − l, −1 − s) for (l, s) in the strip (left_in,
left_out).

The map (l, s) ↦ (−1 − l, −1 − s) sends x to −φ² − x and x* to
φ − 2 − x*, which preserves the window up to its end points, so the left
half of Λ is the right half reflected about −φ² / 2. The other sign
patterns give nothing more: l ≥ 0 > s only (0, −1) (middle_only), and
l < 0 ≤ s nothing (no_upper_left). The end points of the window matter
only at x = −1, where x* = −1 and the point is kept, and at x = −φ,
where x* = φ − 1 and it is not.

So Λ is traced by a two-sided walk P (two_sided_point): P k is the point
of the walk at step k for k ≥ 0, P (−1) = (0, −1), and P (−2 − k) is the
reflection of the point at step k. Its points are exactly those of Λ
(model_set_point, model_set_onto), and each step P (z + 1) − P z is a
tile, L = (1, 0) or S = (0, 1), the letter at z of the two-sided word:
the Fibonacci word read backwards, then L S, then the word
(two_sided_word, two_sided_step). Each step adds φ or 1 to x, so P lists
Λ in increasing order, and neighbours in Λ are φ or 1 apart; the order
on ℤ[φ] itself is not formalised. The two-sided word is not periodic,
since its right half, the Fibonacci word, is not even eventually
periodic (two_sided_aperiodic).

ModelSet l s is a pair of certificates of lib/golden.ny, and those are
data: a point of Λ has many, so ModelSet l s is not a proposition
(model_set_not_prop). model_set_point and model_set_onto are about the
points (l, s). They do not make ℤ equivalent to the type of points
paired with certificates, which has many elements over each point.

A type of the points themselves needs a proposition, and a computed test
gives one. Deciding the two comparisons of ModelSet l s gives a boolean,
model_set_test l s, true exactly when ModelSet l s has an element
(model_set_test_sound, model_set_test_complete), and IsTrue of a boolean
is a proposition. So LambdaPoint, the pairs (l, s) that the test
accepts, has one element for each point of Λ. The map (l, s) ↦ l + s
from LambdaPoint to ℤ has contractible fibres, so it is an equivalence,
and its inverse is the two-sided walk (lambda_point_sum_equiv). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/bool"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/golden"
import "../../lib/int"
import "../../lib/hlevel"
import "fibonacci"
import "cut_and_project"
import "aperiodicity"

def ModelSet (l s : Int) : Type
  ≔ Prod
      (PhiLe (nat_add (minus_part s) (minus_part l), plus_part l)
         (suc. (nat_add (plus_part s) (plus_part l)), minus_part l))
      (PhiLt (suc. (nat_add (plus_part s) (plus_part l)), minus_part l)
         (nat_add (minus_part s) (minus_part l), suc. (plus_part l)))

{` A point of Λ has many certificates: raising the exponent of the
first comparison gives another one. `}
def model_set_not_prop (l s : Int) (h : ModelSet l s)
  (p : IsProp (ModelSet l s))
  : Empty
  ≔ phi_le_next_differs
      (nat_add (minus_part s) (minus_part l), plus_part l)
      (suc. (nat_add (plus_part s) (plus_part l)), minus_part l) (h .fst)
      (p h
         (phi_le_next (nat_add (minus_part s) (minus_part l), plus_part l)
            (suc. (nat_add (plus_part s) (plus_part l)), minus_part l)
            (h .fst),
          h .snd) .fst)

{` The quadrant: the window of cut_and_project.ny. `}
def right_in (a b : Nat) (h : Strip a b) : ModelSet (pos. a) (pos. b)
  ≔ strip_window a b h

def right_out (a b : Nat) (h : ModelSet (pos. a) (pos. b)) : Strip a b
  ≔ window_strip a b h

{` The point x = −1. `}
def middle_in : ModelSet (pos. 0) (negsuc. 0) ≔ (
  phi_le_refl (1, zero.),
  (1, ((), ())))

def nat_le_phi (a : Nat) : PhiLe (a, zero.) (zero., a) ≔ match a [
| zero. ↦ phi_le_refl (zero., zero.)
| suc. a ↦ phi_lt_weaken (suc. a, zero.) (zero., suc. a) (nat_below_phi a)]

def one_lt_two : PhiLt (1, zero.) (2, zero.) ≔ (1, ((), ()))

def middle_only (a b : Nat) (h : ModelSet (pos. a) (negsuc. b))
  : Prod (Id Int (pos. a) (pos. 0)) (Id Int (negsuc. b) (negsuc. 0))
  ≔ match a [
| zero. ↦ match b [
  | zero. ↦ (pos. zero., negsuc. zero.)
  | suc. b ↦
      absurd
        (Prod (Id Int (pos. 0) (pos. 0))
           (Id Int (negsuc. (suc. b)) (negsuc. 0)))
        (phi_lt_le_absurd (1, zero.) (2, zero.) one_lt_two
           (phi_le_trans (2, zero.) (suc. (suc. b), zero.) (1, zero.)
              (phi_le_of_cle (2, zero.) (suc. (suc. b), zero.) ((), ()))
              (h .fst)))]
| suc. a ↦
    let up : PhiLe (suc. b, suc. a) (suc. (suc. a), zero.)
      ≔ phi_le_rw (suc. b, suc. a) (suc. b, suc. a)
          (suc. (nat_add zero. (suc. a)), zero.) (suc. (suc. a), zero.)
          (suc. (refl b), suc. (refl a))
          (suc. (nat_add_zero_left (suc. a)), zero.) (h .fst) in
    absurd
      (Prod (Id Int (pos. (suc. a)) (pos. 0))
         (Id Int (negsuc. b) (negsuc. 0)))
      (phi_lt_le_absurd (suc. (suc. a), zero.) (suc. b, suc. a)
         (phi_lt_le_trans (suc. (suc. a), zero.) (1, suc. a)
            (suc. b, suc. a)
            (phi_lt_add (suc. a, zero.) (zero., suc. a) (1, zero.)
               (1, zero.) (nat_below_phi a) (phi_le_refl (1, zero.)))
            (phi_le_of_cle (1, suc. a) (suc. b, suc. a)
               ((), le_refl (suc. a)))) up)]

{` Nothing with l < 0 ≤ s: there s + l + 1 < (l + 1) φ would say
b + 1 + (a + 1) φ < a + 1 + φ, while a ≤ a φ. `}
def no_upper_left (a b : Nat) (h : ModelSet (negsuc. a) (pos. b)) : Empty
  ≔ phi_lt_le_absurd (suc. b, suc. a) (suc. a, 1)
      (phi_lt_rw (suc. b, suc. a) (suc. b, suc. a)
         (nat_add zero. (suc. a), 1) (suc. a, 1)
         (suc. (refl b), suc. (refl a))
         (nat_add_zero_left (suc. a), suc. zero.) (h .snd))
      (phi_le_trans (suc. a, 1) (1, suc. a) (suc. b, suc. a)
         (phi_le_add (a, zero.) (zero., a) (1, 1) (1, 1) (nat_le_phi a)
            (phi_le_refl (1, 1)))
         (phi_le_of_cle (1, suc. a) (suc. b, suc. a) ((), le_refl (suc. a))))

{` The reflected quadrant. `}
def reflect_sum (a b : Nat)
  : Id Nat (nat_add (suc. b) (suc. a)) (suc. (suc. (nat_add b a)))
  ≔ suc. (nat_add_suc_left b a)

def left_out (a b : Nat) (h : ModelSet (negsuc. a) (negsuc. b)) : Strip a b
  ≔
  let n : Nat ≔ suc. (nat_add b a) in
  let w2 : PhiLe (n, zero.) (zero., suc. a)
    ≔ phi_le_cancel (n, zero.) (zero., suc. a) (1, zero.)
        (phi_le_rw (nat_add (suc. b) (suc. a), zero.) (suc. n, zero.)
           (1, suc. a) (1, suc. a) (reflect_sum a b, zero.)
           (suc. zero., suc. (refl a)) (h .fst)) in
  let w1 : PhiLt (zero., a) (n, zero.)
    ≔ phi_lt_cancel (zero., a) (n, zero.) (1, 1)
        (phi_lt_rw (1, suc. a) (1, suc. a) (nat_add (suc. b) (suc. a), 1)
           (suc. n, 1) (suc. zero., suc. (refl a))
           (reflect_sum a b, suc. zero.) (h .snd)) in
  window_strip a b
    (phi_lt_weaken (zero., a) (n, zero.) w1,
     match phi_compare n a [
     | inl. below ↦ below
     | inr. above ↦
         absurd (PhiLt (n, zero.) (zero., suc. a))
           (phi_lt_le_absurd (zero., suc. a) (n, zero.) above w2)])

def left_in (a b : Nat) (h : Strip a b) : ModelSet (negsuc. a) (negsuc. b)
  ≔
  let n : Nat ≔ suc. (nat_add b a) in
  let w ≔ strip_window a b h in
  let w1 : PhiLt (zero., a) (n, zero.) ≔ match a [
  | zero. ↦ (1, ((), ()))
  | suc. a' ↦ match phi_compare n a' [
    | inl. below ↦
        absurd (PhiLt (zero., suc. a') (n, zero.))
          (phi_lt_le_absurd (n, zero.) (zero., suc. a') below (w .fst))
    | inr. above ↦ above]] in
  (phi_le_rw (suc. n, zero.) (nat_add (suc. b) (suc. a), zero.) (1, suc. a)
     (1, suc. a)
     (inv Nat (nat_add (suc. b) (suc. a)) (suc. n) (reflect_sum a b),
      zero.) (suc. zero., suc. (refl a))
     (phi_le_add (n, zero.) (zero., suc. a) (1, zero.) (1, zero.)
        (phi_lt_weaken (n, zero.) (zero., suc. a) (w .snd))
        (phi_le_refl (1, zero.))),
   phi_lt_rw (1, suc. a) (1, suc. a) (suc. n, 1)
     (nat_add (suc. b) (suc. a), 1) (suc. zero., suc. (refl a))
     (inv Nat (nat_add (suc. b) (suc. a)) (suc. n) (reflect_sum a b),
      suc. zero.)
     (phi_lt_add (zero., a) (n, zero.) (1, 1) (1, 1) w1
        (phi_le_refl (1, 1))))

{` The three kinds of points. `}
def model_set_cases (l s : Int) (h : ModelSet l s)
  : Sum
      (Pair Nat
         (a ↦
          Pair Nat
            (b ↦
             Prod (Prod (Id Int l (pos. a)) (Id Int s (pos. b)))
               (Strip a b))))
      (Sum (Prod (Id Int l (pos. 0)) (Id Int s (negsuc. 0)))
         (Pair Nat
            (a ↦
             Pair Nat
               (b ↦
                Prod (Prod (Id Int l (negsuc. a)) (Id Int s (negsuc. b)))
                  (Strip a b)))))
  ≔ match l [
| pos. a ↦ match s [
  | pos. b ↦
      inl. (a, (b, ((pos. (refl a), pos. (refl b)), right_out a b h)))
  | negsuc. b ↦ inr. (inl. (middle_only a b h))]
| negsuc. a ↦ match s [
  | pos. b ↦ match no_upper_left a b h [ ]
  | negsuc. b ↦
      inr.
        (inr.
           (a, (b, ((negsuc. (refl a), negsuc. (refl b)), left_out a b h))))]]

{` The two-sided walk. P z for z ≥ 0 is the point of the walk at step z;
P (−1) = (0, −1); and P (−2 − k) is the reflection of the point of the
walk at step k. `}
def two_sided_point (z : Int) : Prod Int Int ≔ match z [
| pos. k ↦ (pos. (walk_point k .fst), pos. (walk_point k .snd))
| negsuc. n ↦ match n [
  | zero. ↦ (pos. zero., negsuc. zero.)
  | suc. k ↦ (negsuc. (walk_point k .fst), negsuc. (walk_point k .snd))]]

{` The two-sided Fibonacci word: the word read backwards, then L S, then
the word. `}
def two_sided_word (z : Int) : Tile ≔ match z [
| pos. k ↦ fib_word k
| negsuc. n ↦ match n [
  | zero. ↦ short.
  | suc. n ↦ match n [ zero. ↦ long. | suc. k ↦ fib_word k ]]]

def tile_vec (t : Tile) : Prod Int Int ≔ match t [
| long. ↦ (pos. 1, pos. 0)
| short. ↦ (pos. 0, pos. 1)]

def int_vadd (p q : Prod Int Int) : Prod Int Int ≔ (
  int_add (p .fst) (q .fst),
  int_add (p .snd) (q .snd))

def step_right (l s : Nat) (t : Tile)
  : Id (Prod Int Int) (pos. (move l s t .fst), pos. (move l s t .snd))
      (int_vadd (pos. l, pos. s) (tile_vec t))
  ≔ match t [ long. ↦ refl _ | short. ↦ refl _ ]

def step_left (l s : Nat) (t : Tile)
  : Id (Prod Int Int) (negsuc. l, negsuc. s)
      (int_vadd (negsuc. (move l s t .fst), negsuc. (move l s t .snd))
         (tile_vec t))
  ≔ match t [ long. ↦ refl _ | short. ↦ refl _ ]

{` Each step of the two-sided walk is a tile: P (z + 1) is P z moved by
the letter at z. `}
def two_sided_step (z : Int)
  : Id (Prod Int Int) (two_sided_point (int_add z (pos. 1)))
      (int_vadd (two_sided_point z) (tile_vec (two_sided_word z)))
  ≔ match z [
| pos. k ↦ step_right (walk_point k .fst) (walk_point k .snd) (fib_word k)
| negsuc. n ↦ match n [
  | zero. ↦ refl _
  | suc. n ↦ match n [
    | zero. ↦ refl _
    | suc. k ↦
        step_left (walk_point k .fst) (walk_point k .snd) (fib_word k)]]]

{` The points of the two-sided walk are the points of Λ. `}
def model_set_point (z : Int)
  : ModelSet (two_sided_point z .fst) (two_sided_point z .snd)
  ≔ match z [
| pos. k ↦
    right_in (walk_point k .fst) (walk_point k .snd) (walk_point_strip k)
| negsuc. n ↦ match n [
  | zero. ↦ middle_in
  | suc. k ↦
      left_in (walk_point k .fst) (walk_point k .snd) (walk_point_strip k)]]

def model_set_onto (l s : Int) (h : ModelSet l s)
  : Pair Int (z ↦ Id (Prod Int Int) (two_sided_point z) (l, s))
  ≔ match model_set_cases l s h [
| inl. r ↦
    let a ≔ r .fst in
    let b ≔ r .snd .fst in
    let e ≔ strip_on_walk a b (r .snd .snd .snd) in
    (pos. (nat_add a b),
     (cat Int (pos. (walk_point (nat_add a b) .fst)) (pos. a) l
        (pos. (inv Nat a (walk_point (nat_add a b) .fst) (e .fst)))
        (inv Int l (pos. a) (r .snd .snd .fst .fst)),
      cat Int (pos. (walk_point (nat_add a b) .snd)) (pos. b) s
        (pos. (inv Nat b (walk_point (nat_add a b) .snd) (e .snd)))
        (inv Int s (pos. b) (r .snd .snd .fst .snd))))
| inr. r ↦ match r [
  | inl. m ↦ (
      negsuc. zero.,
      (inv Int l (pos. zero.) (m .fst), inv Int s (negsuc. zero.) (m .snd)))
  | inr. r ↦
      let a ≔ r .fst in
      let b ≔ r .snd .fst in
      let e ≔ strip_on_walk a b (r .snd .snd .snd) in
      (negsuc. (suc. (nat_add a b)),
       (cat Int (negsuc. (walk_point (nat_add a b) .fst)) (negsuc. a) l
          (negsuc. (inv Nat a (walk_point (nat_add a b) .fst) (e .fst)))
          (inv Int l (negsuc. a) (r .snd .snd .fst .fst)),
        cat Int (negsuc. (walk_point (nat_add a b) .snd)) (negsuc. b) s
          (negsuc. (inv Nat b (walk_point (nat_add a b) .snd) (e .snd)))
          (inv Int s (negsuc. b) (r .snd .snd .fst .snd))))]]

def two_sided_aperiodic (p : Nat)
  (per : (z : Int)
         → Id Tile (two_sided_word (int_add z (pos. (suc. p))))
             (two_sided_word z))
  : Empty
  ≔ not_eventually_periodic p zero.
      (n _ ↦
       cat Tile (fib_word (nat_add (suc. p) n))
         (fib_word (nat_add n (suc. p))) (fib_word n)
         (ap fib_word (nat_add_comm (suc. p) n)) (per (pos. n)))

{` A test of membership. ModelSet l s says ms_lower l s ≤ ms_middle l s
< ms_upper l s, for l φ ≤ s + l + 1 < (l + 1) φ. Deciding the two
comparisons (phi_le_dec, phi_lt_dec) gives a boolean, which is true
exactly when ModelSet l s has an element (model_set_test_sound,
model_set_test_complete). `}
def ms_lower (l s : Int) : NPhi ≔ (
  nat_add (minus_part s) (minus_part l),
  plus_part l)

def ms_middle (l s : Int) : NPhi ≔ (
  suc. (nat_add (plus_part s) (plus_part l)),
  minus_part l)

def ms_upper (l s : Int) : NPhi ≔ (
  nat_add (minus_part s) (minus_part l),
  suc. (plus_part l))

def ms_test_lower (l s : Int) : Bool
  ≔ decide (PhiLe (ms_lower l s) (ms_middle l s))
      (PhiLt (ms_middle l s) (ms_lower l s))
      (phi_le_dec (ms_lower l s) (ms_middle l s))

def ms_test_upper (l s : Int) : Bool
  ≔ decide (PhiLt (ms_middle l s) (ms_upper l s))
      (PhiLe (ms_upper l s) (ms_middle l s))
      (phi_lt_dec (ms_middle l s) (ms_upper l s))

def model_set_test (l s : Int) : Bool
  ≔ band (ms_test_lower l s) (ms_test_upper l s)

def model_set_test_sound (l s : Int) (h : IsTrue (model_set_test l s))
  : ModelSet l s
  ≔ (
  decide_sound (PhiLe (ms_lower l s) (ms_middle l s))
    (PhiLt (ms_middle l s) (ms_lower l s))
    (phi_le_dec (ms_lower l s) (ms_middle l s))
    (is_true_band_fst (ms_test_lower l s) (ms_test_upper l s) h),
  decide_sound (PhiLt (ms_middle l s) (ms_upper l s))
    (PhiLe (ms_upper l s) (ms_middle l s))
    (phi_lt_dec (ms_middle l s) (ms_upper l s))
    (is_true_band_snd (ms_test_lower l s) (ms_test_upper l s) h))

def model_set_test_complete (l s : Int) (h : ModelSet l s)
  : IsTrue (model_set_test l s)
  ≔ is_true_band (ms_test_lower l s) (ms_test_upper l s)
      (decide_complete (PhiLe (ms_lower l s) (ms_middle l s))
         (PhiLt (ms_middle l s) (ms_lower l s))
         (phi_le_dec (ms_lower l s) (ms_middle l s)) (h .fst)
         (b a ↦ phi_lt_le_absurd (ms_middle l s) (ms_lower l s) b a))
      (decide_complete (PhiLt (ms_middle l s) (ms_upper l s))
         (PhiLe (ms_upper l s) (ms_middle l s))
         (phi_lt_dec (ms_middle l s) (ms_upper l s)) (h .snd)
         (b a ↦ phi_lt_le_absurd (ms_middle l s) (ms_upper l s) a b))

{` The test computes: (2, 1) and (0, −1) are points of Λ, while (0, 2),
which would need the word SS, and (−1, 0) are not. `}
def two_one_in : IsTrue (model_set_test (pos. 2) (pos. 1)) ≔ ()

def middle_point_in : IsTrue (model_set_test (pos. 0) (negsuc. 0)) ≔ ()

def zero_two_out (h : IsTrue (model_set_test (pos. 0) (pos. 2))) : Empty
  ≔ h

def upper_left_out (h : IsTrue (model_set_test (negsuc. 0) (pos. 0)))
  : Empty
  ≔ h

{` The points of Λ as a type: pairs of integers that the test accepts.
IsTrue b is a proposition, so each point of Λ is one element of
LambdaPoint, where ModelSet would give it one for each certificate. `}
def LambdaPoint : Type
  ≔ Pair (Prod Int Int) (p ↦ IsTrue (model_set_test (p .fst) (p .snd)))

{` The two-sided walk reaches its step z at a point with l + s = z. `}
def two_sided_point_sum (z : Int)
  : Id Int (int_add (two_sided_point z .fst) (two_sided_point z .snd)) z
  ≔ match z [
| pos. k ↦ pos. (walk_point_sum k)
| negsuc. n ↦ match n [
  | zero. ↦ refl (negsuc. zero. : Int)
  | suc. k ↦
      negsuc.
        (cat Nat (nat_add (suc. (walk_point k .fst)) (walk_point k .snd))
           (suc. (nat_add (walk_point k .fst) (walk_point k .snd)))
           (suc. k)
           (nat_add_suc_left (walk_point k .fst) (walk_point k .snd))
           (suc. (walk_point_sum k)))]]

{` So a point (l, s) of Λ is the point of the walk at step l + s. `}
def two_sided_point_at_sum (l s : Int) (h : ModelSet l s)
  : Id (Prod Int Int) (two_sided_point (int_add l s)) (l, s)
  ≔
  let z ≔ model_set_onto l s h .fst in
  let e ≔ model_set_onto l s h .snd in
  let sum_z : Id Int (int_add l s) z
    ≔ cat Int (int_add l s)
        (int_add (two_sided_point z .fst) (two_sided_point z .snd)) z
        (inv Int
           (int_add (two_sided_point z .fst) (two_sided_point z .snd))
           (int_add l s) (refl int_add (e .fst) (e .snd)))
        (two_sided_point_sum z) in
  cat (Prod Int Int) (two_sided_point (int_add l s)) (two_sided_point z)
    (l, s) (ap two_sided_point sum_z) e

def lambda_point_of_int (z : Int) : LambdaPoint ≔ (
  two_sided_point z,
  model_set_test_complete (two_sided_point z .fst) (two_sided_point z .snd)
    (model_set_point z))

def lambda_point_sum (p : LambdaPoint) : Int
  ≔ int_add (p .fst .fst) (p .fst .snd)

def lambda_point_of_sum (p : LambdaPoint)
  : Id LambdaPoint (lambda_point_of_int (lambda_point_sum p)) p
  ≔
  let e
    ≔ two_sided_point_at_sum (p .fst .fst) (p .fst .snd)
        (model_set_test_sound (p .fst .fst) (p .fst .snd) (p .snd)) in
  (e,
   is_prop_over (Prod Int Int)
     (q ↦ IsTrue (model_set_test (q .fst) (q .snd)))
     (q ↦ is_true_prop (model_set_test (q .fst) (q .snd)))
     (two_sided_point (lambda_point_sum p)) (p .fst) e
     (lambda_point_of_int (lambda_point_sum p) .snd) (p .snd))

{` Λ is ℤ: the map (l, s) ↦ l + s from the points of Λ to the integers
has contractible fibres, so it is an equivalence, and the two-sided walk
is its inverse. The fibre over z is centred at the point of the walk at
step z. `}
def lambda_point_sum_equiv (z : Int)
  : Contr (Fibre LambdaPoint Int lambda_point_sum z)
  ≔ (
  centre ≔ (lambda_point_of_int z, two_sided_point_sum z),
  contract ≔ a ↦
    let p ≔ a .fst in
    let e : Id LambdaPoint p (lambda_point_of_int z)
      ≔ cat LambdaPoint p (lambda_point_of_int (lambda_point_sum p))
          (lambda_point_of_int z)
          (inv LambdaPoint (lambda_point_of_int (lambda_point_sum p)) p
             (lambda_point_of_sum p)) (ap lambda_point_of_int (a .snd)) in
    (e,
     is_prop_over LambdaPoint (q ↦ Id Int (lambda_point_sum q) z)
       (q ↦ int_is_set (lambda_point_sum q) z) p (lambda_point_of_int z) e
       (a .snd) (two_sided_point_sum z)))
