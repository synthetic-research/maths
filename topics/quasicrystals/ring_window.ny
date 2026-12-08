{` Λ in an ordered commutative ring.

Let R be an ordered commutative ring with an element r such that
r² = r + 1 and 1 < r, as φ = (1 + √5)/2 is in the real numbers. Then
1 − r is the other root of x² = x + 1. Under the map a + b φ ↦ a + b r
of lib/zphi_ring.ny the pair (l, s), which is the number s + l φ, goes
to s + l r, and its conjugate goes to y = s + l (1 − r)
(ring_conjugate, by zphi_eval_star). The pair (l, s) lies in Λ exactly
when y lies in the window [−1, r − 1): y < −1 fails, and y < r − 1
(RingWindow, ring_window_from_model_set, model_set_from_ring_window).
The order of R need not be linear, so the lower end of the window is
stated as the failure of a strict inequality; in ℤ[φ] that is
equivalent to the comparison ZPhiLe (zphi_le_from_not_lt). So Λ is the
cut-and-project set of ℤ² with the window [−1, r − 1) of R, in every
such R. Its points are in R in the order of the two-sided walk: for
points p and q of LambdaPoint, l + s is smaller at p than at q exactly
when the value of p in R is below that of q
(lambda_eval_lt_from_sum_lt, sum_lt_from_lambda_eval_lt). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/int"
import "../../lib/zphi"
import "../../lib/ring"
import "../../lib/zphi_ring"
import "model_set"

def ring_conjugate (X : Type) (R : CommRing X) (r : X) (l s : Int) : X
  ≔ R
      .additive
      .add (int_cast X R s)
        (R .mul (int_cast X R l)
           (R .additive .add (R .one) (R .additive .neg r)))

def RingWindow (X : Type) (R : CommRing X) (O : RingOrder X R) (r y : X)
  : Type
  ≔ Prod (Not (O .lt y (R .additive .neg (R .one))))
      (O .lt y (R .additive .add r (R .additive .neg (R .one))))

def ring_window_from_model_set (X : Type) (R : CommRing X)
  (O : RingOrder X R) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (l s : Int) (h : ModelSet l s)
  : RingWindow X R O r (ring_conjugate X R r l s)
  ≔
  let A ≔ R .additive in
  let ev ≔ zphi_eval X R r in
  let xs ≔ zphi_star (lambda_x (l, s)) in
  let y ≔ ring_conjugate X R r l s in
  let w ≔ model_set_window l s h in
  let ey : Id X (ev xs) y ≔ zphi_eval_star X R r (lambda_x (l, s)) in
  (k ↦
     zphi_lt_le_absurd xs (negsuc. 0, pos. 0)
       (zphi_lt_from_eval_lt X R O r r2 r1 xs (negsuc. 0, pos. 0)
          (order_lt_rw X R O y (ev xs) (A .neg (R .one))
             (ev (negsuc. 0, pos. 0)) (inv X (ev xs) y ey)
             (inv X (ev (negsuc. 0, pos. 0)) (A .neg (R .one))
                (zphi_eval_minus_one X R r)) k)) (w .fst),
   order_lt_rw X R O (ev xs) y (ev (negsuc. 0, pos. 1))
     (A .add r (A .neg (R .one))) ey (zphi_eval_phi_minus_one X R r)
     (zphi_eval_lt X R O r r2 r1 xs (negsuc. 0, pos. 1) (w .snd)))

def model_set_from_ring_window (X : Type) (R : CommRing X)
  (O : RingOrder X R) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (l s : Int)
  (h : RingWindow X R O r (ring_conjugate X R r l s))
  : ModelSet l s
  ≔
  let A ≔ R .additive in
  let ev ≔ zphi_eval X R r in
  let xs ≔ zphi_star (lambda_x (l, s)) in
  let y ≔ ring_conjugate X R r l s in
  let ey : Id X (ev xs) y ≔ zphi_eval_star X R r (lambda_x (l, s)) in
  window_model_set l s
    (zphi_le_from_not_lt (negsuc. 0, pos. 0) xs
       (k ↦
        h .fst
          (order_lt_rw X R O (ev xs) y (ev (negsuc. 0, pos. 0))
             (A .neg (R .one)) ey (zphi_eval_minus_one X R r)
             (zphi_eval_lt X R O r r2 r1 xs (negsuc. 0, pos. 0) k))),
     zphi_lt_from_eval_lt X R O r r2 r1 xs (negsuc. 0, pos. 1)
       (order_lt_rw X R O y (ev xs) (A .add r (A .neg (R .one)))
          (ev (negsuc. 0, pos. 1)) (inv X (ev xs) y ey)
          (inv X (ev (negsuc. 0, pos. 1)) (A .add r (A .neg (R .one)))
             (zphi_eval_phi_minus_one X R r)) (h .snd)))

def lambda_eval_lt_from_sum_lt (X : Type) (R : CommRing X)
  (O : RingOrder X R) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (p q : LambdaPoint)
  (h : IntLt (lambda_point_sum p) (lambda_point_sum q))
  : O .lt (zphi_eval X R r (lambda_point_x p))
      (zphi_eval X R r (lambda_point_x q))
  ≔ zphi_eval_lt X R O r r2 r1 (lambda_point_x p) (lambda_point_x q)
      (lambda_x_lt_from_sum_lt p q h)

def sum_lt_from_lambda_eval_lt (X : Type) (R : CommRing X)
  (O : RingOrder X R) (r : X)
  (r2 : Id X (R .mul r r) (R .additive .add r (R .one)))
  (r1 : O .lt (R .one) r) (p q : LambdaPoint)
  (h : O .lt (zphi_eval X R r (lambda_point_x p))
         (zphi_eval X R r (lambda_point_x q)))
  : IntLt (lambda_point_sum p) (lambda_point_sum q)
  ≔ sum_lt_from_lambda_x_lt p q
      (zphi_lt_from_eval_lt X R O r r2 r1 (lambda_point_x p)
         (lambda_point_x q) h)
