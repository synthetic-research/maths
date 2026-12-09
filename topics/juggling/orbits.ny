{` Balls as orbits.

A valid siteswap a of period n = m + 1 throws at each integer beat i a
ball that lands at f i = i + a i, with a i read at the residue of i
(int_land). This is the affine permutation of affine.ny
(int_land_affine), so f is injective and onto (int_land_injective,
int_unland, int_land_unland). Here a ball is a trajectory: an orbit of f
through the beats with a nonzero throw. The balls form the quotient of
those beats by lying on the same trajectory, built from one beat of each
trajectory, and there are as many as siteswap.ny counts. Following the
trajectories matches the beats in the states at any two times. Sorted
by the cycles of the landing permutation of the residues, each cycle
carries as many balls as its winding number, so the winding numbers add
up to the number of balls.

Residues. f moves residues by the landing permutation of siteswap.ny
(int_land_residue, iter_land_residue), as the residue of i + k is the
residue of i moved on by k (residue_shift).

Strict increase. Nonzero m a i says that the throw at i is nonzero, a
proposition (nonzero_is_prop). A zero throw makes i a fixed point of f
(zero_land) and a nonzero throw does not (nonzero_from_land_ne,
land_ne_from_nonzero), so f and its inverse keep the beats with a
nonzero throw (NonzeroBeat; nonzero_land, nonzero_unland, nonzero_iter,
nonzero_iter_unland). f never moves a beat back (le_land, le_iter), and
from a beat with a nonzero throw every step moves forward (lt_land,
lt_iter): k steps from i reach at least i + k (iter_grows), and the
trajectory never comes back to i (no_return).

Trajectories. i and j lie on the same trajectory when some iterate of f
takes i to j, or some iterate with at least one step takes j to i
(SameBall). For beats with a nonzero throw this is a proposition
(same_ball_is_prop): the iterates of such a beat are all different
(iter_index_injective), so the number of steps is determined, and the
two cases exclude each other, since together they would bring i back to
itself. It is an equivalence relation (same_ball_refl, same_ball_sym,
same_ball_trans): i and j lie on the same trajectory exactly when an
iterate of i meets an iterate of j (meet_from_same_ball,
same_ball_from_meet).

States. The beat x is in the state at t when it is the landing beat, at
or after t, of a throw made before t (InState). This is a proposition
(in_state_is_prop), and the throw at x is nonzero
(nonzero_from_in_state): the throw that lands at x jumps past t, so it
is nonzero, and f keeps the beats with a nonzero throw. Each trajectory
lands exactly once in each state: for a beat i with a nonzero throw and
every integer t, the beats of its trajectory in the state at t form a
contractible type (Crossing, crossing_contr). There is one: go back
along the trajectory to a beat below t (beat_below), and then forward to
a step from below t to t or beyond: by iter_grows the trajectory passes
t, and a search on the numbers finds the step (crossing_from_below,
nat_crossing of fin.ny). There is at most one: if x and y are in the
state at t and y is reached from x in at least one step, then the throw
that lands at y is made at x or later, so not before t
(in_state_unique_step, in_state_unique).

Balls. A ball is a beat in the state at 0 (StateBeats, Ball). Each beat
with a nonzero throw goes to the beat of its trajectory in the state at
0 (ball_of, same_ball_of), and a ball, as a beat with a nonzero throw,
goes to itself (ball_beat, ball_of_beat). Two beats go to the same ball
exactly when they lie on the same trajectory (ball_of_id_from_same_ball,
same_ball_from_ball_of_id). So Ball is the quotient of the beats with a
nonzero throw by lying on the same trajectory: a map from those beats
into a set that is constant on trajectories factors through ball_of in
one way only (RespectsBalls, ball_universal, by section_universal of
hlevel.ny).

The states of siteswap.ny. There the throw made d + 1 beats before the
natural beat t is read at the residue d + 1 steps back from that of t
(history). It is the throw at the integer beat t − (d + 1), which is
before beat 0 when t < d + 1 (residue_back). For a valid siteswap,
state m a t e is 1 exactly when t + e is in the state at t
(in_state_from_state, state_from_in_state), and then e is below the sum
of the throws (lt_window_from_state). So the beats in the state at t
correspond to the e below that sum with state m a t e = 1 (StateIndex,
beat_of_state, beat_of_state_bijective), and there are balls m a t of
them (card_state_beats, by card_ones of cardinality.ny). In particular
Ball has balls m a 0 elements, the number of balls of the siteswap
(card_ball).

The states at all times. Each beat in the state at t goes to the beat of
its trajectory in the state at u (state_crossing, state_move,
same_ball_state_move), the only beat of that trajectory there
(state_move_unique). Moving from t to t changes nothing, and moving from
s to t and then to u is moving from s to u (state_move_id,
state_move_comp). So moving from t to u is a bijection, with moving back
as its inverse (state_move_inverse, state_move_bijective), and, the
states being sets (state_beats_is_set), its fibres are contractible
(state_move_equiv). The state at every integer t, negative ones
included, has balls m a 0 beats (card_state_beats_int). For natural t
this derives again that balls m a t does not depend on t
(balls_from_state_move), which siteswap.ny proves from one beat to the
next (balls_from_valid). This second derivation is not independent of
the first: the inverse of the landing map on integer beats (int_unland)
rests on the landing permutation of siteswap.ny, whose proof uses the
step from one beat to the next (balls_succ_from_valid).

Cycles and winding numbers. Let σ be the landing permutation and L the
length of the cycle of the residue r (cycles.ny). The cycle sum adds the
throws a r, a (σ r), …, a (σ^(L − 1) r) along the cycle (cycle_sum).
After k steps a beat with residue r has moved by
a r + a (σ r) + … + a (σ^(k − 1) r) (iter_land_sum,
iter_land_from_residue), and after L steps its residue is r again, so
the cycle sum is a multiple w·n (cycle_sum_fixes, cycle_sum_winding),
with w the winding number (winding). A trajectory stays on one cycle of
residues (same_cycle_from_same_ball).

The balls of a cycle. BallsIn m a v r are the balls whose beat in the
state at 0 has its residue on the cycle of r; then every beat of the
ball does, and a ball with one beat on the cycle is one of them
(balls_in_beat, balls_in_from_beat). There are w of them
(card_balls_in_at, card_balls_in). If w = 0, the cycle sum is 0, and a
trajectory through the cycle would come back to the same beat after
L steps (no_balls_in_zero). Otherwise the throw at r is nonzero
(nonzero_residue), and the balls are those of the beats r + q·n for
q < w (beat_nat, residue_beat_nat, ball_in). Going around the cycle
c times takes r + q·n to r + (q + c·w)·n (iter_beat_nat,
iter_cycle_beat), and a number of steps that brings a beat with residue
r back to residue r is a multiple of L (dvd_from_iter_fixes of
cycles.ny), so these balls are different (beat_shift_from_iter,
eq_from_shift_below, ball_in_injective). Every ball on the cycle is one
of them: its trajectory reaches a beat r + q₀·n ≥ 0 (residue_on_ball),
and writing q₀ = q + c·w with q < w, going around the cycle c times from
r + q·n reaches it (ball_in_onto). Lying on the same cycle moves the
balls of one element of a cycle to those of another (balls_in_move,
balls_in_move_bijective), so the winding number, and with it the cycle
sum, is the same at every element of the cycle (winding_same_cycle,
cycle_sum_same_cycle).

The winding numbers of the cycles add up to the number of balls. Each
cycle is counted once, at its least element, the one that cycle_of
fixes (IsCycleRep, cycle_rep_dec of cycles.ny): winding_total adds the
winding numbers at those elements, and 0 at the others (cycle_winding).
Sending each ball to the least element of the cycle of its residue
(ball_cycle) sorts the balls. The balls sent to a least element r are
the balls of its cycle (BallsAt, balls_in_from_at, balls_at_from_in,
balls_in_from_at_bijective), w of them, and no ball is sent to an
element that is not least on its cycle (no_balls_at). So Ball has
winding_total elements (card_balls_at, card_ball_winding, by
card_classified of cardinality.ny), and winding_total is balls m a 0
(winding_total_balls).

For 531, σ swaps 0 and 2 and fixes 1. The cycle (0 2) has sum 6 and
winding number 2, the cycle (1) has sum 3 and winding number 1, and the
two winding numbers add up to the 3 balls (cycles_531, windings_531,
balls_in_531_02, balls_in_531_1). The beats 5 and −6 lie on the
trajectory of the ball at beat 0 in the state at 0, 4 on that of the
ball at 1, and 3 on that of the ball at 2 (trajectories_531), and the
cycle (0 2) carries the balls at 0 and 2 (balls_of_cycles_531). The
trajectory of the ball at beat 0 in the state at 0 is at beat 11 in the
state at 7 and at beat −1 in the state at −3 (moves_531), and the
state at −3 has 3 beats (state_531_negative). 441 has a single cycle, of
length 3 and winding number 3 (windings_441). For both 531 and 441 the
winding numbers add up to 3 (winding_totals), and 000 has no balls
(balls_000). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/zmod"
import "../../lib/int"
import "../../lib/int_div"
import "../../lib/perm"
import "../../lib/cardinality"
import "../../lib/cycles"
import "siteswap"
import "affine"

{` The landing map on integer beats, and its residues. `}
def int_land (m : Nat) (a : Siteswap m) (i : Int) : Int
  ≔ int_add i (pos. (a (zmod_of_int m i)))

def int_land_affine (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  : Id Int (affine_of_siteswap m a v .map i) (int_land m a i)
  ≔ affine_of_siteswap_map m a v i

def int_land_injective (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Injective Int Int (int_land m a)
  ≔ i j e ↦
    affine_of_siteswap m a v
    .bijective
    .fst i j
      (calc
         affine_of_siteswap m a v .map i
         = int_land m a i
             by int_land_affine m a v i
         = int_land m a j
             by e
         = affine_of_siteswap m a v .map j
             by ← int_land_affine m a v j ∎)

def int_unland (m : Nat) (a : Siteswap m) (v : Valid m a) (j : Int) : Int
  ≔ affine_of_siteswap m a v .bijective .snd j .fst

def int_land_unland (m : Nat) (a : Siteswap m) (v : Valid m a) (j : Int)
  : Id Int (int_land m a (int_unland m a v j)) j
  ≔ cat Int (int_land m a (int_unland m a v j))
      (affine_of_siteswap m a v .map (int_unland m a v j)) j
      (inv Int (affine_of_siteswap m a v .map (int_unland m a v j))
         (int_land m a (int_unland m a v j))
         (int_land_affine m a v (int_unland m a v j)))
      (affine_of_siteswap m a v .bijective .snd j .snd)

def residue_shift (m : Nat) (i : Int) (k : Nat)
  : Id (Fin (suc. m)) (zmod_of_int m (int_add i (pos. k)))
      (zmod_iter m k (zmod_of_int m i))
  ≔ cat (Fin (suc. m)) (zmod_of_int m (int_add i (pos. k)))
      (zmod_of_nat m (nat_add (fin_val (suc. m) (zmod_of_int m i)) k))
      (zmod_iter m k (zmod_of_int m i)) (residue_add_nat m i k)
      (zmod_of_nat_shift m (zmod_of_int m i) k)

def int_land_residue (m : Nat) (a : Siteswap m) (i : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (int_land m a i))
      (landing_residue m a (zmod_of_int m i))
  ≔ residue_add_nat m i (a (zmod_of_int m i))

def iter_land_residue (m : Nat) (a : Siteswap m) (k : Nat) (i : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (iter Int (int_land m a) k i))
      (iter (Fin (suc. m)) (landing_residue m a) k (zmod_of_int m i))
  ≔ iter_comm Int (Fin (suc. m)) (int_land m a) (landing_residue m a)
      (zmod_of_int m) (int_land_residue m a) k i

{` Beats with a nonzero throw, and the strict increase along their
trajectories. `}
def Nonzero (m : Nat) (a : Siteswap m) (i : Int) : Type
  ≔ Le 1 (a (zmod_of_int m i))

def nonzero_is_prop (m : Nat) (a : Siteswap m) (i : Int)
  : IsProp (Nonzero m a i)
  ≔ le_is_prop 1 (a (zmod_of_int m i))

def zero_land (m : Nat) (a : Siteswap m) (i : Int)
  (z : Id Nat (a (zmod_of_int m i)) zero.)
  : Id Int (int_land m a i) i
  ≔ cat Int (int_land m a i) (int_add i (pos. zero.)) i
      (ap (k ↦ int_add i (pos. k)) z) (int_add_zero i)

def nonzero_from_land_ne (m : Nat) (a : Siteswap m) (i : Int)
  (q : Not (Id Int (int_land m a i) i))
  : Nonzero m a i
  ≔ match le_dec 1 (a (zmod_of_int m i)) [
| inl. h ↦ h
| inr. h ↦
    absurd (Nonzero m a i)
      (q (zero_land m a i (zero_from_not_pos (a (zmod_of_int m i)) h)))]

def land_ne_from_nonzero (m : Nat) (a : Siteswap m) (i : Int)
  (h : Nonzero m a i) (e : Id Int (int_land m a i) i)
  : Empty
  ≔
  let z : Id Nat (a (zmod_of_int m i)) zero.
    ≔ ap plus_part
        (int_add_cancel_left i (pos. (a (zmod_of_int m i))) (pos. zero.)
           (cat Int (int_add i (pos. (a (zmod_of_int m i)))) i
              (int_add i (pos. zero.)) e
              (inv Int (int_add i (pos. zero.)) i (int_add_zero i)))) in
  tr Nat (x ↦ Le 1 x) (a (zmod_of_int m i)) zero. z h

def nonzero_land (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i)
  : Nonzero m a (int_land m a i)
  ≔ nonzero_from_land_ne m a (int_land m a i)
      (e ↦
       land_ne_from_nonzero m a i h
         (int_land_injective m a v (int_land m a i) i e))

def nonzero_unland (m : Nat) (a : Siteswap m) (v : Valid m a) (j : Int)
  (h : Nonzero m a j)
  : Nonzero m a (int_unland m a v j)
  ≔ nonzero_from_land_ne m a (int_unland m a v j)
      (e ↦
       land_ne_from_nonzero m a j h
         (calc
            int_land m a j
            = int_land m a (int_unland m a v j)
                by ← ap (int_land m a)
                       (cat Int (int_unland m a v j)
                          (int_land m a (int_unland m a v j)) j
                          (inv Int (int_land m a (int_unland m a v j))
                             (int_unland m a v j) e)
                          (int_land_unland m a v j))
            = j
                by int_land_unland m a v j ∎))

def le_land (m : Nat) (a : Siteswap m) (i : Int) : IntLe i (int_land m a i)
  ≔ (a (zmod_of_int m i), refl (int_land m a i))

def lt_land (m : Nat) (a : Siteswap m) (i : Int) (h : Nonzero m a i)
  : IntLt i (int_land m a i)
  ≔ (
  nat_pred (a (zmod_of_int m i)),
  ap (k ↦ int_add i (pos. k)) (suc_pred (a (zmod_of_int m i)) h))

def nonzero_iter (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (k : Nat)
  : Nonzero m a (iter Int (int_land m a) k i)
  ≔ match k [
| zero. ↦ h
| suc. k ↦
    nonzero_land m a v (iter Int (int_land m a) k i)
      (nonzero_iter m a v i h k)]

def le_iter (m : Nat) (a : Siteswap m) (i : Int) (k : Nat)
  : IntLe i (iter Int (int_land m a) k i)
  ≔ match k [
| zero. ↦ int_le_refl i
| suc. k ↦
    int_le_trans i (iter Int (int_land m a) k i)
      (int_land m a (iter Int (int_land m a) k i)) (le_iter m a i k)
      (le_land m a (iter Int (int_land m a) k i))]

def lt_iter (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (k : Nat)
  : IntLt i (iter Int (int_land m a) (suc. k) i)
  ≔ int_le_lt_trans i (iter Int (int_land m a) k i)
      (int_land m a (iter Int (int_land m a) k i)) (le_iter m a i k)
      (lt_land m a (iter Int (int_land m a) k i) (nonzero_iter m a v i h k))

def no_return (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (k : Nat)
  (e : Id Int (iter Int (int_land m a) (suc. k) i) i)
  : Empty
  ≔ int_lt_irrefl i
      (tr Int (x ↦ IntLt i x) (iter Int (int_land m a) (suc. k) i) i e
         (lt_iter m a v i h k))

def iter_grows (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (k : Nat)
  : IntLe (int_add i (pos. k)) (iter Int (int_land m a) k i)
  ≔ match k [
| zero. ↦ (
    zero.,
    cat Int (int_add (int_add i (pos. zero.)) (pos. zero.))
      (int_add i (pos. zero.)) i (int_add_zero (int_add i (pos. zero.)))
      (int_add_zero i))
| suc. k ↦
    let x ≔ iter Int (int_land m a) k i in
    let l : IntLt (int_add i (pos. k)) (int_land m a x)
      ≔ int_le_lt_trans (int_add i (pos. k)) x (int_land m a x)
          (iter_grows m a v i h k)
          (lt_land m a x (nonzero_iter m a v i h k)) in
    (l .fst,
     calc
       int_add (int_add i (pos. (suc. k))) (pos. (l .fst))
       = int_add (int_add i (pos. k)) (pos. (suc. (l .fst)))
           by int_eq 3
                (iadd. (iadd. (ix 2 0) (iadd. (ix 2 1) (ilit. (pos. 1))))
                   (ix 2 2))
                (iadd. (iadd. (ix 2 0) (ix 2 1))
                   (iadd. (ix 2 2) (ilit. (pos. 1)))) true.
                (i, (pos. k, (pos. (l .fst), ())))
       = int_land m a x
           by l .snd ∎)]

def iter_land_unland (m : Nat) (a : Siteswap m) (v : Valid m a) (k : Nat)
  (j : Int)
  : Id Int (iter Int (int_land m a) k (iter Int (int_unland m a v) k j)) j
  ≔ match k [
| zero. ↦ refl j
| suc. k ↦
    let y ≔ iter Int (int_unland m a v) k j in
    calc
      iter Int (int_land m a) (suc. k) (int_unland m a v y)
      = iter Int (int_land m a) k (int_land m a (int_unland m a v y))
          by iter_succ_right Int (int_land m a) k (int_unland m a v y)
      = iter Int (int_land m a) k y
          by ap (iter Int (int_land m a) k) (int_land_unland m a v y)
      = j
          by iter_land_unland m a v k j ∎]

def nonzero_iter_unland (m : Nat) (a : Siteswap m) (v : Valid m a)
  (j : Int) (h : Nonzero m a j) (k : Nat)
  : Nonzero m a (iter Int (int_unland m a v) k j)
  ≔ match k [
| zero. ↦ h
| suc. k ↦
    nonzero_unland m a v (iter Int (int_unland m a v) k j)
      (nonzero_iter_unland m a v j h k)]

{` Lying on the same trajectory, a proposition and an equivalence
relation. `}
def SameBall (m : Nat) (a : Siteswap m) (i j : Int) : Type
  ≔ Sum (Pair Nat (k ↦ Id Int (iter Int (int_land m a) k i) j))
      (Pair Nat (k ↦ Id Int (iter Int (int_land m a) (suc. k) j) i))

def iter_index_injective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i : Int) (h : Nonzero m a i) (k k' : Nat)
  (e : Id Int (iter Int (int_land m a) k i) (iter Int (int_land m a) k' i))
  : Id Nat k k'
  ≔ match k [
| zero. ↦ match k' [
  | zero. ↦ refl zero.
  | suc. k' ↦
      absurd (Id Nat zero. (suc. k'))
        (no_return m a v i h k'
           (inv Int i (iter Int (int_land m a) (suc. k') i) e))]
| suc. k ↦ match k' [
  | zero. ↦ absurd (Id Nat (suc. k) zero.) (no_return m a v i h k e)
  | suc. k' ↦
      suc.
        (iter_index_injective m a v i h k k'
           (int_land_injective m a v (iter Int (int_land m a) k i)
              (iter Int (int_land m a) k' i) e))]]

def same_ball_is_prop (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i j : Int) (hi : Nonzero m a i) (hj : Nonzero m a j)
  : IsProp (SameBall m a i j)
  ≔
  let f ≔ int_land m a in
  sum_is_prop (Pair Nat (k ↦ Id Int (iter Int f k i) j))
    (Pair Nat (k ↦ Id Int (iter Int f (suc. k) j) i))
    (u u' ↦
     pair_id_from_fst Nat (k ↦ Id Int (iter Int f k i) j)
       (k ↦ int_is_set (iter Int f k i) j) u u'
       (iter_index_injective m a v i hi (u .fst) (u' .fst)
          (cat Int (iter Int f (u .fst) i) j (iter Int f (u' .fst) i)
             (u .snd) (inv Int (iter Int f (u' .fst) i) j (u' .snd)))))
    (u u' ↦
     pair_id_from_fst Nat (k ↦ Id Int (iter Int f (suc. k) j) i)
       (k ↦ int_is_set (iter Int f (suc. k) j) i) u u'
       (suc_injective (u .fst) (u' .fst)
          (iter_index_injective m a v j hj (suc. (u .fst)) (suc. (u' .fst))
             (cat Int (iter Int f (suc. (u .fst)) j) i
                (iter Int f (suc. (u' .fst)) j) (u .snd)
                (inv Int (iter Int f (suc. (u' .fst)) j) i (u' .snd))))))
    (u w ↦
     no_return m a v i hi (nat_add (u .fst) (w .fst))
       (calc
          iter Int f (suc. (nat_add (u .fst) (w .fst))) i
          = iter Int f (suc. (w .fst)) (iter Int f (u .fst) i)
              by iter_add Int f (u .fst) (suc. (w .fst)) i
          = iter Int f (suc. (w .fst)) j
              by ap (iter Int f (suc. (w .fst))) (u .snd)
          = i
              by w .snd ∎))

def same_ball_refl (m : Nat) (a : Siteswap m) (i : Int) : SameBall m a i i
  ≔ inl. (zero., refl i)

def same_ball_sym_inl (m : Nat) (a : Siteswap m) (i j : Int) (k : Nat)
  (p : Id Int (iter Int (int_land m a) k i) j)
  : SameBall m a j i
  ≔ match k [ zero. ↦ inl. (zero., inv Int i j p) | suc. k ↦ inr. (k, p) ]

def same_ball_sym (m : Nat) (a : Siteswap m) (i j : Int)
  (h : SameBall m a i j)
  : SameBall m a j i
  ≔ match h [
| inl. u ↦ same_ball_sym_inl m a i j (u .fst) (u .snd)
| inr. w ↦ inl. (suc. (w .fst), w .snd)]

def same_ball_from_meet (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i j : Int) (k l : Nat)
  (e : Id Int (iter Int (int_land m a) k i) (iter Int (int_land m a) l j))
  : SameBall m a i j
  ≔ match k [
| zero. ↦
    same_ball_sym m a j i
      (inl. (l, inv Int i (iter Int (int_land m a) l j) e))
| suc. k ↦ match l [
  | zero. ↦ inl. (suc. k, e)
  | suc. l ↦
      same_ball_from_meet m a v i j k l
        (int_land_injective m a v (iter Int (int_land m a) k i)
           (iter Int (int_land m a) l j) e)]]

def meet_from_same_ball (m : Nat) (a : Siteswap m) (i j : Int)
  (h : SameBall m a i j)
  : Pair Nat
      (k ↦
       Pair Nat
         (l ↦
          Id Int (iter Int (int_land m a) k i)
            (iter Int (int_land m a) l j)))
  ≔ match h [
| inl. u ↦ (u .fst, (zero., u .snd))
| inr. w ↦ (
    zero.,
    (suc. (w .fst),
     inv Int (iter Int (int_land m a) (suc. (w .fst)) j) i (w .snd)))]

def same_ball_trans (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i j l : Int) (h : SameBall m a i j) (h' : SameBall m a j l)
  : SameBall m a i l
  ≔
  let f ≔ int_land m a in
  let u ≔ meet_from_same_ball m a i j h in
  let w ≔ meet_from_same_ball m a j l h' in
  same_ball_from_meet m a v i l (nat_add (u .fst) (w .fst))
    (nat_add (w .snd .fst) (u .snd .fst))
    (calc
       iter Int f (nat_add (u .fst) (w .fst)) i
       = iter Int f (w .fst) (iter Int f (u .fst) i)
           by iter_add Int f (u .fst) (w .fst) i
       = iter Int f (w .fst) (iter Int f (u .snd .fst) j)
           by ap (iter Int f (w .fst)) (u .snd .snd)
       = iter Int f (u .snd .fst) (iter Int f (w .fst) j)
           by iter_iter_comm Int f (w .fst) (u .snd .fst) j
       = iter Int f (u .snd .fst) (iter Int f (w .snd .fst) l)
           by ap (iter Int f (u .snd .fst)) (w .snd .snd)
       = iter Int f (nat_add (w .snd .fst) (u .snd .fst)) l
           by ← iter_add Int f (w .snd .fst) (u .snd .fst) l ∎)

{` States on integer beats: each trajectory lands exactly once in each
state. `}
def InState (m : Nat) (a : Siteswap m) (t x : Int) : Type
  ≔ Prod (IntLe t x)
      (Pair Int (s ↦ Prod (IntLt s t) (Id Int (int_land m a s) x)))

def in_state_is_prop (m : Nat) (a : Siteswap m) (v : Valid m a) (t x : Int)
  : IsProp (InState m a t x)
  ≔ prod_is_prop (IntLe t x)
      (Pair Int (s ↦ Prod (IntLt s t) (Id Int (int_land m a s) x)))
      (int_le_prop t x)
      (u u' ↦
       pair_id_from_fst Int
         (s ↦ Prod (IntLt s t) (Id Int (int_land m a s) x))
         (s ↦
          prod_is_prop (IntLt s t) (Id Int (int_land m a s) x)
            (int_lt_prop s t) (int_is_set (int_land m a s) x)) u u'
         (int_land_injective m a v (u .fst) (u' .fst)
            (cat Int (int_land m a (u .fst)) x (int_land m a (u' .fst))
               (u .snd .snd)
               (inv Int (int_land m a (u' .fst)) x (u' .snd .snd)))))

def nonzero_from_in_state (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t x : Int) (h : InState m a t x)
  : Nonzero m a x
  ≔
  let s ≔ h .snd .fst in
  let hs : Nonzero m a s
    ≔ nonzero_from_land_ne m a s
        (e ↦
         no_lt_from_le t s
           (tr Int (y ↦ IntLe t y) x s
              (cat Int x (int_land m a s) s
                 (inv Int (int_land m a s) x (h .snd .snd .snd)) e)
              (h .fst)) (h .snd .snd .fst)) in
  tr Int (Nonzero m a) (int_land m a s) x (h .snd .snd .snd)
    (nonzero_land m a v s hs)

def Crossing (m : Nat) (a : Siteswap m) (i t : Int) : Type
  ≔ Pair Int (x ↦ Prod (InState m a t x) (SameBall m a i x))

def crossing_from_below (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i : Int) (h : Nonzero m a i) (t : Int) (lt : IntLt i t)
  : Crossing m a i t
  ≔
  let f ≔ int_land m a in
  let N : Nat ≔ suc. (lt .fst) in
  let c
    ≔ nat_crossing (k ↦ IntLt (iter Int f k i) t)
        (k ↦ int_lt_dec (iter Int f k i) t) N lt
        (l ↦
         no_lt_from_le t (iter Int f N i)
           (tr Int (y ↦ IntLe y (iter Int f N i)) (int_add i (pos. N)) t
              (lt .snd) (iter_grows m a v i h N)) l) in
  (iter Int f (suc. (c .fst)) i,
   ((int_le_from_not_lt (iter Int f (suc. (c .fst)) i) t (c .snd .snd),
     (iter Int f (c .fst) i,
      (c .snd .fst, refl (iter Int f (suc. (c .fst)) i)))),
    inl. (suc. (c .fst), refl (iter Int f (suc. (c .fst)) i))))

def beat_below (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (t : Int)
  : Pair Int
      (j ↦ Prod (Nonzero m a j) (Prod (IntLt j t) (SameBall m a j i)))
  ≔ match int_lt_dec i t [
| inl. lt ↦ (i, (h, (lt, same_ball_refl m a i)))
| inr. nlt ↦
    let le : IntLe t i ≔ int_le_from_not_lt i t nlt in
    let d ≔ le .fst in
    let j ≔ iter Int (int_unland m a v) (suc. d) i in
    let hj : Nonzero m a j ≔ nonzero_iter_unland m a v i h (suc. d) in
    let back : Id Int (iter Int (int_land m a) (suc. d) j) i
      ≔ iter_land_unland m a v (suc. d) i in
    (j,
     (hj,
      (int_lt_from_add_le j t d
         (int_le_from_id_upper (int_add j (pos. (suc. d)))
            (iter Int (int_land m a) (suc. d) j) (int_add t (pos. d))
            (cat Int (iter Int (int_land m a) (suc. d) j) i
               (int_add t (pos. d)) back
               (inv Int (int_add t (pos. d)) i (le .snd)))
            (iter_grows m a v j hj (suc. d))),
       inl. (suc. d, back))))]

def crossing (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (t : Int)
  : Crossing m a i t
  ≔
  let b ≔ beat_below m a v i h t in
  let c
    ≔ crossing_from_below m a v (b .fst) (b .snd .fst) t (b .snd .snd .fst)
    in
  (c .fst,
   (c .snd .fst,
    same_ball_trans m a v i (b .fst) (c .fst)
      (same_ball_sym m a (b .fst) i (b .snd .snd .snd)) (c .snd .snd)))

def in_state_unique_step (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t x y : Int) (hx : InState m a t x) (hy : InState m a t y) (k : Nat)
  (e : Id Int (iter Int (int_land m a) k x) y)
  : Id Int x y
  ≔ match k [
| zero. ↦ e
| suc. k ↦
    let s ≔ hy .snd .fst in
    let es : Id Int (iter Int (int_land m a) k x) s
      ≔ int_land_injective m a v (iter Int (int_land m a) k x) s
          (cat Int (int_land m a (iter Int (int_land m a) k x)) y
             (int_land m a s) e
             (inv Int (int_land m a s) y (hy .snd .snd .snd))) in
    absurd (Id Int x y)
      (no_lt_from_le t s
         (int_le_trans t x s (hx .fst)
            (tr Int (z ↦ IntLe x z) (iter Int (int_land m a) k x) s es
               (le_iter m a x k))) (hy .snd .snd .fst))]

def in_state_unique (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t x y : Int) (hx : InState m a t x) (hy : InState m a t y)
  (b : SameBall m a x y)
  : Id Int x y
  ≔ match b [
| inl. u ↦ in_state_unique_step m a v t x y hx hy (u .fst) (u .snd)
| inr. w ↦
    inv Int y x
      (in_state_unique_step m a v t y x hy hx (suc. (w .fst)) (w .snd))]

def crossing_contr (m : Nat) (a : Siteswap m) (v : Valid m a) (i : Int)
  (h : Nonzero m a i) (t : Int)
  : Contr (Crossing m a i t)
  ≔ (
  centre ≔ crossing m a v i h t,
  contract ≔ c ↦
    let c0 ≔ crossing m a v i h t in
    pair_id_from_fst Int (x ↦ Prod (InState m a t x) (SameBall m a i x))
      (x u u' ↦
       (in_state_is_prop m a v t x (u .fst) (u' .fst),
        same_ball_is_prop m a v i x h
          (nonzero_from_in_state m a v t x (u .fst)) (u .snd) (u' .snd))) c
      c0
      (in_state_unique m a v t (c .fst) (c0 .fst) (c .snd .fst)
         (c0 .snd .fst)
         (same_ball_trans m a v (c .fst) i (c0 .fst)
            (same_ball_sym m a i (c .fst) (c .snd .snd)) (c0 .snd .snd))))

{` The balls: the quotient of the beats with a nonzero throw by lying on
the same trajectory, represented by the beats in the state at 0. `}
def NonzeroBeat (m : Nat) (a : Siteswap m) : Type ≔ Pair Int (Nonzero m a)

def StateBeats (m : Nat) (a : Siteswap m) (t : Int) : Type
  ≔ Pair Int (InState m a t)

def state_beats_id_from_fst (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Int) (x y : StateBeats m a t) (e : Id Int (x .fst) (y .fst))
  : Id (StateBeats m a t) x y
  ≔ pair_id_from_fst Int (InState m a t) (in_state_is_prop m a v t) x y e

def Ball (m : Nat) (a : Siteswap m) : Type ≔ StateBeats m a (pos. zero.)

def ball_of (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : NonzeroBeat m a)
  : Ball m a
  ≔ (
  crossing m a v (b .fst) (b .snd) (pos. zero.) .fst,
  crossing m a v (b .fst) (b .snd) (pos. zero.) .snd .fst)

def same_ball_of (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b : NonzeroBeat m a)
  : SameBall m a (b .fst) (ball_of m a v b .fst)
  ≔ crossing m a v (b .fst) (b .snd) (pos. zero.) .snd .snd

def ball_beat (m : Nat) (a : Siteswap m) (v : Valid m a) (x : Ball m a)
  : NonzeroBeat m a
  ≔ (x .fst, nonzero_from_in_state m a v (pos. zero.) (x .fst) (x .snd))

def ball_id_from_fst (m : Nat) (a : Siteswap m) (v : Valid m a)
  (x y : Ball m a) (e : Id Int (x .fst) (y .fst))
  : Id (Ball m a) x y
  ≔ state_beats_id_from_fst m a v (pos. zero.) x y e

def ball_of_beat (m : Nat) (a : Siteswap m) (v : Valid m a) (x : Ball m a)
  : Id (Ball m a) (ball_of m a v (ball_beat m a v x)) x
  ≔
  let y ≔ ball_of m a v (ball_beat m a v x) in
  ball_id_from_fst m a v y x
    (inv Int (x .fst) (y .fst)
       (in_state_unique m a v (pos. zero.) (x .fst) (y .fst) (x .snd)
          (y .snd) (same_ball_of m a v (ball_beat m a v x))))

def ball_of_id_from_same_ball (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b b' : NonzeroBeat m a) (h : SameBall m a (b .fst) (b' .fst))
  : Id (Ball m a) (ball_of m a v b) (ball_of m a v b')
  ≔
  let x ≔ ball_of m a v b in
  let x' ≔ ball_of m a v b' in
  ball_id_from_fst m a v x x'
    (in_state_unique m a v (pos. zero.) (x .fst) (x' .fst) (x .snd)
       (x' .snd)
       (same_ball_trans m a v (x .fst) (b .fst) (x' .fst)
          (same_ball_sym m a (b .fst) (x .fst) (same_ball_of m a v b))
          (same_ball_trans m a v (b .fst) (b' .fst) (x' .fst) h
             (same_ball_of m a v b'))))

def same_ball_from_ball_of_id (m : Nat) (a : Siteswap m) (v : Valid m a)
  (b b' : NonzeroBeat m a)
  (e : Id (Ball m a) (ball_of m a v b) (ball_of m a v b'))
  : SameBall m a (b .fst) (b' .fst)
  ≔ same_ball_trans m a v (b .fst) (ball_of m a v b' .fst) (b' .fst)
      (tr Int (y ↦ SameBall m a (b .fst) y) (ball_of m a v b .fst)
         (ball_of m a v b' .fst) (e .fst) (same_ball_of m a v b))
      (same_ball_sym m a (b' .fst) (ball_of m a v b' .fst)
         (same_ball_of m a v b'))

def RespectsBalls (m : Nat) (a : Siteswap m) (X : Type)
  (f : NonzeroBeat m a → X)
  : Type
  ≔ (b b' : NonzeroBeat m a) → SameBall m a (b .fst) (b' .fst)
    → Id X (f b) (f b')

def ball_universal (m : Nat) (a : Siteswap m) (v : Valid m a) (X : Type)
  (sx : IsSet X) (f : NonzeroBeat m a → X) (h : RespectsBalls m a X f)
  : Contr (Factorisation (NonzeroBeat m a) (Ball m a) X (ball_of m a v) f)
  ≔ section_universal (NonzeroBeat m a) (Ball m a) X sx (ball_of m a v)
      (ball_beat m a v) (ball_of_beat m a v) f
      (b ↦ h b (ball_beat m a v (ball_of m a v b)) (same_ball_of m a v b))

{` The states of siteswap.ny on integer beats. `}
def residue_back (m t d : Nat)
  : Id (Fin (suc. m)) (zmod_of_int m (int_add (pos. t) (negsuc. d)))
      (back m (zmod_of_nat m t) d)
  ≔
  let s ≔ int_add (pos. t) (negsuc. d) in
  zmod_iter_injective m (suc. d) (zmod_of_int m s)
    (back m (zmod_of_nat m t) d)
    (calc
       zmod_iter m (suc. d) (zmod_of_int m s)
       = zmod_of_int m (int_add s (pos. (suc. d)))
           by ← residue_shift m s (suc. d)
       = zmod_of_int m (pos. t)
           by ap (zmod_of_int m)
                (int_eq 2
                   (iadd. (iadd. (ix 1 0) (ineg. (ix 1 1))) (ix 1 1))
                   (ix 1 0) true. (pos. t, (pos. (suc. d), ())))
       = zmod_iter m (suc. d) (back m (zmod_of_nat m t) d)
           by ← zmod_iter_back m (zmod_of_nat m t) d ∎)

def in_state_from_state (m : Nat) (a : Siteswap m) (t e : Nat)
  (h : Le 1 (state m a t e))
  : InState m a (pos. t) (pos. (nat_add t e))
  ≔
  let p
    ≔ nat_sum_pos (fin_sum (suc. m) a)
        (d ↦ nat_delta (history m a t d) (suc. (nat_add e d))) h in
  let d ≔ p .fst in
  let q : Id Nat (history m a t d) (suc. (nat_add e d))
    ≔ id_from_nat_delta (history m a t d) (suc. (nat_add e d)) (p .snd) in
  let s ≔ int_add (pos. t) (negsuc. d) in
  ((e, refl (pos. (nat_add t e))),
   (s,
    ((d,
      int_eq 2 (iadd. (iadd. (ix 1 0) (ineg. (ix 1 1))) (ix 1 1)) (ix 1 0)
        true. (pos. t, (pos. (suc. d), ()))),
     calc
       int_land m a s
       = int_add s (pos. (history m a t d))
           by ap (r ↦ int_add s (pos. (a r))) (residue_back m t d)
       = int_add s (pos. (suc. (nat_add e d)))
           by ap (k ↦ int_add s (pos. k)) q
       = pos. (nat_add t e)
           by int_eq 3
                (iadd. (iadd. (ix 2 0) (ineg. (ix 2 1)))
                   (iadd. (ix 2 2) (ix 2 1))) (iadd. (ix 2 0) (ix 2 2))
                true. (pos. t, (pos. (suc. d), (pos. e, ()))) ∎)))

def state_from_in_state (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t e : Nat) (h : InState m a (pos. t) (pos. (nat_add t e)))
  : Id Nat (state m a t e) 1
  ≔
  let s ≔ h .snd .fst in
  let d ≔ h .snd .snd .fst .fst in
  let P : Int ≔ pos. (suc. d) in
  let ds : Id Int (int_add s P) (pos. t) ≔ h .snd .snd .fst .snd in
  let es : Id Int s (int_add (pos. t) (negsuc. d)) ≔ calc
    s
    = int_add (int_add s P) (negsuc. d)
        by int_eq 2 (ix 1 0)
             (iadd. (iadd. (ix 1 0) (ix 1 1)) (ineg. (ix 1 1))) true.
             (s, (P, ()))
    = int_add (pos. t) (negsuc. d)
        by ap (u ↦ int_add u (negsuc. d)) ds ∎ in
  let rs : Id (Fin (suc. m)) (zmod_of_int m s) (back m (zmod_of_nat m t) d)
    ≔ cat (Fin (suc. m)) (zmod_of_int m s)
        (zmod_of_int m (int_add (pos. t) (negsuc. d)))
        (back m (zmod_of_nat m t) d) (ap (zmod_of_int m) es)
        (residue_back m t d) in
  let throw_s : Id Nat (a (zmod_of_int m s)) (suc. (nat_add e d))
    ≔ ap plus_part
        (int_add_cancel_left s (pos. (a (zmod_of_int m s)))
           (int_add (pos. e) P)
           (calc
              int_land m a s
              = pos. (nat_add t e)
                  by h .snd .snd .snd
              = int_add (int_add s P) (pos. e)
                  by ← ap (u ↦ int_add u (pos. e)) ds
              = int_add s (int_add (pos. e) P)
                  by int_eq 3 (iadd. (iadd. (ix 2 0) (ix 2 1)) (ix 2 2))
                       (iadd. (ix 2 0) (iadd. (ix 2 2) (ix 2 1))) true.
                       (s, (P, (pos. e, ()))) ∎)) in
  let hd : Id Nat (history m a t d) (suc. (nat_add e d))
    ≔ cat Nat (a (back m (zmod_of_nat m t) d)) (a (zmod_of_int m s))
        (suc. (nat_add e d))
        (ap a
           (inv (Fin (suc. m)) (zmod_of_int m s)
              (back m (zmod_of_nat m t) d) rs)) throw_s in
  let g : Nat → Nat
    ≔ j ↦ nat_delta (history m a t j) (suc. (nat_add e j)) in
  let one : Id Nat (g d) 1
    ≔ cat Nat (nat_delta (history m a t d) (suc. (nat_add e d)))
        (nat_delta (suc. (nat_add e d)) (suc. (nat_add e d))) 1
        (ap (x ↦ nat_delta x (suc. (nat_add e d))) hd)
        (nat_delta_self (suc. (nat_add e d))) in
  let lt : Le (suc. d) (fin_sum (suc. m) a)
    ≔ le_trans (suc. d) (suc. (nat_add e d)) (fin_sum (suc. m) a)
        (le_add_left e d)
        (le_from_id (history m a t d) (suc. (nat_add e d))
           (fin_sum (suc. m) a) hd (history_le m a t d)) in
  le_antisym (state m a t e) 1 (state_le_one_from_valid m a v t e)
    (le_trans 1 (g d) (state m a t e)
       (le_from_id_upper 1 1 (g d) (inv Nat (g d) 1 one) ())
       (le_nat_sum (fin_sum (suc. m) a) g d lt))

{` The number of balls: the state at t has balls m a t elements. `}
def lt_window_from_state (m : Nat) (a : Siteswap m) (t e : Nat)
  (h : Id Nat (state m a t e) 1)
  : Le (suc. e) (fin_sum (suc. m) a)
  ≔ match le_dec (suc. e) (fin_sum (suc. m) a) [
| inl. l ↦ l
| inr. nl ↦
    absurd (Le (suc. e) (fin_sum (suc. m) a))
      (no_zero_eq_suc zero.
         (cat Nat zero. (state m a t e) 1
            (inv Nat (state m a t e) zero.
               (state_beyond m a t e
                  (lt_from_not_le (suc. e) (fin_sum (suc. m) a) nl))) h))]

def StateIndex (m : Nat) (a : Siteswap m) (t : Nat) : Type
  ≔ Pair (Fin (fin_sum (suc. m) a))
      (e ↦ Id Nat (state m a t (fin_val (fin_sum (suc. m) a) e)) 1)

def beat_of_state (m : Nat) (a : Siteswap m) (t : Nat)
  (x : StateIndex m a t)
  : StateBeats m a (pos. t)
  ≔
  let e ≔ fin_val (fin_sum (suc. m) a) (x .fst) in
  (pos. (nat_add t e),
   in_state_from_state m a t e
     (le_from_id_upper 1 1 (state m a t e)
        (inv Nat (state m a t e) 1 (x .snd)) ()))

def beat_of_state_bijective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Bijective (StateIndex m a t) (StateBeats m a (pos. t))
      (beat_of_state m a t)
  ≔
  let W ≔ fin_sum (suc. m) a in
  (x y e ↦
     pair_id_from_fst (Fin W) (j ↦ Id Nat (state m a t (fin_val W j)) 1)
       (j ↦ nat_is_set (state m a t (fin_val W j)) 1) x y
       (fin_val_injective W (x .fst) (y .fst)
          (nat_add_cancel_left t (fin_val W (x .fst)) (fin_val W (y .fst))
             (ap plus_part (e .fst)))),
   y ↦
     let k ≔ y .snd .fst .fst in
     let hk : Id Nat (state m a t k) 1
       ≔ state_from_in_state m a v t k
           (tr Int (InState m a (pos. t)) (y .fst) (pos. (nat_add t k))
              (inv Int (pos. (nat_add t k)) (y .fst) (y .snd .fst .snd))
              (y .snd)) in
     let lt ≔ lt_window_from_state m a t k hk in
     let j ≔ fin_of_lt W k lt in
     let x : StateIndex m a t ≔ (
       j,
       tr Nat (z ↦ Id Nat (state m a t z) 1) k (fin_val W j)
         (inv Nat (fin_val W j) k (fin_val_of_lt W k lt)) hk) in
     (x,
      state_beats_id_from_fst m a v (pos. t) (beat_of_state m a t x) y
        (calc
           (pos. (nat_add t (fin_val W j)) : Int)
           = pos. (nat_add t k)
               by ap (z ↦ pos. (nat_add t z)) (fin_val_of_lt W k lt)
           = y .fst
               by y .snd .fst .snd ∎)))

def card_state_beats (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Nat)
  : Card (StateBeats m a (pos. t)) (balls m a t)
  ≔ card_bij (StateBeats m a (pos. t)) (StateIndex m a t) (balls m a t)
      (bij_inv (StateIndex m a t) (StateBeats m a (pos. t))
         (beat_of_state m a t) (beat_of_state_bijective m a v t))
      (bijective_inv (StateIndex m a t) (StateBeats m a (pos. t))
         (beat_of_state m a t) (beat_of_state_bijective m a v t))
      (card_ones (fin_sum (suc. m) a) (state m a t)
         (state_le_one_from_valid m a v t))

def card_ball (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Card (Ball m a) (balls m a zero.)
  ≔ card_state_beats m a v zero.

{` Moving between the states at two times. `}
def state_crossing (m : Nat) (a : Siteswap m) (v : Valid m a) (t u : Int)
  (x : StateBeats m a t)
  : Crossing m a (x .fst) u
  ≔ crossing m a v (x .fst)
      (nonzero_from_in_state m a v t (x .fst) (x .snd)) u

def state_move (m : Nat) (a : Siteswap m) (v : Valid m a) (t u : Int)
  (x : StateBeats m a t)
  : StateBeats m a u
  ≔ (state_crossing m a v t u x .fst, state_crossing m a v t u x .snd .fst)

def same_ball_state_move (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t u : Int) (x : StateBeats m a t)
  : SameBall m a (x .fst) (state_move m a v t u x .fst)
  ≔ state_crossing m a v t u x .snd .snd

def state_move_unique (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t u : Int) (x : StateBeats m a t) (y : StateBeats m a u)
  (b : SameBall m a (x .fst) (y .fst))
  : Id (StateBeats m a u) (state_move m a v t u x) y
  ≔
  let x' ≔ state_move m a v t u x in
  state_beats_id_from_fst m a v u x' y
    (in_state_unique m a v u (x' .fst) (y .fst) (x' .snd) (y .snd)
       (same_ball_trans m a v (x' .fst) (x .fst) (y .fst)
          (same_ball_sym m a (x .fst) (x' .fst)
             (same_ball_state_move m a v t u x)) b))

def state_move_id (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Int)
  (x : StateBeats m a t)
  : Id (StateBeats m a t) (state_move m a v t t x) x
  ≔ state_move_unique m a v t t x x (same_ball_refl m a (x .fst))

def state_move_comp (m : Nat) (a : Siteswap m) (v : Valid m a)
  (s t u : Int) (x : StateBeats m a s)
  : Id (StateBeats m a u) (state_move m a v t u (state_move m a v s t x))
      (state_move m a v s u x)
  ≔
  let y ≔ state_move m a v s t x in
  let z ≔ state_move m a v t u y in
  inv (StateBeats m a u) (state_move m a v s u x) z
    (state_move_unique m a v s u x z
       (same_ball_trans m a v (x .fst) (y .fst) (z .fst)
          (same_ball_state_move m a v s t x)
          (same_ball_state_move m a v t u y)))

def state_move_inverse (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t u : Int) (x : StateBeats m a t)
  : Id (StateBeats m a t) (state_move m a v u t (state_move m a v t u x)) x
  ≔ cat (StateBeats m a t) (state_move m a v u t (state_move m a v t u x))
      (state_move m a v t t x) x (state_move_comp m a v t u t x)
      (state_move_id m a v t x)

def state_move_bijective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t u : Int)
  : Bijective (StateBeats m a t) (StateBeats m a u) (state_move m a v t u)
  ≔ bijective_from_inverse (StateBeats m a t) (StateBeats m a u)
      (state_move m a v t u) (state_move m a v u t)
      (state_move_inverse m a v t u) (state_move_inverse m a v u t)

def state_beats_is_set (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Int)
  : IsSet (StateBeats m a t)
  ≔ pair_is_set Int int_is_set (InState m a t) (in_state_is_prop m a v t)

def state_move_equiv (m : Nat) (a : Siteswap m) (v : Valid m a) (t u : Int)
  (y : StateBeats m a u)
  : Contr
      (Fibre (StateBeats m a t) (StateBeats m a u) (state_move m a v t u) y)
  ≔ contr_fibre_from_inverse (StateBeats m a t) (StateBeats m a u)
      (state_beats_is_set m a v u) (state_move m a v t u)
      (state_move m a v u t) (state_move_inverse m a v t u)
      (state_move_inverse m a v u t) y

def card_state_beats_int (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Int)
  : Card (StateBeats m a t) (balls m a zero.)
  ≔ card_bij (StateBeats m a t) (Ball m a) (balls m a zero.)
      (state_move m a v t (pos. zero.))
      (state_move_bijective m a v t (pos. zero.)) (card_ball m a v)

def balls_from_state_move (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Id Nat (balls m a t) (balls m a zero.)
  ≔ card_unique (StateBeats m a (pos. t)) (balls m a t) (balls m a zero.)
      (card_state_beats m a v t) (card_state_beats_int m a v (pos. t))

{` Cycle sums and winding numbers. `}
def cycle_sum (m : Nat) (a : Siteswap m) (v : Valid m a) (r : Fin (suc. m))
  : Nat
  ≔ nat_sum (cycle_length (suc. m) (landing_perm m a v) r)
      (j ↦ a (iter (Fin (suc. m)) (landing_residue m a) j r))

def iter_land_sum (m : Nat) (a : Siteswap m) (i : Int) (k : Nat)
  : Id Int (iter Int (int_land m a) k i)
      (int_add i
         (pos.
            (nat_sum k
               (j ↦
                a
                  (iter (Fin (suc. m)) (landing_residue m a) j
                     (zmod_of_int m i))))))
  ≔ match k [
| zero. ↦ inv Int (int_add i (pos. zero.)) i (int_add_zero i)
| suc. k ↦
    let g : Nat → Nat
      ≔ j ↦
        a (iter (Fin (suc. m)) (landing_residue m a) j (zmod_of_int m i))
      in
    let x ≔ iter Int (int_land m a) k i in
    calc
      int_land m a x
      = int_add x (pos. (g k))
          by ap (r ↦ int_add x (pos. (a r))) (iter_land_residue m a k i)
      = int_add (int_add i (pos. (nat_sum k g))) (pos. (g k))
          by ap (u ↦ int_add u (pos. (g k))) (iter_land_sum m a i k)
      = int_add i (pos. (nat_add (nat_sum k g) (g k)))
          by int_add_assoc i (pos. (nat_sum k g)) (pos. (g k))
      = int_add i (pos. (nat_sum (suc. k) g))
          by ← ap (n ↦ int_add i (pos. n)) (nat_sum_snoc k g) ∎]

def iter_land_from_residue (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  (i : Int) (ri : Id (Fin (suc. m)) (zmod_of_int m i) r) (k : Nat)
  : Id Int (iter Int (int_land m a) k i)
      (int_add i
         (pos.
            (nat_sum k
               (j ↦ a (iter (Fin (suc. m)) (landing_residue m a) j r)))))
  ≔ cat Int (iter Int (int_land m a) k i)
      (int_add i
         (pos.
            (nat_sum k
               (j ↦
                a
                  (iter (Fin (suc. m)) (landing_residue m a) j
                     (zmod_of_int m i))))))
      (int_add i
         (pos.
            (nat_sum k
               (j ↦ a (iter (Fin (suc. m)) (landing_residue m a) j r)))))
      (iter_land_sum m a i k)
      (ap
         (x ↦
          int_add i
            (pos.
               (nat_sum k
                  (j ↦ a (iter (Fin (suc. m)) (landing_residue m a) j x)))))
         ri)

def cycle_sum_fixes (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m))
  : Id (Fin (suc. m)) (zmod_iter m (cycle_sum m a v r) r) r
  ≔
  let L ≔ cycle_length (suc. m) (landing_perm m a v) r in
  let c ≔ cycle_sum m a v r in
  let i : Int ≔ pos. (fin_val (suc. m) r) in
  let ri : Id (Fin (suc. m)) (zmod_of_int m i) r ≔ zmod_section m r in
  calc
    zmod_iter m c r
    = zmod_iter m c (zmod_of_int m i)
        by ← ap (zmod_iter m c) ri
    = zmod_of_int m (int_add i (pos. c))
        by ← residue_shift m i c
    = zmod_of_int m (iter Int (int_land m a) L i)
        by ← ap (zmod_of_int m) (iter_land_from_residue m a r i ri L)
    = iter (Fin (suc. m)) (landing_residue m a) L (zmod_of_int m i)
        by iter_land_residue m a L i
    = iter (Fin (suc. m)) (landing_residue m a) L r
        by ap (iter (Fin (suc. m)) (landing_residue m a) L) ri
    = r
        by iter_cycle_length (suc. m) (landing_perm m a v) r ∎

def winding (m : Nat) (a : Siteswap m) (v : Valid m a) (r : Fin (suc. m))
  : Nat
  ≔ nat_div m (cycle_sum m a v r)

def cycle_sum_winding (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m))
  : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) (winding m a v r))
  ≔ dvd_from_zmod_of_nat_zero m (cycle_sum m a v r)
      (zmod_of_nat_zero_from_iter m (cycle_sum m a v r) r
         (cycle_sum_fixes m a v r))

def same_cycle_from_same_ball (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i j : Int) (h : SameBall m a i j)
  : SameCycle (suc. m) (landing_perm m a v) (zmod_of_int m i)
      (zmod_of_int m j)
  ≔
  let s ≔ landing_perm m a v in
  let f ≔ landing_residue m a in
  match h [
  | inl. u ↦
      tr (Fin (suc. m)) (x ↦ SameCycle (suc. m) s (zmod_of_int m i) x)
        (iter (Fin (suc. m)) f (u .fst) (zmod_of_int m i))
        (zmod_of_int m j)
        (cat (Fin (suc. m))
           (iter (Fin (suc. m)) f (u .fst) (zmod_of_int m i))
           (zmod_of_int m (iter Int (int_land m a) (u .fst) i))
           (zmod_of_int m j)
           (inv (Fin (suc. m))
              (zmod_of_int m (iter Int (int_land m a) (u .fst) i))
              (iter (Fin (suc. m)) f (u .fst) (zmod_of_int m i))
              (iter_land_residue m a (u .fst) i))
           (ap (zmod_of_int m) (u .snd)))
        (same_cycle_iter (suc. m) s (zmod_of_int m i) (u .fst))
  | inr. w ↦
      same_cycle_sym (suc. m) s (zmod_of_int m j) (zmod_of_int m i)
        (tr (Fin (suc. m)) (x ↦ SameCycle (suc. m) s (zmod_of_int m j) x)
           (iter (Fin (suc. m)) f (suc. (w .fst)) (zmod_of_int m j))
           (zmod_of_int m i)
           (cat (Fin (suc. m))
              (iter (Fin (suc. m)) f (suc. (w .fst)) (zmod_of_int m j))
              (zmod_of_int m (iter Int (int_land m a) (suc. (w .fst)) j))
              (zmod_of_int m i)
              (inv (Fin (suc. m))
                 (zmod_of_int m (iter Int (int_land m a) (suc. (w .fst)) j))
                 (iter (Fin (suc. m)) f (suc. (w .fst)) (zmod_of_int m j))
                 (iter_land_residue m a (suc. (w .fst)) j))
              (ap (zmod_of_int m) (w .snd)))
           (same_cycle_iter (suc. m) s (zmod_of_int m j) (suc. (w .fst))))]

{` The balls of a cycle: there are as many as its winding number. `}
def BallsIn (m : Nat) (a : Siteswap m) (v : Valid m a) (r : Fin (suc. m))
  : Type
  ≔ Pair (Ball m a)
      (x ↦
       SameCycle (suc. m) (landing_perm m a v) r (zmod_of_int m (x .fst)))

def balls_in_id_from_fst (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x y : BallsIn m a v r)
  (e : Id (Ball m a) (x .fst) (y .fst))
  : Id (BallsIn m a v r) x y
  ≔ pair_id_from_fst (Ball m a)
      (z ↦
       SameCycle (suc. m) (landing_perm m a v) r (zmod_of_int m (z .fst)))
      (z ↦
       same_cycle_is_prop (suc. m) (landing_perm m a v) r
         (zmod_of_int m (z .fst))) x y e

def beat_nat (m : Nat) (r : Fin (suc. m)) (q : Nat) : Int
  ≔ pos. (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) q))

def residue_beat_nat (m : Nat) (r : Fin (suc. m)) (q : Nat)
  : Id (Fin (suc. m)) (zmod_of_int m (beat_nat m r q)) r
  ≔ zmod_of_nat_euclid m r q

def iter_beat_nat (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) w)) (q : Nat)
  : Id Int
      (iter Int (int_land m a)
         (cycle_length (suc. m) (landing_perm m a v) r) (beat_nat m r q))
      (beat_nat m r (nat_add q w))
  ≔
  let L ≔ cycle_length (suc. m) (landing_perm m a v) r in
  let x ≔ fin_val (suc. m) r in
  calc
    iter Int (int_land m a) L (beat_nat m r q)
    = int_add (beat_nat m r q) (pos. (cycle_sum m a v r))
        by iter_land_from_residue m a r (beat_nat m r q)
             (residue_beat_nat m r q) L
    = int_add (beat_nat m r q) (pos. (nat_mul (suc. m) w))
        by ap (k ↦ int_add (beat_nat m r q) (pos. k)) e
    = beat_nat m r (nat_add q w)
        by ap (k ↦ pos. k)
             (cat Nat
                (nat_add (nat_add x (nat_mul (suc. m) q))
                   (nat_mul (suc. m) w))
                (nat_add x
                   (nat_add (nat_mul (suc. m) q) (nat_mul (suc. m) w)))
                (nat_add x (nat_mul (suc. m) (nat_add q w)))
                (nat_add_assoc x (nat_mul (suc. m) q) (nat_mul (suc. m) w))
                (ap (nat_add x)
                   (inv Nat (nat_mul (suc. m) (nat_add q w))
                      (nat_add (nat_mul (suc. m) q) (nat_mul (suc. m) w))
                      (nat_mul_add_left (suc. m) q w)))) ∎

def iter_cycle_beat (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) w)) (c q : Nat)
  : Id Int
      (iter Int (int_land m a)
         (nat_mul (cycle_length (suc. m) (landing_perm m a v) r) c)
         (beat_nat m r q)) (beat_nat m r (nat_add q (nat_mul w c)))
  ≔ match c [
| zero. ↦ refl (beat_nat m r q)
| suc. c ↦
    let L ≔ cycle_length (suc. m) (landing_perm m a v) r in
    calc
      iter Int (int_land m a) (nat_add (nat_mul L c) L) (beat_nat m r q)
      = iter Int (int_land m a) L
          (iter Int (int_land m a) (nat_mul L c) (beat_nat m r q))
          by iter_add Int (int_land m a) (nat_mul L c) L (beat_nat m r q)
      = iter Int (int_land m a) L (beat_nat m r (nat_add q (nat_mul w c)))
          by ap (iter Int (int_land m a) L)
               (iter_cycle_beat m a v r w e c q)
      = beat_nat m r (nat_add (nat_add q (nat_mul w c)) w)
          by iter_beat_nat m a v r w e (nat_add q (nat_mul w c))
      = beat_nat m r (nat_add q (nat_add (nat_mul w c) w))
          by ap (beat_nat m r) (nat_add_assoc q (nat_mul w c) w) ∎]

def beat_shift_from_iter (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) w)) (q q' k : Nat)
  (p : Id Int (iter Int (int_land m a) k (beat_nat m r q))
         (beat_nat m r q'))
  : Id Nat q'
      (nat_add q (nat_mul w (cycle_quot (suc. m) (landing_perm m a v) r k)))
  ≔
  let s ≔ landing_perm m a v in
  let f ≔ landing_residue m a in
  let c ≔ cycle_quot (suc. m) s r k in
  let fix : Id (Fin (suc. m)) (iter (Fin (suc. m)) f k r) r ≔ calc
    iter (Fin (suc. m)) f k r
    = iter (Fin (suc. m)) f k (zmod_of_int m (beat_nat m r q))
        by ← ap (iter (Fin (suc. m)) f k) (residue_beat_nat m r q)
    = zmod_of_int m (iter Int (int_land m a) k (beat_nat m r q))
        by ← iter_land_residue m a k (beat_nat m r q)
    = zmod_of_int m (beat_nat m r q')
        by ap (zmod_of_int m) p
    = r
        by residue_beat_nat m r q' ∎ in
  let eb
    : Id Int (beat_nat m r q') (beat_nat m r (nat_add q (nat_mul w c)))
    ≔ calc
    beat_nat m r q'
    = iter Int (int_land m a) k (beat_nat m r q)
        by ← p
    = iter Int (int_land m a) (nat_mul (cycle_length (suc. m) s r) c)
        (beat_nat m r q)
        by ap (j ↦ iter Int (int_land m a) j (beat_nat m r q))
             (dvd_from_iter_fixes (suc. m) s r k fix)
    = beat_nat m r (nat_add q (nat_mul w c))
        by iter_cycle_beat m a v r w e c q ∎ in
  nat_mul_cancel_left m q' (nat_add q (nat_mul w c))
    (nat_add_cancel_left (fin_val (suc. m) r) (nat_mul (suc. m) q')
       (nat_mul (suc. m) (nat_add q (nat_mul w c))) (ap plus_part eb))

def eq_from_shift_below (q q' w c : Nat) (l : Le (suc. q') w)
  (e : Id Nat q' (nat_add q (nat_mul w c)))
  : Id Nat q' q
  ≔ match c [
| zero. ↦ e
| suc. c ↦
    absurd (Id Nat q' q)
      (no_suc_le_self q'
         (le_trans (suc. q') w q' l
            (le_from_id_upper w (nat_add (nat_add q (nat_mul w c)) w) q'
               (cat Nat (nat_add (nat_add q (nat_mul w c)) w)
                  (nat_add q (nat_add (nat_mul w c) w)) q'
                  (nat_add_assoc q (nat_mul w c) w)
                  (inv Nat q' (nat_add q (nat_add (nat_mul w c) w)) e))
               (le_add_left (nat_add q (nat_mul w c)) w))))]

def residue_on_ball (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x : BallsIn m a v r)
  : Pair Nat
      (j ↦
       Id (Fin (suc. m))
         (zmod_of_int m (iter Int (int_land m a) j (x .fst .fst))) r)
  ≔
  let s ≔ landing_perm m a v in
  let X ≔ x .fst .fst in
  let h ≔ same_cycle_sym (suc. m) s r (zmod_of_int m X) (x .snd) in
  (h .fst,
   cat (Fin (suc. m)) (zmod_of_int m (iter Int (int_land m a) (h .fst) X))
     (iter (Fin (suc. m)) (landing_residue m a) (h .fst) (zmod_of_int m X))
     r (iter_land_residue m a (h .fst) X) (h .snd .snd))

def no_balls_in_zero (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (e : Id Nat (cycle_sum m a v r) zero.)
  (x : BallsIn m a v r)
  : Empty
  ≔
  let X ≔ x .fst .fst in
  let hX ≔ nonzero_from_in_state m a v (pos. zero.) X (x .fst .snd) in
  let jr ≔ residue_on_ball m a v r x in
  let y ≔ iter Int (int_land m a) (jr .fst) X in
  no_return m a v y (nonzero_iter m a v X hX (jr .fst))
    (least_fixes (suc. m) (landing_perm m a v) r .fst)
    (calc
       iter Int (int_land m a)
         (cycle_length (suc. m) (landing_perm m a v) r) y
       = int_add y (pos. (cycle_sum m a v r))
           by iter_land_from_residue m a r y (jr .snd)
                (cycle_length (suc. m) (landing_perm m a v) r)
       = int_add y (pos. zero.)
           by ap (k ↦ int_add y (pos. k)) e
       = y
           by int_add_zero y ∎)

def nonzero_residue (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) (suc. w)))
  : Le 1 (a r)
  ≔ match le_dec 1 (a r) [
| inl. h ↦ h
| inr. nh ↦
    let L ≔ cycle_length (suc. m) (landing_perm m a v) r in
    let i : Int ≔ pos. (fin_val (suc. m) r) in
    let ri : Id (Fin (suc. m)) (zmod_of_int m i) r ≔ zmod_section m r in
    let z : Id Nat (a (zmod_of_int m i)) zero.
      ≔ cat Nat (a (zmod_of_int m i)) (a r) zero. (ap a ri)
          (zero_from_not_pos (a r) nh) in
    let c0 : Id Nat (cycle_sum m a v r) zero.
      ≔ ap plus_part
          (int_add_cancel_left i (pos. (cycle_sum m a v r)) (pos. zero.)
             (calc
                int_add i (pos. (cycle_sum m a v r))
                = iter Int (int_land m a) L i
                    by ← iter_land_from_residue m a r i ri L
                = i
                    by iter_fixed Int (int_land m a) i (zero_land m a i z)
                         L
                = int_add i (pos. zero.)
                    by ← int_add_zero i ∎)) in
    absurd (Le 1 (a r))
      (no_suc_eq_zero (nat_add (nat_mul (suc. m) w) m)
         (cat Nat (nat_mul (suc. m) (suc. w)) (cycle_sum m a v r) zero.
            (inv Nat (cycle_sum m a v r) (nat_mul (suc. m) (suc. w)) e) c0))]

def nonzero_beat_nat (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  (q : Nat) (h : Le 1 (a r))
  : Nonzero m a (beat_nat m r q)
  ≔ tr (Fin (suc. m)) (x ↦ Le 1 (a x)) r (zmod_of_int m (beat_nat m r q))
      (inv (Fin (suc. m)) (zmod_of_int m (beat_nat m r q)) r
         (residue_beat_nat m r q)) h

def ball_in (m : Nat) (a : Siteswap m) (v : Valid m a) (r : Fin (suc. m))
  (h : Le 1 (a r)) (q : Nat)
  : BallsIn m a v r
  ≔
  let b : NonzeroBeat m a ≔ (beat_nat m r q, nonzero_beat_nat m a r q h) in
  (ball_of m a v b,
   tr (Fin (suc. m))
     (x ↦
      SameCycle (suc. m) (landing_perm m a v) x
        (zmod_of_int m (ball_of m a v b .fst)))
     (zmod_of_int m (beat_nat m r q)) r (residue_beat_nat m r q)
     (same_cycle_from_same_ball m a v (beat_nat m r q)
        (ball_of m a v b .fst) (same_ball_of m a v b)))

def ball_in_injective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) w)) (h : Le 1 (a r))
  (q q' : Nat) (l : Le (suc. q) w) (l' : Le (suc. q') w)
  (p : Id (BallsIn m a v r) (ball_in m a v r h q) (ball_in m a v r h q'))
  : Id Nat q q'
  ≔
  let s ≔ landing_perm m a v in
  let b : NonzeroBeat m a ≔ (beat_nat m r q, nonzero_beat_nat m a r q h) in
  let b' : NonzeroBeat m a ≔ (beat_nat m r q', nonzero_beat_nat m a r q' h)
  in
  match same_ball_from_ball_of_id m a v b b' (p .fst) [
  | inl. u ↦
      inv Nat q' q
        (eq_from_shift_below q q' w (cycle_quot (suc. m) s r (u .fst)) l'
           (beat_shift_from_iter m a v r w e q q' (u .fst) (u .snd)))
  | inr. u ↦
      eq_from_shift_below q' q w (cycle_quot (suc. m) s r (suc. (u .fst)))
        l (beat_shift_from_iter m a v r w e q' q (suc. (u .fst)) (u .snd))]

def ball_in_onto (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) (suc. w)))
  (h : Le 1 (a r)) (x : BallsIn m a v r)
  : Pair (Fin (suc. w))
      (q ↦ Id (BallsIn m a v r) (ball_in m a v r h (fin_val (suc. w) q)) x)
  ≔
  let L ≔ cycle_length (suc. m) (landing_perm m a v) r in
  let X ≔ x .fst .fst in
  let jr ≔ residue_on_ball m a v r x in
  let j ≔ jr .fst in
  let y ≔ iter Int (int_land m a) j X in
  let ley : IntLe (pos. zero.) y
    ≔ int_le_trans (pos. zero.) X y (x .fst .snd .fst) (le_iter m a X j) in
  let Y : Nat ≔ nat_add zero. (ley .fst) in
  let eY : Id Int (pos. Y) y ≔ ley .snd in
  let rY : Id (Fin (suc. m)) (zmod_of_nat m Y) r
    ≔ cat (Fin (suc. m)) (zmod_of_nat m Y) (zmod_of_int m y) r
        (ap (zmod_of_int m) eY) (jr .snd) in
  let q0 ≔ nat_div m Y in
  let q ≔ zmod_of_nat w q0 in
  let c ≔ nat_div w q0 in
  let yq : Id Int (beat_nat m r q0) y
    ≔ cat Int (beat_nat m r q0) (pos. Y) y
        (ap (k ↦ pos. k)
           (cat Nat (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) q0))
              (nat_add (fin_val (suc. m) (zmod_of_nat m Y))
                 (nat_mul (suc. m) q0)) Y
              (ap (z ↦ nat_add (fin_val (suc. m) z) (nat_mul (suc. m) q0))
                 (inv (Fin (suc. m)) (zmod_of_nat m Y) r rY))
              (nat_div_mod m Y))) eY in
  let path
    : Id Int
        (iter Int (int_land m a) (nat_mul L c)
           (beat_nat m r (fin_val (suc. w) q))) y ≔ calc
    iter Int (int_land m a) (nat_mul L c)
      (beat_nat m r (fin_val (suc. w) q))
    = beat_nat m r (nat_add (fin_val (suc. w) q) (nat_mul (suc. w) c))
        by iter_cycle_beat m a v r (suc. w) e c (fin_val (suc. w) q)
    = beat_nat m r q0
        by ap (beat_nat m r) (nat_div_mod w q0)
    = y
        by yq ∎ in
  let b : NonzeroBeat m a ≔ (
    beat_nat m r (fin_val (suc. w) q),
    nonzero_beat_nat m a r (fin_val (suc. w) q) h) in
  let sb : SameBall m a (b .fst) X
    ≔ same_ball_trans m a v (b .fst) y X (inl. (nat_mul L c, path))
        (same_ball_sym m a X y (inl. (j, refl y))) in
  (q,
   balls_in_id_from_fst m a v r (ball_in m a v r h (fin_val (suc. w) q)) x
     (cat (Ball m a) (ball_of m a v b)
        (ball_of m a v (ball_beat m a v (x .fst))) (x .fst)
        (ball_of_id_from_same_ball m a v b (ball_beat m a v (x .fst)) sb)
        (ball_of_beat m a v (x .fst))))

def card_balls_in_at (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (w : Nat)
  (e : Id Nat (cycle_sum m a v r) (nat_mul (suc. m) w))
  : Card (BallsIn m a v r) w
  ≔ match w [
| zero. ↦ (
    x ↦ absurd (Fin zero.) (no_balls_in_zero m a v r e x),
    (x x' _ ↦
       absurd (Id (BallsIn m a v r) x x') (no_balls_in_zero m a v r e x),
     y ↦ match y [ ]))
| suc. w ↦
    let h ≔ nonzero_residue m a v r w e in
    let g : Fin (suc. w) → BallsIn m a v r
      ≔ q ↦ ball_in m a v r h (fin_val (suc. w) q) in
    let bg : Bijective (Fin (suc. w)) (BallsIn m a v r) g ≔ (
      q q' p ↦
        fin_val_injective (suc. w) q q'
          (ball_in_injective m a v r (suc. w) e h (fin_val (suc. w) q)
             (fin_val (suc. w) q') (fin_val_lt (suc. w) q)
             (fin_val_lt (suc. w) q') p),
      x ↦ ball_in_onto m a v r w e h x) in
    (bij_inv (Fin (suc. w)) (BallsIn m a v r) g bg,
     bijective_inv (Fin (suc. w)) (BallsIn m a v r) g bg)]

def card_balls_in (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m))
  : Card (BallsIn m a v r) (winding m a v r)
  ≔ card_balls_in_at m a v r (winding m a v r) (cycle_sum_winding m a v r)

def balls_in_beat (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x : BallsIn m a v r) (i : Int)
  (b : SameBall m a (x .fst .fst) i)
  : SameCycle (suc. m) (landing_perm m a v) r (zmod_of_int m i)
  ≔ same_cycle_trans (suc. m) (landing_perm m a v) r
      (zmod_of_int m (x .fst .fst)) (zmod_of_int m i) (x .snd)
      (same_cycle_from_same_ball m a v (x .fst .fst) i b)

def balls_in_from_beat (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x : Ball m a) (i : Int) (b : SameBall m a (x .fst) i)
  (h : SameCycle (suc. m) (landing_perm m a v) r (zmod_of_int m i))
  : BallsIn m a v r
  ≔ (
  x,
  same_cycle_trans (suc. m) (landing_perm m a v) r (zmod_of_int m i)
    (zmod_of_int m (x .fst)) h
    (same_cycle_from_same_ball m a v i (x .fst)
       (same_ball_sym m a (x .fst) i b)))

def balls_in_move (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r r' : Fin (suc. m)) (h : SameCycle (suc. m) (landing_perm m a v) r r')
  (x : BallsIn m a v r)
  : BallsIn m a v r'
  ≔ (
  x .fst,
  same_cycle_trans (suc. m) (landing_perm m a v) r' r
    (zmod_of_int m (x .fst .fst))
    (same_cycle_sym (suc. m) (landing_perm m a v) r r' h) (x .snd))

def balls_in_move_bijective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r r' : Fin (suc. m)) (h : SameCycle (suc. m) (landing_perm m a v) r r')
  : Bijective (BallsIn m a v r) (BallsIn m a v r')
      (balls_in_move m a v r r' h)
  ≔
  let h' ≔ same_cycle_sym (suc. m) (landing_perm m a v) r r' h in
  (x y e ↦ balls_in_id_from_fst m a v r x y (e .fst),
   y ↦ (
     balls_in_move m a v r' r h' y,
     balls_in_id_from_fst m a v r'
       (balls_in_move m a v r r' h (balls_in_move m a v r' r h' y)) y
       (refl (y .fst))))

def winding_same_cycle (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r r' : Fin (suc. m)) (h : SameCycle (suc. m) (landing_perm m a v) r r')
  : Id Nat (winding m a v r) (winding m a v r')
  ≔ card_unique (BallsIn m a v r) (winding m a v r) (winding m a v r')
      (card_balls_in m a v r)
      (card_bij (BallsIn m a v r) (BallsIn m a v r') (winding m a v r')
         (balls_in_move m a v r r' h)
         (balls_in_move_bijective m a v r r' h) (card_balls_in m a v r'))

def cycle_sum_same_cycle (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r r' : Fin (suc. m)) (h : SameCycle (suc. m) (landing_perm m a v) r r')
  : Id Nat (cycle_sum m a v r) (cycle_sum m a v r')
  ≔ calc
  cycle_sum m a v r
  = nat_mul (suc. m) (winding m a v r)
      by cycle_sum_winding m a v r
  = nat_mul (suc. m) (winding m a v r')
      by ap (nat_mul (suc. m)) (winding_same_cycle m a v r r' h)
  = cycle_sum m a v r'
      by ← cycle_sum_winding m a v r' ∎

{` The winding numbers add up to the number of balls. `}
def cycle_winding (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (d : Dec (IsCycleRep (suc. m) (landing_perm m a v) r))
  : Nat
  ≔ match d [ inl. _ ↦ winding m a v r | inr. _ ↦ zero. ]

def winding_total (m : Nat) (a : Siteswap m) (v : Valid m a) : Nat
  ≔ fin_sum (suc. m)
      (r ↦
       cycle_winding m a v r
         (cycle_rep_dec (suc. m) (landing_perm m a v) r))

def ball_cycle (m : Nat) (a : Siteswap m) (v : Valid m a) (x : Ball m a)
  : Fin (suc. m)
  ≔ cycle_of (suc. m) (landing_perm m a v) (zmod_of_int m (x .fst)) .fst

def BallsAt (m : Nat) (a : Siteswap m) (v : Valid m a) (r : Fin (suc. m))
  : Type
  ≔ Pair (Ball m a) (x ↦ Id (Fin (suc. m)) (ball_cycle m a v x) r)

def balls_at_id_from_fst (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x y : BallsAt m a v r)
  (e : Id (Ball m a) (x .fst) (y .fst))
  : Id (BallsAt m a v r) x y
  ≔ pair_id_from_fst (Ball m a)
      (z ↦ Id (Fin (suc. m)) (ball_cycle m a v z) r)
      (z ↦ fin_is_set (suc. m) (ball_cycle m a v z) r) x y e

def balls_in_from_at (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x : BallsAt m a v r)
  : BallsIn m a v r
  ≔
  let s ≔ landing_perm m a v in
  let i ≔ zmod_of_int m (x .fst .fst) in
  (x .fst,
   same_cycle_sym (suc. m) s i r
     (tr (Fin (suc. m)) (r' ↦ SameCycle (suc. m) s i r')
        (ball_cycle m a v (x .fst)) r (x .snd)
        (same_cycle_cycle_of (suc. m) s i)))

def balls_at_from_in (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (e : IsCycleRep (suc. m) (landing_perm m a v) r)
  (x : BallsIn m a v r)
  : BallsAt m a v r
  ≔
  let s ≔ landing_perm m a v in
  let i ≔ zmod_of_int m (x .fst .fst) in
  (x .fst,
   cat (Fin (suc. m)) (cycle_of (suc. m) s i .fst)
     (cycle_of (suc. m) s r .fst) r
     (inv (Fin (suc. m)) (cycle_of (suc. m) s r .fst)
        (cycle_of (suc. m) s i .fst)
        (cycle_of_id_from_same_cycle (suc. m) s r i (x .snd) .fst)) e)

def balls_in_from_at_bijective (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (e : IsCycleRep (suc. m) (landing_perm m a v) r)
  : Bijective (BallsAt m a v r) (BallsIn m a v r)
      (balls_in_from_at m a v r)
  ≔ (
  x y p ↦ balls_at_id_from_fst m a v r x y (p .fst),
  y ↦ (
    balls_at_from_in m a v r e y,
    balls_in_id_from_fst m a v r
      (balls_in_from_at m a v r (balls_at_from_in m a v r e y)) y
      (refl (y .fst))))

def no_balls_at (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m))
  (ne : IsCycleRep (suc. m) (landing_perm m a v) r → Empty)
  (x : BallsAt m a v r)
  : Empty
  ≔
  let s ≔ landing_perm m a v in
  ne
    (tr (Fin (suc. m)) (IsCycleRep (suc. m) s) (ball_cycle m a v (x .fst))
       r (x .snd)
       (cycle_rep_cycle_of (suc. m) s (zmod_of_int m (x .fst .fst))))

def card_balls_at (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (d : Dec (IsCycleRep (suc. m) (landing_perm m a v) r))
  : Card (BallsAt m a v r) (cycle_winding m a v r d)
  ≔ match d [
| inl. e ↦
    card_bij (BallsAt m a v r) (BallsIn m a v r) (winding m a v r)
      (balls_in_from_at m a v r) (balls_in_from_at_bijective m a v r e)
      (card_balls_in m a v r)
| inr. ne ↦ card_empty (BallsAt m a v r) (no_balls_at m a v r ne)]

def card_ball_winding (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Card (Ball m a) (winding_total m a v)
  ≔ card_classified (Ball m a) (suc. m) (ball_cycle m a v)
      (r ↦
       cycle_winding m a v r
         (cycle_rep_dec (suc. m) (landing_perm m a v) r))
      (r ↦
       card_balls_at m a v r
         (cycle_rep_dec (suc. m) (landing_perm m a v) r))

def winding_total_balls (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Id Nat (winding_total m a v) (balls m a zero.)
  ≔ card_unique (Ball m a) (winding_total m a v) (balls m a zero.)
      (card_ball_winding m a v) (card_ball m a v)

{` Examples: 531, 441 and 000. `}
def cycles_531
  : Prod
      (Id Nat (cycle_length 3 (landing_perm 2 (ss3 5 3 1) valid_531) none.)
         2)
      (Prod
         (Id Nat
            (cycle_length 3 (landing_perm 2 (ss3 5 3 1) valid_531)
               (some. none.)) 1)
         (Prod
            (Id (Fin 3)
               (cycle_of 3 (landing_perm 2 (ss3 5 3 1) valid_531)
                  (some. (some. none.)) .fst) none.)
            (Id (Fin 3)
               (cycle_of 3 (landing_perm 2 (ss3 5 3 1) valid_531)
                  (some. none.) .fst) (some. none.))))
  ≔ (
  refl (2 : Nat),
  (refl (1 : Nat), (refl (none. : Fin 3), refl (some. none. : Fin 3))))

def windings_531
  : Prod (Id Nat (cycle_sum 2 (ss3 5 3 1) valid_531 none.) 6)
      (Prod (Id Nat (winding 2 (ss3 5 3 1) valid_531 none.) 2)
         (Prod (Id Nat (cycle_sum 2 (ss3 5 3 1) valid_531 (some. none.)) 3)
            (Prod
               (Id Nat (winding 2 (ss3 5 3 1) valid_531 (some. none.)) 1)
               (Id Nat
                  (nat_add (winding 2 (ss3 5 3 1) valid_531 none.)
                     (winding 2 (ss3 5 3 1) valid_531 (some. none.)))
                  (balls 2 (ss3 5 3 1) zero.)))))
  ≔ (
  refl (6 : Nat),
  (refl (2 : Nat), (refl (3 : Nat), (refl (1 : Nat), refl (3 : Nat)))))

def balls_in_531_02 : Card (BallsIn 2 (ss3 5 3 1) valid_531 none.) 2
  ≔ card_balls_in 2 (ss3 5 3 1) valid_531 none.

def balls_in_531_1 : Card (BallsIn 2 (ss3 5 3 1) valid_531 (some. none.)) 1
  ≔ card_balls_in 2 (ss3 5 3 1) valid_531 (some. none.)

def trajectories_531
  : Prod
      (Id Int (ball_of 2 (ss3 5 3 1) valid_531 (pos. 5, ()) .fst) (pos. 0))
      (Prod
         (Id Int (ball_of 2 (ss3 5 3 1) valid_531 (negsuc. 5, ()) .fst)
            (pos. 0))
         (Prod
            (Id Int (ball_of 2 (ss3 5 3 1) valid_531 (pos. 4, ()) .fst)
               (pos. 1))
            (Id Int (ball_of 2 (ss3 5 3 1) valid_531 (pos. 3, ()) .fst)
               (pos. 2))))
  ≔ (
  refl (pos. 0 : Int),
  (refl (pos. 0 : Int), (refl (pos. 1 : Int), refl (pos. 2 : Int))))

def balls_of_cycles_531
  : Prod
      (Id Int (ball_in 2 (ss3 5 3 1) valid_531 none. () 0 .fst .fst)
         (pos. 0))
      (Prod
         (Id Int (ball_in 2 (ss3 5 3 1) valid_531 none. () 1 .fst .fst)
            (pos. 2))
         (Id Int
            (ball_in 2 (ss3 5 3 1) valid_531 (some. none.) () 0 .fst .fst)
            (pos. 1)))
  ≔ (refl (pos. 0 : Int), (refl (pos. 2 : Int), refl (pos. 1 : Int)))

def moves_531
  : Prod
      (Id Int
         (state_move 2 (ss3 5 3 1) valid_531 (pos. 0) (pos. 7)
            (ball_of 2 (ss3 5 3 1) valid_531 (pos. 5, ())) .fst) (pos. 11))
      (Id Int
         (state_move 2 (ss3 5 3 1) valid_531 (pos. 0) (negsuc. 2)
            (ball_of 2 (ss3 5 3 1) valid_531 (pos. 5, ())) .fst)
         (negsuc. 0))
  ≔ (refl (pos. 11 : Int), refl (negsuc. 0 : Int))

def state_531_negative : Card (StateBeats 2 (ss3 5 3 1) (negsuc. 2)) 3
  ≔ card_state_beats_int 2 (ss3 5 3 1) valid_531 (negsuc. 2)

def windings_441
  : Prod
      (Id Nat (cycle_length 3 (landing_perm 2 (ss3 4 4 1) valid_441) none.)
         3) (Id Nat (winding 2 (ss3 4 4 1) valid_441 none.) 3)
  ≔ (refl (3 : Nat), refl (3 : Nat))

def winding_totals
  : Prod (Id Nat (winding_total 2 (ss3 5 3 1) valid_531) 3)
      (Id Nat (winding_total 2 (ss3 4 4 1) valid_441) 3)
  ≔ (refl (3 : Nat), refl (3 : Nat))

def balls_000 : Card (Ball 2 (ss3 0 0 0)) 0
  ≔ card_ball 2 (ss3 0 0 0) valid_000
