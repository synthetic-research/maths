{` Siteswaps: validity, the permutation test, the state of the balls in
the air, and the number of balls.

A siteswap of period m + 1 is a vector a : Fin (m + 1) → ℕ of throw
heights (Siteswap), repeated over the beats: the throw at beat t is the
entry at the residue of t mod (m + 1) (throw). The ball thrown at beat t
is caught and thrown again at beat t + a (t mod (m + 1)) (land), and a
throw of 0 is an empty beat. The pattern is valid when no two throws land
at the same beat, that is, when the landing map is injective (Valid), a
proposition (valid_is_prop). Beats here are natural numbers.

The permutation test. The throw at residue r lands at the residue of
r + a r (landing_residue), and the landing beat of t reduces to the
landing residue of t mod (m + 1) (zmod_land). The landing map is
injective exactly when the landing residues are: validity, a statement
about all beats, has maps both ways to a test on m + 1 residues
(valid_from_injective, injective_from_valid), which finite search decides
(valid_dec). One direction cancels the throw; the other takes two
residues with the same landing residue and, by Euclidean division, finds
beats of those residues that land at the same beat. For a valid siteswap
the landing residues are onto as well as injective
(landing_residue_onto_from_valid). This follows from the count of balls
below rather than from the pigeonhole principle: exactly one ball lands
at each beat whose throw is not 0, and a residue whose throw is 0 is its
own landing residue. So validity has maps both ways to the landing
residues being a bijection, a permutation of the residues
(bijective_from_valid, valid_from_bijective).

States. Looking back through residues, the throw made d + 1 beats before
beat t is a at back m r d, where r is the residue of t (history), so the
pattern has been running forever: the balls in the air at beat 0 were
thrown before it. That throw is in the air at t and lands at beat t + e
exactly when it is d + 1 + e. The state at t (state) counts, for each e,
the balls in the air at t that land at t + e, looking back as many beats
as the sum of the throws (window), which no throw exceeds (throw_le). So
no ball lands that many beats after t or later (state_beyond). For every
siteswap, the state moves by one beat by shifting and adding the ball
thrown at t (state_succ): the balls in the air at t + 1 that land at
t + 1 + e are those in the air at t that land there, together with the
new ball if a t = e + 1. For a valid siteswap, no two balls in the air
land at the same beat (no_collision_from_valid), so the state is a set
(state_le_one_from_valid), and at most one ball lands at t, none when the
throw at t is 0 (state_zero_le_from_valid).

The number of balls. balls m a t is the size of the state at t, and
air_time m a t is the sum of the remaining air times e of its balls. For
every siteswap, the size grows by the ball thrown at t and shrinks by the
balls landing at t (balls_succ), and the remaining air time at t + 1 plus
the size at t + 1 is the remaining air time at t plus the throw at t
(air_time_succ). For a valid siteswap the size never decreases
(balls_le_succ_from_valid), and it has period m + 1 (balls_period), so it
is constant (balls_succ_from_valid, balls_from_valid): it is the number
of balls. Then exactly one ball lands at each beat with a nonzero throw
and none at the others (landing_from_valid), and the remaining air time
loses the number of balls and gains the throw at each beat
(air_time_succ_from_valid). The remaining air time has period m + 1
(air_time_period), so the sizes of the states at the m + 1 beats of a
period add up to the sum of the throws, for every siteswap (sum_balls).
For a valid siteswap, m + 1 times the number of balls is the sum of the
throws (average_from_valid): the number of balls is the average throw,
and m + 1 divides the sum (divides_sum_from_valid).

Examples. 3, 51, 441 and 531 are valid with three balls, and the throws
of 531 at residues 0, 1 and 2 land at residues 2, 1 and 0. 432 also has
average 3, but the balls thrown at beats 0 and 1 both land at beat 4, so
it is not valid: in its state at beat 0, three balls land at beat 1, and
the number of balls in the air changes from beat to beat. With empty
beats, 000 is valid with no balls and 02 with one. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/zmod"

{` Siteswaps, the landing map and validity. `}
def Siteswap (m : Nat) : Type ≔ Fin (suc. m) → Nat

def throw (m : Nat) (a : Siteswap m) (t : Nat) : Nat ≔ a (zmod_of_nat m t)

def land (m : Nat) (a : Siteswap m) (t : Nat) : Nat
  ≔ nat_add t (throw m a t)

def Valid (m : Nat) (a : Siteswap m) : Type ≔ Injective Nat Nat (land m a)

def valid_is_prop (m : Nat) (a : Siteswap m) : IsProp (Valid m a)
  ≔ pi_is_prop Nat
      (s ↦ (t : Nat) → Id Nat (land m a s) (land m a t) → Id Nat s t)
      (s ↦
       pi_is_prop Nat (t ↦ Id Nat (land m a s) (land m a t) → Id Nat s t)
         (t ↦
          pi_is_prop (Id Nat (land m a s) (land m a t)) (_ ↦ Id Nat s t)
            (_ ↦ nat_is_set s t)))

{` The permutation test. `}
def landing_residue (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  : Fin (suc. m)
  ≔ zmod_of_nat m (nat_add (fin_val (suc. m) r) (a r))

def zmod_land (m : Nat) (a : Siteswap m) (t : Nat)
  : Id (Fin (suc. m)) (zmod_of_nat m (land m a t))
      (landing_residue m a (zmod_of_nat m t))
  ≔ cat (Fin (suc. m)) (zmod_of_nat m (land m a t))
      (zmod_iter m (throw m a t) (zmod_of_nat m t))
      (landing_residue m a (zmod_of_nat m t))
      (zmod_of_nat_add_iter m t (throw m a t))
      (inv (Fin (suc. m)) (landing_residue m a (zmod_of_nat m t))
         (zmod_iter m (throw m a t) (zmod_of_nat m t))
         (zmod_of_nat_shift m (zmod_of_nat m t) (throw m a t)))

def valid_from_injective (m : Nat) (a : Siteswap m)
  (inj : Injective (Fin (suc. m)) (Fin (suc. m)) (landing_residue m a))
  : Valid m a
  ≔ s t e ↦
  let r
    ≔ inj (zmod_of_nat m s) (zmod_of_nat m t)
        (cat (Fin (suc. m)) (landing_residue m a (zmod_of_nat m s))
           (zmod_of_nat m (land m a s))
           (landing_residue m a (zmod_of_nat m t))
           (inv (Fin (suc. m)) (zmod_of_nat m (land m a s))
              (landing_residue m a (zmod_of_nat m s)) (zmod_land m a s))
           (cat (Fin (suc. m)) (zmod_of_nat m (land m a s))
              (zmod_of_nat m (land m a t))
              (landing_residue m a (zmod_of_nat m t))
              (ap (zmod_of_nat m) e) (zmod_land m a t))) in
  nat_add_cancel_right (throw m a s) s t
    (cat Nat (land m a s) (land m a t) (nat_add t (throw m a s)) e
       (ap (nat_add t)
          (ap a (inv (Fin (suc. m)) (zmod_of_nat m s) (zmod_of_nat m t) r))))

{` The beat r + (m + 1) k lands at r + a r + (m + 1) k. `}
def land_euclid (m : Nat) (a : Siteswap m) (r : Fin (suc. m)) (k : Nat)
  : Id Nat (land m a (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)))
      (nat_add (nat_add (fin_val (suc. m) r) (a r)) (nat_mul (suc. m) k))
  ≔ cat Nat (land m a (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)))
      (nat_add (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)) (a r))
      (nat_add (nat_add (fin_val (suc. m) r) (a r)) (nat_mul (suc. m) k))
      (ap
         (x ↦
          nat_add (nat_add (fin_val (suc. m) r) (nat_mul (suc. m) k)) (a x))
         (zmod_of_nat_euclid m r k))
      (nat_add_right_comm (fin_val (suc. m) r) (nat_mul (suc. m) k) (a r))

def injective_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Injective (Fin (suc. m)) (Fin (suc. m)) (landing_residue m a)
  ≔ r r' e ↦
  let x ≔ nat_add (fin_val (suc. m) r) (a r) in
  let y ≔ nat_add (fin_val (suc. m) r') (a r') in
  let s ≔ nat_add (fin_val (suc. m) r) (nat_mul (suc. m) (nat_div m y)) in
  let t ≔ nat_add (fin_val (suc. m) r') (nat_mul (suc. m) (nat_div m x)) in
  let l ≔ calc
    land m a s
    = nat_add x (nat_mul (suc. m) (nat_div m y))
        by land_euclid m a r (nat_div m y)
    = nat_add
        (nat_add (fin_val (suc. m) (zmod_of_nat m x))
           (nat_mul (suc. m) (nat_div m x)))
        (nat_mul (suc. m) (nat_div m y))
        by ← ap (z ↦ nat_add z (nat_mul (suc. m) (nat_div m y)))
               (nat_div_mod m x)
    = nat_add
        (nat_add (fin_val (suc. m) (zmod_of_nat m x))
           (nat_mul (suc. m) (nat_div m y)))
        (nat_mul (suc. m) (nat_div m x))
        by nat_add_right_comm (fin_val (suc. m) (zmod_of_nat m x))
             (nat_mul (suc. m) (nat_div m x))
             (nat_mul (suc. m) (nat_div m y))
    = nat_add
        (nat_add (fin_val (suc. m) (zmod_of_nat m y))
           (nat_mul (suc. m) (nat_div m y)))
        (nat_mul (suc. m) (nat_div m x))
        by ap
             (z ↦
              nat_add
                (nat_add (fin_val (suc. m) z)
                   (nat_mul (suc. m) (nat_div m y)))
                (nat_mul (suc. m) (nat_div m x))) e
    = nat_add y (nat_mul (suc. m) (nat_div m x))
        by ap (z ↦ nat_add z (nat_mul (suc. m) (nat_div m x)))
             (nat_div_mod m y)
    = land m a t
        by ← land_euclid m a r' (nat_div m x) ∎ in
  calc
    r
    = zmod_of_nat m s
        by ← zmod_of_nat_euclid m r (nat_div m y)
    = zmod_of_nat m t
        by ap (zmod_of_nat m) (v s t l)
    = r'
        by zmod_of_nat_euclid m r' (nat_div m x) ∎

def valid_dec (m : Nat) (a : Siteswap m) : Dec (Valid m a)
  ≔ match fin_injective_dec (suc. m) (suc. m) (landing_residue m a) [
| inl. h ↦ inl. (valid_from_injective m a h)
| inr. h ↦ inr. (v ↦ h (injective_from_valid m a v))]

{` Looking back: back m r d is the residue d + 1 beats before a beat of
residue r. One beat later, looking back one beat further gives the same
residue, and d + 1 successors undo the d + 1 predecessors. `}
def back (m : Nat) (r : Fin (suc. m)) (d : Nat) : Fin (suc. m) ≔ match d [
| zero. ↦ zmod_pred m r
| suc. d ↦ back m (zmod_pred m r) d]

def back_succ_zero (m : Nat) (r : Fin (suc. m))
  : Id (Fin (suc. m)) (back m (zmod_succ m r) zero.) r
  ≔ zmod_pred_succ m r

def back_succ (m : Nat) (r : Fin (suc. m)) (d : Nat)
  : Id (Fin (suc. m)) (back m (zmod_succ m r) (suc. d)) (back m r d)
  ≔ ap (x ↦ back m x d) (zmod_pred_succ m r)

def zmod_iter_back (m : Nat) (r : Fin (suc. m)) (d : Nat)
  : Id (Fin (suc. m)) (zmod_iter m (suc. d) (back m r d)) r
  ≔ match d [
| zero. ↦ zmod_succ_pred m r
| suc. d ↦
    cat (Fin (suc. m))
      (zmod_succ m (zmod_iter m (suc. d) (back m (zmod_pred m r) d)))
      (zmod_succ m (zmod_pred m r)) r
      (ap (zmod_succ m) (zmod_iter_back m (zmod_pred m r) d))
      (zmod_succ_pred m r)]

{` The state. history m a t d is the throw made d + 1 beats before t, and
state m a t e counts the throws in the air at t that land at t + e. `}
def window (m : Nat) (a : Siteswap m) : Nat ≔ fin_sum (suc. m) a

def history (m : Nat) (a : Siteswap m) (t d : Nat) : Nat
  ≔ a (back m (zmod_of_nat m t) d)

def state (m : Nat) (a : Siteswap m) (t e : Nat) : Nat
  ≔ nat_sum (window m a)
      (d ↦ nat_delta (history m a t d) (suc. (nat_add e d)))

def balls (m : Nat) (a : Siteswap m) (t : Nat) : Nat
  ≔ nat_sum (window m a) (state m a t)

def air_time (m : Nat) (a : Siteswap m) (t : Nat) : Nat
  ≔ nat_sum (window m a) (e ↦ nat_mul e (state m a t e))

def throw_le (m : Nat) (a : Siteswap m) (t : Nat)
  : Le (throw m a t) (window m a)
  ≔ le_fin_sum (suc. m) a (zmod_of_nat m t)

def history_le (m : Nat) (a : Siteswap m) (t d : Nat)
  : Le (history m a t d) (window m a)
  ≔ le_fin_sum (suc. m) a (back m (zmod_of_nat m t) d)

def state_beyond (m : Nat) (a : Siteswap m) (t e : Nat)
  (h : Le (window m a) e)
  : Id Nat (state m a t e) zero.
  ≔ nat_sum_zero_from (window m a)
      (d ↦ nat_delta (history m a t d) (suc. (nat_add e d)))
      (d ↦
       nat_delta_from_lt (history m a t d) (suc. (nat_add e d))
         (le_trans (history m a t d) (window m a) (nat_add e d)
            (history_le m a t d)
            (le_trans (window m a) e (nat_add e d) h
               (le_add_right e e d (le_refl e)))))

{` Beats with the same residue have the same state, size and remaining air
time. `}
def state_id_from_zmod (m : Nat) (a : Siteswap m) (s t : Nat)
  (p : Id (Fin (suc. m)) (zmod_of_nat m s) (zmod_of_nat m t)) (e : Nat)
  : Id Nat (state m a s e) (state m a t e)
  ≔ ap
      (r ↦
       nat_sum (window m a)
         (d ↦ nat_delta (a (back m r d)) (suc. (nat_add e d)))) p

def balls_id_from_zmod (m : Nat) (a : Siteswap m) (s t : Nat)
  (p : Id (Fin (suc. m)) (zmod_of_nat m s) (zmod_of_nat m t))
  : Id Nat (balls m a s) (balls m a t)
  ≔ nat_sum_ext (window m a) (state m a s) (state m a t)
      (state_id_from_zmod m a s t p)

def air_time_id_from_zmod (m : Nat) (a : Siteswap m) (s t : Nat)
  (p : Id (Fin (suc. m)) (zmod_of_nat m s) (zmod_of_nat m t))
  : Id Nat (air_time m a s) (air_time m a t)
  ≔ nat_sum_ext (window m a) (e ↦ nat_mul e (state m a s e))
      (e ↦ nat_mul e (state m a t e))
      (e ↦ ap (nat_mul e) (state_id_from_zmod m a s t p e))

{` The state one beat later, for a history h' that is h one beat later
after a throw x, looking back K beats where no throw exceeds K. `}
def lands_cons (K e x : Nat) (h h' : Nat → Nat) (h0 : Id Nat (h' zero.) x)
  (hs : (d : Nat) → Id Nat (h' (suc. d)) (h d))
  (bound : (d : Nat) → Le (h d) K) (bx : Le x K)
  : Id Nat (nat_sum K (d ↦ nat_delta (h' d) (suc. (nat_add e d))))
      (nat_add
         (nat_sum K (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
         (nat_delta x (suc. e)))
  ≔ match K [
| zero. ↦
    inv Nat (nat_add zero. (nat_delta x (suc. e))) zero.
      (ap (nat_add zero.)
         (nat_delta_from_lt x (suc. e) (le_trans x zero. e bx ())))
| suc. K ↦ calc
    nat_add (nat_delta (h' zero.) (suc. e))
      (nat_sum K (d ↦ nat_delta (h' (suc. d)) (suc. (suc. (nat_add e d)))))
    = nat_add (nat_delta x (suc. e))
        (nat_sum K
           (d ↦ nat_delta (h' (suc. d)) (suc. (suc. (nat_add e d)))))
        by ap
             (y ↦
              nat_add (nat_delta y (suc. e))
                (nat_sum K
                   (d ↦ nat_delta (h' (suc. d)) (suc. (suc. (nat_add e d))))))
             h0
    = nat_add (nat_delta x (suc. e))
        (nat_sum K (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
        by ap (nat_add (nat_delta x (suc. e)))
             (nat_sum_ext K
                (d ↦ nat_delta (h' (suc. d)) (suc. (suc. (nat_add e d))))
                (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d)))
                (d ↦
                 refl nat_delta (hs d)
                   (suc.
                      (inv Nat (nat_add (suc. e) d) (suc. (nat_add e d))
                         (nat_add_suc_left e d))
                    : Id Nat (suc. (suc. (nat_add e d)))
                        (suc. (nat_add (suc. e) d)))))
    = nat_add (nat_sum K (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
        (nat_delta x (suc. e))
        by nat_add_comm (nat_delta x (suc. e))
             (nat_sum K (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
    = nat_add
        (nat_add
           (nat_sum K (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
           (nat_delta (h K) (suc. (nat_add (suc. e) K))))
        (nat_delta x (suc. e))
        by ap
             (y ↦
              nat_add
                (nat_add
                   (nat_sum K
                      (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d)))) y)
                (nat_delta x (suc. e)))
             (inv Nat (nat_delta (h K) (suc. (nat_add (suc. e) K))) zero.
                (nat_delta_from_lt (h K) (suc. (nat_add (suc. e) K))
                   (le_trans (h K) (suc. K) (nat_add (suc. e) K) (bound K)
                      (le_from_id_upper (suc. K) (suc. (nat_add e K))
                         (nat_add (suc. e) K)
                         (inv Nat (nat_add (suc. e) K) (suc. (nat_add e K))
                            (nat_add_suc_left e K)) (le_add_left e K)))))
    = nat_add
        (nat_sum (suc. K) (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d))))
        (nat_delta x (suc. e))
        by ← ap (y ↦ nat_add y (nat_delta x (suc. e)))
               (nat_sum_snoc K
                  (d ↦ nat_delta (h d) (suc. (nat_add (suc. e) d)))) ∎]

def state_succ (m : Nat) (a : Siteswap m) (t e : Nat)
  : Id Nat (state m a (suc. t) e)
      (nat_add (state m a t (suc. e)) (nat_delta (throw m a t) (suc. e)))
  ≔ lands_cons (window m a) e (throw m a t) (history m a t)
      (history m a (suc. t)) (ap a (back_succ_zero m (zmod_of_nat m t)))
      (d ↦ ap a (back_succ m (zmod_of_nat m t) d)) (history_le m a t)
      (throw_le m a t)

{` For a valid siteswap, a throw made d + 1 beats before a beat of residue
r that lands e beats after it lands at the residue e steps after r, and
the residues of the throws are determined by where they land. So no two
balls in the air land at the same beat, and none lands at a beat whose
throw is 0. `}
def landing_residue_back (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  (e d : Nat) (p : Id Nat (a (back m r d)) (suc. (nat_add e d)))
  : Id (Fin (suc. m)) (landing_residue m a (back m r d)) (zmod_iter m e r)
  ≔ calc
  landing_residue m a (back m r d)
  = zmod_iter m (a (back m r d)) (back m r d)
      by zmod_of_nat_shift m (back m r d) (a (back m r d))
  = zmod_iter m (suc. (nat_add e d)) (back m r d)
      by ap (k ↦ zmod_iter m k (back m r d)) p
  = zmod_iter m (nat_add (suc. d) e) (back m r d)
      by ap (k ↦ zmod_iter m k (back m r d))
           (cat Nat (suc. (nat_add e d)) (suc. (nat_add d e))
              (nat_add (suc. d) e) (suc. (nat_add_comm e d))
              (inv Nat (nat_add (suc. d) e) (suc. (nat_add d e))
                 (nat_add_suc_left d e)))
  = zmod_iter m e (zmod_iter m (suc. d) (back m r d))
      by ← zmod_iter_iter m e (suc. d) (back m r d)
  = zmod_iter m e r
      by ap (zmod_iter m e) (zmod_iter_back m r d) ∎

def no_collision_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (e d d' : Nat)
  (p : Id Nat (a (back m r d)) (suc. (nat_add e d)))
  (p' : Id Nat (a (back m r d')) (suc. (nat_add e d')))
  : Id Nat d d'
  ≔
  let q
    ≔ injective_from_valid m a v (back m r d) (back m r d')
        (cat (Fin (suc. m)) (landing_residue m a (back m r d))
           (zmod_iter m e r) (landing_residue m a (back m r d'))
           (landing_residue_back m a r e d p)
           (inv (Fin (suc. m)) (landing_residue m a (back m r d'))
              (zmod_iter m e r) (landing_residue_back m a r e d' p'))) in
  nat_add_cancel_left e d d'
    (suc_injective (nat_add e d) (nat_add e d')
       (calc
          (suc. (nat_add e d) : Nat)
          = a (back m r d)
              by ← p
          = a (back m r d')
              by ap a q
          = suc. (nat_add e d')
              by p' ∎))

def no_landing_from_zero (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (d : Nat) (z : Id Nat (a r) zero.)
  (p : Id Nat (a (back m r d)) (suc. (nat_add zero. d)))
  : Empty
  ≔
  let q
    ≔ injective_from_valid m a v (back m r d) r
        (calc
           landing_residue m a (back m r d)
           = r
               by landing_residue_back m a r zero. d p
           = zmod_iter m zero. r
               by refl r
           = zmod_iter m (a r) r
               by ← ap (k ↦ zmod_iter m k r) z
           = landing_residue m a r
               by ← zmod_of_nat_shift m r (a r) ∎) in
  no_suc_eq_zero (nat_add zero. d)
    (calc
       (suc. (nat_add zero. d) : Nat)
       = a (back m r d)
           by ← p
       = a r
           by ap a q
       = zero.
           by z ∎)

def state_le_one_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t e : Nat)
  : Le (state m a t e) 1
  ≔ nat_sum_le_one (window m a)
      (d ↦ nat_delta (history m a t d) (suc. (nat_add e d)))
      (d ↦ nat_delta_le_one (history m a t d) (suc. (nat_add e d)))
      (d d' k k' ↦
       no_collision_from_valid m a v (zmod_of_nat m t) e d d'
         (id_from_nat_delta (history m a t d) (suc. (nat_add e d)) k)
         (id_from_nat_delta (history m a t d') (suc. (nat_add e d')) k'))

def state_zero_le_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Le (state m a t zero.) (nat_sign (throw m a t))
  ≔ le_sign_from_le_one (state m a t zero.) (throw m a t)
      (state_le_one_from_valid m a v t zero.)
      (z ↦
       nat_sum_zero_from (window m a)
         (d ↦ nat_delta (history m a t d) (suc. (nat_add zero. d)))
         (d ↦
          nat_delta_from_neq (history m a t d) (suc. (nat_add zero. d))
            (p ↦ no_landing_from_zero m a v (zmod_of_nat m t) d z p)))

{` The size of the state and the remaining air time, one beat later, for
every siteswap. `}
def balls_succ (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (nat_add (balls m a (suc. t)) (state m a t zero.))
      (nat_add (balls m a t) (nat_sign (throw m a t)))
  ≔
  let W ≔ window m a in
  let S ≔ state m a t in
  let x ≔ throw m a t in
  calc
    nat_add (nat_sum W (state m a (suc. t))) (S zero.)
    = nat_add (nat_sum W (e ↦ nat_add (S (suc. e)) (nat_delta x (suc. e))))
        (S zero.)
        by ap (y ↦ nat_add y (S zero.))
             (nat_sum_ext W (state m a (suc. t))
                (e ↦ nat_add (S (suc. e)) (nat_delta x (suc. e)))
                (e ↦ state_succ m a t e))
    = nat_add
        (nat_add (nat_sum W (e ↦ S (suc. e)))
           (nat_sum W (e ↦ nat_delta x (suc. e)))) (S zero.)
        by ap (y ↦ nat_add y (S zero.))
             (nat_sum_add W (e ↦ S (suc. e)) (e ↦ nat_delta x (suc. e)))
    = nat_add (nat_add (nat_sum W (e ↦ S (suc. e))) (nat_sign x)) (S zero.)
        by ap
             (y ↦
              nat_add (nat_add (nat_sum W (e ↦ S (suc. e))) y) (S zero.))
             (nat_sum_delta_suc W x (throw_le m a t))
    = nat_add (nat_add (nat_sum W (e ↦ S (suc. e))) (S zero.)) (nat_sign x)
        by nat_add_right_comm (nat_sum W (e ↦ S (suc. e))) (nat_sign x)
             (S zero.)
    = nat_add (nat_add (S zero.) (nat_sum W (e ↦ S (suc. e)))) (nat_sign x)
        by ap (y ↦ nat_add y (nat_sign x))
             (nat_add_comm (nat_sum W (e ↦ S (suc. e))) (S zero.))
    = nat_add (nat_add (nat_sum W S) (S W)) (nat_sign x)
        by ap (y ↦ nat_add y (nat_sign x)) (nat_sum_snoc W S)
    = nat_add (nat_sum W S) (nat_sign x)
        by ap (y ↦ nat_add (nat_add (nat_sum W S) y) (nat_sign x))
             (state_beyond m a t W (le_refl W)) ∎

def air_time_shift (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat
      (nat_sum (window m a) (e ↦ nat_mul (suc. e) (state m a t (suc. e))))
      (air_time m a t)
  ≔
  let W ≔ window m a in
  let S ≔ state m a t in
  calc
    nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e)))
    = nat_add zero. (nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e))))
        by ← nat_add_zero_left
               (nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e))))
    = nat_add (nat_mul zero. (S zero.))
        (nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e))))
        by ← ap
               (y ↦
                nat_add y (nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e)))))
               (nat_mul_zero_left (S zero.))
    = nat_add (nat_sum W (e ↦ nat_mul e (S e))) (nat_mul W (S W))
        by nat_sum_snoc W (e ↦ nat_mul e (S e))
    = nat_sum W (e ↦ nat_mul e (S e))
        by ap (y ↦ nat_add (nat_sum W (e ↦ nat_mul e (S e))) (nat_mul W y))
             (state_beyond m a t W (le_refl W)) ∎

def air_time_succ (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (nat_add (air_time m a (suc. t)) (balls m a (suc. t)))
      (nat_add (air_time m a t) (throw m a t))
  ≔
  let W ≔ window m a in
  let S ≔ state m a t in
  let S' ≔ state m a (suc. t) in
  let x ≔ throw m a t in
  calc
    nat_add (nat_sum W (e ↦ nat_mul e (S' e))) (nat_sum W S')
    = nat_sum W (e ↦ nat_add (nat_mul e (S' e)) (S' e))
        by ← nat_sum_add W (e ↦ nat_mul e (S' e)) S'
    = nat_sum W (e ↦ nat_mul (suc. e) (S' e))
        by nat_sum_ext W (e ↦ nat_add (nat_mul e (S' e)) (S' e))
             (e ↦ nat_mul (suc. e) (S' e))
             (e ↦
              inv Nat (nat_mul (suc. e) (S' e))
                (nat_add (nat_mul e (S' e)) (S' e))
                (nat_mul_suc_left e (S' e)))
    = nat_sum W
        (e ↦ nat_mul (suc. e) (nat_add (S (suc. e)) (nat_delta x (suc. e))))
        by nat_sum_ext W (e ↦ nat_mul (suc. e) (S' e))
             (e ↦
              nat_mul (suc. e)
                (nat_add (S (suc. e)) (nat_delta x (suc. e))))
             (e ↦ ap (nat_mul (suc. e)) (state_succ m a t e))
    = nat_sum W
        (e ↦
         nat_add (nat_mul (suc. e) (S (suc. e)))
           (nat_mul (suc. e) (nat_delta x (suc. e))))
        by nat_sum_ext W
             (e ↦
              nat_mul (suc. e)
                (nat_add (S (suc. e)) (nat_delta x (suc. e))))
             (e ↦
              nat_add (nat_mul (suc. e) (S (suc. e)))
                (nat_mul (suc. e) (nat_delta x (suc. e))))
             (e ↦
              nat_mul_add_left (suc. e) (S (suc. e)) (nat_delta x (suc. e)))
    = nat_add (nat_sum W (e ↦ nat_mul (suc. e) (S (suc. e))))
        (nat_sum W (e ↦ nat_mul (suc. e) (nat_delta x (suc. e))))
        by nat_sum_add W (e ↦ nat_mul (suc. e) (S (suc. e)))
             (e ↦ nat_mul (suc. e) (nat_delta x (suc. e)))
    = nat_add (air_time m a t) x
        by refl nat_add (air_time_shift m a t)
             (nat_sum_mul_delta_suc W x (throw_le m a t)) ∎

{` For a valid siteswap the size of the state never decreases, it has
period m + 1, and so it is constant: the number of balls. `}
def balls_le_succ_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Le (balls m a t) (balls m a (suc. t))
  ≔ le_from_add_le_add_right (nat_sign (throw m a t)) (balls m a t)
      (balls m a (suc. t))
      (le_from_id (nat_add (balls m a (suc. t)) (state m a t zero.))
         (nat_add (balls m a t) (nat_sign (throw m a t)))
         (nat_add (balls m a (suc. t)) (nat_sign (throw m a t)))
         (balls_succ m a t)
         (add_le_add_left (state m a t zero.) (nat_sign (throw m a t))
            (balls m a (suc. t)) (state_zero_le_from_valid m a v t)))

def balls_period (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (balls m a (nat_add t (suc. m))) (balls m a t)
  ≔ balls_id_from_zmod m a (nat_add t (suc. m)) t (zmod_of_nat_period m t)

def balls_succ_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Id Nat (balls m a (suc. t)) (balls m a t)
  ≔ const_from_le_period m (balls m a) (balls_le_succ_from_valid m a v)
      (balls_period m a) t

def balls_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Nat)
  : Id Nat (balls m a t) (balls m a zero.)
  ≔ match t [
| zero. ↦ refl (balls m a zero.)
| suc. t ↦
    cat Nat (balls m a (suc. t)) (balls m a t) (balls m a zero.)
      (balls_succ_from_valid m a v t) (balls_from_valid m a v t)]

def landing_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Nat)
  : Id Nat (state m a t zero.) (nat_sign (throw m a t))
  ≔ nat_add_cancel_left (balls m a t) (state m a t zero.)
      (nat_sign (throw m a t))
      (cat Nat (nat_add (balls m a t) (state m a t zero.))
         (nat_add (balls m a (suc. t)) (state m a t zero.))
         (nat_add (balls m a t) (nat_sign (throw m a t)))
         (ap (y ↦ nat_add y (state m a t zero.))
            (inv Nat (balls m a (suc. t)) (balls m a t)
               (balls_succ_from_valid m a v t))) (balls_succ m a t))

def air_time_period (m : Nat) (a : Siteswap m) (t : Nat)
  : Id Nat (air_time m a (nat_add t (suc. m))) (air_time m a t)
  ≔ air_time_id_from_zmod m a (nat_add t (suc. m)) t
      (zmod_of_nat_period m t)

def air_time_succ_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Id Nat (nat_add (air_time m a (suc. t)) (balls m a t))
      (nat_add (air_time m a t) (throw m a t))
  ≔ cat Nat (nat_add (air_time m a (suc. t)) (balls m a t))
      (nat_add (air_time m a (suc. t)) (balls m a (suc. t)))
      (nat_add (air_time m a t) (throw m a t))
      (ap (nat_add (air_time m a (suc. t)))
         (inv Nat (balls m a (suc. t)) (balls m a t)
            (balls_succ_from_valid m a v t))) (air_time_succ m a t)

{` For a valid siteswap the landing residues are also onto: exactly one
ball lands at each beat whose throw is not 0, and a residue whose throw
is 0 is its own landing residue. `}
def landing_residue_onto_case (m : Nat) (a : Siteswap m) (v : Valid m a)
  (r : Fin (suc. m)) (x : Nat) (z : Id Nat (a r) x)
  : Pair (Fin (suc. m)) (s ↦ Id (Fin (suc. m)) (landing_residue m a s) r)
  ≔ match x [
| zero. ↦ (
    r,
    cat (Fin (suc. m)) (landing_residue m a r) (zmod_iter m (a r) r) r
      (zmod_of_nat_shift m r (a r)) (ap (k ↦ zmod_iter m k r) z))
| suc. x ↦
    let t ≔ fin_val (suc. m) r in
    let one
      ≔ cat Nat (state m a t zero.) (nat_sign (throw m a t)) 1
          (landing_from_valid m a v t)
          (ap nat_sign
             (cat Nat (a (zmod_of_nat m t)) (a r) (suc. x)
                (ap a (zmod_section m r)) z)) in
    let p
      ≔ nat_sum_pos (window m a)
          (d ↦ nat_delta (history m a t d) (suc. (nat_add zero. d)))
          (le_from_id_upper 1 1 (state m a t zero.)
             (inv Nat (state m a t zero.) 1 one) ()) in
    (back m (zmod_of_nat m t) (p .fst),
     cat (Fin (suc. m))
       (landing_residue m a (back m (zmod_of_nat m t) (p .fst)))
       (zmod_of_nat m t) r
       (landing_residue_back m a (zmod_of_nat m t) zero. (p .fst)
          (id_from_nat_delta (history m a t (p .fst))
             (suc. (nat_add zero. (p .fst))) (p .snd))) (zmod_section m r))]

def landing_residue_onto_from_valid (m : Nat) (a : Siteswap m)
  (v : Valid m a)
  : Surjective (Fin (suc. m)) (Fin (suc. m)) (landing_residue m a)
  ≔ r ↦ landing_residue_onto_case m a v r (a r) (refl (a r))

{` So validity has maps both ways to the landing residues being a
bijection, a permutation of the residues. `}
def bijective_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Bijective (Fin (suc. m)) (Fin (suc. m)) (landing_residue m a)
  ≔ (injective_from_valid m a v, landing_residue_onto_from_valid m a v)

def valid_from_bijective (m : Nat) (a : Siteswap m)
  (b : Bijective (Fin (suc. m)) (Fin (suc. m)) (landing_residue m a))
  : Valid m a
  ≔ valid_from_injective m a (b .fst)

{` The number of balls is the average throw. Summing air_time_succ over a
period, the remaining air time returns to its value, so the sizes of the
states add up to the throws. `}
def sum_throws (m : Nat) (a : Siteswap m)
  : Id Nat (nat_sum (suc. m) (throw m a)) (fin_sum (suc. m) a)
  ≔ fin_sum_ext (suc. m) (j ↦ a (zmod_of_nat m (fin_val (suc. m) j))) a
      (j ↦ ap a (zmod_section m j))

def sum_balls (m : Nat) (a : Siteswap m)
  : Id Nat (nat_sum (suc. m) (t ↦ balls m a (suc. t))) (fin_sum (suc. m) a)
  ≔
  let A ≔ air_time m a in
  nat_add_cancel_left (A zero.) (nat_sum (suc. m) (t ↦ balls m a (suc. t)))
    (fin_sum (suc. m) a)
    (calc
       nat_add (A zero.) (nat_sum (suc. m) (t ↦ balls m a (suc. t)))
       = nat_add (A (suc. m)) (nat_sum (suc. m) (t ↦ balls m a (suc. t)))
           by ← ap
                  (y ↦
                   nat_add y (nat_sum (suc. m) (t ↦ balls m a (suc. t))))
                  (air_time_id_from_zmod m a (suc. m) zero. (zmod_order m))
       = nat_add (A zero.) (nat_sum (suc. m) (throw m a))
           by nat_sum_telescope (suc. m) A (t ↦ balls m a (suc. t))
                (throw m a) (air_time_succ m a)
       = nat_add (A zero.) (fin_sum (suc. m) a)
           by ap (nat_add (A zero.)) (sum_throws m a) ∎)

def average_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a) (t : Nat)
  : Id Nat (nat_mul (suc. m) (balls m a t)) (fin_sum (suc. m) a)
  ≔ calc
  nat_mul (suc. m) (balls m a t)
  = nat_mul (suc. m) (balls m a zero.)
      by ap (nat_mul (suc. m)) (balls_from_valid m a v t)
  = nat_mul (balls m a zero.) (suc. m)
      by nat_mul_comm (suc. m) (balls m a zero.)
  = nat_sum (suc. m) (_ ↦ balls m a zero.)
      by ← nat_sum_const (suc. m) (balls m a zero.)
  = nat_sum (suc. m) (t ↦ balls m a (suc. t))
      by nat_sum_ext (suc. m) (_ ↦ balls m a zero.)
           (t ↦ balls m a (suc. t))
           (t ↦
            inv Nat (balls m a (suc. t)) (balls m a zero.)
              (balls_from_valid m a v (suc. t)))
  = fin_sum (suc. m) a
      by sum_balls m a ∎

{` m + 1 divides the sum of the throws, with the number of balls as the
quotient. `}
def divides_sum_from_valid (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Pair Nat (c ↦ Id Nat (nat_mul (suc. m) c) (fin_sum (suc. m) a))
  ≔ (balls m a zero., average_from_valid m a v zero.)

{` Examples: siteswaps of periods 1, 2 and 3, and the entries of a state
as a list. `}
def ss1 (x : Nat) : Siteswap 0 ≔ _ ↦ x

def ss2 (x y : Nat) : Siteswap 1 ≔ r ↦ match r [ none. ↦ x | some. _ ↦ y ]

def ss3 (x y z : Nat) : Siteswap 2 ≔ r ↦ match r [
| none. ↦ x
| some. r ↦ match r [ none. ↦ y | some. _ ↦ z ]]

def tabulate (K : Nat) (g : Nat → Nat) : List Nat ≔ match K [
| zero. ↦ nil.
| suc. K ↦ cons. (g zero.) (tabulate K (e ↦ g (suc. e)))]

def valid_3 : Valid 0 (ss1 3)
  ≔ decide_sound (Valid 0 (ss1 3)) (Not (Valid 0 (ss1 3)))
      (valid_dec 0 (ss1 3)) ()

def valid_51 : Valid 1 (ss2 5 1)
  ≔ decide_sound (Valid 1 (ss2 5 1)) (Not (Valid 1 (ss2 5 1)))
      (valid_dec 1 (ss2 5 1)) ()

def valid_441 : Valid 2 (ss3 4 4 1)
  ≔ decide_sound (Valid 2 (ss3 4 4 1)) (Not (Valid 2 (ss3 4 4 1)))
      (valid_dec 2 (ss3 4 4 1)) ()

def valid_531 : Valid 2 (ss3 5 3 1)
  ≔ decide_sound (Valid 2 (ss3 5 3 1)) (Not (Valid 2 (ss3 5 3 1)))
      (valid_dec 2 (ss3 5 3 1)) ()

def balls_examples
  : Prod (Id Nat (balls 0 (ss1 3) zero.) 3)
      (Prod (Id Nat (balls 1 (ss2 5 1) zero.) 3)
         (Prod (Id Nat (balls 2 (ss3 4 4 1) zero.) 3)
            (Id Nat (balls 2 (ss3 5 3 1) zero.) 3)))
  ≔ (refl _, (refl _, (refl _, refl _)))

def landing_residue_531
  : Prod
      (Id (Fin 3) (landing_residue 2 (ss3 5 3 1) none.)
         (some. (some. none.)))
      (Prod
         (Id (Fin 3) (landing_residue 2 (ss3 5 3 1) (some. none.))
            (some. none.))
         (Id (Fin 3) (landing_residue 2 (ss3 5 3 1) (some. (some. none.)))
            none.))
  ≔ (refl _, (refl _, refl _))

{` The states of 531 at beats 0, 1 and 2, for landing 0 to 4 beats later:
the balls in the air land at beats 0, 1, 2, then 1, 2, 5, then 2, 4, 5. `}
def states_531
  : Prod
      (Id (List Nat) (tabulate 5 (state 2 (ss3 5 3 1) zero.))
         (cons. 1 (cons. 1 (cons. 1 (cons. 0 (cons. 0 nil.))))))
      (Prod
         (Id (List Nat) (tabulate 5 (state 2 (ss3 5 3 1) 1))
            (cons. 1 (cons. 1 (cons. 0 (cons. 0 (cons. 1 nil.))))))
         (Id (List Nat) (tabulate 5 (state 2 (ss3 5 3 1) 2))
            (cons. 1 (cons. 0 (cons. 1 (cons. 1 (cons. 0 nil.)))))))
  ≔ (refl _, (refl _, refl _))

def average_531 : Id Nat (nat_mul 3 (balls 2 (ss3 5 3 1) zero.)) 9
  ≔ average_from_valid 2 (ss3 5 3 1) valid_531 zero.

{` 432 has average 3, but the balls thrown at beats 0 and 1 land at beat
4, and at beat 0 three balls are in the air that all land at beat 1. The
numbers of balls in the air at beats 0, 1 and 2 are 3, 4 and 2, and over
a period they still add up to the sum of the throws (sum_balls). `}
def sum_432 : Id Nat (fin_sum 3 (ss3 4 3 2)) 9 ≔ refl _

def no_valid_432 : Not (Valid 2 (ss3 4 3 2))
  ≔ v ↦ no_zero_eq_suc zero. (v zero. 1 (refl (4 : Nat)))

def state_432 : Id Nat (state 2 (ss3 4 3 2) zero. 1) 3 ≔ refl _

def balls_432
  : Prod (Id Nat (balls 2 (ss3 4 3 2) zero.) 3)
      (Prod (Id Nat (balls 2 (ss3 4 3 2) 1) 4)
         (Prod (Id Nat (balls 2 (ss3 4 3 2) 2) 2)
            (Id Nat (nat_sum 3 (t ↦ balls 2 (ss3 4 3 2) (suc. t))) 9)))
  ≔ (refl _, (refl _, (refl _, sum_balls 2 (ss3 4 3 2))))

{` Empty beats: 000 is valid with no balls, and 02 with one. `}
def valid_000 : Valid 2 (ss3 0 0 0)
  ≔ decide_sound (Valid 2 (ss3 0 0 0)) (Not (Valid 2 (ss3 0 0 0)))
      (valid_dec 2 (ss3 0 0 0)) ()

def valid_02 : Valid 1 (ss2 0 2)
  ≔ decide_sound (Valid 1 (ss2 0 2)) (Not (Valid 1 (ss2 0 2)))
      (valid_dec 1 (ss2 0 2)) ()

def balls_empty_beats
  : Prod (Id Nat (balls 2 (ss3 0 0 0) zero.) 0)
      (Id Nat (balls 1 (ss2 0 2) zero.) 1)
  ≔ (refl _, refl _)
