{` Affine permutations, and siteswaps as affine permutations.

An affine permutation of period m + 1 is a bijection g of the integers
with g (i + m + 1) = g i + m + 1 (AffinePerm): beats are now integers,
reaching into the past. Periodicity extends to every multiple of the
period (periodic_shift). Every integer is the beat r + (m + 1) k of a
residue r in a period k (beat), by Euclidean division (int_div.ny), and
g sends the beat of residue r in period k to the beat of residue σ r in
period q r + k (periodic_beat, window_formula), where σ r and q r are
the residue and the quotient of g r (window_residue, window_quotient).
So g is determined by its window (σ, q). σ is a permutation of the
residues (window_residue_bijective, window_perm): its inverse takes the
residue of the preimage. Conversely, a permutation σ and a vector q of
integers give an affine permutation (affine_of_window), whose inverse
comes from σ⁻¹ and −q ∘ σ⁻¹ (window_map_inverse), and the two
constructions are inverse: affine permutations correspond one to one to
windows (window_equiv). Windows compose as (σ, q) ∘ (τ, p) =
(σ ∘ τ, q ∘ τ + p) (window_comp), and the affine permutations form a
group under composition (affine_group).

The average displacement av g is the sum of the quotients of the window
(av). It is a homomorphism to the integers (av_comp, av_hom): the
quotients of a composite are those of its parts, the first permuted,
and finite sums are invariant under permutations (int_sum_bij). m + 1
times it is the sum of the displacements g r − r over the residues
(av_displacement), so m + 1 divides that sum, with quotient av g.

Siteswaps. A valid siteswap a gives the affine permutation with the
landing permutation as residues and the quotients of r + a r
(affine_of_siteswap). It sends i to i + a (i mod (m + 1))
(affine_of_siteswap_map), on natural numbers it is the landing map
(affine_of_siteswap_land), and it is above the identity: i ≤ g i for
every beat i (Above, above_of_siteswap). Conversely, an affine
permutation above the identity throws, at residue r, the distance from
r to its image (siteswap_of_affine). It sends i to i + a (i mod (m + 1))
(affine_map_from_above), so its landing map is injective and the
siteswap is valid (valid_of_above). The two constructions are inverse:
valid siteswaps correspond one to one to affine permutations above the
identity (siteswap_affine_equiv). The number of balls is the average
displacement (balls_av), because the quotients of r + a r add up to it
(balls_quotients).

Composition. Throwing by b and then by a gives the siteswap that throws
b r and then a at the landing residue of r (siteswap_comp). Its landing
map is the composite (land_comp), so it is valid (valid_comp), its
number of balls is the sum (balls_comp), and its affine permutation is
the composite (affine_of_siteswap_comp). Composites of affine
permutations above the identity are above it (above_comp). Inverses are
not: an affine permutation above the identity whose inverse is above it
too is the identity (id_from_above_inv), so the inverse of the affine
permutation of a valid siteswap is above the identity only when every
throw is 0 (zero_from_above_inv).

The drop decomposition. The gap from r to x is the value of x − r
(gap): it is x − r when r ≤ x, and x + m + 1 − r when x < r, a drop
(gap_add). A permutation σ and a vector q of natural numbers give the
siteswap that throws gap (σ r) r + (m + 1) q r at residue r
(siteswap_of_drops). Its landing permutation is σ
(landing_residue_of_drops), so it is valid (valid_of_drops), and every
valid siteswap arises once in this way, with q r the quotient of a r by
m + 1 (drops_equiv). The gaps add up to m + 1 times the number of
drops, the residues r with σ r < r (sum_gaps, drops), so the number of
balls is the number of drops plus the sum of q (balls_of_drops,
balls_from_drops).

Examples. The affine permutation of 531 sends 0, 1 and 2 to 5, 4 and 3,
and −1 to 0. Its window has residues 2, 1 and 0 and quotients 1, 1 and
1, and its average displacement is 3. 51 after 51 is 66, 531 after 531
is 666, and 441 after 441 is 855, which has 3 + 3 = 6 balls. 531 after
441 is 756, but 441 after 531 is 675. The siteswap 1 of period 1 sends
each beat to the next, and its inverse sends 0 to −1, so the inverse is
not above the identity. The landing permutations of 531 and 441 have
one drop each, and the quotients of their throws are 1, 1 and 0. The
landing permutation of 51 swaps the two residues, and with q = (0, 0),
(1, 0) and (2, 0) it gives 11, 31 and 51. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/group"
import "../../lib/zmod"
import "../../lib/int"
import "../../lib/ring"
import "../../lib/perm"
import "../../lib/int_div"
import "siteswap"

{` Affine permutations of period m + 1. `}
def Periodic (m : Nat) (g : Int → Int) : Type
  ≔ (i : Int)
    → Id Int (g (int_add i (pos. (suc. m))))
        (int_add (g i) (pos. (suc. m)))

def periodic_is_prop (m : Nat) (g : Int → Int) : IsProp (Periodic m g)
  ≔ pi_is_prop Int
      (i ↦
       Id Int (g (int_add i (pos. (suc. m))))
         (int_add (g i) (pos. (suc. m))))
      (i ↦
       int_is_set (g (int_add i (pos. (suc. m))))
         (int_add (g i) (pos. (suc. m))))

def AffinePerm (m : Nat) : Type ≔ sig (
  map : Int → Int,
  periodic : Periodic m map,
  bijective : Bijective Int Int map )

def affine_id_from_map (m : Nat) (g h : AffinePerm m)
  (e : Id (Int → Int) (g .map) (h .map))
  : Id (AffinePerm m) g h
  ≔ (
  e,
  is_prop_over (Int → Int) (Periodic m) (periodic_is_prop m) (g .map)
    (h .map) e (g .periodic) (h .periodic),
  is_prop_over (Int → Int) (Bijective Int Int)
    (f ↦ bijective_is_prop Int Int int_is_set int_is_set f) (g .map)
    (h .map) e (g .bijective) (h .bijective))

def affine_ext (m : Nat) (g h : AffinePerm m)
  (e : (i : Int) → Id Int (g .map i) (h .map i))
  : Id (AffinePerm m) g h
  ≔ affine_id_from_map m g h (funext Int Int (g .map) (h .map) e)

def affine_is_set (m : Nat) : IsSet (AffinePerm m)
  ≔ is_set_from_codes (AffinePerm m)
      (g h ↦ Id (Int → Int) (g .map) (h .map))
      (g h ↦ fun_is_set Int Int int_is_set (g .map) (h .map))
      (g h p ↦ p .map) (g h c ↦ affine_id_from_map m g h c)
      (g h p ↦
       (refl (p .map),
        is_set_over (Int → Int) (Periodic m)
          (f ↦ prop_is_set (Periodic m f) (periodic_is_prop m f)) (g .map)
          (h .map) (p .map) (g .periodic) (h .periodic)
          (is_prop_over (Int → Int) (Periodic m) (periodic_is_prop m)
             (g .map) (h .map) (p .map) (g .periodic) (h .periodic))
          (p .periodic),
        is_set_over (Int → Int) (Bijective Int Int)
          (f ↦
           prop_is_set (Bijective Int Int f)
             (bijective_is_prop Int Int int_is_set int_is_set f)) (g .map)
          (h .map) (p .map) (g .bijective) (h .bijective)
          (is_prop_over (Int → Int) (Bijective Int Int)
             (f ↦ bijective_is_prop Int Int int_is_set int_is_set f)
             (g .map) (h .map) (p .map) (g .bijective) (h .bijective))
          (p .bijective)))

{` The beat r + (m + 1) q, of residue r in period q. `}
def beat (m : Nat) (r : Fin (suc. m)) (q : Int) : Int
  ≔ int_add (pos. (fin_val (suc. m) r)) (int_mul (pos. (suc. m)) q)

{` Periodicity shifts by every multiple of the period. `}
def periodic_shift_nat (m : Nat) (g : Int → Int) (p : Periodic m g)
  (i : Int) (j : Nat)
  : Id Int (g (int_add i (int_mul (pos. (suc. m)) (pos. j))))
      (int_add (g i) (int_mul (pos. (suc. m)) (pos. j)))
  ≔ match j [
| zero. ↦ calc
    g (int_add i (int_mul (pos. (suc. m)) (pos. zero.)))
    = g i
        by ap g
             (int_eq 2
                (iadd. (ix 1 0) (imul. (ix 1 1) (ilit. (pos. zero.))))
                (ix 1 0) true. (i, (pos. (suc. m), ())))
    = int_add (g i) (int_mul (pos. (suc. m)) (pos. zero.))
        by int_eq 2 (ix 1 0)
             (iadd. (ix 1 0) (imul. (ix 1 1) (ilit. (pos. zero.)))) true.
             (g i, (pos. (suc. m), ())) ∎
| suc. j ↦ calc
    g (int_add i (int_mul (pos. (suc. m)) (pos. (suc. j))))
    = g
        (int_add (int_add i (int_mul (pos. (suc. m)) (pos. j)))
           (pos. (suc. m)))
        by ap g
             (int_eq 3
                (iadd. (ix 2 0)
                   (imul. (ix 2 1) (iadd. (ix 2 2) (ilit. (pos. 1)))))
                (iadd. (iadd. (ix 2 0) (imul. (ix 2 1) (ix 2 2))) (ix 2 1))
                true. (i, (pos. (suc. m), (pos. j, ()))))
    = int_add (g (int_add i (int_mul (pos. (suc. m)) (pos. j))))
        (pos. (suc. m))
        by p (int_add i (int_mul (pos. (suc. m)) (pos. j)))
    = int_add (int_add (g i) (int_mul (pos. (suc. m)) (pos. j)))
        (pos. (suc. m))
        by ap (u ↦ int_add u (pos. (suc. m)))
             (periodic_shift_nat m g p i j)
    = int_add (g i) (int_mul (pos. (suc. m)) (pos. (suc. j)))
        by int_eq 3
             (iadd. (iadd. (ix 2 0) (imul. (ix 2 1) (ix 2 2))) (ix 2 1))
             (iadd. (ix 2 0)
                (imul. (ix 2 1) (iadd. (ix 2 2) (ilit. (pos. 1))))) true.
             (g i, (pos. (suc. m), (pos. j, ()))) ∎]

def periodic_shift (m : Nat) (g : Int → Int) (p : Periodic m g) (i k : Int)
  : Id Int (g (int_add i (int_mul (pos. (suc. m)) k)))
      (int_add (g i) (int_mul (pos. (suc. m)) k))
  ≔ match k [
| pos. j ↦ periodic_shift_nat m g p i j
| negsuc. j ↦
    let i' ≔ int_add i (int_mul (pos. (suc. m)) (negsuc. j)) in
    let e ≔ calc
      g i
      = g (int_add i' (int_mul (pos. (suc. m)) (pos. (suc. j))))
          by ap g
               (int_eq 3 (ix 2 0)
                  (iadd. (iadd. (ix 2 0) (imul. (ix 2 1) (ineg. (ix 2 2))))
                     (imul. (ix 2 1) (ix 2 2))) true.
                  (i, (pos. (suc. m), (pos. (suc. j), ()))))
      = int_add (g i') (int_mul (pos. (suc. m)) (pos. (suc. j)))
          by periodic_shift_nat m g p i' (suc. j) ∎ in
    calc
      g i'
      = int_add (int_add (g i') (int_mul (pos. (suc. m)) (pos. (suc. j))))
          (int_mul (pos. (suc. m)) (negsuc. j))
          by int_eq 3 (ix 2 0)
               (iadd. (iadd. (ix 2 0) (imul. (ix 2 1) (ix 2 2)))
                  (imul. (ix 2 1) (ineg. (ix 2 2)))) true.
               (g i', (pos. (suc. m), (pos. (suc. j), ())))
      = int_add (g i) (int_mul (pos. (suc. m)) (negsuc. j))
          by ← ap (u ↦ int_add u (int_mul (pos. (suc. m)) (negsuc. j))) e ∎]

{` The window: the residue and the quotient of the image of each residue,
and the image of every beat in terms of them. `}
def window_residue (m : Nat) (g : Int → Int) (r : Fin (suc. m))
  : Fin (suc. m)
  ≔ zmod_of_int m (g (pos. (fin_val (suc. m) r)))

def window_quotient (m : Nat) (g : Int → Int) (r : Fin (suc. m)) : Int
  ≔ int_div m (g (pos. (fin_val (suc. m) r)))

def window_beat (m : Nat) (g : Int → Int) (r : Fin (suc. m))
  : Id Int (g (pos. (fin_val (suc. m) r)))
      (beat m (window_residue m g r) (window_quotient m g r))
  ≔ inv Int (beat m (window_residue m g r) (window_quotient m g r))
      (g (pos. (fin_val (suc. m) r)))
      (int_div_mod m (g (pos. (fin_val (suc. m) r))))

def periodic_beat (m : Nat) (g : Int → Int) (p : Periodic m g)
  (r : Fin (suc. m)) (k : Int)
  : Id Int (g (beat m r k))
      (beat m (window_residue m g r) (int_add (window_quotient m g r) k))
  ≔ calc
  g (beat m r k)
  = int_add (g (pos. (fin_val (suc. m) r))) (int_mul (pos. (suc. m)) k)
      by periodic_shift m g p (pos. (fin_val (suc. m) r)) k
  = int_add (beat m (window_residue m g r) (window_quotient m g r))
      (int_mul (pos. (suc. m)) k)
      by ap (u ↦ int_add u (int_mul (pos. (suc. m)) k)) (window_beat m g r)
  = beat m (window_residue m g r) (int_add (window_quotient m g r) k)
      by int_eq 4
           (iadd. (iadd. (ix 3 0) (imul. (ix 3 1) (ix 3 2)))
              (imul. (ix 3 1) (ix 3 3)))
           (iadd. (ix 3 0) (imul. (ix 3 1) (iadd. (ix 3 2) (ix 3 3))))
           true.
           (pos. (fin_val (suc. m) (window_residue m g r)),
            (pos. (suc. m), (window_quotient m g r, (k, ())))) ∎

def beat_of_int (m : Nat) (i : Int)
  : Id Int i (beat m (zmod_of_int m i) (int_div m i))
  ≔ inv Int (beat m (zmod_of_int m i) (int_div m i)) i (int_div_mod m i)

def window_formula (m : Nat) (g : Int → Int) (p : Periodic m g) (i : Int)
  : Id Int (g i)
      (beat m (window_residue m g (zmod_of_int m i))
         (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i)))
  ≔ cat Int (g i) (g (beat m (zmod_of_int m i) (int_div m i)))
      (beat m (window_residue m g (zmod_of_int m i))
         (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i)))
      (ap g (beat_of_int m i))
      (periodic_beat m g p (zmod_of_int m i) (int_div m i))

def residue_beat (m : Nat) (r : Fin (suc. m)) (k : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (beat m r k)) r
  ≔ zmod_of_int_euclid m r k

def quotient_beat (m : Nat) (r : Fin (suc. m)) (k : Int)
  : Id Int (int_div m (beat m r k)) k
  ≔ int_div_euclid m r k

def residue_formula (m : Nat) (g : Int → Int) (p : Periodic m g) (i : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (g i))
      (window_residue m g (zmod_of_int m i))
  ≔ cat (Fin (suc. m)) (zmod_of_int m (g i))
      (zmod_of_int m
         (beat m (window_residue m g (zmod_of_int m i))
            (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i))))
      (window_residue m g (zmod_of_int m i))
      (ap (zmod_of_int m) (window_formula m g p i))
      (residue_beat m (window_residue m g (zmod_of_int m i))
         (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i)))

def quotient_formula (m : Nat) (g : Int → Int) (p : Periodic m g) (i : Int)
  : Id Int (int_div m (g i))
      (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i))
  ≔ cat Int (int_div m (g i))
      (int_div m
         (beat m (window_residue m g (zmod_of_int m i))
            (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i))))
      (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i))
      (ap (int_div m) (window_formula m g p i))
      (quotient_beat m (window_residue m g (zmod_of_int m i))
         (int_add (window_quotient m g (zmod_of_int m i)) (int_div m i)))

{` Every window comes from an affine permutation: the map that sends the
beat of residue r in period k to the beat of residue s r in period
q r + k. `}
def window_map (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int) (i : Int)
  : Int
  ≔ beat m (s (zmod_of_int m i))
      (int_add (q (zmod_of_int m i)) (int_div m i))

def residue_add_period (m : Nat) (i : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (int_add i (pos. (suc. m))))
      (zmod_of_int m i)
  ≔ cat (Fin (suc. m)) (zmod_of_int m (int_add i (pos. (suc. m))))
      (zmod_of_int m (int_add i (int_mul (pos. (suc. m)) (pos. 1))))
      (zmod_of_int m i)
      (ap (zmod_of_int m)
         (int_eq 2 (iadd. (ix 1 0) (ix 1 1))
            (iadd. (ix 1 0) (imul. (ix 1 1) (ilit. (pos. 1)))) true.
            (i, (pos. (suc. m), ())))) (zmod_of_int_shift m i (pos. 1))

def quotient_add_period (m : Nat) (i : Int)
  : Id Int (int_div m (int_add i (pos. (suc. m))))
      (int_add (int_div m i) (pos. 1))
  ≔ cat Int (int_div m (int_add i (pos. (suc. m))))
      (int_div m (int_add i (int_mul (pos. (suc. m)) (pos. 1))))
      (int_add (int_div m i) (pos. 1))
      (ap (int_div m)
         (int_eq 2 (iadd. (ix 1 0) (ix 1 1))
            (iadd. (ix 1 0) (imul. (ix 1 1) (ilit. (pos. 1)))) true.
            (i, (pos. (suc. m), ())))) (int_div_shift m i (pos. 1))

def window_map_periodic (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int)
  : Periodic m (window_map m s q)
  ≔ i ↦
  let r ≔ zmod_of_int m i in
  calc
    window_map m s q (int_add i (pos. (suc. m)))
    = beat m (s r) (int_add (q r) (int_div m (int_add i (pos. (suc. m)))))
        by ap
             (x ↦
              beat m (s x)
                (int_add (q x) (int_div m (int_add i (pos. (suc. m))))))
             (residue_add_period m i)
    = beat m (s r) (int_add (q r) (int_add (int_div m i) (pos. 1)))
        by ap (y ↦ beat m (s r) (int_add (q r) y))
             (quotient_add_period m i)
    = int_add (window_map m s q i) (pos. (suc. m))
        by int_eq 4
             (iadd. (ix 3 0)
                (imul. (ix 3 1)
                   (iadd. (ix 3 2) (iadd. (ix 3 3) (ilit. (pos. 1))))))
             (iadd.
                (iadd. (ix 3 0) (imul. (ix 3 1) (iadd. (ix 3 2) (ix 3 3))))
                (ix 3 1)) true.
             (pos. (fin_val (suc. m) (s r)),
              (pos. (suc. m), (q r, (int_div m i, ())))) ∎

def residue_window_map (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int) (i : Int)
  : Id (Fin (suc. m)) (zmod_of_int m (window_map m s q i))
      (s (zmod_of_int m i))
  ≔ residue_beat m (s (zmod_of_int m i))
      (int_add (q (zmod_of_int m i)) (int_div m i))

def quotient_window_map (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int) (i : Int)
  : Id Int (int_div m (window_map m s q i))
      (int_add (q (zmod_of_int m i)) (int_div m i))
  ≔ quotient_beat m (s (zmod_of_int m i))
      (int_add (q (zmod_of_int m i)) (int_div m i))

def window_residue_of_map (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int) (r : Fin (suc. m))
  : Id (Fin (suc. m)) (window_residue m (window_map m s q) r) (s r)
  ≔ cat (Fin (suc. m)) (window_residue m (window_map m s q) r)
      (s (zmod_of_int m (pos. (fin_val (suc. m) r)))) (s r)
      (residue_window_map m s q (pos. (fin_val (suc. m) r)))
      (ap s (zmod_section m r))

def window_quotient_of_map (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (q : Fin (suc. m) → Int) (r : Fin (suc. m))
  : Id Int (window_quotient m (window_map m s q) r) (q r)
  ≔ calc
  window_quotient m (window_map m s q) r
  = int_add (q (zmod_of_int m (pos. (fin_val (suc. m) r))))
      (int_div m (pos. (fin_val (suc. m) r)))
      by quotient_window_map m s q (pos. (fin_val (suc. m) r))
  = int_add (q r) (pos. zero.)
      by refl int_add (ap q (zmod_section m r)) (int_div_val m r)
  = q r
      by int_add_zero (q r) ∎

{` Two windows whose residue maps are inverse, and whose quotients cancel
along them, give inverse maps. `}
def window_map_inverse (m : Nat) (s t : Fin (suc. m) → Fin (suc. m))
  (q q' : Fin (suc. m) → Int)
  (ts : (r : Fin (suc. m)) → Id (Fin (suc. m)) (t (s r)) r)
  (qq : (r : Fin (suc. m)) → Id Int (int_add (q' (s r)) (q r)) (pos. zero.))
  (i : Int)
  : Id Int (window_map m t q' (window_map m s q i)) i
  ≔
  let r ≔ zmod_of_int m i in
  let j ≔ window_map m s q i in
  calc
    window_map m t q' j
    = beat m (t (s r)) (int_add (q' (s r)) (int_div m j))
        by ap (x ↦ beat m (t x) (int_add (q' x) (int_div m j)))
             (residue_window_map m s q i)
    = beat m (t (s r)) (int_add (q' (s r)) (int_add (q r) (int_div m i)))
        by ap (y ↦ beat m (t (s r)) (int_add (q' (s r)) y))
             (quotient_window_map m s q i)
    = beat m r (int_add (int_add (q' (s r)) (q r)) (int_div m i))
        by refl (beat m) (ts r)
             (int_eq 3 (iadd. (ix 2 0) (iadd. (ix 2 1) (ix 2 2)))
                (iadd. (iadd. (ix 2 0) (ix 2 1)) (ix 2 2)) true.
                (q' (s r), (q r, (int_div m i, ()))))
    = beat m r (int_add (pos. zero.) (int_div m i))
        by ap (y ↦ beat m r (int_add y (int_div m i))) (qq r)
    = beat m r (int_div m i)
        by ap (beat m r) (int_add_zero_left (int_div m i))
    = i
        by int_div_mod m i ∎

def window_map_bijective (m : Nat) (s : Fin (suc. m) → Fin (suc. m))
  (b : Bijective (Fin (suc. m)) (Fin (suc. m)) s) (q : Fin (suc. m) → Int)
  : Bijective Int Int (window_map m s q)
  ≔
  let t ≔ bij_inv (Fin (suc. m)) (Fin (suc. m)) s b in
  let q' : Fin (suc. m) → Int ≔ x ↦ int_neg (q (t x)) in
  bijective_from_inverse Int Int (window_map m s q) (window_map m t q')
    (window_map_inverse m s t q q'
       (bij_inv_left (Fin (suc. m)) (Fin (suc. m)) s b)
       (r ↦
        cat Int (int_add (int_neg (q (t (s r)))) (q r))
          (int_add (int_neg (q r)) (q r)) (pos. zero.)
          (ap (x ↦ int_add (int_neg (q x)) (q r))
             (bij_inv_left (Fin (suc. m)) (Fin (suc. m)) s b r))
          (int_add_neg_left (q r))))
    (window_map_inverse m t s q' q
       (bij_inv_right (Fin (suc. m)) (Fin (suc. m)) s b)
       (r ↦
        int_eq 1 (iadd. (ix 0 0) (ineg. (ix 0 0))) (ilit. (pos. zero.))
          true. (q (t r), ())))

def affine_of_window (m : Nat) (s : Perm (suc. m)) (q : Fin (suc. m) → Int)
  : AffinePerm m
  ≔ (
  map ≔ window_map m (s .fst) q,
  periodic ≔ window_map_periodic m (s .fst) q,
  bijective ≔ window_map_bijective m (s .fst) (s .snd) q)

{` The residues of the window of an affine permutation form a
permutation: the inverse takes the residue of the preimage. `}
def window_residue_bijective (m : Nat) (g : AffinePerm m)
  : Bijective (Fin (suc. m)) (Fin (suc. m)) (window_residue m (g .map))
  ≔
  let ginv ≔ bij_inv Int Int (g .map) (g .bijective) in
  bijective_from_inverse (Fin (suc. m)) (Fin (suc. m))
    (window_residue m (g .map))
    (x ↦ zmod_of_int m (ginv (pos. (fin_val (suc. m) x))))
    (r ↦
     let Q ≔ window_quotient m (g .map) r in
     let e
       : Id Int (pos. (fin_val (suc. m) (window_residue m (g .map) r)))
           (g .map (beat m r (int_neg Q))) ≔ calc
       (pos. (fin_val (suc. m) (window_residue m (g .map) r)) : Int)
       = beat m (window_residue m (g .map) r) (int_add Q (int_neg Q))
           by int_eq 3 (ix 2 0)
                (iadd. (ix 2 0)
                   (imul. (ix 2 1) (iadd. (ix 2 2) (ineg. (ix 2 2)))))
                true.
                (pos. (fin_val (suc. m) (window_residue m (g .map) r)),
                 (pos. (suc. m), (Q, ())))
       = g .map (beat m r (int_neg Q))
           by ← periodic_beat m (g .map) (g .periodic) r (int_neg Q) ∎ in
     calc
       zmod_of_int m
         (ginv (pos. (fin_val (suc. m) (window_residue m (g .map) r))))
       = zmod_of_int m (ginv (g .map (beat m r (int_neg Q))))
           by ap (x ↦ zmod_of_int m (ginv x)) e
       = zmod_of_int m (beat m r (int_neg Q))
           by ap (zmod_of_int m)
                (bij_inv_left Int Int (g .map) (g .bijective)
                   (beat m r (int_neg Q)))
       = r
           by residue_beat m r (int_neg Q) ∎)
    (x ↦
     calc
       window_residue m (g .map)
         (zmod_of_int m (ginv (pos. (fin_val (suc. m) x))))
       = zmod_of_int m (g .map (ginv (pos. (fin_val (suc. m) x))))
           by ← residue_formula m (g .map) (g .periodic)
                  (ginv (pos. (fin_val (suc. m) x)))
       = zmod_of_int m (pos. (fin_val (suc. m) x))
           by ap (zmod_of_int m)
                (bij_inv_right Int Int (g .map) (g .bijective)
                   (pos. (fin_val (suc. m) x)))
       = x
           by zmod_section m x ∎)

def window_perm (m : Nat) (g : AffinePerm m) : Perm (suc. m) ≔ (
  window_residue m (g .map),
  window_residue_bijective m g)

{` An affine permutation is determined by its window, and every window
comes from one. `}
def Window (m : Nat) : Type ≔ Prod (Perm (suc. m)) (Fin (suc. m) → Int)

def window_is_set (m : Nat) : IsSet (Window m)
  ≔ prod_is_set (Perm (suc. m)) (Fin (suc. m) → Int) (perm_is_set (suc. m))
      (fun_is_set (Fin (suc. m)) Int int_is_set)

def window (m : Nat) (g : AffinePerm m) : Window m ≔ (
  window_perm m g,
  window_quotient m (g .map))

def affine_of_window_of_affine (m : Nat) (g : AffinePerm m)
  : Id (AffinePerm m)
      (affine_of_window m (window_perm m g) (window_quotient m (g .map))) g
  ≔ affine_ext m
      (affine_of_window m (window_perm m g) (window_quotient m (g .map))) g
      (i ↦
       inv Int (g .map i)
         (window_map m (window_residue m (g .map))
            (window_quotient m (g .map)) i)
         (window_formula m (g .map) (g .periodic) i))

def window_of_affine_of_window (m : Nat) (s : Perm (suc. m))
  (q : Fin (suc. m) → Int)
  : Id (Window m) (window m (affine_of_window m s q)) (s, q)
  ≔ (
  perm_ext (suc. m) (window_perm m (affine_of_window m s q)) s
    (r ↦ window_residue_of_map m (s .fst) q r),
  funext (Fin (suc. m)) Int (window_quotient m (window_map m (s .fst) q)) q
    (r ↦ window_quotient_of_map m (s .fst) q r))

def window_equiv (m : Nat) (w : Window m)
  : Contr (Fibre (AffinePerm m) (Window m) (window m) w)
  ≔ contr_fibre_from_inverse (AffinePerm m) (Window m) (window_is_set m)
      (window m) (w ↦ affine_of_window m (w .fst) (w .snd))
      (g ↦ affine_of_window_of_affine m g)
      (w ↦ window_of_affine_of_window m (w .fst) (w .snd)) w

{` Composition, the identity and inverses. `}
def affine_comp (m : Nat) (g h : AffinePerm m) : AffinePerm m ≔ (
  map ≔ i ↦ g .map (h .map i),
  periodic ≔ i ↦
    cat Int (g .map (h .map (int_add i (pos. (suc. m)))))
      (g .map (int_add (h .map i) (pos. (suc. m))))
      (int_add (g .map (h .map i)) (pos. (suc. m)))
      (ap (g .map) (h .periodic i)) (g .periodic (h .map i)),
  bijective ≔
    bijective_comp Int Int Int (h .map) (g .map) (h .bijective)
      (g .bijective))

def affine_id (m : Nat) : AffinePerm m ≔ (
  map ≔ i ↦ i,
  periodic ≔ i ↦ refl (int_add i (pos. (suc. m))),
  bijective ≔ bijective_id Int)

def affine_inv (m : Nat) (g : AffinePerm m) : AffinePerm m ≔
  let ginv ≔ bij_inv Int Int (g .map) (g .bijective) in
  (map ≔ ginv,
   periodic ≔ i ↦ calc
     ginv (int_add i (pos. (suc. m)))
     = ginv (g .map (int_add (ginv i) (pos. (suc. m))))
         by ← ap ginv
                (cat Int (g .map (int_add (ginv i) (pos. (suc. m))))
                   (int_add (g .map (ginv i)) (pos. (suc. m)))
                   (int_add i (pos. (suc. m))) (g .periodic (ginv i))
                   (ap (u ↦ int_add u (pos. (suc. m)))
                      (bij_inv_right Int Int (g .map) (g .bijective) i)))
     = int_add (ginv i) (pos. (suc. m))
         by bij_inv_left Int Int (g .map) (g .bijective)
              (int_add (ginv i) (pos. (suc. m))) ∎,
   bijective ≔ bijective_inv Int Int (g .map) (g .bijective))

def affine_group (m : Nat) : Group (AffinePerm m) ≔ (
  is_set ≔ affine_is_set m,
  mul ≔ affine_comp m,
  unit ≔ affine_id m,
  inv ≔ affine_inv m,
  unit_left ≔ g ↦
    affine_ext m (affine_comp m (affine_id m) g) g (i ↦ refl (g .map i)),
  unit_right ≔ g ↦
    affine_ext m (affine_comp m g (affine_id m)) g (i ↦ refl (g .map i)),
  inverse_left ≔ g ↦
    affine_ext m (affine_comp m (affine_inv m g) g) (affine_id m)
      (i ↦ bij_inv_left Int Int (g .map) (g .bijective) i),
  inverse_right ≔ g ↦
    affine_ext m (affine_comp m g (affine_inv m g)) (affine_id m)
      (i ↦ bij_inv_right Int Int (g .map) (g .bijective) i),
  assoc ≔ g h k ↦
    affine_ext m (affine_comp m (affine_comp m g h) k)
      (affine_comp m g (affine_comp m h k))
      (i ↦ refl (g .map (h .map (k .map i)))))

{` Windows compose as (σ, q) ∘ (τ, p) = (σ ∘ τ, q ∘ τ + p). `}
def window_comp_beat (m : Nat) (g h : AffinePerm m) (r : Fin (suc. m))
  : Id Int (g .map (h .map (pos. (fin_val (suc. m) r))))
      (beat m (window_residue m (g .map) (window_residue m (h .map) r))
         (int_add
            (window_quotient m (g .map) (window_residue m (h .map) r))
            (window_quotient m (h .map) r)))
  ≔ cat Int (g .map (h .map (pos. (fin_val (suc. m) r))))
      (g .map
         (beat m (window_residue m (h .map) r)
            (window_quotient m (h .map) r)))
      (beat m (window_residue m (g .map) (window_residue m (h .map) r))
         (int_add
            (window_quotient m (g .map) (window_residue m (h .map) r))
            (window_quotient m (h .map) r)))
      (ap (g .map) (window_beat m (h .map) r))
      (periodic_beat m (g .map) (g .periodic) (window_residue m (h .map) r)
         (window_quotient m (h .map) r))

def window_residue_comp (m : Nat) (g h : AffinePerm m) (r : Fin (suc. m))
  : Id (Fin (suc. m)) (window_residue m (affine_comp m g h .map) r)
      (window_residue m (g .map) (window_residue m (h .map) r))
  ≔ cat (Fin (suc. m)) (window_residue m (affine_comp m g h .map) r)
      (zmod_of_int m
         (beat m (window_residue m (g .map) (window_residue m (h .map) r))
            (int_add
               (window_quotient m (g .map) (window_residue m (h .map) r))
               (window_quotient m (h .map) r))))
      (window_residue m (g .map) (window_residue m (h .map) r))
      (ap (zmod_of_int m) (window_comp_beat m g h r))
      (residue_beat m
         (window_residue m (g .map) (window_residue m (h .map) r))
         (int_add
            (window_quotient m (g .map) (window_residue m (h .map) r))
            (window_quotient m (h .map) r)))

def window_quotient_comp (m : Nat) (g h : AffinePerm m) (r : Fin (suc. m))
  : Id Int (window_quotient m (affine_comp m g h .map) r)
      (int_add (window_quotient m (g .map) (window_residue m (h .map) r))
         (window_quotient m (h .map) r))
  ≔ cat Int (window_quotient m (affine_comp m g h .map) r)
      (int_div m
         (beat m (window_residue m (g .map) (window_residue m (h .map) r))
            (int_add
               (window_quotient m (g .map) (window_residue m (h .map) r))
               (window_quotient m (h .map) r))))
      (int_add (window_quotient m (g .map) (window_residue m (h .map) r))
         (window_quotient m (h .map) r))
      (ap (int_div m) (window_comp_beat m g h r))
      (quotient_beat m
         (window_residue m (g .map) (window_residue m (h .map) r))
         (int_add
            (window_quotient m (g .map) (window_residue m (h .map) r))
            (window_quotient m (h .map) r)))

def window_comp (m : Nat) (g h : AffinePerm m)
  : Id (Window m) (window m (affine_comp m g h))
      (perm_comp (suc. m) (window_perm m g) (window_perm m h),
       r ↦
         int_add (window_quotient m (g .map) (window_residue m (h .map) r))
           (window_quotient m (h .map) r))
  ≔ (
  perm_ext (suc. m) (window_perm m (affine_comp m g h))
    (perm_comp (suc. m) (window_perm m g) (window_perm m h))
    (window_residue_comp m g h),
  funext (Fin (suc. m)) Int (window_quotient m (affine_comp m g h .map))
    (r ↦
     int_add (window_quotient m (g .map) (window_residue m (h .map) r))
       (window_quotient m (h .map) r)) (window_quotient_comp m g h))

{` The average displacement: the sum of the quotients of the window. It
is a homomorphism to the integers, and m + 1 times it is the sum of the
displacements g r − r over the residues. `}
def av (m : Nat) (g : AffinePerm m) : Int
  ≔ int_sum (suc. m) (window_quotient m (g .map))

def av_comp (m : Nat) (g h : AffinePerm m)
  : Id Int (av m (affine_comp m g h)) (int_add (av m g) (av m h))
  ≔ calc
  av m (affine_comp m g h)
  = int_sum (suc. m)
      (r ↦
       int_add (window_quotient m (g .map) (window_residue m (h .map) r))
         (window_quotient m (h .map) r))
      by int_sum_ext (suc. m) (window_quotient m (affine_comp m g h .map))
           (r ↦
            int_add
              (window_quotient m (g .map) (window_residue m (h .map) r))
              (window_quotient m (h .map) r)) (window_quotient_comp m g h)
  = int_add
      (int_sum (suc. m)
         (r ↦ window_quotient m (g .map) (window_residue m (h .map) r)))
      (av m h)
      by int_sum_add (suc. m)
           (r ↦ window_quotient m (g .map) (window_residue m (h .map) r))
           (window_quotient m (h .map))
  = int_add (av m g) (av m h)
      by ap (u ↦ int_add u (av m h))
           (int_sum_bij (suc. m) (window_residue m (h .map))
              (window_residue_bijective m h) (window_quotient m (g .map))) ∎

def av_hom (m : Nat)
  : MulHom (AffinePerm m) Int (affine_group m)
      (group_from_abelian Int int_group)
  ≔ (map ≔ av m, map_mul ≔ av_comp m)

def av_displacement (m : Nat) (g : AffinePerm m)
  : Id Int (int_mul (pos. (suc. m)) (av m g))
      (int_sum (suc. m)
         (r ↦
          int_sub (g .map (pos. (fin_val (suc. m) r)))
            (pos. (fin_val (suc. m) r))))
  ≔
  let s ≔ window_residue m (g .map) in
  let q ≔ window_quotient m (g .map) in
  let v ≔ fin_val (suc. m) in
  calc
    int_mul (pos. (suc. m)) (av m g)
    = int_add (pos. zero.) (int_mul (pos. (suc. m)) (av m g))
        by ← int_add_zero_left (int_mul (pos. (suc. m)) (av m g))
    = int_add (sub_nat (fin_sum (suc. m) v) (fin_sum (suc. m) v))
        (int_mul (pos. (suc. m)) (av m g))
        by ← ap (u ↦ int_add u (int_mul (pos. (suc. m)) (av m g)))
               (sub_nat_self (fin_sum (suc. m) v))
    = int_add
        (sub_nat (fin_sum (suc. m) (r ↦ v (s r))) (fin_sum (suc. m) v))
        (int_mul (pos. (suc. m)) (av m g))
        by ← ap
               (u ↦
                int_add (sub_nat u (fin_sum (suc. m) v))
                  (int_mul (pos. (suc. m)) (av m g)))
               (fin_sum_bij (suc. m) s (window_residue_bijective m g) v)
    = int_add (int_sum (suc. m) (r ↦ sub_nat (v (s r)) (v r)))
        (int_sum (suc. m) (r ↦ int_mul (pos. (suc. m)) (q r)))
        by ← refl int_add (int_sum_sub_nat (suc. m) (r ↦ v (s r)) v)
               (int_sum_mul_left (suc. m) (pos. (suc. m)) q)
    = int_sum (suc. m)
        (r ↦
         int_add (sub_nat (v (s r)) (v r)) (int_mul (pos. (suc. m)) (q r)))
        by ← int_sum_add (suc. m) (r ↦ sub_nat (v (s r)) (v r))
               (r ↦ int_mul (pos. (suc. m)) (q r))
    = int_sum (suc. m) (r ↦ int_sub (g .map (pos. (v r))) (pos. (v r)))
        by int_sum_ext (suc. m)
             (r ↦
              int_add (sub_nat (v (s r)) (v r))
                (int_mul (pos. (suc. m)) (q r)))
             (r ↦ int_sub (g .map (pos. (v r))) (pos. (v r)))
             (r ↦
              calc
                int_add (sub_nat (v (s r)) (v r))
                  (int_mul (pos. (suc. m)) (q r))
                = int_add (int_sub (pos. (v (s r))) (pos. (v r)))
                    (int_mul (pos. (suc. m)) (q r))
                    by ← ap (u ↦ int_add u (int_mul (pos. (suc. m)) (q r)))
                           (int_sub_pos (v (s r)) (v r))
                = int_sub (beat m (s r) (q r)) (pos. (v r))
                    by int_eq 4
                         (iadd. (isub. (ix 3 0) (ix 3 1))
                            (imul. (ix 3 2) (ix 3 3)))
                         (isub. (iadd. (ix 3 0) (imul. (ix 3 2) (ix 3 3)))
                            (ix 3 1)) true.
                         (pos. (v (s r)),
                          (pos. (v r), (pos. (suc. m), (q r, ()))))
                = int_sub (g .map (pos. (v r))) (pos. (v r))
                    by ← ap (u ↦ int_sub u (pos. (v r)))
                           (window_beat m (g .map) r) ∎) ∎

{` Valid siteswaps are the affine permutations that never send a beat
back. A valid siteswap a gives the affine permutation with the landing
permutation as residues and the quotients of r + a r: it sends i to
i + a (i mod (m + 1)), and on natural numbers it is the landing map. `}
def Above (m : Nat) (g : AffinePerm m) : Type
  ≔ (i : Int) → IntLe i (g .map i)

def above_is_prop (m : Nat) (g : AffinePerm m) : IsProp (Above m g)
  ≔ pi_is_prop Int (i ↦ IntLe i (g .map i)) (i ↦ int_le_prop i (g .map i))

def landing_perm (m : Nat) (a : Siteswap m) (v : Valid m a) : Perm (suc. m)
  ≔ (landing_residue m a, bijective_from_valid m a v)

def landing_quotient (m : Nat) (a : Siteswap m) (r : Fin (suc. m)) : Int
  ≔ pos. (nat_div m (nat_add (fin_val (suc. m) r) (a r)))

def affine_of_siteswap (m : Nat) (a : Siteswap m) (v : Valid m a)
  : AffinePerm m
  ≔ affine_of_window m (landing_perm m a v) (landing_quotient m a)

def affine_of_siteswap_map (m : Nat) (a : Siteswap m) (v : Valid m a)
  (i : Int)
  : Id Int (affine_of_siteswap m a v .map i)
      (int_add i (pos. (a (zmod_of_int m i))))
  ≔
  let r ≔ zmod_of_int m i in
  let x ≔ nat_add (fin_val (suc. m) r) (a r) in
  calc
    affine_of_siteswap m a v .map i
    = int_add (beat m (zmod_of_nat m x) (pos. (nat_div m x)))
        (int_mul (pos. (suc. m)) (int_div m i))
        by int_eq 4
             (iadd. (ix 3 0) (imul. (ix 3 1) (iadd. (ix 3 2) (ix 3 3))))
             (iadd. (iadd. (ix 3 0) (imul. (ix 3 1) (ix 3 2)))
                (imul. (ix 3 1) (ix 3 3))) true.
             (pos. (fin_val (suc. m) (zmod_of_nat m x)),
              (pos. (suc. m), (pos. (nat_div m x), (int_div m i, ()))))
    = int_add (pos. x) (int_mul (pos. (suc. m)) (int_div m i))
        by ap (u ↦ int_add u (int_mul (pos. (suc. m)) (int_div m i)))
             (int_div_mod m (pos. x))
    = int_add (beat m r (int_div m i)) (pos. (a r))
        by int_eq 4
             (iadd. (iadd. (ix 3 0) (ix 3 1)) (imul. (ix 3 2) (ix 3 3)))
             (iadd. (iadd. (ix 3 0) (imul. (ix 3 2) (ix 3 3))) (ix 3 1))
             true.
             (pos. (fin_val (suc. m) r),
              (pos. (a r), (pos. (suc. m), (int_div m i, ()))))
    = int_add i (pos. (a r))
        by ap (u ↦ int_add u (pos. (a r))) (int_div_mod m i) ∎

def affine_of_siteswap_land (m : Nat) (a : Siteswap m) (v : Valid m a)
  (t : Nat)
  : Id Int (affine_of_siteswap m a v .map (pos. t)) (pos. (land m a t))
  ≔ affine_of_siteswap_map m a v (pos. t)

def above_of_siteswap (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Above m (affine_of_siteswap m a v)
  ≔ i ↦ (
  a (zmod_of_int m i),
  inv Int (affine_of_siteswap m a v .map i)
    (int_add i (pos. (a (zmod_of_int m i))))
    (affine_of_siteswap_map m a v i))

{` Conversely, an affine permutation above the identity throws, at the
beat of residue r, the distance from r to its image. It sends i to
i + a (i mod (m + 1)), so its siteswap is valid because the map is
injective. `}
def siteswap_of_affine (m : Nat) (g : AffinePerm m) (h : Above m g)
  : Siteswap m
  ≔ r ↦ h (pos. (fin_val (suc. m) r)) .fst

def affine_map_from_above (m : Nat) (g : AffinePerm m) (h : Above m g)
  (i : Int)
  : Id Int (g .map i)
      (int_add i (pos. (siteswap_of_affine m g h (zmod_of_int m i))))
  ≔
  let r ≔ zmod_of_int m i in
  let k ≔ siteswap_of_affine m g h r in
  calc
    g .map i
    = g .map (beat m r (int_div m i))
        by ap (g .map) (beat_of_int m i)
    = int_add (g .map (pos. (fin_val (suc. m) r)))
        (int_mul (pos. (suc. m)) (int_div m i))
        by periodic_shift m (g .map) (g .periodic)
             (pos. (fin_val (suc. m) r)) (int_div m i)
    = int_add (int_add (pos. (fin_val (suc. m) r)) (pos. k))
        (int_mul (pos. (suc. m)) (int_div m i))
        by ← ap (u ↦ int_add u (int_mul (pos. (suc. m)) (int_div m i)))
               (h (pos. (fin_val (suc. m) r)) .snd)
    = int_add (beat m r (int_div m i)) (pos. k)
        by int_eq 4
             (iadd. (iadd. (ix 3 0) (ix 3 1)) (imul. (ix 3 2) (ix 3 3)))
             (iadd. (iadd. (ix 3 0) (imul. (ix 3 2) (ix 3 3))) (ix 3 1))
             true.
             (pos. (fin_val (suc. m) r),
              (pos. k, (pos. (suc. m), (int_div m i, ()))))
    = int_add i (pos. k)
        by ap (u ↦ int_add u (pos. k)) (int_div_mod m i) ∎

def valid_of_above (m : Nat) (g : AffinePerm m) (h : Above m g)
  : Valid m (siteswap_of_affine m g h)
  ≔ s t e ↦
    ap plus_part
      (g
       .bijective
       .fst (pos. s) (pos. t)
         (calc
            g .map (pos. s)
            = pos. (land m (siteswap_of_affine m g h) s)
                by affine_map_from_above m g h (pos. s)
            = pos. (land m (siteswap_of_affine m g h) t)
                by ap (x ↦ pos. x) e
            = g .map (pos. t)
                by ← affine_map_from_above m g h (pos. t) ∎))

{` The two constructions are inverse: valid siteswaps correspond one to
one to affine permutations above the identity. `}
def ValidSiteswap (m : Nat) : Type ≔ Pair (Siteswap m) (Valid m)

def AboveAffine (m : Nat) : Type ≔ Pair (AffinePerm m) (Above m)

def affine_of_valid (m : Nat) (x : ValidSiteswap m) : AboveAffine m ≔ (
  affine_of_siteswap m (x .fst) (x .snd),
  above_of_siteswap m (x .fst) (x .snd))

def valid_of_affine (m : Nat) (y : AboveAffine m) : ValidSiteswap m ≔ (
  siteswap_of_affine m (y .fst) (y .snd),
  valid_of_above m (y .fst) (y .snd))

def valid_of_affine_of_valid (m : Nat) (x : ValidSiteswap m)
  : Id (ValidSiteswap m) (valid_of_affine m (affine_of_valid m x)) x
  ≔ pair_id_from_fst (Siteswap m) (Valid m) (valid_is_prop m)
      (valid_of_affine m (affine_of_valid m x)) x
      (funext (Fin (suc. m)) Nat
         (siteswap_of_affine m (affine_of_siteswap m (x .fst) (x .snd))
            (above_of_siteswap m (x .fst) (x .snd))) (x .fst)
         (r ↦ ap (x .fst) (zmod_section m r)))

def affine_of_valid_of_affine (m : Nat) (y : AboveAffine m)
  : Id (AboveAffine m) (affine_of_valid m (valid_of_affine m y)) y
  ≔
  let a ≔ siteswap_of_affine m (y .fst) (y .snd) in
  pair_id_from_fst (AffinePerm m) (Above m) (above_is_prop m)
    (affine_of_valid m (valid_of_affine m y)) y
    (affine_ext m
       (affine_of_siteswap m a (valid_of_above m (y .fst) (y .snd)))
       (y .fst)
       (i ↦
        cat Int
          (affine_of_siteswap m a (valid_of_above m (y .fst) (y .snd))
           .map i) (int_add i (pos. (a (zmod_of_int m i)))) (y .fst .map i)
          (affine_of_siteswap_map m a (valid_of_above m (y .fst) (y .snd))
             i)
          (inv Int (y .fst .map i) (int_add i (pos. (a (zmod_of_int m i))))
             (affine_map_from_above m (y .fst) (y .snd) i))))

def siteswap_affine_equiv (m : Nat) (y : AboveAffine m)
  : Contr (Fibre (ValidSiteswap m) (AboveAffine m) (affine_of_valid m) y)
  ≔ contr_fibre_from_inverse (ValidSiteswap m) (AboveAffine m)
      (pair_is_set (AffinePerm m) (affine_is_set m) (Above m)
         (above_is_prop m)) (affine_of_valid m) (valid_of_affine m)
      (valid_of_affine_of_valid m) (affine_of_valid_of_affine m) y

{` The number of balls is the average displacement. The quotients of
r + a r add up to it: their m + 1 multiples and the landing residues
add up to the throws and the residues, and the landing residues are a
permutation of the residues. `}
def balls_quotients (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Id Nat
      (fin_sum (suc. m)
         (r ↦ nat_div m (nat_add (fin_val (suc. m) r) (a r))))
      (balls m a zero.)
  ≔
  let w ≔ fin_val (suc. m) in
  let D : Fin (suc. m) → Nat ≔ r ↦ nat_div m (nat_add (w r) (a r)) in
  nat_mul_cancel_left m (fin_sum (suc. m) D) (balls m a zero.)
    (nat_add_cancel_left (fin_sum (suc. m) w)
       (nat_mul (suc. m) (fin_sum (suc. m) D))
       (nat_mul (suc. m) (balls m a zero.))
       (calc
          nat_add (fin_sum (suc. m) w)
            (nat_mul (suc. m) (fin_sum (suc. m) D))
          = nat_add (fin_sum (suc. m) (r ↦ w (landing_residue m a r)))
              (nat_mul (suc. m) (fin_sum (suc. m) D))
              by ← ap
                     (u ↦ nat_add u (nat_mul (suc. m) (fin_sum (suc. m) D)))
                     (fin_sum_bij (suc. m) (landing_residue m a)
                        (bijective_from_valid m a v) w)
          = nat_add (fin_sum (suc. m) (r ↦ w (landing_residue m a r)))
              (fin_sum (suc. m) (r ↦ nat_mul (suc. m) (D r)))
              by ← ap
                     (nat_add
                        (fin_sum (suc. m) (r ↦ w (landing_residue m a r))))
                     (fin_sum_mul_left (suc. m) (suc. m) D)
          = fin_sum (suc. m)
              (r ↦
               nat_add (w (landing_residue m a r)) (nat_mul (suc. m) (D r)))
              by ← fin_sum_add (suc. m) (r ↦ w (landing_residue m a r))
                     (r ↦ nat_mul (suc. m) (D r))
          = fin_sum (suc. m) (r ↦ nat_add (w r) (a r))
              by fin_sum_ext (suc. m)
                   (r ↦
                    nat_add (w (landing_residue m a r))
                      (nat_mul (suc. m) (D r))) (r ↦ nat_add (w r) (a r))
                   (r ↦ nat_div_mod m (nat_add (w r) (a r)))
          = nat_add (fin_sum (suc. m) w) (fin_sum (suc. m) a)
              by fin_sum_add (suc. m) w a
          = nat_add (fin_sum (suc. m) w)
              (nat_mul (suc. m) (balls m a zero.))
              by ← ap (nat_add (fin_sum (suc. m) w))
                     (average_from_valid m a v zero.) ∎))

def balls_av (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Id Int (av m (affine_of_siteswap m a v)) (pos. (balls m a zero.))
  ≔ calc
  av m (affine_of_siteswap m a v)
  = int_sum (suc. m) (landing_quotient m a)
      by int_sum_ext (suc. m)
           (window_quotient m
              (window_map m (landing_residue m a) (landing_quotient m a)))
           (landing_quotient m a)
           (window_quotient_of_map m (landing_residue m a)
              (landing_quotient m a))
  = pos.
      (fin_sum (suc. m)
         (r ↦ nat_div m (nat_add (fin_val (suc. m) r) (a r))))
      by int_sum_pos (suc. m)
           (r ↦ nat_div m (nat_add (fin_val (suc. m) r) (a r)))
  = pos. (balls m a zero.)
      by ap (x ↦ pos. x) (balls_quotients m a v) ∎

{` Composition. Valid siteswaps are closed under composition, which
adds their numbers of balls: throwing by b and then by a throws b r and
then a at the landing residue of r. On affine permutations it is
composition, and composites of affine permutations above the identity
are above it. `}
def siteswap_comp (m : Nat) (a b : Siteswap m) : Siteswap m
  ≔ r ↦ nat_add (b r) (a (landing_residue m b r))

def land_comp (m : Nat) (a b : Siteswap m) (t : Nat)
  : Id Nat (land m (siteswap_comp m a b) t) (land m a (land m b t))
  ≔ calc
  land m (siteswap_comp m a b) t
  = nat_add (land m b t) (a (landing_residue m b (zmod_of_nat m t)))
      by ← nat_add_assoc t (throw m b t)
             (a (landing_residue m b (zmod_of_nat m t)))
  = land m a (land m b t)
      by ← ap (x ↦ nat_add (land m b t) (a x)) (zmod_land m b t) ∎

def valid_comp (m : Nat) (a b : Siteswap m) (va : Valid m a)
  (vb : Valid m b)
  : Valid m (siteswap_comp m a b)
  ≔ s t e ↦
    vb s t
      (va (land m b s) (land m b t)
         (calc
            land m a (land m b s)
            = land m (siteswap_comp m a b) s
                by ← land_comp m a b s
            = land m (siteswap_comp m a b) t
                by e
            = land m a (land m b t)
                by land_comp m a b t ∎))

def balls_comp (m : Nat) (a b : Siteswap m) (va : Valid m a)
  (vb : Valid m b)
  : Id Nat (balls m (siteswap_comp m a b) zero.)
      (nat_add (balls m a zero.) (balls m b zero.))
  ≔ nat_mul_cancel_left m (balls m (siteswap_comp m a b) zero.)
      (nat_add (balls m a zero.) (balls m b zero.))
      (calc
         nat_mul (suc. m) (balls m (siteswap_comp m a b) zero.)
         = fin_sum (suc. m) (siteswap_comp m a b)
             by average_from_valid m (siteswap_comp m a b)
                  (valid_comp m a b va vb) zero.
         = nat_add (fin_sum (suc. m) b)
             (fin_sum (suc. m) (r ↦ a (landing_residue m b r)))
             by fin_sum_add (suc. m) b (r ↦ a (landing_residue m b r))
         = nat_add (fin_sum (suc. m) b) (fin_sum (suc. m) a)
             by ap (nat_add (fin_sum (suc. m) b))
                  (fin_sum_bij (suc. m) (landing_residue m b)
                     (bijective_from_valid m b vb) a)
         = nat_add (fin_sum (suc. m) a) (fin_sum (suc. m) b)
             by nat_add_comm (fin_sum (suc. m) b) (fin_sum (suc. m) a)
         = nat_add (nat_mul (suc. m) (balls m a zero.))
             (nat_mul (suc. m) (balls m b zero.))
             by ← refl nat_add (average_from_valid m a va zero.)
                    (average_from_valid m b vb zero.)
         = nat_mul (suc. m) (nat_add (balls m a zero.) (balls m b zero.))
             by ← nat_mul_add_left (suc. m) (balls m a zero.)
                    (balls m b zero.) ∎)

def residue_add_nat (m : Nat) (i : Int) (k : Nat)
  : Id (Fin (suc. m)) (zmod_of_int m (int_add i (pos. k)))
      (zmod_of_nat m (nat_add (fin_val (suc. m) (zmod_of_int m i)) k))
  ≔ cat (Fin (suc. m)) (zmod_of_int m (int_add i (pos. k)))
      (zmod_add m (zmod_of_int m i) (zmod_of_nat m k))
      (zmod_of_nat m (nat_add (fin_val (suc. m) (zmod_of_int m i)) k))
      (zmod_of_int_add m i (pos. k))
      (inv (Fin (suc. m))
         (zmod_of_nat m (nat_add (fin_val (suc. m) (zmod_of_int m i)) k))
         (zmod_add m (zmod_of_int m i) (zmod_of_nat m k))
         (cat (Fin (suc. m))
            (zmod_of_nat m (nat_add (fin_val (suc. m) (zmod_of_int m i)) k))
            (zmod_add m
               (zmod_of_nat m (fin_val (suc. m) (zmod_of_int m i)))
               (zmod_of_nat m k))
            (zmod_add m (zmod_of_int m i) (zmod_of_nat m k))
            (zmod_of_nat_add m (fin_val (suc. m) (zmod_of_int m i)) k)
            (ap (u ↦ zmod_add m u (zmod_of_nat m k))
               (zmod_section m (zmod_of_int m i)))))

def affine_of_siteswap_comp (m : Nat) (a b : Siteswap m) (va : Valid m a)
  (vb : Valid m b)
  : Id (AffinePerm m)
      (affine_of_siteswap m (siteswap_comp m a b) (valid_comp m a b va vb))
      (affine_comp m (affine_of_siteswap m a va)
         (affine_of_siteswap m b vb))
  ≔ affine_ext m
      (affine_of_siteswap m (siteswap_comp m a b) (valid_comp m a b va vb))
      (affine_comp m (affine_of_siteswap m a va)
         (affine_of_siteswap m b vb))
      (i ↦
       let r ≔ zmod_of_int m i in
       let j ≔ affine_of_siteswap m b vb .map i in
       calc
         affine_of_siteswap m (siteswap_comp m a b)
             (valid_comp m a b va vb)
         .map i
         = int_add i (pos. (siteswap_comp m a b r))
             by affine_of_siteswap_map m (siteswap_comp m a b)
                  (valid_comp m a b va vb) i
         = int_add (int_add i (pos. (b r)))
             (pos. (a (landing_residue m b r)))
             by int_eq 3 (iadd. (ix 2 0) (iadd. (ix 2 1) (ix 2 2)))
                  (iadd. (iadd. (ix 2 0) (ix 2 1)) (ix 2 2)) true.
                  (i, (pos. (b r), (pos. (a (landing_residue m b r)), ())))
         = int_add (int_add i (pos. (b r)))
             (pos. (a (zmod_of_int m (int_add i (pos. (b r))))))
             by ← ap (x ↦ int_add (int_add i (pos. (b r))) (pos. (a x)))
                    (residue_add_nat m i (b r))
         = int_add j (pos. (a (zmod_of_int m j)))
             by ← ap (k ↦ int_add k (pos. (a (zmod_of_int m k))))
                    (affine_of_siteswap_map m b vb i)
         = affine_of_siteswap m a va .map j
             by ← affine_of_siteswap_map m a va j ∎)

def above_comp (m : Nat) (g h : AffinePerm m) (hg : Above m g)
  (hh : Above m h)
  : Above m (affine_comp m g h)
  ≔ i ↦
    int_le_trans i (h .map i) (g .map (h .map i)) (hh i) (hg (h .map i))

{` Not under inverses: an affine permutation above the identity whose
inverse is above it too is the identity, so the inverse of the affine
permutation of a valid siteswap is above the identity only when every
throw is 0. `}
def id_from_above_inv (m : Nat) (g : AffinePerm m) (h : Above m g)
  (h' : Above m (affine_inv m g)) (i : Int)
  : Id Int (g .map i) i
  ≔ int_le_antisym (g .map i) i
      (tr Int (j ↦ IntLe (g .map i) j)
         (bij_inv Int Int (g .map) (g .bijective) (g .map i)) i
         (bij_inv_left Int Int (g .map) (g .bijective) i) (h' (g .map i)))
      (h i)

def zero_from_above_inv (m : Nat) (a : Siteswap m) (v : Valid m a)
  (h' : Above m (affine_inv m (affine_of_siteswap m a v)))
  (r : Fin (suc. m))
  : Id Nat (a r) zero.
  ≔
  let g ≔ affine_of_siteswap m a v in
  let p : Int ≔ pos. (fin_val (suc. m) r) in
  let e
    : Id Int
        (pos.
           (nat_add (fin_val (suc. m) r)
              (a (zmod_of_nat m (fin_val (suc. m) r)))))
        (pos. (nat_add (fin_val (suc. m) r) zero.))
    ≔ cat Int
        (pos.
           (nat_add (fin_val (suc. m) r)
              (a (zmod_of_nat m (fin_val (suc. m) r))))) (g .map p)
        (pos. (nat_add (fin_val (suc. m) r) zero.))
        (inv Int (g .map p)
           (pos.
              (nat_add (fin_val (suc. m) r)
                 (a (zmod_of_nat m (fin_val (suc. m) r)))))
           (affine_of_siteswap_map m a v p))
        (id_from_above_inv m g (above_of_siteswap m a v) h' p) in
  cat Nat (a r) (a (zmod_of_nat m (fin_val (suc. m) r))) zero.
    (inv Nat (a (zmod_of_nat m (fin_val (suc. m) r))) (a r)
       (ap a (zmod_section m r)))
    (nat_add_cancel_left (fin_val (suc. m) r)
       (a (zmod_of_nat m (fin_val (suc. m) r))) zero. (ap plus_part e))

{` The drop decomposition. The gap from r to x is the value of x − r; it
is x − r when r ≤ x, and x + m + 1 − r when x < r, a drop. A
permutation σ and a vector q of natural numbers give the siteswap with
throws gap (σ r) r + (m + 1) q r, whose landing permutation is σ; every
valid siteswap arises once in this way, with q r the quotient of a r.
The number of balls is the number of drops of σ plus the sum of q. `}
def gap (m : Nat) (x r : Fin (suc. m)) : Nat
  ≔ fin_val (suc. m) (zmod_add m x (zmod_neg m r))

def gap_from_add (m : Nat) (x r : Fin (suc. m)) (c : Nat) (le : Le c m)
  (e : Id (Fin (suc. m)) (zmod_of_nat m (nat_add c (fin_val (suc. m) r))) x)
  : Id Nat (gap m x r) c
  ≔
  let z ≔ zmod_of_nat m c in
  let ez : Id (Fin (suc. m)) (zmod_add m z r) x ≔ calc
    zmod_add m z r
    = zmod_add m z (zmod_of_nat m (fin_val (suc. m) r))
        by ← ap (zmod_add m z) (zmod_section m r)
    = zmod_of_nat m (nat_add c (fin_val (suc. m) r))
        by ← zmod_of_nat_add m c (fin_val (suc. m) r)
    = x
        by e ∎ in
  calc
    gap m x r
    = fin_val (suc. m) (zmod_add m (zmod_add m z r) (zmod_neg m r))
        by ← ap (y ↦ fin_val (suc. m) (zmod_add m y (zmod_neg m r))) ez
    = fin_val (suc. m) z
        by ap (fin_val (suc. m)) (zmod_add_sub_cancel m z r)
    = c
        by zmod_of_nat_val m c le ∎

def gap_add (m : Nat) (x r : Fin (suc. m))
  : Id Nat (nat_add (gap m x r) (fin_val (suc. m) r))
      (nat_add (fin_val (suc. m) x)
         (nat_mul (suc. m)
            (nat_lt_ind (fin_val (suc. m) x) (fin_val (suc. m) r))))
  ≔
  let vx ≔ fin_val (suc. m) x in
  let vr ≔ fin_val (suc. m) r in
  match le_dec vr vx [
  | inl. le ↦
      let c ≔ nat_sub vx vr in
      let ec : Id Nat (nat_add c vr) vx ≔ sub_add_from_le vx vr le in
      let le_c : Le c m
        ≔ le_trans c vx m
            (le_from_id_upper c (nat_add c vr) vx ec
               (le_add_right c c vr (le_refl c))) (fin_val_le m x) in
      calc
        nat_add (gap m x r) vr
        = nat_add c vr
            by ap (y ↦ nat_add y vr)
                 (gap_from_add m x r c le_c
                    (cat (Fin (suc. m)) (zmod_of_nat m (nat_add c vr))
                       (zmod_of_nat m vx) x (ap (zmod_of_nat m) ec)
                       (zmod_section m x)))
        = vx
            by ec
        = nat_add vx (nat_mul (suc. m) (nat_lt_ind vx vr))
            by ← ap (y ↦ nat_add vx (nat_mul (suc. m) y))
                   (nat_lt_ind_from_le vx vr le) ∎
  | inr. nle ↦
      let lt : Le (suc. vx) vr ≔ lt_from_not_le vr vx nle in
      let A ≔ nat_add vx (suc. m) in
      let le_A : Le vr A
        ≔ le_trans vr m A (fin_val_le m r)
            (le_trans m (suc. m) A (le_suc m) (le_add_left vx (suc. m))) in
      let c ≔ nat_sub A vr in
      let ec : Id Nat (nat_add c vr) A ≔ sub_add_from_le A vr le_A in
      let le_c : Le c m
        ≔ le_from_add_le_add_right vx c m
            (le_from_id_upper (nat_add c vx) (nat_add vx m) (nat_add m vx)
               (nat_add_comm vx m)
               (le_from_id_upper (nat_add c (suc. vx)) (nat_add c vr) A ec
                  (add_le_add_left (suc. vx) vr c lt))) in
      calc
        nat_add (gap m x r) vr
        = nat_add c vr
            by ap (y ↦ nat_add y vr)
                 (gap_from_add m x r c le_c
                    (cat (Fin (suc. m)) (zmod_of_nat m (nat_add c vr))
                       (zmod_of_nat m A) x (ap (zmod_of_nat m) ec)
                       (cat (Fin (suc. m)) (zmod_of_nat m A)
                          (zmod_of_nat m vx) x (zmod_of_nat_period m vx)
                          (zmod_section m x))))
        = A
            by ec
        = nat_add vx (nat_mul (suc. m) 1)
            by ← ap (nat_add vx) (nat_add_zero_left (suc. m))
        = nat_add vx (nat_mul (suc. m) (nat_lt_ind vx vr))
            by ← ap (y ↦ nat_add vx (nat_mul (suc. m) y))
                   (nat_lt_ind_from_lt vx vr lt) ∎]

def drop (m : Nat) (s : Fin (suc. m) → Fin (suc. m)) (r : Fin (suc. m))
  : Nat
  ≔ nat_lt_ind (fin_val (suc. m) (s r)) (fin_val (suc. m) r)

def drops (m : Nat) (s : Perm (suc. m)) : Nat
  ≔ fin_sum (suc. m) (drop m (s .fst))

def sum_gaps (m : Nat) (s : Perm (suc. m))
  : Id Nat (fin_sum (suc. m) (r ↦ gap m (s .fst r) r))
      (nat_mul (suc. m) (drops m s))
  ≔
  let w ≔ fin_val (suc. m) in
  let G : Fin (suc. m) → Nat ≔ r ↦ gap m (s .fst r) r in
  nat_add_cancel_right (fin_sum (suc. m) w) (fin_sum (suc. m) G)
    (nat_mul (suc. m) (drops m s))
    (calc
       nat_add (fin_sum (suc. m) G) (fin_sum (suc. m) w)
       = fin_sum (suc. m) (r ↦ nat_add (G r) (w r))
           by ← fin_sum_add (suc. m) G w
       = fin_sum (suc. m)
           (r ↦
            nat_add (w (s .fst r)) (nat_mul (suc. m) (drop m (s .fst) r)))
           by fin_sum_ext (suc. m) (r ↦ nat_add (G r) (w r))
                (r ↦
                 nat_add (w (s .fst r))
                   (nat_mul (suc. m) (drop m (s .fst) r)))
                (r ↦ gap_add m (s .fst r) r)
       = nat_add (fin_sum (suc. m) (r ↦ w (s .fst r)))
           (fin_sum (suc. m) (r ↦ nat_mul (suc. m) (drop m (s .fst) r)))
           by fin_sum_add (suc. m) (r ↦ w (s .fst r))
                (r ↦ nat_mul (suc. m) (drop m (s .fst) r))
       = nat_add (fin_sum (suc. m) w) (nat_mul (suc. m) (drops m s))
           by refl nat_add (fin_sum_perm (suc. m) s w)
                (fin_sum_mul_left (suc. m) (suc. m) (drop m (s .fst)))
       = nat_add (nat_mul (suc. m) (drops m s)) (fin_sum (suc. m) w)
           by nat_add_comm (fin_sum (suc. m) w)
                (nat_mul (suc. m) (drops m s)) ∎)

def siteswap_of_drops (m : Nat) (s : Perm (suc. m))
  (q : Fin (suc. m) → Nat)
  : Siteswap m
  ≔ r ↦ nat_add (gap m (s .fst r) r) (nat_mul (suc. m) (q r))

def landing_residue_of_drops (m : Nat) (s : Perm (suc. m))
  (q : Fin (suc. m) → Nat) (r : Fin (suc. m))
  : Id (Fin (suc. m)) (landing_residue m (siteswap_of_drops m s q) r)
      (s .fst r)
  ≔
  let y ≔ zmod_add m (s .fst r) (zmod_neg m r) in
  calc
    landing_residue m (siteswap_of_drops m s q) r
    = zmod_add m (zmod_of_nat m (fin_val (suc. m) r))
        (zmod_of_nat m
           (nat_add (fin_val (suc. m) y) (nat_mul (suc. m) (q r))))
        by zmod_of_nat_add m (fin_val (suc. m) r)
             (nat_add (fin_val (suc. m) y) (nat_mul (suc. m) (q r)))
    = zmod_add m r y
        by refl (zmod_add m) (zmod_section m r)
             (zmod_of_nat_euclid m y (q r))
    = s .fst r
        by zmod_add_sub m r (s .fst r) ∎

def valid_of_drops (m : Nat) (s : Perm (suc. m)) (q : Fin (suc. m) → Nat)
  : Valid m (siteswap_of_drops m s q)
  ≔ valid_from_injective m (siteswap_of_drops m s q)
      (r r' e ↦
       s
       .snd
       .fst r r'
         (cat (Fin (suc. m)) (s .fst r)
            (landing_residue m (siteswap_of_drops m s q) r) (s .fst r')
            (inv (Fin (suc. m))
               (landing_residue m (siteswap_of_drops m s q) r) (s .fst r)
               (landing_residue_of_drops m s q r))
            (cat (Fin (suc. m))
               (landing_residue m (siteswap_of_drops m s q) r)
               (landing_residue m (siteswap_of_drops m s q) r') (s .fst r')
               e (landing_residue_of_drops m s q r'))))

def Drops (m : Nat) : Type ≔ Prod (Perm (suc. m)) (Fin (suc. m) → Nat)

def drops_of_valid (m : Nat) (x : ValidSiteswap m) : Drops m ≔ (
  landing_perm m (x .fst) (x .snd),
  r ↦ nat_div m (x .fst r))

def valid_of_drops_pair (m : Nat) (w : Drops m) : ValidSiteswap m ≔ (
  siteswap_of_drops m (w .fst) (w .snd),
  valid_of_drops m (w .fst) (w .snd))

def gap_landing (m : Nat) (a : Siteswap m) (r : Fin (suc. m))
  : Id Nat (gap m (landing_residue m a r) r)
      (fin_val (suc. m) (zmod_of_nat m (a r)))
  ≔ gap_from_add m (landing_residue m a r) r
      (fin_val (suc. m) (zmod_of_nat m (a r)))
      (fin_val_le m (zmod_of_nat m (a r)))
      (calc
         zmod_of_nat m
           (nat_add (fin_val (suc. m) (zmod_of_nat m (a r)))
              (fin_val (suc. m) r))
         = zmod_add m
             (zmod_of_nat m (fin_val (suc. m) (zmod_of_nat m (a r))))
             (zmod_of_nat m (fin_val (suc. m) r))
             by zmod_of_nat_add m (fin_val (suc. m) (zmod_of_nat m (a r)))
                  (fin_val (suc. m) r)
         = zmod_add m (zmod_of_nat m (a r)) r
             by refl (zmod_add m) (zmod_section m (zmod_of_nat m (a r)))
                  (zmod_section m r)
         = zmod_add m r (zmod_of_nat m (a r))
             by zmod_add_comm m (zmod_of_nat m (a r)) r
         = zmod_add m (zmod_of_nat m (fin_val (suc. m) r))
             (zmod_of_nat m (a r))
             by ← ap (u ↦ zmod_add m u (zmod_of_nat m (a r)))
                    (zmod_section m r)
         = landing_residue m a r
             by ← zmod_of_nat_add m (fin_val (suc. m) r) (a r) ∎)

def valid_of_drops_of_valid (m : Nat) (x : ValidSiteswap m)
  : Id (ValidSiteswap m) (valid_of_drops_pair m (drops_of_valid m x)) x
  ≔ pair_id_from_fst (Siteswap m) (Valid m) (valid_is_prop m)
      (valid_of_drops_pair m (drops_of_valid m x)) x
      (funext (Fin (suc. m)) Nat
         (siteswap_of_drops m (landing_perm m (x .fst) (x .snd))
            (r ↦ nat_div m (x .fst r))) (x .fst)
         (r ↦
          cat Nat
            (nat_add (gap m (landing_residue m (x .fst) r) r)
               (nat_mul (suc. m) (nat_div m (x .fst r))))
            (nat_add (fin_val (suc. m) (zmod_of_nat m (x .fst r)))
               (nat_mul (suc. m) (nat_div m (x .fst r)))) (x .fst r)
            (ap (u ↦ nat_add u (nat_mul (suc. m) (nat_div m (x .fst r))))
               (gap_landing m (x .fst) r)) (nat_div_mod m (x .fst r))))

def drops_of_valid_of_drops (m : Nat) (w : Drops m)
  : Id (Drops m) (drops_of_valid m (valid_of_drops_pair m w)) w
  ≔ (
  perm_ext (suc. m)
    (landing_perm m (siteswap_of_drops m (w .fst) (w .snd))
       (valid_of_drops m (w .fst) (w .snd))) (w .fst)
    (landing_residue_of_drops m (w .fst) (w .snd)),
  funext (Fin (suc. m)) Nat
    (r ↦ nat_div m (siteswap_of_drops m (w .fst) (w .snd) r)) (w .snd)
    (r ↦
     nat_div_euclid m (zmod_add m (w .fst .fst r) (zmod_neg m r))
       (w .snd r)))

def drops_equiv (m : Nat) (w : Drops m)
  : Contr (Fibre (ValidSiteswap m) (Drops m) (drops_of_valid m) w)
  ≔ contr_fibre_from_inverse (ValidSiteswap m) (Drops m)
      (prod_is_set (Perm (suc. m)) (Fin (suc. m) → Nat)
         (perm_is_set (suc. m)) (fun_is_set (Fin (suc. m)) Nat nat_is_set))
      (drops_of_valid m) (valid_of_drops_pair m)
      (valid_of_drops_of_valid m) (drops_of_valid_of_drops m) w

def balls_of_drops (m : Nat) (s : Perm (suc. m)) (q : Fin (suc. m) → Nat)
  : Id Nat (balls m (siteswap_of_drops m s q) zero.)
      (nat_add (drops m s) (fin_sum (suc. m) q))
  ≔ nat_mul_cancel_left m (balls m (siteswap_of_drops m s q) zero.)
      (nat_add (drops m s) (fin_sum (suc. m) q))
      (calc
         nat_mul (suc. m) (balls m (siteswap_of_drops m s q) zero.)
         = fin_sum (suc. m) (siteswap_of_drops m s q)
             by average_from_valid m (siteswap_of_drops m s q)
                  (valid_of_drops m s q) zero.
         = nat_add (fin_sum (suc. m) (r ↦ gap m (s .fst r) r))
             (fin_sum (suc. m) (r ↦ nat_mul (suc. m) (q r)))
             by fin_sum_add (suc. m) (r ↦ gap m (s .fst r) r)
                  (r ↦ nat_mul (suc. m) (q r))
         = nat_add (nat_mul (suc. m) (drops m s))
             (nat_mul (suc. m) (fin_sum (suc. m) q))
             by refl nat_add (sum_gaps m s)
                  (fin_sum_mul_left (suc. m) (suc. m) q)
         = nat_mul (suc. m) (nat_add (drops m s) (fin_sum (suc. m) q))
             by ← nat_mul_add_left (suc. m) (drops m s)
                    (fin_sum (suc. m) q) ∎)

def balls_from_drops (m : Nat) (a : Siteswap m) (v : Valid m a)
  : Id Nat (balls m a zero.)
      (nat_add (drops m (landing_perm m a v))
         (fin_sum (suc. m) (r ↦ nat_div m (a r))))
  ≔ cat Nat (balls m a zero.)
      (balls m
         (siteswap_of_drops m (landing_perm m a v) (r ↦ nat_div m (a r)))
         zero.)
      (nat_add (drops m (landing_perm m a v))
         (fin_sum (suc. m) (r ↦ nat_div m (a r))))
      (ap (b ↦ balls m b zero.)
         (inv (Siteswap m)
            (siteswap_of_drops m (landing_perm m a v) (r ↦ nat_div m (a r)))
            a (valid_of_drops_of_valid m (a, v) .fst)))
      (balls_of_drops m (landing_perm m a v) (r ↦ nat_div m (a r)))

{` Examples. The affine permutation of 531 sends 0, 1 and 2 to 5, 4 and
3, so its window has residues 2, 1 and 0 and quotients 1, 1 and 1, and
it sends −1 to 0. Its average displacement is its number of balls. `}
def window_531
  : Prod
      (Id Int (affine_of_siteswap 2 (ss3 5 3 1) valid_531 .map (pos. 0))
         (pos. 5))
      (Prod
         (Id (Fin 3)
            (window_residue 2
               (affine_of_siteswap 2 (ss3 5 3 1) valid_531 .map) none.)
            (some. (some. none.)))
         (Prod
            (Id Int
               (window_quotient 2
                  (affine_of_siteswap 2 (ss3 5 3 1) valid_531 .map) none.)
               (pos. 1))
            (Id Int
               (affine_of_siteswap 2 (ss3 5 3 1) valid_531 .map (negsuc. 0))
               (pos. 0))))
  ≔ (refl _, (refl _, (refl _, refl _)))

def av_531
  : Id Int (av 2 (affine_of_siteswap 2 (ss3 5 3 1) valid_531)) (pos. 3)
  ≔ balls_av 2 (ss3 5 3 1) valid_531

{` Composites: 51 after 51 is 66, 531 after 531 is 666 and 441 after
441 is 855, each with six balls. Composition depends on the order: 531
after 441 is 756, and 441 after 531 is 675. `}
def comp_examples
  : Prod
      (Id (List Nat)
         (tabulate 2 (throw 1 (siteswap_comp 1 (ss2 5 1) (ss2 5 1))))
         (cons. 6 (cons. 6 nil.)))
      (Prod
         (Id (List Nat)
            (tabulate 3 (throw 2 (siteswap_comp 2 (ss3 5 3 1) (ss3 5 3 1))))
            (cons. 6 (cons. 6 (cons. 6 nil.))))
         (Prod
            (Id (List Nat)
               (tabulate 3
                  (throw 2 (siteswap_comp 2 (ss3 4 4 1) (ss3 4 4 1))))
               (cons. 8 (cons. 5 (cons. 5 nil.))))
            (Prod
               (Id (List Nat)
                  (tabulate 3
                     (throw 2 (siteswap_comp 2 (ss3 5 3 1) (ss3 4 4 1))))
                  (cons. 7 (cons. 5 (cons. 6 nil.))))
               (Id (List Nat)
                  (tabulate 3
                     (throw 2 (siteswap_comp 2 (ss3 4 4 1) (ss3 5 3 1))))
                  (cons. 6 (cons. 7 (cons. 5 nil.)))))))
  ≔ (refl _, (refl _, (refl _, (refl _, refl _))))

def balls_855
  : Id Nat (balls 2 (siteswap_comp 2 (ss3 4 4 1) (ss3 4 4 1)) zero.) 6
  ≔ balls_comp 2 (ss3 4 4 1) (ss3 4 4 1) valid_441 valid_441

{` The period-1 siteswap 1 sends each beat to the next. Its inverse
sends 0 to −1, so it is not above the identity. `}
def valid_1 : Valid 0 (ss1 1)
  ≔ decide_sound (Valid 0 (ss1 1)) (Not (Valid 0 (ss1 1)))
      (valid_dec 0 (ss1 1)) ()

def inv_1
  : Id Int
      (affine_inv 0 (affine_of_siteswap 0 (ss1 1) valid_1) .map (pos. 0))
      (negsuc. 0)
  ≔
  let g ≔ affine_of_siteswap 0 (ss1 1) valid_1 in
  let ginv ≔ bij_inv Int Int (g .map) (g .bijective) in
  cat Int (ginv (pos. 0)) (ginv (g .map (negsuc. 0))) (negsuc. 0)
    (ap ginv
       (inv Int (g .map (negsuc. 0)) (pos. 0)
          (affine_of_siteswap_map 0 (ss1 1) valid_1 (negsuc. 0))))
    (bij_inv_left Int Int (g .map) (g .bijective) (negsuc. 0))

def no_above_inv_1
  : Not (Above 0 (affine_inv 0 (affine_of_siteswap 0 (ss1 1) valid_1)))
  ≔ h ↦
    no_suc_eq_zero zero. (zero_from_above_inv 0 (ss1 1) valid_1 h none.)

{` Drops: the landing permutations of 531 and 441 each have one drop, at
residue 2, and the quotients of their throws are 1, 1 and 0, so each
has 1 + 2 = 3 balls. The landing permutation of 51 swaps the two
residues; with q = (0, 0), (1, 0) and (2, 0) it gives 11, 31 and 51. `}
def drops_examples
  : Prod (Id Nat (drops 2 (landing_perm 2 (ss3 5 3 1) valid_531)) 1)
      (Prod (Id Nat (drops 2 (landing_perm 2 (ss3 4 4 1) valid_441)) 1)
         (Prod
            (Id (List Nat)
               (tabulate 3 (t ↦ nat_div 2 (throw 2 (ss3 5 3 1) t)))
               (cons. 1 (cons. 1 (cons. 0 nil.))))
            (Id (List Nat)
               (tabulate 3 (t ↦ nat_div 2 (throw 2 (ss3 4 4 1) t)))
               (cons. 1 (cons. 1 (cons. 0 nil.))))))
  ≔ (refl _, (refl _, (refl _, refl _)))

def siteswaps_of_drops_51
  : Prod
      (Id (List Nat)
         (tabulate 2
            (throw 1
               (siteswap_of_drops 1 (landing_perm 1 (ss2 5 1) valid_51)
                  (ss2 0 0)))) (cons. 1 (cons. 1 nil.)))
      (Prod
         (Id (List Nat)
            (tabulate 2
               (throw 1
                  (siteswap_of_drops 1 (landing_perm 1 (ss2 5 1) valid_51)
                     (ss2 1 0)))) (cons. 3 (cons. 1 nil.)))
         (Id (List Nat)
            (tabulate 2
               (throw 1
                  (siteswap_of_drops 1 (landing_perm 1 (ss2 5 1) valid_51)
                     (ss2 2 0)))) (cons. 5 (cons. 1 nil.))))
  ≔ (refl _, (refl _, refl _))
