{` Necklace splitting: the controls for M and σ.

The symmetry of M and σ, proved in two more ways, so as to measure what
equivariance.ny saves. Each version proves, at Bool, that M is
invariant under the swap of partial allocations and that σ is
equivariant.

Version 1: definitions on Bool, with direct proofs. M and σ are written
again for Bool alone (bool_mismatches, bool_max_cuts, bool_first_sign),
and their symmetry is proved by induction on the beads
(bool_max_cuts_invariant, bool_first_sign_equivariant). On every
partial allocation of four beads, they compute the same values as the
definitions of max_cuts.ny (versions_agree).

Version 2: the definitions of max_cuts.ny, for abstract recipients, with
explicit proofs of equivariance. A symmetry of a recipient structure is
a map that commutes with the swap and keeps the equality test
(Symmetry). M is invariant under every symmetry, and σ is equivariant
(max_cuts_map, first_sign_map), by induction on the beads. Negation is
a symmetry of Bool (bnot_symmetry), which gives the statements of
equivariance.ny (max_cuts_invariant_explicit,
first_sign_equivariant_explicit). The second algorithm for M, from
pairs.ny, is invariant through its agreement with M
(max_cuts_pairs_invariant_explicit).

The README compares the costs of the three versions. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "allocations"
import "max_cuts"
import "pairs"

{` Version 1: definitions on Bool, with direct proofs of their symmetry. `}
def bool_differs (e : Option Bool) (t : Bool) : Bool ≔ match e [
| none. ↦ false.
| some. u ↦ bnot (beq u t)]

def bool_mismatches (n : Nat) (e : Option Bool) (x : Fin n → Option Bool)
  : Nat
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ bool_mismatches_step n e (x none.) (i ↦ x (some. i))]

and bool_mismatches_step (n : Nat) (e o : Option Bool)
  (xs : Fin n → Option Bool)
  : Nat
  ≔ match o [
| none. ↦ bool_mismatches n (option_map Bool Bool bnot e) xs
| some. t ↦
    tally (bool_differs e t) (bool_mismatches n (some. (bnot t)) xs)]

def bool_max_cuts (N : Nat) (x : PartialAllocation N Bool) : Nat
  ≔ nat_sub (nat_pred N) (bool_mismatches N none. x)

def bool_first_sign (N : Nat) (x : PartialAllocation N Bool) : Option Bool
  ≔ match N [
| zero. ↦ none.
| suc. n ↦ bool_first_sign_step n (x none.) (i ↦ x (some. i))]

and bool_first_sign_step (n : Nat) (o : Option Bool)
  (xs : Fin n → Option Bool)
  : Option Bool
  ≔ match o [
| none. ↦ option_map Bool Bool bnot (bool_first_sign n xs)
| some. t ↦ some. t]

def bool_negate (n : Nat) (x : Fin n → Option Bool) : Fin n → Option Bool
  ≔ i ↦ option_map Bool Bool bnot (x i)

def bool_differs_negate (e : Option Bool) (t : Bool)
  : Id Bool (bool_differs (option_map Bool Bool bnot e) (bnot t))
      (bool_differs e t)
  ≔ match e [
| none. ↦ refl (false. : Bool)
| some. u ↦ match u, t [
  | true., true. ↦ refl (false. : Bool)
  | true., false. ↦ refl (true. : Bool)
  | false., true. ↦ refl (true. : Bool)
  | false., false. ↦ refl (false. : Bool)]]

def bool_mismatches_negate (n : Nat) (e : Option Bool)
  (x : Fin n → Option Bool)
  : Id Nat
      (bool_mismatches n (option_map Bool Bool bnot e) (bool_negate n x))
      (bool_mismatches n e x)
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ bool_mismatches_negate_step n e (x none.) (i ↦ x (some. i))]

and bool_mismatches_negate_step (n : Nat) (e o : Option Bool)
  (xs : Fin n → Option Bool)
  : Id Nat
      (bool_mismatches_step n (option_map Bool Bool bnot e)
         (option_map Bool Bool bnot o) (bool_negate n xs))
      (bool_mismatches_step n e o xs)
  ≔ match o [
| none. ↦ bool_mismatches_negate n (option_map Bool Bool bnot e) xs
| some. t ↦
    refl tally (bool_differs_negate e t)
      (bool_mismatches_negate n (some. (bnot t)) xs)]

def bool_max_cuts_invariant (N : Nat) (x : PartialAllocation N Bool)
  : Id Nat (bool_max_cuts N x) (bool_max_cuts N (bool_negate N x))
  ≔ ap (nat_sub (nat_pred N))
      (inv Nat (bool_mismatches N none. (bool_negate N x))
         (bool_mismatches N none. x) (bool_mismatches_negate N none. x))

def bool_first_sign_equivariant (N : Nat) (x : PartialAllocation N Bool)
  : Id (Option Bool) (option_map Bool Bool bnot (bool_first_sign N x))
      (bool_first_sign N (bool_negate N x))
  ≔ match N [
| zero. ↦ refl (none. : Option Bool)
| suc. n ↦ bool_first_sign_equivariant_step n (x none.) (i ↦ x (some. i))]

and bool_first_sign_equivariant_step (n : Nat) (o : Option Bool)
  (xs : Fin n → Option Bool)
  : Id (Option Bool)
      (option_map Bool Bool bnot (bool_first_sign_step n o xs))
      (bool_first_sign_step n (option_map Bool Bool bnot o)
         (bool_negate n xs))
  ≔ match o [
| none. ↦ ap (option_map Bool Bool bnot) (bool_first_sign_equivariant n xs)
| some. t ↦ refl (some. (bnot t) : Option Bool)]

{` Version 2: the definitions of max_cuts.ny, for abstract recipients,
with explicit proofs of equivariance. A symmetry of a recipient structure
is a map that commutes with the swap and keeps the equality test. `}
def Symmetry (T : Type) (R : Recipients T) : Type ≔ sig (
  map : T → T,
  swap_map : (t : T) → Id T (map (R .swap t)) (R .swap (map t)),
  same_map : (a b : T) → Id Bool (R .same (map a) (map b)) (R .same a b) )

def option_map_swap (T : Type) (R : Recipients T) (f : Symmetry T R)
  (e : Option T)
  : Id (Option T) (option_map T T (f .map) (option_map T T (R .swap) e))
      (option_map T T (R .swap) (option_map T T (f .map) e))
  ≔ match e [
| none. ↦ refl (none. : Option T)
| some. t ↦
    (some. (f .swap_map t)
     : Id (Option T) (some. (f .map (R .swap t)))
         (some. (R .swap (f .map t))))]

def differs_map (T : Type) (R : Recipients T) (f : Symmetry T R)
  (e : Option T) (t : T)
  : Id Bool (differs T R (option_map T T (f .map) e) (f .map t))
      (differs T R e t)
  ≔ match e [
| none. ↦ refl (false. : Bool)
| some. u ↦ ap bnot (f .same_map u t)]

def scan_at (T : Type) (R : Recipients T) (n : Nat) (xs : Fin n → Option T)
  (e : Option T)
  : Nat
  ≔ mismatches T R n e xs

def mismatches_map (T : Type) (R : Recipients T) (f : Symmetry T R)
  (n : Nat) (e : Option T) (x : Fin n → Option T)
  : Id Nat
      (mismatches T R n (option_map T T (f .map) e)
         (i ↦ option_map T T (f .map) (x i))) (mismatches T R n e x)
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ mismatches_map_step T R f n e (x none.) (i ↦ x (some. i))]

and mismatches_map_step (T : Type) (R : Recipients T) (f : Symmetry T R)
  (n : Nat) (e o : Option T) (xs : Fin n → Option T)
  : Id Nat
      (mismatches_step T R n (option_map T T (f .map) e)
         (option_map T T (f .map) o) (i ↦ option_map T T (f .map) (xs i)))
      (mismatches_step T R n e o xs)
  ≔ match o [
| none. ↦
    cat Nat
      (scan_at T R n (i ↦ option_map T T (f .map) (xs i))
         (option_map T T (R .swap) (option_map T T (f .map) e)))
      (scan_at T R n (i ↦ option_map T T (f .map) (xs i))
         (option_map T T (f .map) (option_map T T (R .swap) e)))
      (mismatches T R n (option_map T T (R .swap) e) xs)
      (ap (scan_at T R n (i ↦ option_map T T (f .map) (xs i)))
         (inv (Option T)
            (option_map T T (f .map) (option_map T T (R .swap) e))
            (option_map T T (R .swap) (option_map T T (f .map) e))
            (option_map_swap T R f e)))
      (mismatches_map T R f n (option_map T T (R .swap) e) xs)
| some. t ↦
    refl tally (differs_map T R f e t)
      (cat Nat
         (scan_at T R n (i ↦ option_map T T (f .map) (xs i))
            (some. (R .swap (f .map t))))
         (scan_at T R n (i ↦ option_map T T (f .map) (xs i))
            (some. (f .map (R .swap t))))
         (mismatches T R n (some. (R .swap t)) xs)
         (ap (scan_at T R n (i ↦ option_map T T (f .map) (xs i)))
            (inv (Option T) (some. (f .map (R .swap t)))
               (some. (R .swap (f .map t)))
               (some. (f .swap_map t)
                : Id (Option T) (some. (f .map (R .swap t)))
                    (some. (R .swap (f .map t))))))
         (mismatches_map T R f n (some. (R .swap t)) xs))]

def max_cuts_map (T : Type) (R : Recipients T) (f : Symmetry T R) (N : Nat)
  (x : PartialAllocation N T)
  : Id Nat (max_cuts T R N (i ↦ option_map T T (f .map) (x i)))
      (max_cuts T R N x)
  ≔ ap (nat_sub (nat_pred N)) (mismatches_map T R f N none. x)

def first_sign_map (T : Type) (R : Recipients T) (f : Symmetry T R)
  (N : Nat) (x : PartialAllocation N T)
  : Id (Option T) (first_sign T R N (i ↦ option_map T T (f .map) (x i)))
      (option_map T T (f .map) (first_sign T R N x))
  ≔ match N [
| zero. ↦ refl (none. : Option T)
| suc. n ↦ first_sign_map_step T R f n (x none.) (i ↦ x (some. i))]

and first_sign_map_step (T : Type) (R : Recipients T) (f : Symmetry T R)
  (n : Nat) (o : Option T) (xs : Fin n → Option T)
  : Id (Option T)
      (first_sign_step T R n (option_map T T (f .map) o)
         (i ↦ option_map T T (f .map) (xs i)))
      (option_map T T (f .map) (first_sign_step T R n o xs))
  ≔ match o [
| none. ↦
    cat (Option T)
      (option_map T T (R .swap)
         (first_sign T R n (i ↦ option_map T T (f .map) (xs i))))
      (option_map T T (R .swap)
         (option_map T T (f .map) (first_sign T R n xs)))
      (option_map T T (f .map)
         (option_map T T (R .swap) (first_sign T R n xs)))
      (ap (option_map T T (R .swap)) (first_sign_map T R f n xs))
      (inv (Option T)
         (option_map T T (f .map)
            (option_map T T (R .swap) (first_sign T R n xs)))
         (option_map T T (R .swap)
            (option_map T T (f .map) (first_sign T R n xs)))
         (option_map_swap T R f (first_sign T R n xs)))
| some. t ↦ refl (some. (f .map t) : Option T)]

{` At Bool, negation is a symmetry. `}
def beq_bnot (a b : Bool) : Id Bool (beq (bnot a) (bnot b)) (beq a b)
  ≔ match a, b [
| true., true. ↦ refl (true. : Bool)
| true., false. ↦ refl (false. : Bool)
| false., true. ↦ refl (false. : Bool)
| false., false. ↦ refl (true. : Bool)]

def bnot_symmetry : Symmetry Bool bool_recipients ≔ (
  bnot,
  t ↦ refl (bnot (bnot t)),
  beq_bnot)

def max_cuts_invariant_explicit (N : Nat) (x : PartialAllocation N Bool)
  : Id Nat (max_cuts Bool bool_recipients N x)
      (max_cuts Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ inv Nat
      (max_cuts Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
      (max_cuts Bool bool_recipients N x)
      (max_cuts_map Bool bool_recipients bnot_symmetry N x)

def first_sign_equivariant_explicit (N : Nat)
  (x : PartialAllocation N Bool)
  : Id (Option Bool)
      (option_map Bool Bool bnot (first_sign Bool bool_recipients N x))
      (first_sign Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ inv (Option Bool)
      (first_sign Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
      (option_map Bool Bool bnot (first_sign Bool bool_recipients N x))
      (first_sign_map Bool bool_recipients bnot_symmetry N x)

{` The second algorithm for M, from pairs.ny, in version 2: its
invariance goes through its agreement with max_cuts. `}
def max_cuts_pairs_invariant_explicit (N : Nat)
  (x : PartialAllocation N Bool)
  : Id Nat (max_cuts_pairs Bool bool_recipients N x)
      (max_cuts_pairs Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
  ≔ cat Nat (max_cuts_pairs Bool bool_recipients N x)
      (max_cuts Bool bool_recipients N x)
      (max_cuts_pairs Bool bool_recipients N
         (swap_partial Bool bool_recipients N x))
      (max_cuts_pairs_agrees Bool bool_recipients N x)
      (cat Nat (max_cuts Bool bool_recipients N x)
         (max_cuts Bool bool_recipients N
            (swap_partial Bool bool_recipients N x))
         (max_cuts_pairs Bool bool_recipients N
            (swap_partial Bool bool_recipients N x))
         (max_cuts_invariant_explicit N x)
         (inv Nat
            (max_cuts_pairs Bool bool_recipients N
               (swap_partial Bool bool_recipients N x))
            (max_cuts Bool bool_recipients N
               (swap_partial Bool bool_recipients N x))
            (max_cuts_pairs_agrees Bool bool_recipients N
               (swap_partial Bool bool_recipients N x))))

{` Version 1 computes the same M and σ as max_cuts.ny, checked on every
partial allocation of four beads. `}
def option_test (o o' : Option Bool) : Bool ≔ match o [
| none. ↦ match o' [ none. ↦ true. | some. _ ↦ false. ]
| some. a ↦ match o' [ none. ↦ false. | some. b ↦ beq a b ]]

def versions_agree
  : Id Bool
      (for_all (Option Bool) options 4
         (x ↦
          band
            (nat_test (bool_max_cuts 4 x)
               (max_cuts Bool bool_recipients 4 x))
            (option_test (bool_first_sign 4 x)
               (first_sign Bool bool_recipients 4 x)))) true.
  ≔ refl _
