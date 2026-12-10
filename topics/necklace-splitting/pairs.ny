{` Necklace splitting: the closed form as a count over pairs.

Let the beads that a partial allocation x assigns be i_1 < … < i_r,
counted from 0, with recipients t_1, …, t_r, and let s be the swap. The
closed form of the maximum number of cuts is

M(x) = N − 1 − #{j : t_{j+1} ≠ s^(i_{j+1} − i_j)(t_j)}.

max_cuts.ny computes it in one scan from the left (mismatches). Here it
is computed as it is written: the assigned beads are listed with their
positions (assigned), and the count runs over pairs of consecutive ones,
comparing the swap iterated over the gap, s^(i_{j+1} − i_j)(t_j), with
t_{j+1} (pair_mismatches, max_cuts_pairs). Like the scan, it uses the
swap and the equality test alone.

The two forms agree for every recipient structure, with no law on the
swap or the equality test (max_cuts_pairs_agrees). After an assigned
bead i_0 with recipient t_0, the scan carries s^(i − i_0)(t_0) at each
later bead i. The induction keeps i_0 ≤ i, so that
(i + 1) − i_0 = (i − i_0) + 1 (pairs_after_agree), and restarts at each
assigned bead (pairs_after_first, pairs_agree).

It serves as a second algorithm for M: equivariance.ny gets its
symmetry with no new proof, and controls.ny gets it in version 2
through this agreement. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "allocations"
import "max_cuts"

{` The closed form as a count over pairs of consecutive assigned beads. `}
def iterate (A : Type) (f : A → A) (n : Nat) (a : A) : A ≔ match n [
| zero. ↦ a
| suc. n ↦ f (iterate A f n a)]

def assigned (T : Type) (n i : Nat) (x : Fin n → Option T)
  : List (Prod Nat T)
  ≔ match n [
| zero. ↦ nil.
| suc. n ↦ assigned_step T n i (x none.) (j ↦ x (some. j))]

and assigned_step (T : Type) (n i : Nat) (o : Option T)
  (xs : Fin n → Option T)
  : List (Prod Nat T)
  ≔ match o [
| none. ↦ assigned T n (suc. i) xs
| some. t ↦ cons. (i, t) (assigned T n (suc. i) xs)]

def pair_mismatches_after (T : Type) (R : Recipients T) (p : Prod Nat T)
  (l : List (Prod Nat T))
  : Nat
  ≔ match l [
| nil. ↦ zero.
| cons. q l ↦
    tally
      (bnot
         (R .same
            (iterate T (R .swap) (nat_sub (q .fst) (p .fst)) (p .snd))
            (q .snd))) (pair_mismatches_after T R q l)]

def pair_mismatches (T : Type) (R : Recipients T) (l : List (Prod Nat T))
  : Nat
  ≔ match l [ nil. ↦ zero. | cons. p l ↦ pair_mismatches_after T R p l ]

def max_cuts_pairs (T : Type) (R : Recipients T) (N : Nat)
  (x : PartialAllocation N T)
  : Nat
  ≔ nat_sub (nat_pred N) (pair_mismatches T R (assigned T N zero. x))

{` The two algorithms agree, for every recipient structure. `}
def scan_from (T : Type) (R : Recipients T) (n : Nat)
  (xs : Fin n → Option T) (t : T) (d : Nat)
  : Nat
  ≔ mismatches T R n (some. (iterate T (R .swap) d t)) xs

def sub_suc_self (i : Nat) : Id Nat (nat_sub (suc. i) i) 1
  ≔ cat Nat (nat_sub (suc. i) i) (suc. (nat_sub i i)) 1
      (sub_suc_from_le i i (le_refl i)) (suc. (nat_sub_self i))

def pairs_after_agree (T : Type) (R : Recipients T) (n i i0 : Nat) (t0 : T)
  (h : Le i0 i) (x : Fin n → Option T)
  : Id Nat (scan_from T R n x t0 (nat_sub i i0))
      (pair_mismatches_after T R (i0, t0) (assigned T n i x))
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦
    pairs_after_agree_step T R n i i0 t0 h (x none.) (j ↦ x (some. j))]

and pairs_after_agree_step (T : Type) (R : Recipients T) (n i i0 : Nat)
  (t0 : T) (h : Le i0 i) (o : Option T) (xs : Fin n → Option T)
  : Id Nat
      (mismatches_step T R n
         (some. (iterate T (R .swap) (nat_sub i i0) t0)) o xs)
      (pair_mismatches_after T R (i0, t0) (assigned_step T n i o xs))
  ≔ match o [
| none. ↦
    cat Nat (scan_from T R n xs t0 (suc. (nat_sub i i0)))
      (scan_from T R n xs t0 (nat_sub (suc. i) i0))
      (pair_mismatches_after T R (i0, t0) (assigned T n (suc. i) xs))
      (ap (scan_from T R n xs t0)
         (inv Nat (nat_sub (suc. i) i0) (suc. (nat_sub i i0))
            (sub_suc_from_le i i0 h)))
      (pairs_after_agree T R n (suc. i) i0 t0
         (le_trans i0 i (suc. i) h (le_suc i)) xs)
| some. t ↦
    ap (tally (bnot (R .same (iterate T (R .swap) (nat_sub i i0) t0) t)))
      (pairs_after_first T R n i t xs)]

and pairs_after_first (T : Type) (R : Recipients T) (n i : Nat) (t : T)
  (xs : Fin n → Option T)
  : Id Nat (mismatches T R n (some. (R .swap t)) xs)
      (pair_mismatches_after T R (i, t) (assigned T n (suc. i) xs))
  ≔ cat Nat (scan_from T R n xs t 1)
      (scan_from T R n xs t (nat_sub (suc. i) i))
      (pair_mismatches_after T R (i, t) (assigned T n (suc. i) xs))
      (ap (scan_from T R n xs t)
         (inv Nat (nat_sub (suc. i) i) 1 (sub_suc_self i)))
      (pairs_after_agree T R n (suc. i) i t (le_suc i) xs)

def pairs_agree (T : Type) (R : Recipients T) (n i : Nat)
  (x : Fin n → Option T)
  : Id Nat (mismatches T R n none. x)
      (pair_mismatches T R (assigned T n i x))
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ pairs_agree_step T R n i (x none.) (j ↦ x (some. j))]

and pairs_agree_step (T : Type) (R : Recipients T) (n i : Nat)
  (o : Option T) (xs : Fin n → Option T)
  : Id Nat (mismatches_step T R n none. o xs)
      (pair_mismatches T R (assigned_step T n i o xs))
  ≔ match o [
| none. ↦ pairs_agree T R n (suc. i) xs
| some. t ↦ pairs_after_first T R n i t xs]

def max_cuts_pairs_agrees (T : Type) (R : Recipients T) (N : Nat)
  (x : PartialAllocation N T)
  : Id Nat (max_cuts_pairs T R N x) (max_cuts T R N x)
  ≔ ap (nat_sub (nat_pred N))
      (inv Nat (mismatches T R N none. x)
         (pair_mismatches T R (assigned T N zero. x))
         (pairs_agree T R N zero. x))
