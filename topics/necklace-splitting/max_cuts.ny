{` Necklace splitting: partial allocations and the maximum number of cuts.

Partial allocations. A partial allocation gives some beads a recipient,
x : Fin N → Option T (PartialAllocation). y extends x when y gives every
bead that x assigns the same recipient (Extends), and an allocation z
completes x when it extends it (Completes). The swap acts on partial
allocations bead by bead (swap_partial).

The closed form. Let the beads that x assigns be i_1 < … < i_r, counted
from 0, with recipients t_1, …, t_r. The closed form of the maximum
number of cuts is

M(x) = N − 1 − #{j : t_{j+1} ≠ s^(i_{j+1} − i_j)(t_j)}     (max_cuts)

and the sign of the first bead is σ(x) = s^(i_1)(t_1) (first_sign),
none when x assigns no bead. Both are written for an arbitrary
recipient structure, with the swap and the equality test alone. The
count is computed in one pass from the left (mismatches): it carries
e = s^(i − i_j)(t_j) from the last assigned bead i_j, swapping it at
each bead, compares it with the next assigned recipient t_{j+1}, and
restarts from t_{j+1}. Likewise σ(x) swaps once for each unassigned bead
in front of i_1.

At Bool. A completion that cuts at every pair of adjacent beads from
i_j to i_{j+1} gives i_{j+1} the recipient s^(i_{j+1} − i_j)(t_j), so
each mismatch costs a cut. The bound is proved for every suffix that
follows a bead u, with the expectation e at its first bead
(suffix_bound): its mismatches and cuts add up to at most its length,
plus one when e is not the swap of u. Before the first assigned bead
nothing is expected, and the bound for a whole completion z gains the
gap between z(0) and σ(x) (prefix_bound): the mismatches, the cuts and
that gap add up to at most N − 1. So every completion has at most M(x)
cuts (cuts_le_max_cuts), and one with M(x) cuts starts with σ(x)
(first_bead_from_max_cuts). The completion that cuts wherever it can,
starting from σ(x), or from true when x assigns no bead, attains M(x)
(max_completion, max_cuts_attained).

A completion of y is one of x when y extends x, so M(y) ≤ M(x)
(max_cuts_le_from_extends). If moreover M(y) = M(x) and x assigns a
bead, then σ(y) = σ(x) (sign_from_max_cuts_eq): y assigns a bead too
(sign_is_some_from_extends), and a completion of y with M(y) cuts
starts with σ(y), and, as a completion of x with M(x) cuts, with σ(x).
The hypothesis that x assigns a bead is needed: on two beads, the
partial allocation that assigns nothing and the one that gives bead 0
to true both have M = 1, and their signs are none and true
(sign_stability_needs_a_bead).

Examples. M and σ compute on closed partial allocations
(max_cuts_examples). The largest number of cuts over the completions
is also found by brute force, trying both recipients at each unassigned
bead (best). For every partial allocation of four beads, M agrees with
it, and every completion with M(x) cuts gives bead 0 the recipient σ(x)
when x assigns a bead (best_examples).

Pálvölgyi's m(A, B) (Definition 2.1 of his paper) is, by the results
above, M with the sign of σ: with the beads counted from 1, A the beads
given to true and B those given to false, it is positive when σ is true.
His examples m({2}, ∅) = −(n − 1), for n ≥ 2, m({3}, {5, 6}) = n − 3,
for n ≥ 6, and m([n], ∅) = 0 hold for every such n
(palvolgyi_first_example, palvolgyi_second_example,
palvolgyi_third_example), and for n = 5 the completion that attains M
is his A′ = {2, 4}, B′ = {1, 3, 5} (palvolgyi_completion). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/bool"
import "../../lib/fin"
import "allocations"

{` Partial allocations, extension and completions. `}
def PartialAllocation (N : Nat) (T : Type) : Type ≔ Fin N → Option T

def Extends (T : Type) (N : Nat) (x y : PartialAllocation N T) : Type
  ≔ (i : Fin N) (t : T) → Id (Option T) (x i) (some. t)
    → Id (Option T) (y i) (some. t)

def Completes (T : Type) (N : Nat) (x : PartialAllocation N T)
  (z : Allocation N T)
  : Type
  ≔ Extends T N x (i ↦ some. (z i))

def extends_trans (T : Type) (N : Nat) (x y w : PartialAllocation N T)
  (h : Extends T N x y) (k : Extends T N y w)
  : Extends T N x w
  ≔ i t p ↦ k i t (h i t p)

def option_map (A B : Type) (f : A → B) (o : Option A) : Option B
  ≔ match o [ none. ↦ none. | some. a ↦ some. (f a) ]

def swap_partial (T : Type) (R : Recipients T) (N : Nat)
  (x : PartialAllocation N T)
  : PartialAllocation N T
  ≔ i ↦ option_map T T (R .swap) (x i)

{` The closed form: mismatches, the maximum number of cuts, and the sign
of the first bead. `}
def differs (T : Type) (R : Recipients T) (e : Option T) (t : T) : Bool
  ≔ match e [ none. ↦ false. | some. u ↦ bnot (R .same u t) ]

def mismatches (T : Type) (R : Recipients T) (n : Nat) (e : Option T)
  (x : Fin n → Option T)
  : Nat
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ mismatches_step T R n e (x none.) (i ↦ x (some. i))]

and mismatches_step (T : Type) (R : Recipients T) (n : Nat)
  (e o : Option T) (xs : Fin n → Option T)
  : Nat
  ≔ match o [
| none. ↦ mismatches T R n (option_map T T (R .swap) e) xs
| some. t ↦
    tally (differs T R e t) (mismatches T R n (some. (R .swap t)) xs)]

def max_cuts (T : Type) (R : Recipients T) (N : Nat)
  (x : PartialAllocation N T)
  : Nat
  ≔ nat_sub (nat_pred N) (mismatches T R N none. x)

def first_sign (T : Type) (R : Recipients T) (N : Nat)
  (x : PartialAllocation N T)
  : Option T
  ≔ match N [
| zero. ↦ none.
| suc. n ↦ first_sign_step T R n (x none.) (i ↦ x (some. i))]

and first_sign_step (T : Type) (R : Recipients T) (n : Nat) (o : Option T)
  (xs : Fin n → Option T)
  : Option T
  ≔ match o [
| none. ↦ option_map T T (R .swap) (first_sign T R n xs)
| some. t ↦ some. t]

{` Arithmetic of the bound. `}
def le_tally (X n : Nat) (b b' : Bool) (h : Le X (tally b n))
  : Le X (tally b' (suc. n))
  ≔ match b, b' [
| false., false. ↦ le_trans X n (suc. n) h (le_suc n)
| false., true. ↦
    le_trans X n (suc. (suc. n)) h
      (le_trans n (suc. n) (suc. (suc. n)) (le_suc n) (le_suc (suc. n)))
| true., false. ↦ h
| true., true. ↦ le_trans X (suc. n) (suc. (suc. n)) h (le_suc (suc. n))]

def le_suc_add_left (M C n : Nat) (h : Le (nat_add M C) n)
  : Le (nat_add (suc. M) C) (suc. n)
  ≔ tr Nat (y ↦ Le y (suc. n)) (suc. (nat_add M C)) (nat_add (suc. M) C)
      (inv Nat (nat_add (suc. M) C) (suc. (nat_add M C))
         (nat_add_suc_left M C)) h

def le_sub_from_add_le (M C n : Nat) (h : Le (nat_add M C) n)
  : Le C (nat_sub n M)
  ≔ match M [
| zero. ↦ tr Nat (y ↦ Le y n) (nat_add zero. C) C (nat_add_zero_left C) h
| suc. M ↦ match n [
  | zero. ↦
    match
      tr Nat (y ↦ Le y zero.) (nat_add (suc. M) C) (suc. (nat_add M C))
        (nat_add_suc_left M C) h [ ]
  | suc. n ↦
      le_sub_from_add_le M C n
        (tr Nat (y ↦ Le y (suc. n)) (nat_add (suc. M) C)
           (suc. (nat_add M C)) (nat_add_suc_left M C) h)]]

{` The bound on a suffix that follows a bead u, with expectation e. `}
def suffix_none_case (n M C : Nat) (w u e : Bool)
  (ih : Le (nat_add M C) (tally (bnot (beq (bnot u) (bnot e))) n))
  : Le (nat_add M (tally (bnot (beq w u)) C))
      (tally (bnot (beq (bnot w) e)) (suc. n))
  ≔ match w, u, e [
| true., true., true. ↦ le_tally (nat_add M C) n false. true. ih
| true., true., false. ↦ le_tally (nat_add M C) n true. false. ih
| false., false., true. ↦ le_tally (nat_add M C) n true. false. ih
| false., false., false. ↦ le_tally (nat_add M C) n false. true. ih
| true., false., true. ↦ ih
| true., false., false. ↦ ih
| false., true., true. ↦ ih
| false., true., false. ↦ ih]

def suffix_some_case (n M C : Nat) (w u e t : Bool) (hu : Id Bool u t)
  (ih : Le (nat_add M C) (tally (bnot (beq (bnot u) (bnot t))) n))
  : Le (nat_add (tally (bnot (beq e t)) M) (tally (bnot (beq w u)) C))
      (tally (bnot (beq (bnot w) e)) (suc. n))
  ≔ match u, t [
| true., false. ↦ match no_true_eq_false hu [ ]
| false., true. ↦ match no_false_eq_true hu [ ]
| true., true. ↦ match w, e [
  | true., true. ↦ le_tally (nat_add M C) n false. true. ih
  | true., false. ↦ le_suc_add_left M C n ih
  | false., true. ↦ ih
  | false., false. ↦ le_suc_add_left M C n ih]
| false., false. ↦ match w, e [
  | false., false. ↦ le_tally (nat_add M C) n false. true. ih
  | false., true. ↦ le_suc_add_left M C n ih
  | true., false. ↦ ih
  | true., true. ↦ le_suc_add_left M C n ih]]

def suffix_bound (n : Nat) (e w : Bool) (x : Fin n → Option Bool)
  (z : Fin n → Bool) (h : Completes Bool n x z)
  : Le
      (nat_add (mismatches Bool bool_recipients n (some. e) x)
         (cuts_after Bool bool_recipients n w z))
      (tally (bnot (beq (bnot w) e)) n)
  ≔ match n [
| zero. ↦ ()
| suc. n ↦
    suffix_bound_step n e w (x none.) (i ↦ x (some. i)) (z none.)
      (i ↦ z (some. i)) (h none.) (i t p ↦ h (some. i) t p)]

and suffix_bound_step (n : Nat) (e w : Bool) (o : Option Bool)
  (xs : Fin n → Option Bool) (u : Bool) (zs : Fin n → Bool)
  (ho : (t : Bool) → Id (Option Bool) o (some. t)
        → Id (Option Bool) (some. u) (some. t))
  (hs : Completes Bool n xs zs)
  : Le
      (nat_add (mismatches_step Bool bool_recipients n (some. e) o xs)
         (tally (bnot (beq w u)) (cuts_after Bool bool_recipients n u zs)))
      (tally (bnot (beq (bnot w) e)) (suc. n))
  ≔ match o [
| none. ↦
    suffix_none_case n
      (mismatches Bool bool_recipients n (some. (bnot e)) xs)
      (cuts_after Bool bool_recipients n u zs) w u e
      (suffix_bound n (bnot e) u xs zs hs)
| some. t ↦
    suffix_some_case n
      (mismatches Bool bool_recipients n (some. (bnot t)) xs)
      (cuts_after Bool bool_recipients n u zs) w u e t
      (some_injective Bool u t (ho t (some. (refl t))))
      (suffix_bound n (bnot t) u xs zs hs)]

{` The bound on a whole completion, with the gap at the first bead. `}
def gap (f : Option Bool) (u : Bool) : Nat ≔ match f [
| none. ↦ zero.
| some. v ↦ tally (bnot (beq v u)) zero.]

def prefix_some_case (n M C : Nat) (u t : Bool) (hu : Id Bool u t)
  (ih : Le (nat_add M C) (tally (bnot (beq (bnot u) (bnot t))) n))
  : Le (nat_add (nat_add M C) (tally (bnot (beq t u)) zero.)) n
  ≔ match u, t [
| true., true. ↦ ih
| false., false. ↦ ih
| true., false. ↦ match no_true_eq_false hu [ ]
| false., true. ↦ match no_false_eq_true hu [ ]]

def le_lower (X m : Nat) (h : Le (suc. X) m) : Le X (suc. m)
  ≔ le_trans X (suc. X) (suc. m) (le_suc X)
      (le_trans (suc. X) m (suc. m) h (le_suc m))

def prefix_none_case (m M C : Nat) (u z0 : Bool) (f : Option Bool)
  (ih : Le (nat_add (nat_add M C) (gap f z0)) m)
  : Le
      (nat_add (nat_add M (tally (bnot (beq u z0)) C))
         (gap (option_map Bool Bool bnot f) u)) (suc. m)
  ≔ match f [
| none. ↦ match u, z0 [
  | true., true. ↦ le_trans (nat_add M C) m (suc. m) ih (le_suc m)
  | false., false. ↦ le_trans (nat_add M C) m (suc. m) ih (le_suc m)
  | true., false. ↦ ih
  | false., true. ↦ ih]
| some. v ↦ match u, z0, v [
  | true., true., true. ↦ ih
  | true., true., false. ↦ le_lower (nat_add M C) m ih
  | false., false., true. ↦ le_lower (nat_add M C) m ih
  | false., false., false. ↦ ih
  | true., false., true. ↦ ih
  | true., false., false. ↦ ih
  | false., true., true. ↦ ih
  | false., true., false. ↦ ih]]

def prefix_bound (n : Nat) (x : Fin (suc. n) → Option Bool)
  (z : Fin (suc. n) → Bool) (h : Completes Bool (suc. n) x z)
  : Le
      (nat_add
         (nat_add (mismatches Bool bool_recipients (suc. n) none. x)
            (cuts Bool bool_recipients (suc. n) z))
         (gap (first_sign Bool bool_recipients (suc. n) x) (z none.))) n
  ≔ prefix_step n (x none.) (i ↦ x (some. i)) (z none.) (i ↦ z (some. i))
      (h none.) (i t p ↦ h (some. i) t p)

and prefix_step (n : Nat) (o : Option Bool) (xs : Fin n → Option Bool)
  (u : Bool) (zs : Fin n → Bool)
  (ho : (t : Bool) → Id (Option Bool) o (some. t)
        → Id (Option Bool) (some. u) (some. t))
  (hs : Completes Bool n xs zs)
  : Le
      (nat_add
         (nat_add (mismatches_step Bool bool_recipients n none. o xs)
            (cuts_after Bool bool_recipients n u zs))
         (gap (first_sign_step Bool bool_recipients n o xs) u)) n
  ≔ match o [
| some. t ↦
    prefix_some_case n
      (mismatches Bool bool_recipients n (some. (bnot t)) xs)
      (cuts_after Bool bool_recipients n u zs) u t
      (some_injective Bool u t (ho t (some. (refl t))))
      (suffix_bound n (bnot t) u xs zs hs)
| none. ↦ match n [
  | zero. ↦ ()
  | suc. m ↦
      prefix_none_case m
        (mismatches Bool bool_recipients (suc. m) none. xs)
        (cuts Bool bool_recipients (suc. m) zs) u (zs none.)
        (first_sign Bool bool_recipients (suc. m) xs)
        (prefix_bound m xs zs hs)]]

{` Every completion has at most M(x) cuts, and one with M(x) cuts
starts with σ(x). `}
def le_add_gap (Y g n : Nat) (h : Le (nat_add Y g) n) : Le Y n
  ≔ le_trans Y (nat_add Y g) n (le_add_right Y Y g (le_refl Y)) h

def cuts_le_max_cuts (N : Nat) (x : PartialAllocation N Bool)
  (z : Allocation N Bool) (h : Completes Bool N x z)
  : Le (cuts Bool bool_recipients N z) (max_cuts Bool bool_recipients N x)
  ≔ match N [
| zero. ↦ ()
| suc. n ↦
    le_sub_from_add_le (mismatches Bool bool_recipients (suc. n) none. x)
      (cuts Bool bool_recipients (suc. n) z) n
      (le_add_gap
         (nat_add (mismatches Bool bool_recipients (suc. n) none. x)
            (cuts Bool bool_recipients (suc. n) z))
         (gap (first_sign Bool bool_recipients (suc. n) x) (z none.)) n
         (prefix_bound n x z h))]

def eq_from_gap (n : Nat) (v u : Bool)
  (h : Le (nat_add n (tally (bnot (beq v u)) zero.)) n)
  : Id Bool u v
  ≔ match v, u [
| true., true. ↦ true.
| false., false. ↦ false.
| true., false. ↦ match no_suc_le_self n h [ ]
| false., true. ↦ match no_suc_le_self n h [ ]]

def add_sub_from_le (M n : Nat) (h : Le M n)
  : Id Nat (nat_add M (nat_sub n M)) n
  ≔ cat Nat (nat_add M (nat_sub n M)) (nat_add (nat_sub n M) M) n
      (nat_add_comm M (nat_sub n M)) (sub_add_from_le n M h)

def first_bead_from_max_cuts (n : Nat)
  (x : PartialAllocation (suc. n) Bool) (z : Allocation (suc. n) Bool)
  (h : Completes Bool (suc. n) x z)
  (hc : Id Nat (cuts Bool bool_recipients (suc. n) z)
          (max_cuts Bool bool_recipients (suc. n) x)) (v : Bool)
  (hv : Id (Option Bool) (first_sign Bool bool_recipients (suc. n) x)
          (some. v))
  : Id Bool (z none.) v
  ≔
  let M ≔ mismatches Bool bool_recipients (suc. n) none. x in
  let C ≔ cuts Bool bool_recipients (suc. n) z in
  let bound : Le (nat_add (nat_add M C) (gap (some. v) (z none.))) n
    ≔ tr (Option Bool) (f ↦ Le (nat_add (nat_add M C) (gap f (z none.))) n)
        (first_sign Bool bool_recipients (suc. n) x) (some. v) hv
        (prefix_bound n x z h) in
  let m_le : Le M n
    ≔ le_trans M (nat_add M C) n (le_add_right M M C (le_refl M))
        (le_add_gap (nat_add M C) (gap (some. v) (z none.)) n bound) in
  let sum : Id Nat (nat_add M C) n
    ≔ cat Nat (nat_add M C) (nat_add M (nat_sub n M)) n (ap (nat_add M) hc)
        (add_sub_from_le M n m_le) in
  eq_from_gap n v (z none.)
    (tr Nat (y ↦ Le (nat_add y (gap (some. v) (z none.))) n) (nat_add M C)
       n sum bound)

{` The completion that cuts wherever it can attains M(x). `}
def pick (s : Bool) (o : Option Bool) : Bool ≔ match o [
| none. ↦ s
| some. t ↦ t]

def greedy (n : Nat) (s : Bool) (x : Fin n → Option Bool) : Fin n → Bool
  ≔ match n [
| zero. ↦ i ↦ match i [ ]
| suc. n ↦ i ↦ match i [
  | none. ↦ pick s (x none.)
  | some. i ↦ greedy n (bnot (pick s (x none.))) (j ↦ x (some. j)) i]]

def pick_agrees (s : Bool) (o : Option Bool) (t : Bool)
  (p : Id (Option Bool) o (some. t))
  : Id (Option Bool) (some. (pick s o)) (some. t)
  ≔ match o [ none. ↦ match no_none_eq_some Bool t p [ ] | some. _ ↦ p ]

def greedy_completes (n : Nat) (s : Bool) (x : Fin n → Option Bool)
  : Completes Bool n x (greedy n s x)
  ≔ match n [
| zero. ↦ i ↦ match i [ ]
| suc. n ↦ i t p ↦ match i [
  | none. ↦ pick_agrees s (x none.) t p
  | some. i ↦
      greedy_completes n (bnot (pick s (x none.))) (j ↦ x (some. j)) i t p]]

def greedy_suffix_some (m M C : Nat) (w t : Bool)
  (ih : Id Nat (nat_add M C) m)
  : Id Nat
      (nat_add (tally (bnot (beq (bnot w) t)) M) (tally (bnot (beq w t)) C))
      (suc. m)
  ≔ match w, t [
| true., true. ↦
    cat Nat (nat_add (suc. M) C) (suc. (nat_add M C)) (suc. m)
      (nat_add_suc_left M C) (suc. ih)
| false., false. ↦
    cat Nat (nat_add (suc. M) C) (suc. (nat_add M C)) (suc. m)
      (nat_add_suc_left M C) (suc. ih)
| true., false. ↦ suc. ih
| false., true. ↦ suc. ih]

def greedy_suffix (n : Nat) (w : Bool) (x : Fin n → Option Bool)
  : Id Nat
      (nat_add (mismatches Bool bool_recipients n (some. (bnot w)) x)
         (cuts_after Bool bool_recipients n w (greedy n (bnot w) x))) n
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ greedy_suffix_step n w (x none.) (i ↦ x (some. i))]

and greedy_suffix_step (n : Nat) (w : Bool) (o : Option Bool)
  (xs : Fin n → Option Bool)
  : Id Nat
      (nat_add
         (mismatches_step Bool bool_recipients n (some. (bnot w)) o xs)
         (tally (bnot (beq w (pick (bnot w) o)))
            (cuts_after Bool bool_recipients n (pick (bnot w) o)
               (greedy n (bnot (pick (bnot w) o)) xs)))) (suc. n)
  ≔ match o [
| none. ↦ match w [
  | true. ↦ suc. (greedy_suffix n false. xs)
  | false. ↦ suc. (greedy_suffix n true. xs)]
| some. t ↦
    greedy_suffix_some n
      (mismatches Bool bool_recipients n (some. (bnot t)) xs)
      (cuts_after Bool bool_recipients n t (greedy n (bnot t) xs)) w t
      (greedy_suffix n t xs)]

def sign_shift (f : Option Bool) (s : Bool)
  (hs : (v : Bool) →
        Id (Option Bool) (option_map Bool Bool bnot f) (some. v)
        → Id Bool s v) (v : Bool) (p : Id (Option Bool) f (some. v))
  : Id Bool (bnot s) v
  ≔ cat Bool (bnot s) (bnot (bnot v)) v
      (ap bnot (hs (bnot v) (ap (option_map Bool Bool bnot) p)))
      (bnot_bnot v)

def greedy_prefix_none (m : Nat) (s : Bool) (o : Option Bool)
  (xs : Fin m → Option Bool) (M C : Nat)
  (hs : (v : Bool) →
        Id (Option Bool)
          (option_map Bool Bool bnot
             (first_sign_step Bool bool_recipients m o xs)) (some. v)
        → Id Bool s v) (ih : Id Nat (nat_add M C) m)
  : Id Nat (nat_add M (tally (bnot (beq s (pick (bnot s) o))) C)) (suc. m)
  ≔ match o [
| none. ↦ match s [ true. ↦ suc. ih | false. ↦ suc. ih ]
| some. t ↦ match s, t [
  | true., false. ↦ suc. ih
  | false., true. ↦ suc. ih
  | true., true. ↦ match no_true_eq_false (hs false. (some. false.)) [ ]
  | false., false. ↦ match no_false_eq_true (hs true. (some. true.)) [ ]]]

def greedy_prefix (n : Nat) (s : Bool) (x : Fin (suc. n) → Option Bool)
  (hs : (v : Bool) →
        Id (Option Bool) (first_sign Bool bool_recipients (suc. n) x)
          (some. v)
        → Id Bool s v)
  : Id Nat
      (nat_add (mismatches Bool bool_recipients (suc. n) none. x)
         (cuts Bool bool_recipients (suc. n) (greedy (suc. n) s x))) n
  ≔ greedy_prefix_step n s (x none.) (i ↦ x (some. i)) hs

and greedy_prefix_step (n : Nat) (s : Bool) (o : Option Bool)
  (xs : Fin n → Option Bool)
  (hs : (v : Bool) →
        Id (Option Bool) (first_sign_step Bool bool_recipients n o xs)
          (some. v)
        → Id Bool s v)
  : Id Nat
      (nat_add (mismatches_step Bool bool_recipients n none. o xs)
         (cuts_after Bool bool_recipients n (pick s o)
            (greedy n (bnot (pick s o)) xs))) n
  ≔ match o [
| some. t ↦ greedy_suffix n t xs
| none. ↦ match n [
  | zero. ↦ zero.
  | suc. m ↦
      greedy_prefix_none m s (xs none.) (i ↦ xs (some. i))
        (mismatches Bool bool_recipients (suc. m) none. xs)
        (cuts Bool bool_recipients (suc. m) (greedy (suc. m) (bnot s) xs))
        hs
        (greedy_prefix m (bnot s) xs
           (sign_shift (first_sign Bool bool_recipients (suc. m) xs) s hs))]]

def start (f : Option Bool) : Bool ≔ match f [
| none. ↦ true.
| some. v ↦ v]

def start_from_some (f : Option Bool) (v : Bool)
  (p : Id (Option Bool) f (some. v))
  : Id Bool (start f) v
  ≔ match f [
| none. ↦ match no_none_eq_some Bool v p [ ]
| some. w ↦ some_injective Bool w v p]

def max_completion (N : Nat) (x : PartialAllocation N Bool)
  : Allocation N Bool
  ≔ greedy N (start (first_sign Bool bool_recipients N x)) x

def max_completion_completes (N : Nat) (x : PartialAllocation N Bool)
  : Completes Bool N x (max_completion N x)
  ≔ greedy_completes N (start (first_sign Bool bool_recipients N x)) x

def max_cuts_attained (N : Nat) (x : PartialAllocation N Bool)
  : Id Nat (cuts Bool bool_recipients N (max_completion N x))
      (max_cuts Bool bool_recipients N x)
  ≔ match N [
| zero. ↦ zero.
| suc. n ↦
    let M ≔ mismatches Bool bool_recipients (suc. n) none. x in
    let C
      ≔ cuts Bool bool_recipients (suc. n) (max_completion (suc. n) x) in
    let sum : Id Nat (nat_add M C) n
      ≔ greedy_prefix n
          (start (first_sign Bool bool_recipients (suc. n) x)) x
          (start_from_some (first_sign Bool bool_recipients (suc. n) x)) in
    let m_le : Le M n
      ≔ tr Nat (y ↦ Le M y) (nat_add M C) n sum
          (le_add_right M M C (le_refl M)) in
    nat_add_cancel_right M C (nat_sub n M)
      (cat Nat (nat_add C M) n (nat_add (nat_sub n M) M)
         (cat Nat (nat_add C M) (nat_add M C) n (nat_add_comm C M) sum)
         (inv Nat (nat_add (nat_sub n M) M) n (sub_add_from_le n M m_le)))]

{` Monotonicity and the stability of the sign. `}
def max_cuts_le_from_extends (N : Nat) (x y : PartialAllocation N Bool)
  (h : Extends Bool N x y)
  : Le (max_cuts Bool bool_recipients N y)
      (max_cuts Bool bool_recipients N x)
  ≔ tr Nat (a ↦ Le a (max_cuts Bool bool_recipients N x))
      (cuts Bool bool_recipients N (max_completion N y))
      (max_cuts Bool bool_recipients N y) (max_cuts_attained N y)
      (cuts_le_max_cuts N x (max_completion N y)
         (extends_trans Bool N x y (i ↦ some. (max_completion N y i)) h
            (max_completion_completes N y)))

def option_map_bnot_some (f : Option Bool) (v : Bool)
  (p : Id (Option Bool) (option_map Bool Bool bnot f) (some. v))
  : Id (Option Bool) f (some. (bnot v))
  ≔ match f [
| none. ↦ match no_none_eq_some Bool v p [ ]
| some. w ↦
    some.
      (cat Bool w (bnot (bnot w)) (bnot v)
         (inv Bool (bnot (bnot w)) w (bnot_bnot w))
         (ap bnot (some_injective Bool (bnot w) v p)))]

def some_start_map (g : Option Bool)
  (p : Id (Option Bool) g (some. (start g)))
  : Id (Option Bool) (option_map Bool Bool bnot g)
      (some. (start (option_map Bool Bool bnot g)))
  ≔ match g [
| none. ↦ match no_none_eq_some Bool true. p [ ]
| some. w ↦ some. (refl (bnot w))]

def sign_is_some_from_extends (n : Nat)
  (x y : PartialAllocation (suc. n) Bool) (h : Extends Bool (suc. n) x y)
  (v : Bool)
  (hv : Id (Option Bool) (first_sign Bool bool_recipients (suc. n) x)
          (some. v))
  : Id (Option Bool) (first_sign Bool bool_recipients (suc. n) y)
      (some. (start (first_sign Bool bool_recipients (suc. n) y)))
  ≔ sign_is_some_step n (x none.) (i ↦ x (some. i)) (y none.)
      (i ↦ y (some. i)) (h none.) (i t p ↦ h (some. i) t p) v hv

and sign_is_some_step (n : Nat) (ox : Option Bool)
  (xs : Fin n → Option Bool) (oy : Option Bool) (ys : Fin n → Option Bool)
  (hh : (t : Bool) → Id (Option Bool) ox (some. t)
        → Id (Option Bool) oy (some. t)) (ht : Extends Bool n xs ys)
  (v : Bool)
  (hv : Id (Option Bool) (first_sign_step Bool bool_recipients n ox xs)
          (some. v))
  : Id (Option Bool) (first_sign_step Bool bool_recipients n oy ys)
      (some. (start (first_sign_step Bool bool_recipients n oy ys)))
  ≔ match oy [
| some. t ↦ some. (refl t)
| none. ↦ match ox [
  | some. t ↦ match no_none_eq_some Bool t (hh t (some. (refl t))) [ ]
  | none. ↦ match n [
    | zero. ↦ match no_none_eq_some Bool v hv [ ]
    | suc. m ↦
        some_start_map (first_sign Bool bool_recipients (suc. m) ys)
          (sign_is_some_from_extends m xs ys ht (bnot v)
             (option_map_bnot_some
                (first_sign Bool bool_recipients (suc. m) xs) v hv))]]]

def sign_from_max_cuts_eq (n : Nat) (x y : PartialAllocation (suc. n) Bool)
  (h : Extends Bool (suc. n) x y)
  (e : Id Nat (max_cuts Bool bool_recipients (suc. n) y)
         (max_cuts Bool bool_recipients (suc. n) x)) (v : Bool)
  (hv : Id (Option Bool) (first_sign Bool bool_recipients (suc. n) x)
          (some. v))
  : Id (Option Bool) (first_sign Bool bool_recipients (suc. n) y) (some. v)
  ≔
  let g ≔ max_completion (suc. n) y in
  let cy ≔ max_cuts_attained (suc. n) y in
  let gx : Completes Bool (suc. n) x g
    ≔ extends_trans Bool (suc. n) x y (i ↦ some. (g i)) h
        (max_completion_completes (suc. n) y) in
  let g0v : Id Bool (g none.) v
    ≔ first_bead_from_max_cuts n x g gx
        (cat Nat (cuts Bool bool_recipients (suc. n) g)
           (max_cuts Bool bool_recipients (suc. n) y)
           (max_cuts Bool bool_recipients (suc. n) x) cy e) v hv in
  let w ≔ start (first_sign Bool bool_recipients (suc. n) y) in
  let hw ≔ sign_is_some_from_extends n x y h v hv in
  let g0w : Id Bool (g none.) w
    ≔ first_bead_from_max_cuts n y g (max_completion_completes (suc. n) y)
        cy w hw in
  cat (Option Bool) (first_sign Bool bool_recipients (suc. n) y) (some. w)
    (some. v) hw
    (some. (cat Bool w (g none.) v (inv Bool (g none.) w g0w) g0v))

{` Examples. `}
def unassigned (N : Nat) : PartialAllocation N Bool ≔ _ ↦ none.

def extends_unassigned (N : Nat) (y : PartialAllocation N Bool)
  : Extends Bool N (unassigned N) y
  ≔ i t p ↦ match no_none_eq_some Bool t p [ ]

def max_cuts_examples
  : Prod
      (Id Nat
         (max_cuts Bool bool_recipients 5
            (vec (Option Bool)
               (cons. (some. true.)
                  (cons. none.
                     (cons. none. (cons. (some. false.) (cons. none. nil.)))))))
         4)
      (Prod
         (Id Nat
            (max_cuts Bool bool_recipients 5
               (vec (Option Bool)
                  (cons. (some. true.)
                     (cons. none.
                        (cons. (some. false.)
                           (cons. none. (cons. none. nil.))))))) 3)
         (Prod
            (Id (Option Bool)
               (first_sign Bool bool_recipients 5
                  (vec (Option Bool)
                     (cons. none.
                        (cons. none.
                           (cons. (some. true.)
                              (cons. none. (cons. none. nil.)))))))
               (some. true.))
            (Prod
               (Id (Option Bool)
                  (first_sign Bool bool_recipients 3
                     (vec (Option Bool)
                        (cons. none.
                           (cons. (some. false.) (cons. none. nil.)))))
                  (some. true.))
               (Id (Option Bool)
                  (first_sign Bool bool_recipients 3 (unassigned 3)) none.))))
  ≔ (refl _, (refl _, (refl _, (refl _, refl _))))

def sign_stability_needs_a_bead
  : Not
      ((x y : PartialAllocation 2 Bool) → Extends Bool 2 x y →
       Id Nat (max_cuts Bool bool_recipients 2 y)
         (max_cuts Bool bool_recipients 2 x)
       → Id (Option Bool) (first_sign Bool bool_recipients 2 y)
           (first_sign Bool bool_recipients 2 x))
  ≔ f ↦
    no_some_eq_none Bool true.
      (f (unassigned 2)
         (vec (Option Bool) (cons. (some. true.) (cons. none. nil.)))
         (extends_unassigned 2
            (vec (Option Bool) (cons. (some. true.) (cons. none. nil.))))
         (refl _))

def nat_max (m n : Nat) : Nat ≔ match m, n [
| zero., n ↦ n
| suc. m, zero. ↦ suc. m
| suc. m, suc. n ↦ suc. (nat_max m n)]

def best_after (n : Nat) (w : Bool) (x : Fin n → Option Bool) : Nat
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ best_after_step n w (x none.) (i ↦ x (some. i))]

and best_after_step (n : Nat) (w : Bool) (o : Option Bool)
  (xs : Fin n → Option Bool)
  : Nat
  ≔ match o [
| some. t ↦ tally (bnot (beq w t)) (best_after n t xs)
| none. ↦
    nat_max (tally (bnot (beq w true.)) (best_after n true. xs))
      (tally (bnot (beq w false.)) (best_after n false. xs))]

def best_step (n : Nat) (o : Option Bool) (xs : Fin n → Option Bool) : Nat
  ≔ match o [
| some. t ↦ best_after n t xs
| none. ↦ nat_max (best_after n true. xs) (best_after n false. xs)]

def best (N : Nat) (x : PartialAllocation N Bool) : Nat ≔ match N [
| zero. ↦ zero.
| suc. n ↦ best_step n (x none.) (i ↦ x (some. i))]

def vcons (A : Type) (n : Nat) (a : A) (xs : Fin n → A) : Fin (suc. n) → A
  ≔ i ↦ match i [ none. ↦ a | some. i ↦ xs i ]

def list_all (A : Type) (l : List A) (p : A → Bool) : Bool ≔ match l [
| nil. ↦ true.
| cons. a l ↦ band (p a) (list_all A l p)]

def for_all (A : Type) (l : List A) (n : Nat) (P : (Fin n → A) → Bool)
  : Bool
  ≔ match n [
| zero. ↦ P (empty_allocation A)
| suc. n ↦ list_all A l (a ↦ for_all A l n (xs ↦ P (vcons A n a xs)))]

def options : List (Option Bool)
  ≔ cons. none. (cons. (some. true.) (cons. (some. false.) nil.))

def bools : List Bool ≔ cons. true. (cons. false. nil.)

def implies (a b : Bool) : Bool ≔ match a [ true. ↦ b | false. ↦ true. ]

def nat_test (m n : Nat) : Bool
  ≔ decide (Id Nat m n) (Not (Id Nat m n)) (nat_dec m n)

def agrees (o : Option Bool) (t : Bool) : Bool ≔ match o [
| none. ↦ true.
| some. u ↦ beq u t]

def completes_test (n : Nat) (x : Fin n → Option Bool) (z : Fin n → Bool)
  : Bool
  ≔ match n [
| zero. ↦ true.
| suc. n ↦
    band (agrees (x none.) (z none.))
      (completes_test n (i ↦ x (some. i)) (i ↦ z (some. i)))]

def best_check (N : Nat) : Bool
  ≔ for_all (Option Bool) options N
      (x ↦ nat_test (max_cuts Bool bool_recipients N x) (best N x))

def sign_check (n : Nat) : Bool
  ≔ for_all (Option Bool) options (suc. n)
      (x ↦
       for_all Bool bools (suc. n)
         (z ↦
          implies
            (band (completes_test (suc. n) x z)
               (nat_test (cuts Bool bool_recipients (suc. n) z)
                  (max_cuts Bool bool_recipients (suc. n) x)))
            (agrees (first_sign Bool bool_recipients (suc. n) x) (z none.))))

def best_examples
  : Prod (Id Bool (best_check 4) true.) (Id Bool (sign_check 3) true.)
  ≔ (true., true.)

{` Pálvölgyi's examples of m(A, B). `}
def mismatches_unassigned (n : Nat) (e : Option Bool)
  : Id Nat (mismatches Bool bool_recipients n e (unassigned n)) zero.
  ≔ match n [
| zero. ↦ zero.
| suc. n ↦ mismatches_unassigned n (option_map Bool Bool bnot e)]

def all_true (n : Nat) : PartialAllocation n Bool ≔ _ ↦ some. true.

def mismatches_all_true (n : Nat)
  : Id Nat (mismatches Bool bool_recipients n (some. false.) (all_true n))
      n
  ≔ match n [ zero. ↦ zero. | suc. n ↦ suc. (mismatches_all_true n) ]

def nat_sub_self (n : Nat) : Id Nat (nat_sub n n) zero. ≔ match n [
| zero. ↦ zero.
| suc. n ↦ nat_sub_self n]

def palvolgyi_first (m : Nat) : PartialAllocation (nat_add m 2) Bool
  ≔ vcons (Option Bool) (nat_add m 1) none.
      (vcons (Option Bool) m (some. true.) (unassigned m))

def palvolgyi_first_example (m : Nat)
  : Prod
      (Id Nat
         (max_cuts Bool bool_recipients (nat_add m 2) (palvolgyi_first m))
         (nat_add m 1))
      (Id (Option Bool)
         (first_sign Bool bool_recipients (nat_add m 2) (palvolgyi_first m))
         (some. false.))
  ≔ (
  ap (nat_sub (nat_add m 1)) (mismatches_unassigned m (some. false.)),
  refl _)

def palvolgyi_completion
  : Id (List Bool) (to_list Bool 5 (max_completion 5 (palvolgyi_first 3)))
      (cons. false.
         (cons. true. (cons. false. (cons. true. (cons. false. nil.)))))
  ≔ refl _

def palvolgyi_second (m : Nat) : PartialAllocation (nat_add m 6) Bool
  ≔ vcons (Option Bool) (nat_add m 5) none.
      (vcons (Option Bool) (nat_add m 4) none.
         (vcons (Option Bool) (nat_add m 3) (some. true.)
            (vcons (Option Bool) (nat_add m 2) none.
               (vcons (Option Bool) (nat_add m 1) (some. false.)
                  (vcons (Option Bool) m (some. false.) (unassigned m))))))

def palvolgyi_second_example (m : Nat)
  : Prod
      (Id Nat
         (max_cuts Bool bool_recipients (nat_add m 6) (palvolgyi_second m))
         (nat_add m 3))
      (Id (Option Bool)
         (first_sign Bool bool_recipients (nat_add m 6)
            (palvolgyi_second m)) (some. true.))
  ≔ (
  ap (nat_sub (nat_add m 3)) (mismatches_unassigned m (some. true.)),
  refl _)

def palvolgyi_third_example (n : Nat)
  : Id Nat (max_cuts Bool bool_recipients n (all_true n)) zero.
  ≔ match n [
| zero. ↦ zero.
| suc. m ↦
    cat Nat
      (nat_sub m
         (mismatches Bool bool_recipients m (some. false.) (all_true m)))
      (nat_sub m m) zero. (ap (nat_sub m) (mismatches_all_true m))
      (nat_sub_self m)]
