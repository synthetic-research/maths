{` The Fibonacci word is not eventually periodic.

Suppose that w (n + p) = w n for every n ≥ N, with p ≥ 1. Then the walk
repeats its steps with period p from step N, so in every period it moves
by the same vector d = (a, b), and the point P_N + i d lies in the strip
for every i (strip_on_progression). Along d the internal coordinate
l − s φ moves by a − b φ, which is not 0 because φ is irrational, while
the strip is bounded. The Archimedean property of the order of
lib/golden.ny gives an i for which P_N + i d has left the strip.

This is the argument of the frequencies and of the projection at once:
a period would shift the internal coordinate by a nonzero amount, and
the window is bounded.

The argument is also constructive. It uses the period only before step
N + p i, where i is computed by the Archimedean property, so for every
proposed period p ≥ 1 and every N a search of those steps finds a
position n ≥ N with w (n + p) ≠ w n (period_fails). `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/stream"
import "../../lib/golden"
import "fibonacci"
import "cut_and_project"
import "infinite_word"

def EventuallyPeriodic (p N : Nat) : Type
  ≔ (n : Nat) → Le N n → Id Tile (fib_word (nat_add p n)) (fib_word n)

{` A step commutes with translation, and the walk only moves forward. `}
def move_shift (d : Prod Nat Nat) (l s : Nat) (t : Tile)
  : Id (Prod Nat Nat) (move (nat_add (d .fst) l) (nat_add (d .snd) s) t)
      (np_add d (move l s t))
  ≔ match t [
| long. ↦ refl (suc. (nat_add (d .fst) l), nat_add (d .snd) s)
| short. ↦ refl (nat_add (d .fst) l, suc. (nat_add (d .snd) s))]

def move_ge (l s : Nat) (t : Tile) : CLe (l, s) (move l s t) ≔ match t [
| long. ↦ (le_suc l, le_refl s)
| short. ↦ (le_refl l, le_suc s)]

def walk_ge (k j : Nat) : CLe (walk_point k) (walk_point (nat_add k j))
  ≔ match j [
| zero. ↦ cle_refl (walk_point k)
| suc. j ↦
    cle_trans (walk_point k) (walk_point (nat_add k j))
      (walk_point (suc. (nat_add k j))) (walk_ge k j)
      (move_ge (walk_point (nat_add k j) .fst)
         (walk_point (nat_add k j) .snd) (fib_word (nat_add k j)))]

{` The vector by which the walk moves during the period from step N. `}
def period_vector (p N : Nat) : Prod Nat Nat ≔ (
  nat_sub (walk_point (nat_add p N) .fst) (walk_point N .fst),
  nat_sub (walk_point (nat_add p N) .snd) (walk_point N .snd))

def period_base (p N : Nat)
  : Id (Prod Nat Nat) (walk_point (nat_add p N))
      (np_add (period_vector p N) (walk_point N))
  ≔
  let ge : CLe (walk_point N) (walk_point (nat_add p N))
    ≔ tr Nat (j ↦ CLe (walk_point N) (walk_point j)) (nat_add N p)
        (nat_add p N) (nat_add_comm N p) (walk_ge N p) in
  (inv Nat
     (nat_add (nat_sub (walk_point (nat_add p N) .fst) (walk_point N .fst))
        (walk_point N .fst)) (walk_point (nat_add p N) .fst)
     (sub_add_from_le (walk_point (nat_add p N) .fst) (walk_point N .fst)
        (ge .fst)),
   inv Nat
     (nat_add (nat_sub (walk_point (nat_add p N) .snd) (walk_point N .snd))
        (walk_point N .snd)) (walk_point (nat_add p N) .snd)
     (sub_add_from_le (walk_point (nat_add p N) .snd) (walk_point N .snd)
        (ge .snd)))

{` With period p from step N, the walk moves by the period vector over
every later period. `}
def periodic_shift (p N : Nat) (per : EventuallyPeriodic p N) (m : Nat)
  : Id (Prod Nat Nat) (walk_point (nat_add p (nat_add N m)))
      (np_add (period_vector p N) (walk_point (nat_add N m)))
  ≔ match m [
| zero. ↦ period_base p N
| suc. m ↦
    let n ≔ nat_add N m in
    let d ≔ period_vector p N in
    let P ≔ walk_point n in
    let Q ≔ walk_point (nat_add p n) in
    calc
      move (Q .fst) (Q .snd) (fib_word (nat_add p n))
      = move (Q .fst) (Q .snd) (fib_word n)
          by ap (move (Q .fst) (Q .snd))
               (per n (le_add_right N N m (le_refl N)))
      = move (nat_add (d .fst) (P .fst)) (nat_add (d .snd) (P .snd))
          (fib_word n)
          by ap (x ↦ move (x .fst) (x .snd) (fib_word n))
               (periodic_shift p N per m)
      = np_add d (move (P .fst) (P .snd) (fib_word n))
          by move_shift d (P .fst) (P .snd) (fib_word n) ∎]

def nat_add_swap_assoc (a b c : Nat)
  : Id Nat (nat_add a (nat_add b c)) (nat_add (nat_add b a) c)
  ≔ calc
  nat_add a (nat_add b c)
  = nat_add (nat_add a b) c
      by ← nat_add_assoc a b c
  = nat_add (nat_add b a) c
      by ap (x ↦ nat_add x c) (nat_add_comm a b) ∎

def periodic_progression (p N : Nat) (per : EventuallyPeriodic p N)
  (i : Nat)
  : Id (Prod Nat Nat) (walk_point (nat_add N (nat_mul p i)))
      (np_add (np_scale i (period_vector p N)) (walk_point N))
  ≔ match i [
| zero. ↦ (
    inv Nat (nat_add zero. (walk_point N .fst)) (walk_point N .fst)
      (nat_add_zero_left (walk_point N .fst)),
    inv Nat (nat_add zero. (walk_point N .snd)) (walk_point N .snd)
      (nat_add_zero_left (walk_point N .snd)))
| suc. i ↦
    let d ≔ period_vector p N in
    let x ≔ nat_mul p i in
    let P ≔ walk_point N in
    calc
      walk_point (nat_add N (nat_add x p))
      = walk_point (nat_add p (nat_add N x))
          by ap walk_point
               (cat Nat (nat_add N (nat_add x p)) (nat_add (nat_add N x) p)
                  (nat_add p (nat_add N x))
                  (inv Nat (nat_add (nat_add N x) p)
                     (nat_add N (nat_add x p)) (nat_add_assoc N x p))
                  (nat_add_comm (nat_add N x) p))
      = np_add d (walk_point (nat_add N x))
          by periodic_shift p N per x
      = np_add d (np_add (np_scale i d) P)
          by ap (np_add d) (periodic_progression p N per i)
      = np_add (np_scale (suc. i) d) P
          by (nat_add_swap_assoc (d .fst) (nat_mul (d .fst) i) (P .fst),
              nat_add_swap_assoc (d .snd) (nat_mul (d .snd) i) (P .snd)) ∎]

def strip_on_progression (p N : Nat) (per : EventuallyPeriodic p N)
  (i : Nat)
  : Strip (np_add (np_scale i (period_vector p N)) (walk_point N) .fst)
      (np_add (np_scale i (period_vector p N)) (walk_point N) .snd)
  ≔ tr (Prod Nat Nat) (q ↦ Strip (q .fst) (q .snd))
      (walk_point (nat_add N (nat_mul p i)))
      (np_add (np_scale i (period_vector p N)) (walk_point N))
      (periodic_progression p N per i)
      (walk_point_strip (nat_add N (nat_mul p i)))

{` The period vector has p steps, so it is not zero when p ≥ 1. `}
def period_vector_sum (p N : Nat)
  : Id Nat (nat_add (period_vector p N .fst) (period_vector p N .snd)) p
  ≔
  let d ≔ period_vector p N in
  let P ≔ walk_point N in
  nat_add_cancel_right (nat_add (P .fst) (P .snd))
    (nat_add (d .fst) (d .snd)) p
    (calc
       nat_add (nat_add (d .fst) (d .snd)) (nat_add (P .fst) (P .snd))
       = nat_add (nat_add (d .fst) (P .fst)) (nat_add (d .snd) (P .snd))
           by nat_add_interchange (d .fst) (d .snd) (P .fst) (P .snd)
       = nat_add (walk_point (nat_add p N) .fst)
           (walk_point (nat_add p N) .snd)
           by ← ap (q ↦ nat_add (q .fst) (q .snd)) (period_base p N)
       = nat_add p N
           by walk_point_sum (nat_add p N)
       = nat_add p (nat_add (P .fst) (P .snd))
           by ← ap (nat_add p) (walk_point_sum N) ∎)

{` A nonzero vector of ℕ² drifts one way or the other across the strip. `}
def drift (a b : Nat) (nonzero : Not (Id Nat (nat_add a b) zero.))
  : Sum (PhiLt (zero., b) (a, zero.)) (PhiLt (a, zero.) (zero., b))
  ≔ match b [
| zero. ↦ match a [
  | zero. ↦
      absurd
        (Sum (PhiLt (zero., zero.) (zero., zero.))
           (PhiLt (zero., zero.) (zero., zero.))) (nonzero zero.)
  | suc. a ↦ inl. (above_phi_zero a)]
| suc. b ↦ match phi_compare a b [
  | inl. below ↦ inr. below
  | inr. above ↦ inl. above]]

def zero_scale (i : Nat) (n : Nat)
  : Id NPhi (nat_mul zero. i, n) (zero., n)
  ≔ (nat_mul_zero_left i, refl n)

def scale_zero (i : Nat) (n : Nat)
  : Id NPhi (n, nat_mul zero. i) (n, zero.)
  ≔ (refl n, nat_mul_zero_left i)

{` Moving forward across the strip, the walk leaves it on the far side;
moving backward, on the near side. `}
def forward_index (a b s : Nat) (hpos : PhiLt (zero., b) (a, zero.)) : Nat
  ≔ phi_archimedes (zero., b) (a, zero.) (zero., suc. s) hpos .fst

def leaves_forward_at (a b l s : Nat) (hpos : PhiLt (zero., b) (a, zero.))
  (st : Strip (nat_add (nat_mul a (forward_index a b s hpos)) l)
          (nat_add (nat_mul b (forward_index a b s hpos)) s))
  : Empty
  ≔
  let A ≔ phi_archimedes (zero., b) (a, zero.) (zero., suc. s) hpos in
  let i ≔ A .fst in
  phi_lt_le_absurd (nat_add (nat_mul a i) l, zero.)
    (zero., suc. (nat_add (nat_mul b i) s)) (st .snd)
    (phi_le_trans (zero., suc. (nat_add (nat_mul b i) s))
       (nat_mul a i, zero.) (nat_add (nat_mul a i) l, zero.)
       (phi_le_rw (nat_mul zero. i, suc. (nat_add (nat_mul b i) s))
          (zero., suc. (nat_add (nat_mul b i) s))
          (nat_mul a i, nat_mul zero. i) (nat_mul a i, zero.)
          (zero_scale i (suc. (nat_add (nat_mul b i) s)))
          (scale_zero i (nat_mul a i)) (A .snd))
       (phi_le_of_cle (nat_mul a i, zero.) (nat_add (nat_mul a i) l, zero.)
          (le_add_right (nat_mul a i) (nat_mul a i) l
             (le_refl (nat_mul a i)),
           ())))

def backward_index (a b l : Nat) (hneg : PhiLt (a, zero.) (zero., b)) : Nat
  ≔ phi_archimedes (a, zero.) (zero., b) (suc. l, zero.) hneg .fst

def leaves_backward_at (a b l s : Nat) (hneg : PhiLt (a, zero.) (zero., b))
  (st : Strip (nat_add (nat_mul a (backward_index a b l hneg)) l)
          (nat_add (nat_mul b (backward_index a b l hneg)) s))
  : Empty
  ≔
  let A ≔ phi_archimedes (a, zero.) (zero., b) (suc. l, zero.) hneg in
  let i ≔ A .fst in
  phi_lt_le_absurd (zero., nat_add (nat_mul b i) s)
    (suc. (nat_add (nat_mul a i) l), zero.) (st .fst)
    (phi_le_trans (suc. (nat_add (nat_mul a i) l), zero.)
       (zero., nat_mul b i) (zero., nat_add (nat_mul b i) s)
       (phi_le_rw (suc. (nat_add (nat_mul a i) l), nat_mul zero. i)
          (suc. (nat_add (nat_mul a i) l), zero.)
          (nat_mul zero. i, nat_mul b i) (zero., nat_mul b i)
          (scale_zero i (suc. (nat_add (nat_mul a i) l)))
          (zero_scale i (nat_mul b i)) (A .snd))
       (phi_le_of_cle (zero., nat_mul b i) (zero., nat_add (nat_mul b i) s)
          ((),
           le_add_right (nat_mul b i) (nat_mul b i) s
             (le_refl (nat_mul b i)))))

{` A nonzero vector leaves the strip at an index that depends only on
the direction of its drift. `}
def drift_index (a b l s : Nat)
  (dr : Sum (PhiLt (zero., b) (a, zero.)) (PhiLt (a, zero.) (zero., b)))
  : Nat
  ≔ match dr [
| inl. hpos ↦ forward_index a b s hpos
| inr. hneg ↦ backward_index a b l hneg]

def leaves_at (a b l s : Nat)
  (dr : Sum (PhiLt (zero., b) (a, zero.)) (PhiLt (a, zero.) (zero., b)))
  (st : Strip (nat_add (nat_mul a (drift_index a b l s dr)) l)
          (nat_add (nat_mul b (drift_index a b l s dr)) s))
  : Empty
  ≔ match dr [
| inl. hpos ↦ leaves_forward_at a b l s hpos st
| inr. hneg ↦ leaves_backward_at a b l s hneg st]

def not_eventually_periodic (p N : Nat)
  (per : EventuallyPeriodic (suc. p) N)
  : Empty
  ≔
  let d ≔ period_vector (suc. p) N in
  let P ≔ walk_point N in
  let strips
    : (i : Nat)
      → Strip (nat_add (nat_mul (d .fst) i) (P .fst))
          (nat_add (nat_mul (d .snd) i) (P .snd))
    ≔ i ↦ strip_on_progression (suc. p) N per i in
  match
    drift (d .fst) (d .snd)
      (z ↦
       no_suc_eq_zero p
         (cat Nat (suc. p) (nat_add (d .fst) (d .snd)) zero.
            (inv Nat (nat_add (d .fst) (d .snd)) (suc. p)
               (period_vector_sum (suc. p) N)) z)) [
  | inl. hpos ↦
      leaves_forward_at (d .fst) (d .snd) (P .fst) (P .snd) hpos
        (strips (forward_index (d .fst) (d .snd) (P .snd) hpos))
  | inr. hneg ↦
      leaves_backward_at (d .fst) (d .snd) (P .fst) (P .snd) hneg
        (strips (backward_index (d .fst) (d .snd) (P .fst) hneg))]

{` The same for the stream. `}
def StreamEventuallyPeriodic (w : Stream Tile) (p N : Nat) : Type
  ≔ (n : Nat) → Le N n → Id Tile (nth Tile w (nat_add p n)) (nth Tile w n)

def fib_stream_not_eventually_periodic (p N : Nat)
  (per : StreamEventuallyPeriodic fib_stream (suc. p) N)
  : Empty
  ≔ not_eventually_periodic p N
      (n le ↦
       calc
         fib_word (nat_add (suc. p) n)
         = nth Tile fib_stream (nat_add (suc. p) n)
             by ← nth_fib_stream (nat_add (suc. p) n)
         = nth Tile fib_stream n
             by per n le
         = fib_word n
             by nth_fib_stream n ∎)

{` An explicit position where a proposed period fails. The argument
above uses the period only before step N + p i, where i is the index at
which the progression leaves the strip, computed by the Archimedean
property. So the period already fails before that step, and searching
the steps from N finds where. `}
def PeriodicUpTo (p N K : Nat) : Type
  ≔ (m : Nat) → Le (suc. m) K
    → Id Tile (fib_word (nat_add p (nat_add N m))) (fib_word (nat_add N m))

def periodic_shift_upto (p N K : Nat) (per : PeriodicUpTo p N K) (m : Nat)
  (h : Le m K)
  : Id (Prod Nat Nat) (walk_point (nat_add p (nat_add N m)))
      (np_add (period_vector p N) (walk_point (nat_add N m)))
  ≔ match m [
| zero. ↦ period_base p N
| suc. m ↦
    let n ≔ nat_add N m in
    let d ≔ period_vector p N in
    let P ≔ walk_point n in
    let Q ≔ walk_point (nat_add p n) in
    calc
      move (Q .fst) (Q .snd) (fib_word (nat_add p n))
      = move (Q .fst) (Q .snd) (fib_word n)
          by ap (move (Q .fst) (Q .snd)) (per m h)
      = move (nat_add (d .fst) (P .fst)) (nat_add (d .snd) (P .snd))
          (fib_word n)
          by ap (x ↦ move (x .fst) (x .snd) (fib_word n))
               (periodic_shift_upto p N K per m
                  (le_trans m (suc. m) K (le_suc m) h))
      = np_add d (move (P .fst) (P .snd) (fib_word n))
          by move_shift d (P .fst) (P .snd) (fib_word n) ∎]

def periodic_progression_upto (p N K : Nat) (per : PeriodicUpTo p N K)
  (i : Nat) (h : Le (nat_mul p i) K)
  : Id (Prod Nat Nat) (walk_point (nat_add N (nat_mul p i)))
      (np_add (np_scale i (period_vector p N)) (walk_point N))
  ≔ match i [
| zero. ↦ (
    inv Nat (nat_add zero. (walk_point N .fst)) (walk_point N .fst)
      (nat_add_zero_left (walk_point N .fst)),
    inv Nat (nat_add zero. (walk_point N .snd)) (walk_point N .snd)
      (nat_add_zero_left (walk_point N .snd)))
| suc. i ↦
    let d ≔ period_vector p N in
    let x ≔ nat_mul p i in
    let P ≔ walk_point N in
    let hx : Le x K
      ≔ le_trans x (nat_add x p) K (le_add_right x x p (le_refl x)) h in
    calc
      walk_point (nat_add N (nat_add x p))
      = walk_point (nat_add p (nat_add N x))
          by ap walk_point
               (cat Nat (nat_add N (nat_add x p)) (nat_add (nat_add N x) p)
                  (nat_add p (nat_add N x))
                  (inv Nat (nat_add (nat_add N x) p)
                     (nat_add N (nat_add x p)) (nat_add_assoc N x p))
                  (nat_add_comm (nat_add N x) p))
      = np_add d (walk_point (nat_add N x))
          by periodic_shift_upto p N K per x hx
      = np_add d (np_add (np_scale i d) P)
          by ap (np_add d) (periodic_progression_upto p N K per i hx)
      = np_add (np_scale (suc. i) d) P
          by (nat_add_swap_assoc (d .fst) (nat_mul (d .fst) i) (P .fst),
              nat_add_swap_assoc (d .snd) (nat_mul (d .snd) i) (P .snd)) ∎]

def period_nonzero (p N : Nat)
  : Not
      (Id Nat
         (nat_add (period_vector (suc. p) N .fst)
            (period_vector (suc. p) N .snd)) zero.)
  ≔ z ↦
    no_suc_eq_zero p
      (cat Nat (suc. p)
         (nat_add (period_vector (suc. p) N .fst)
            (period_vector (suc. p) N .snd)) zero.
         (inv Nat
            (nat_add (period_vector (suc. p) N .fst)
               (period_vector (suc. p) N .snd)) (suc. p)
            (period_vector_sum (suc. p) N)) z)

{` The drift of the period vector, and the number of steps after N
within which the period must fail. `}
def period_drift (p N : Nat)
  : Sum
      (PhiLt (zero., period_vector (suc. p) N .snd)
         (period_vector (suc. p) N .fst, zero.))
      (PhiLt (period_vector (suc. p) N .fst, zero.)
         (zero., period_vector (suc. p) N .snd))
  ≔ drift (period_vector (suc. p) N .fst) (period_vector (suc. p) N .snd)
      (period_nonzero p N)

def failure_bound (p N : Nat) : Nat
  ≔ nat_mul (suc. p)
      (drift_index (period_vector (suc. p) N .fst)
         (period_vector (suc. p) N .snd) (walk_point N .fst)
         (walk_point N .snd) (period_drift p N))

def bounded_absurd (p N : Nat)
  (per : PeriodicUpTo (suc. p) N (failure_bound p N))
  : Empty
  ≔
  let d ≔ period_vector (suc. p) N in
  let P ≔ walk_point N in
  let i
    ≔ drift_index (d .fst) (d .snd) (P .fst) (P .snd) (period_drift p N) in
  leaves_at (d .fst) (d .snd) (P .fst) (P .snd) (period_drift p N)
    (tr (Prod Nat Nat) (q ↦ Strip (q .fst) (q .snd))
       (walk_point (nat_add N (nat_mul (suc. p) i)))
       (np_add (np_scale i d) P)
       (periodic_progression_upto (suc. p) N (failure_bound p N) per i
          (le_refl (failure_bound p N)))
       (walk_point_strip (nat_add N (nat_mul (suc. p) i))))

{` A decidable property of the numbers below K either fails at one of
them or holds at all of them. `}
def extend_below (K : Nat) (P : Nat → Type)
  (g : (m : Nat) → Le (suc. m) K → P m) (pk : P K) (m : Nat) (h : Le m K)
  : P m
  ≔ match le_dec (suc. m) K [
| inl. lt ↦ g m lt
| inr. nl ↦
    tr Nat P K m (le_antisym K m (lt_from_not_le (suc. m) K nl) h) pk]

def search_below (K : Nat) (P : Nat → Type)
  (dec : (m : Nat) → Sum (P m) (Not (P m)))
  : Sum (Pair Nat (m ↦ Prod (Le (suc. m) K) (Not (P m))))
      ((m : Nat) → Le (suc. m) K → P m)
  ≔ match K [
| zero. ↦ inr. (m h ↦ absurd (P m) h)
| suc. K ↦ match search_below K P dec [
  | inl. f ↦
      inl.
        (f .fst,
         (le_trans (suc. (f .fst)) K (suc. K) (f .snd .fst) (le_suc K),
          f .snd .snd))
  | inr. g ↦ match dec K [
    | inl. pk ↦ inr. (m h ↦ extend_below K P g pk m h)
    | inr. nk ↦ inl. (K, (le_refl K, nk))]]]

{` For every proposed period p ≥ 1 and every N, a position n ≥ N with
w (n + p) ≠ w n. With N = 0 this is the constructive form of
nonperiodicity: every proposed period fails somewhere. `}
def period_fails (p N : Nat)
  : Pair Nat
      (n ↦
       Prod (Le N n)
         (Not (Id Tile (fib_word (nat_add (suc. p) n)) (fib_word n))))
  ≔ match
      search_below (failure_bound p N)
        (m ↦
         Id Tile (fib_word (nat_add (suc. p) (nat_add N m)))
           (fib_word (nat_add N m)))
        (m ↦
         tile_dec (fib_word (nat_add (suc. p) (nat_add N m)))
           (fib_word (nat_add N m))) [
| inl. f ↦ (
    nat_add N (f .fst),
    (le_add_right N N (f .fst) (le_refl N), f .snd .snd))
| inr. g ↦
    absurd
      (Pair Nat
         (n ↦
          Prod (Le N n)
            (Not (Id Tile (fib_word (nat_add (suc. p) n)) (fib_word n)))))
      (bounded_absurd p N g)]

def stream_period_fails (p N : Nat)
  : Pair Nat
      (n ↦
       Prod (Le N n)
         (Not
            (Id Tile (nth Tile fib_stream (nat_add (suc. p) n))
               (nth Tile fib_stream n))))
  ≔
  let f ≔ period_fails p N in
  (f .fst,
   (f .snd .fst,
    e ↦
      f
        .snd
        .snd
          (calc
             fib_word (nat_add (suc. p) (f .fst))
             = nth Tile fib_stream (nat_add (suc. p) (f .fst))
                 by ← nth_fib_stream (nat_add (suc. p) (f .fst))
             = nth Tile fib_stream (f .fst)
                 by e
             = fib_word (f .fst)
                 by nth_fib_stream (f .fst) ∎)))

{` The search finds the first failure. Period 1 fails at once, period 5
first fails at position 6, period 8 at 11 and period 13 at 19. `}
def period_one_fails : Id Nat (period_fails zero. zero. .fst) zero.
  ≔ refl _

def period_five_fails : Id Nat (period_fails 4 zero. .fst) 6 ≔ refl _

def period_eight_fails : Id Nat (period_fails 7 zero. .fst) 11 ≔ refl _

def period_thirteen_fails : Id Nat (period_fails 12 zero. .fst) 19 ≔ refl _
