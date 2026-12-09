{` Stabilisation on any finite graph with a sink: the least action
principle, and termination when every vertex has a path to the sink.

chip_firing.ny shows that two legal sequences from c that end in stable
configurations topple each vertex equally often and end at the same
configuration. This file shows when such a sequence exists and how its
toppling counts compare with every other way of stabilising c.

The least action principle. Firing a vector v ∈ ℕⁿ, legally or not,
takes c to c - Δv, which may have negative entries; v is stabilising for
c when c - Δv is stable. Every legal sequence from c topples each vertex
at most as often as v says. The toppling counts of a legal sequence that
ends in a stable configuration are themselves stabilising, so they are
the least stabilising vector, and c has such a sequence exactly when it
has a stabilising vector.

Termination. If every vertex has a path to the sink, then no legal
sequence from c is longer than a bound computed from c and the paths, so
toppling the first vertex that can topple, again and again, ends in a
stable configuration. Every configuration then has a stabilisation, the
same whichever legal sequence reaches it.

Stabilisation and addition. When the sink is global, stab is constant
along legal sequences and fixes the stable configurations, and
stab (stab c + d) = stab (c + d); every vertex has an edge, so the
configuration with no grains is stable. critical_group.ny uses these to
make the stable configurations a commutative monoid.

The integer vector c - Δv is not formed: it is the difference
(c + A·v) - D·v of two configurations. Every recursion is structural, on
a natural number or a list. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/list"
import "chip_firing"

{` A difference p - m of two configurations can topple at k when it holds
at least degree k grains there, that is degree k + m k ≤ p k; it is
stable when it can topple nowhere. A configuration c is the difference
c - 0. `}
def StableDifference (n : Nat) (G : Graph n) (p m : Config n) : Type
  ≔ (k : Fin n) → Le (nat_add (degree n G k) (m k)) (p k) → Empty

{` Firing v ∈ ℕⁿ, legally or not, takes c to c - Δv, that is to the
difference (c + A·v) - D·v. The vector v is stabilising for c when
c - Δv is stable. `}
def StabilisingVector (n : Nat) (G : Graph n) (c : Config n)
  (v : Fin n → Nat)
  : Type
  ≔ StableDifference n G (vadd n c (adj_apply n G v)) (deg_apply n G v)

{` If c can topple at i and v + eᵢ is stabilising for c, then v is
stabilising for the configuration after toppling i: firing v + eᵢ from c
and firing v after the toppling reach the same difference. `}
def stabilising_after_topple (n : Nat) (G : Graph n) (c : Config n)
  (i : Fin n) (h : CanTopple n G c i) (v : Fin n → Nat)
  (s : StabilisingVector n G c (vadd n v (point n i 1)))
  : StabilisingVector n G (topple n G i c) v
  ≔ k t ↦
  let e : Fin n → Nat ≔ point n i 1 in
  let pk : Nat ≔ point n i (degree n G i) k in
  s k
    (le_from_id (nat_add (nat_add (degree n G k) (deg_apply n G v k)) pk)
       (nat_add (degree n G k) (deg_apply n G (vadd n v e) k))
       (nat_add (c k) (adj_apply n G (vadd n v e) k))
       (calc
          nat_add (nat_add (degree n G k) (deg_apply n G v k)) pk
          = nat_add (degree n G k) (nat_add (deg_apply n G v k) pk)
              by nat_add_assoc (degree n G k) (deg_apply n G v k) pk
          = nat_add (degree n G k)
              (nat_add (deg_apply n G v k) (deg_apply n G e k))
              by ← ap
                     (x ↦
                      nat_add (degree n G k)
                        (nat_add (deg_apply n G v k) x))
                     (point_mul n i (degree n G) k)
          = nat_add (degree n G k) (deg_apply n G (vadd n v e) k)
              by ← ap (nat_add (degree n G k))
                     (nat_mul_add_right (v k) (e k) (degree n G k)) ∎)
       (le_from_id_upper
          (nat_add (nat_add (degree n G k) (deg_apply n G v k)) pk)
          (nat_add (nat_add (topple n G i c k) (adj_apply n G v k)) pk)
          (nat_add (c k) (adj_apply n G (vadd n v e) k))
          (calc
             nat_add (nat_add (topple n G i c k) (adj_apply n G v k)) pk
             = nat_add (nat_add (topple n G i c k) pk) (adj_apply n G v k)
                 by nat_add_right_comm (topple n G i c k)
                      (adj_apply n G v k) pk
             = nat_add (nat_add (c k) (G .edge i k)) (adj_apply n G v k)
                 by ← ap (x ↦ nat_add x (adj_apply n G v k))
                        (happly (Fin n) Nat (vadd n c (G .edge i))
                           (vadd n (topple n G i c)
                              (point n i (degree n G i)))
                           (topple_exchange n G i c h) k)
             = nat_add (c k) (nat_add (G .edge i k) (adj_apply n G v k))
                 by nat_add_assoc (c k) (G .edge i k) (adj_apply n G v k)
             = nat_add (c k) (nat_add (adj_apply n G v k) (G .edge i k))
                 by ap (nat_add (c k))
                      (nat_add_comm (G .edge i k) (adj_apply n G v k))
             = nat_add (c k)
                 (nat_add (adj_apply n G v k) (adj_apply n G e k))
                 by ← ap
                        (x ↦ nat_add (c k) (nat_add (adj_apply n G v k) x))
                        (fin_sum_point_mul n i (j ↦ G .edge j k))
             = nat_add (c k) (adj_apply n G (vadd n v e) k)
                 by ← ap (nat_add (c k))
                        (happly (Fin n) Nat (adj_apply n G (vadd n v e))
                           (vadd n (adj_apply n G v) (adj_apply n G e))
                           (adj_apply_add n G v e) k) ∎)
          (add_le_add_right (nat_add (degree n G k) (deg_apply n G v k))
             (nat_add (topple n G i c k) (adj_apply n G v k)) pk t)))

{` A vector that is stabilising for c is positive at every vertex that
can topple in c: firing nothing there leaves at least degree i grains. `}
def no_stabilising_zero (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (h : CanTopple n G c i) (v : Fin n → Nat) (s : StabilisingVector n G c v)
  (p : Id Nat (v i) zero.)
  : Empty
  ≔ s i
      (le_from_id (degree n G i)
         (nat_add (degree n G i) (deg_apply n G v i))
         (nat_add (c i) (adj_apply n G v i))
         (ap (nat_add (degree n G i))
            (inv Nat (deg_apply n G v i) zero.
               (cat Nat (deg_apply n G v i) (nat_mul zero. (degree n G i))
                  zero. (ap (x ↦ nat_mul x (degree n G i)) p)
                  (nat_mul_zero_left (degree n G i)))))
         (le_add_right (degree n G i) (c i) (adj_apply n G v i) h))

def least_action_step (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (w : List (Fin n)) (h : CanTopple n G c i) (v : Fin n → Nat)
  (s : StabilisingVector n G c v)
  (ih : (v' : Fin n → Nat) → StabilisingVector n G (topple n G i c) v'
        → VecLe n (count_vector n w) v') (m : Nat) (p : Id Nat (v i) m)
  : VecLe n (count_vector n (cons. i w)) v
  ≔ match m [
| zero. ↦ match no_stabilising_zero n G c i h v s p [ ]
| suc. m ↦
    let v' : Fin n → Nat ≔ update Nat n i m v in
    let e : Id (Fin n → Nat) (vadd n v' (point n i 1)) v
      ≔ funext (Fin n) Nat (vadd n v' (point n i 1)) v
          (k ↦ update_add_point n i m 1 v (inv Nat (v i) (suc. m) p) k) in
    let r : VecLe n (count_vector n w) v'
      ≔ ih v'
          (stabilising_after_topple n G c i h v'
             (tr (Fin n → Nat) (StabilisingVector n G c) v
                (vadd n v' (point n i 1))
                (inv (Fin n → Nat) (vadd n v' (point n i 1)) v e) s)) in
    (r .fst,
     calc
       v
       = vadd n v' (point n i 1)
           by ← e
       = vadd n (vadd n (count_vector n w) (r .fst)) (point n i 1)
           by ap (x ↦ vadd n x (point n i 1)) (r .snd)
       = vadd n (point n i 1) (vadd n (count_vector n w) (r .fst))
           by vadd_comm n (vadd n (count_vector n w) (r .fst))
                (point n i 1)
       = vadd n (vadd n (point n i 1) (count_vector n w)) (r .fst)
           by ← vadd_assoc n (point n i 1) (count_vector n w) (r .fst) ∎)]

{` The least action principle, in the strong form of Fey, Levine and
Peres: every legal sequence from c topples each vertex at most as often
as any stabilising vector for c says, legal or not. `}
def least_action (n : Nat) (G : Graph n) (c : Config n) (v : Fin n → Nat)
  (w : List (Fin n)) (l : Legal n G c w) (s : StabilisingVector n G c v)
  : VecLe n (count_vector n w) v
  ≔ match w [
| nil. ↦ (v, inv (Fin n → Nat) (vadd n (vzero n) v) v (vadd_zero_left n v))
| cons. i w ↦
    least_action_step n G c i w (l .fst) v s
      (v' s' ↦ least_action n G (topple n G i c) v' w (l .snd) s') (v i)
      (refl (v i))]

{` The toppling counts of a legal sequence that ends in a stable
configuration are stabilising: firing them reaches the endpoint, which
is stable. `}
def stabilising_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  (h : Stable n G (endpoint n G c w))
  : StabilisingVector n G c (count_vector n w)
  ≔ k t ↦
    h k
      (le_from_add_le_add_right (deg_apply n G (count_vector n w) k)
         (degree n G k) (endpoint n G c w k)
         (le_from_id_upper
            (nat_add (degree n G k) (deg_apply n G (count_vector n w) k))
            (vadd n c (adj_apply n G (count_vector n w)) k)
            (nat_add (endpoint n G c w k)
               (deg_apply n G (count_vector n w) k))
            (happly (Fin n) Nat
               (vadd n c (adj_apply n G (count_vector n w)))
               (vadd n (endpoint n G c w)
                  (deg_apply n G (count_vector n w)))
               (laplacian_from_legal n G c w l) k) t))

{` A stabilisation of c is a legal sequence from c that ends in a stable
configuration. Its toppling counts are the least stabilising vector for
c. `}
def Stabilisation (n : Nat) (G : Graph n) (c : Config n) : Type
  ≔ Pair (List (Fin n))
      (w ↦ Prod (Legal n G c w) (Stable n G (endpoint n G c w)))

def least_stabilising_from_stabilisation (n : Nat) (G : Graph n)
  (c : Config n) (st : Stabilisation n G c)
  : Prod (StabilisingVector n G c (count_vector n (st .fst)))
      ((v : Fin n → Nat) → StabilisingVector n G c v
       → VecLe n (count_vector n (st .fst)) v)
  ≔ (
  stabilising_from_legal_stable n G c (st .fst) (st .snd .fst)
    (st .snd .snd),
  v s ↦ least_action n G c v (st .fst) (st .snd .fst) s)

{` Stabilising by toppling the first vertex that can topple, with fuel k:
the result is legal, and it ends in a stable configuration unless it has
used all its fuel. `}
def Run (n : Nat) (G : Graph n) (c : Config n) (k : Nat) : Type
  ≔ Pair (List (Fin n))
      (w ↦
       Prod (Legal n G c w)
         (Sum (Stable n G (endpoint n G c w)) (Id Nat (length (Fin n) w) k)))

def find_topple (n : Nat) (G : Graph n) (c : Config n)
  : Sum (Pair (Fin n) (CanTopple n G c)) (Stable n G c)
  ≔ fin_search n (CanTopple n G c) (i ↦ le_dec (degree n G i) (c i))

def run_tail (A : Type) (m k : Nat) (s : Sum A (Id Nat m k))
  : Sum A (Id Nat (suc. m) (suc. k))
  ≔ match s [ inl. a ↦ inl. a | inr. e ↦ inr. (suc. e) ]

def run_cons (n : Nat) (G : Graph n) (c : Config n) (k : Nat) (i : Fin n)
  (h : CanTopple n G c i) (r : Run n G (topple n G i c) k)
  : Run n G c (suc. k)
  ≔ (
  cons. i (r .fst),
  ((h, r .snd .fst),
   run_tail (Stable n G (endpoint n G (topple n G i c) (r .fst)))
     (length (Fin n) (r .fst)) k (r .snd .snd)))

def run_step (n : Nat) (G : Graph n) (c : Config n) (k : Nat)
  (ih : (i : Fin n) → Run n G (topple n G i c) k)
  (s : Sum (Pair (Fin n) (CanTopple n G c)) (Stable n G c))
  : Run n G c (suc. k)
  ≔ match s [
| inl. f ↦ run_cons n G c k (f .fst) (f .snd) (ih (f .fst))
| inr. h ↦ (nil., ((), inl. h))]

def run (n : Nat) (G : Graph n) (c : Config n) (k : Nat) : Run n G c k
  ≔ match k [
| zero. ↦ (nil., ((), inr. (refl zero.)))
| suc. k ↦
    run_step n G c k (i ↦ run n G (topple n G i c) k) (find_topple n G c)]

{` If no legal sequence from c is longer than L, a run with fuel L + 1
cannot use all its fuel, so it ends in a stable configuration. `}
def stable_from_run (A : Type) (L m : Nat) (s : Sum A (Id Nat m (suc. L)))
  (b : Le m L)
  : A
  ≔ match s [
| inl. a ↦ a
| inr. e ↦ match no_suc_le_self L (le_from_id m (suc. L) L e b) [ ]]

def stabilisation_from_run (n : Nat) (G : Graph n) (c : Config n) (L : Nat)
  (b : (w : List (Fin n)) → Legal n G c w → Le (length (Fin n) w) L)
  (r : Run n G c (suc. L))
  : Stabilisation n G c
  ≔ (
  r .fst,
  (r .snd .fst,
   stable_from_run (Stable n G (endpoint n G c (r .fst))) L
     (length (Fin n) (r .fst)) (r .snd .snd) (b (r .fst) (r .snd .fst))))

def stabilisation_from_bound (n : Nat) (G : Graph n) (c : Config n)
  (L : Nat)
  (b : (w : List (Fin n)) → Legal n G c w → Le (length (Fin n) w) L)
  : Stabilisation n G c
  ≔ stabilisation_from_run n G c L b (run n G c (suc. L))

{` So c has a stabilisation exactly when it has a stabilising vector v:
by the least action principle no legal sequence from c is longer than
the sum of the entries of v. `}
def length_le_from_vec_le (n : Nat) (w : List (Fin n)) (v : Fin n → Nat)
  (r : VecLe n (count_vector n w) v)
  : Le (length (Fin n) w) (fin_sum n v)
  ≔ le_from_id_upper (length (Fin n) w)
      (nat_add (length (Fin n) w) (fin_sum n (r .fst))) (fin_sum n v)
      (calc
         nat_add (length (Fin n) w) (fin_sum n (r .fst))
         = nat_add (fin_sum n (count_vector n w)) (fin_sum n (r .fst))
             by ← ap (x ↦ nat_add x (fin_sum n (r .fst)))
                    (fin_sum_count_vector n w)
         = fin_sum n (vadd n (count_vector n w) (r .fst))
             by ← fin_sum_add n (count_vector n w) (r .fst)
         = fin_sum n v
             by ← ap (fin_sum n) (r .snd) ∎)
      (le_add_right (length (Fin n) w) (length (Fin n) w)
         (fin_sum n (r .fst)) (le_refl (length (Fin n) w)))

def stabilisation_from_stabilising (n : Nat) (G : Graph n) (c : Config n)
  (v : Fin n → Nat) (s : StabilisingVector n G c v)
  : Stabilisation n G c
  ≔ stabilisation_from_bound n G c (fin_sum n v)
      (w l ↦ length_le_from_vec_le n w v (least_action n G c v w l s))

def stabilising_from_stabilisation (n : Nat) (G : Graph n) (c : Config n)
  (st : Stabilisation n G c)
  : Pair (Fin n → Nat) (StabilisingVector n G c)
  ≔ (
  count_vector n (st .fst),
  stabilising_from_legal_stable n G c (st .fst) (st .snd .fst)
    (st .snd .snd))

{` Grains. A toppling at i sends sink i grains to the sink and keeps the
rest, so along a legal sequence the grains at the end and the grains
sent to the sink add up to the grains at the start. `}
def sent_to_sink (n : Nat) (G : Graph n) (w : List (Fin n)) : Nat
  ≔ match w [
| nil. ↦ zero.
| cons. i w ↦ nat_add (G .sink i) (sent_to_sink n G w)]

def total_from_topple (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (h : CanTopple n G c i)
  : Id Nat (fin_sum n c) (nat_add (fin_sum n (topple n G i c)) (G .sink i))
  ≔ nat_add_cancel_right (fin_sum n (G .edge i)) (fin_sum n c)
      (nat_add (fin_sum n (topple n G i c)) (G .sink i))
      (calc
         nat_add (fin_sum n c) (fin_sum n (G .edge i))
         = fin_sum n (vadd n c (G .edge i))
             by ← fin_sum_add n c (G .edge i)
         = fin_sum n (vadd n (topple n G i c) (point n i (degree n G i)))
             by ap (fin_sum n) (topple_exchange n G i c h)
         = nat_add (fin_sum n (topple n G i c))
             (fin_sum n (point n i (degree n G i)))
             by fin_sum_add n (topple n G i c) (point n i (degree n G i))
         = nat_add (fin_sum n (topple n G i c))
             (nat_add (fin_sum n (G .edge i)) (G .sink i))
             by ap (nat_add (fin_sum n (topple n G i c)))
                  (fin_sum_point n i (degree n G i))
         = nat_add
             (nat_add (fin_sum n (topple n G i c)) (fin_sum n (G .edge i)))
             (G .sink i)
             by ← nat_add_assoc (fin_sum n (topple n G i c))
                    (fin_sum n (G .edge i)) (G .sink i)
         = nat_add (nat_add (fin_sum n (topple n G i c)) (G .sink i))
             (fin_sum n (G .edge i))
             by nat_add_right_comm (fin_sum n (topple n G i c))
                  (fin_sum n (G .edge i)) (G .sink i) ∎)

def total_from_legal (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  : Id Nat (fin_sum n c)
      (nat_add (fin_sum n (endpoint n G c w)) (sent_to_sink n G w))
  ≔ match w [
| nil. ↦ refl (fin_sum n c)
| cons. i w ↦ calc
    fin_sum n c
    = nat_add (fin_sum n (topple n G i c)) (G .sink i)
        by total_from_topple n G c i (l .fst)
    = nat_add
        (nat_add (fin_sum n (endpoint n G (topple n G i c) w))
           (sent_to_sink n G w)) (G .sink i)
        by ap (x ↦ nat_add x (G .sink i))
             (total_from_legal n G (topple n G i c) w (l .snd))
    = nat_add (fin_sum n (endpoint n G (topple n G i c) w))
        (nat_add (sent_to_sink n G w) (G .sink i))
        by nat_add_assoc (fin_sum n (endpoint n G (topple n G i c) w))
             (sent_to_sink n G w) (G .sink i)
    = nat_add (fin_sum n (endpoint n G (topple n G i c) w))
        (nat_add (G .sink i) (sent_to_sink n G w))
        by ap (nat_add (fin_sum n (endpoint n G (topple n G i c) w)))
             (nat_add_comm (sent_to_sink n G w) (G .sink i)) ∎]

{` Bounds on toppling counts. Let N be the number of grains of c and u
the toppling counts of a legal sequence from c. A vertex x with an edge
to the sink sends a grain there at each of its topplings, so u x ≤ N. A
vertex x with an edge to y sends a grain to y at each of its topplings,
and y ends with at most N grains after giving away degree y grains at
each of its own, so u x ≤ N + u y · degree y. `}
def count_le_sent_to_sink (n : Nat) (G : Graph n) (x : Fin n)
  (h : Le 1 (G .sink x)) (w : List (Fin n))
  : Le (count_vector n w x) (sent_to_sink n G w)
  ≔ match w [
| nil. ↦ ()
| cons. i w ↦
    add_le_add (point n i 1 x) (G .sink i) (count_vector n w x)
      (sent_to_sink n G w) (point_le n i x 1 (G .sink) h)
      (count_le_sent_to_sink n G x h w)]

def entry_le_total_from_legal (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w) (k : Fin n)
  : Le (endpoint n G c w k) (fin_sum n c)
  ≔ le_trans (endpoint n G c w k) (fin_sum n (endpoint n G c w))
      (fin_sum n c) (le_fin_sum n (endpoint n G c w) k)
      (le_from_id_upper (fin_sum n (endpoint n G c w))
         (nat_add (fin_sum n (endpoint n G c w)) (sent_to_sink n G w))
         (fin_sum n c)
         (inv Nat (fin_sum n c)
            (nat_add (fin_sum n (endpoint n G c w)) (sent_to_sink n G w))
            (total_from_legal n G c w l))
         (le_add_right (fin_sum n (endpoint n G c w))
            (fin_sum n (endpoint n G c w)) (sent_to_sink n G w)
            (le_refl (fin_sum n (endpoint n G c w)))))

def count_le_from_sink (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w) (x : Fin n) (h : Le 1 (G .sink x))
  : Le (count_vector n w x) (fin_sum n c)
  ≔ le_trans (count_vector n w x) (sent_to_sink n G w) (fin_sum n c)
      (count_le_sent_to_sink n G x h w)
      (le_from_id_upper (sent_to_sink n G w)
         (nat_add (fin_sum n (endpoint n G c w)) (sent_to_sink n G w))
         (fin_sum n c)
         (inv Nat (fin_sum n c)
            (nat_add (fin_sum n (endpoint n G c w)) (sent_to_sink n G w))
            (total_from_legal n G c w l))
         (le_add_left (fin_sum n (endpoint n G c w)) (sent_to_sink n G w)))

def count_le_from_edge (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w) (x y : Fin n)
  (h : Le 1 (G .edge x y))
  : Le (count_vector n w x)
      (nat_add (fin_sum n c) (nat_mul (count_vector n w y) (degree n G y)))
  ≔
  let u : Fin n → Nat ≔ count_vector n w in
  let d : Config n ≔ endpoint n G c w in
  le_trans (u x) (nat_add (d y) (deg_apply n G u y))
    (nat_add (fin_sum n c) (nat_mul (u y) (degree n G y)))
    (le_trans (u x) (adj_apply n G u y) (nat_add (d y) (deg_apply n G u y))
       (le_trans (u x) (nat_mul (u x) (G .edge x y)) (adj_apply n G u y)
          (le_mul_from_pos_right (u x) (G .edge x y) h)
          (le_fin_sum n (i ↦ nat_mul (u i) (G .edge i y)) x))
       (le_from_id_upper (adj_apply n G u y)
          (nat_add (c y) (adj_apply n G u y))
          (nat_add (d y) (deg_apply n G u y))
          (happly (Fin n) Nat (vadd n c (adj_apply n G u))
             (vadd n d (deg_apply n G u)) (laplacian_from_legal n G c w l)
             y) (le_add_left (c y) (adj_apply n G u y))))
    (add_le_add_right (d y) (fin_sum n c) (deg_apply n G u y)
       (entry_le_total_from_legal n G c w l y))

{` Paths to the sink. A path from x lists the vertices it visits after x:
each step follows at least one edge, and the last vertex, or x itself if
the list is empty, has an edge to the sink. Along a path the bounds above
compose into a bound on the toppling count of x. `}
def PathToSink (n : Nat) (G : Graph n) (x : Fin n) (p : List (Fin n))
  : Type
  ≔ match p [
| nil. ↦ Le 1 (G .sink x)
| cons. y p ↦ Prod (Le 1 (G .edge x y)) (PathToSink n G y p)]

def SinkReachable (n : Nat) (G : Graph n) : Type
  ≔ (x : Fin n) → Pair (List (Fin n)) (PathToSink n G x)

{` When the sink is global, every vertex has an edge: the first step of
its path to the sink. So its degree is positive, a vertex with no grains
cannot topple, and the configuration with no grains is stable. `}
def degree_pos_from_path (n : Nat) (G : Graph n) (x : Fin n)
  (p : List (Fin n)) (h : PathToSink n G x p)
  : Le 1 (degree n G x)
  ≔ match p [
| nil. ↦
    le_trans 1 (G .sink x) (degree n G x) h
      (le_add_left (fin_sum n (G .edge x)) (G .sink x))
| cons. y p ↦
    le_trans 1 (G .edge x y) (degree n G x) (h .fst)
      (le_add_right (G .edge x y) (fin_sum n (G .edge x)) (G .sink x)
         (le_fin_sum n (G .edge x) y))]

def stable_zero (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : Stable n G (vzero n)
  ≔ i h ↦
    le_trans 1 (degree n G i) zero.
      (degree_pos_from_path n G i (r i .fst) (r i .snd)) h

def path_bound (n : Nat) (G : Graph n) (N : Nat) (p : List (Fin n)) : Nat
  ≔ match p [
| nil. ↦ N
| cons. y p ↦ nat_add N (nat_mul (path_bound n G N p) (degree n G y))]

def count_le_path_bound (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w) (x : Fin n) (p : List (Fin n))
  (q : PathToSink n G x p)
  : Le (count_vector n w x) (path_bound n G (fin_sum n c) p)
  ≔ match p [
| nil. ↦ count_le_from_sink n G c w l x q
| cons. y p ↦
    le_trans (count_vector n w x)
      (nat_add (fin_sum n c) (nat_mul (count_vector n w y) (degree n G y)))
      (nat_add (fin_sum n c)
         (nat_mul (path_bound n G (fin_sum n c) p) (degree n G y)))
      (count_le_from_edge n G c w l x y (q .fst))
      (add_le_add (fin_sum n c) (fin_sum n c)
         (nat_mul (count_vector n w y) (degree n G y))
         (nat_mul (path_bound n G (fin_sum n c) p) (degree n G y))
         (le_refl (fin_sum n c))
         (mul_le_mul_right (count_vector n w y)
            (path_bound n G (fin_sum n c) p) (degree n G y)
            (count_le_path_bound n G c w l y p (q .snd))))]

{` Termination. If every vertex has a path to the sink, no legal sequence
from c is longer than legal_bound, the sum of the path bounds. `}
def legal_bound (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : Nat
  ≔ fin_sum n (x ↦ path_bound n G (fin_sum n c) (r x .fst))

def length_le_from_reachable (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c : Config n) (w : List (Fin n))
  (l : Legal n G c w)
  : Le (length (Fin n) w) (legal_bound n G r c)
  ≔ le_from_id (fin_sum n (count_vector n w)) (length (Fin n) w)
      (legal_bound n G r c) (fin_sum_count_vector n w)
      (fin_sum_le n (count_vector n w)
         (x ↦ path_bound n G (fin_sum n c) (r x .fst))
         (x ↦ count_le_path_bound n G c w l x (r x .fst) (r x .snd)))

def stabilisation_from_reachable (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c : Config n)
  : Stabilisation n G c
  ≔ stabilisation_from_bound n G c (legal_bound n G r c)
      (w l ↦ length_le_from_reachable n G r c w l)

{` The stabilisation of c, when every vertex has a path to the sink. Every
legal sequence from c that ends in a stable configuration ends at stab
and topples each vertex as often as odometer says, and the odometer is
the least stabilising vector for c. `}
def stab (n : Nat) (G : Graph n) (r : SinkReachable n G) (c : Config n)
  : Config n
  ≔ endpoint n G c (stabilisation_from_reachable n G r c .fst)

def odometer (n : Nat) (G : Graph n) (r : SinkReachable n G) (c : Config n)
  : Fin n → Nat
  ≔ count_vector n (stabilisation_from_reachable n G r c .fst)

def stable_stab (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : Stable n G (stab n G r c)
  ≔ stabilisation_from_reachable n G r c .snd .snd

def stab_from_legal_stable (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n) (w : List (Fin n)) (l : Legal n G c w)
  (h : Stable n G (endpoint n G c w))
  : Id (Config n) (endpoint n G c w) (stab n G r c)
  ≔
  let st : Stabilisation n G c ≔ stabilisation_from_reachable n G r c in
  endpoint_eq_from_legal_stable n G c w (st .fst) l h (st .snd .fst)
    (st .snd .snd)

def odometer_from_legal_stable (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c : Config n) (w : List (Fin n))
  (l : Legal n G c w) (h : Stable n G (endpoint n G c w))
  : Id (Fin n → Nat) (count_vector n w) (odometer n G r c)
  ≔
  let st : Stabilisation n G c ≔ stabilisation_from_reachable n G r c in
  count_eq_from_legal_stable n G c w (st .fst) l h (st .snd .fst)
    (st .snd .snd)

def stabilising_odometer (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : StabilisingVector n G c (odometer n G r c)
  ≔ least_stabilising_from_stabilisation n G c
      (stabilisation_from_reachable n G r c) .fst

def odometer_le_from_stabilising (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c : Config n) (v : Fin n → Nat)
  (s : StabilisingVector n G c v)
  : VecLe n (odometer n G r c) v
  ≔ least_stabilising_from_stabilisation n G c
        (stabilisation_from_reachable n G r c)
      .snd v s

{` Uniqueness. The legal sequences that stabilise c need not form a
proposition: different orders of toppling can give different sequences,
as no_stabilisation_is_prop in triangle_graph.ny shows for two grains at
each vertex of the triangle. Their toppling counts do, once they are
characterised as the least stabilising vector.
A vector that stabilises c and is at most every vector that does is
unique: two such vectors are each at most the other, and the proofs that
a vector stabilises and is least carry no information. So the type
Odometer c of such vectors is a proposition, with maps to and from the
stabilisations of c, and when the sink is global it is contractible,
with centre odometer c: unique existence as homotopy type theory states
it, with no truncation. Hence odometer does not depend on the paths to
the sink from which its bound was computed, and neither does stab, since
every stabilisation ends there. `}
def stabilising_is_prop (n : Nat) (G : Graph n) (c : Config n)
  (v : Fin n → Nat)
  : IsProp (StabilisingVector n G c v)
  ≔ s t ↦ k ⤇ h ⤇ match s k.0 h.0 [ ]

def LeastStabilising (n : Nat) (G : Graph n) (c : Config n)
  (v : Fin n → Nat)
  : Type
  ≔ Prod (StabilisingVector n G c v)
      ((v' : Fin n → Nat) → StabilisingVector n G c v' → (k : Fin n)
       → Le (v k) (v' k))

def least_stabilising_is_prop (n : Nat) (G : Graph n) (c : Config n)
  (v : Fin n → Nat)
  : IsProp (LeastStabilising n G c v)
  ≔ x y ↦ (
  stabilising_is_prop n G c v (x .fst) (y .fst),
  v' ⤇ s ⤇ k ⤇
    le_is_prop_over (v k.0) (v k.1) (refl v k.2) (v'.0 k.0) (v'.1 k.1)
      (v'.2 k.2) (x .snd v'.0 s.0 k.0) (y .snd v'.1 s.1 k.1))

def Odometer (n : Nat) (G : Graph n) (c : Config n) : Type
  ≔ Pair (Fin n → Nat) (LeastStabilising n G c)

def odometer_is_prop (n : Nat) (G : Graph n) (c : Config n)
  : IsProp (Odometer n G c)
  ≔ x y ↦
  let v2 : Id (Fin n → Nat) (x .fst) (y .fst)
    ≔ funext (Fin n) Nat (x .fst) (y .fst)
        (k ↦
         le_antisym (x .fst k) (y .fst k)
           (x .snd .snd (y .fst) (y .snd .fst) k)
           (y .snd .snd (x .fst) (x .snd .fst) k)) in
  (v2,
   is_prop_over (Fin n → Nat) (LeastStabilising n G c)
     (least_stabilising_is_prop n G c) (x .fst) (y .fst) v2 (x .snd)
     (y .snd))

def le_from_vec_le (n : Nat) (u v : Fin n → Nat) (h : VecLe n u v)
  (k : Fin n)
  : Le (u k) (v k)
  ≔ le_from_id_upper (u k) (nat_add (u k) (h .fst k)) (v k)
      (inv Nat (v k) (nat_add (u k) (h .fst k)) (h .snd (refl k)))
      (le_add_right (u k) (u k) (h .fst k) (le_refl (u k)))

def odometer_from_stabilisation (n : Nat) (G : Graph n) (c : Config n)
  (st : Stabilisation n G c)
  : Odometer n G c
  ≔ (
  count_vector n (st .fst),
  (least_stabilising_from_stabilisation n G c st .fst,
   v s k ↦
     le_from_vec_le n (count_vector n (st .fst)) v
       (least_stabilising_from_stabilisation n G c st .snd v s) k))

def stabilisation_from_odometer (n : Nat) (G : Graph n) (c : Config n)
  (o : Odometer n G c)
  : Stabilisation n G c
  ≔ stabilisation_from_stabilising n G c (o .fst) (o .snd .fst)

def odometer_contr (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : Contr (Odometer n G c)
  ≔
  let o : Odometer n G c
    ≔ odometer_from_stabilisation n G c
        (stabilisation_from_reachable n G r c) in
  (centre ≔ o, contract ≔ a ↦ odometer_is_prop n G c a o)

def odometer_eq_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (c : Config n)
  : Id (Fin n → Nat) (odometer n G r0 c) (odometer n G r1 c)
  ≔ odometer_is_prop n G c (odometer_contr n G r0 c .centre)
      (odometer_contr n G r1 c .centre) .fst

def stab_eq_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (c : Config n)
  : Id (Config n) (stab n G r0 c) (stab n G r1 c)
  ≔ stab_from_legal_stable n G r1 c
      (stabilisation_from_reachable n G r0 c .fst)
      (stabilisation_from_reachable n G r0 c .snd .fst)
      (stable_stab n G r0 c)

{` Stabilisation and addition. stab is constant along legal sequences:
a legal sequence from c followed by a stabilising sequence of its
endpoint is a stabilising sequence of c. So stab fixes the stable
configurations, and stab (stab c + d) = stab (c + d): the stabilising
sequence of c stays legal from c + d, and ends at stab c + d. And stab c
lies in the class of c. `}
def stab_endpoint (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n) (w : List (Fin n)) (l : Legal n G c w)
  : Id (Config n) (stab n G r (endpoint n G c w)) (stab n G r c)
  ≔
  let e : Config n ≔ endpoint n G c w in
  let st : Stabilisation n G e ≔ stabilisation_from_reachable n G r e in
  let j
    : Id (Config n) (endpoint n G c (append (Fin n) w (st .fst)))
        (endpoint n G e (st .fst))
    ≔ endpoint_append n G c w (st .fst) in
  calc
    stab n G r e
    = endpoint n G c (append (Fin n) w (st .fst))
        by ← j
    = stab n G r c
        by stab_from_legal_stable n G r c (append (Fin n) w (st .fst))
             (legal_append n G c w (st .fst) l (st .snd .fst))
             (tr (Config n) (Stable n G) (endpoint n G e (st .fst))
                (endpoint n G c (append (Fin n) w (st .fst)))
                (inv (Config n)
                   (endpoint n G c (append (Fin n) w (st .fst)))
                   (endpoint n G e (st .fst)) j) (st .snd .snd)) ∎

def stab_from_stable (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n) (h : Stable n G c)
  : Id (Config n) (stab n G r c) c
  ≔ inv (Config n) c (stab n G r c)
      (stab_from_legal_stable n G r c nil. () h)

def stab_stab_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c d : Config n)
  : Id (Config n) (stab n G r (vadd n (stab n G r c) d))
      (stab n G r (vadd n c d))
  ≔
  let st : Stabilisation n G c ≔ stabilisation_from_reachable n G r c in
  calc
    stab n G r (vadd n (stab n G r c) d)
    = stab n G r (endpoint n G (vadd n c d) (st .fst))
        by ap (stab n G r) (endpoint_add n G c d (st .fst) (st .snd .fst))
    = stab n G r (vadd n c d)
        by stab_endpoint n G r (vadd n c d) (st .fst)
             (legal_add n G c d (st .fst) (st .snd .fst)) ∎

def same_class_stab (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : SameClass n G c (stab n G r c)
  ≔ same_class_from_legal n G c (stabilisation_from_reachable n G r c .fst)
      (stabilisation_from_reachable n G r c .snd .fst)

{` Every vertex of a complete graph has an edge to the sink, so every
configuration on it has a stabilisation. `}
def complete_graph_reachable (n : Nat) : SinkReachable n (complete_graph n)
  ≔ x ↦ (nil., ())

{` A path v0 - v1 - v2 with the sink attached to v0 only, so that v2 is
two edges away from the vertex next to the sink. Three grains at v2
stabilise to one grain at v0 and one at v1, toppling v0 once, v1 three
times and v2 six times; both are computed. `}
def line_edge (i j : Fin 3) : Nat ≔ match i [
| none. ↦ match j [ none. ↦ 0 | some. none. ↦ 1 | some. (some. _) ↦ 0 ]
| some. none. ↦ match j [
  | none. ↦ 1
  | some. none. ↦ 0
  | some. (some. _) ↦ 1]
| some. (some. _) ↦ match j [
  | none. ↦ 0
  | some. none. ↦ 1
  | some. (some. _) ↦ 0]]

def line_sink (i : Fin 3) : Nat ≔ match i [ none. ↦ 1 | some. _ ↦ 0 ]

def line_graph : Graph 3 ≔ (edge ≔ line_edge, sink ≔ line_sink)

def line_reachable : SinkReachable 3 line_graph ≔ x ↦ match x [
| none. ↦ (nil., ())
| some. none. ↦ (cons. none. nil., ((), ()))
| some. (some. none.) ↦ (
    cons. (some. none.) (cons. none. nil.),
    ((), ((), ())))
| some. (some. (some. e)) ↦ match e [ ]]

def line_vector (a b d : Nat) (i : Fin 3) : Nat ≔ match i [
| none. ↦ a
| some. none. ↦ b
| some. (some. _) ↦ d]

def line_stab_example
  : Id (Config 3) (stab 3 line_graph line_reachable (line_vector 0 0 3))
      (line_vector 1 1 0)
  ≔ funext (Fin 3) Nat
      (stab 3 line_graph line_reachable (line_vector 0 0 3))
      (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])

def line_odometer_example
  : Id (Fin 3 → Nat)
      (odometer 3 line_graph line_reachable (line_vector 0 0 3))
      (line_vector 1 3 6)
  ≔ funext (Fin 3) Nat
      (odometer 3 line_graph line_reachable (line_vector 0 0 3))
      (line_vector 1 3 6)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])
