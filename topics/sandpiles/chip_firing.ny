{` Chip-firing on any finite graph with a sink.

A graph on the vertices Fin n has edge i j edges from i to j and sink i
edges from i to the sink; parallel edges and loops are allowed, and
undirected graphs are the symmetric case. Toppling a vertex sends one
grain along each of its edges; it is legal when the vertex holds at least
as many grains as it has edges, its degree. Write D for the diagonal
matrix of degrees and A for the matrix whose entry in row k and column i
is edge i k. The reduced Laplacian is Δ = D - A, and toppling i subtracts
its column Δ eᵢ.

For every graph: toppling is deterministic; two different vertices that
can both topple can topple in either order, with the same result; along
every legal sequence from c to d with toppling counts u, c - d = Δu; the
relation c - d ∈ Δℤⁿ, the cokernel of Δ, is an equivalence relation on
configurations respected by toppling and by addition; two legal
sequences from c that end in stable configurations topple each vertex
equally often and end at the same configuration, while no legal sequence
from c topples any vertex more often than they do; a sequence that is
legal from c stays legal from c + d, ending at its old endpoint plus d;
toppling each vertex i u i times is legal from y + D·u and ends at
y + A·u; and grains added to both sides of the relation cancel. Whether
a stabilising sequence exists depends on the graph: stabilisation.ny
proves that it does when every vertex has a path to the sink, and proves
the least action principle. When the sink is global, critical_group.ny
constructs the quotient by the relation from recurrent configurations.
triangle_graph.ny shows that the triangle of triangle.ny and
triangle_cokernel.ny is an instance, and constructs the quotient for it
as ℤ/3 with the residue, which is isomorphic to the recurrent group.

Configurations are vectors Fin n → Nat, so their identifications are
identifications at every vertex: function extensionality is part of Id,
not an axiom. Every recursion is structural, on a natural number or a
list. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/list"

{` A loop at i returns its grain to i. `}
def Graph (n : Nat) : Type ≔ sig (
  edge : Fin n → Fin n → Nat,
  sink : Fin n → Nat )

def degree (n : Nat) (G : Graph n) (i : Fin n) : Nat
  ≔ nat_add (fin_sum n (G .edge i)) (G .sink i)

def Config (n : Nat) : Type ≔ Fin n → Nat

{` Configurations form a set, as functions into the set Nat. `}
def config_is_set (n : Nat) : IsSet (Config n)
  ≔ fun_is_set (Fin n) Nat nat_is_set

{` Toppling, computed with truncated subtraction so that closed instances
compute. It is legal when the vertex holds at least its degree. `}
def CanTopple (n : Nat) (G : Graph n) (c : Config n) (i : Fin n) : Type
  ≔ Le (degree n G i) (c i)

def topple (n : Nat) (G : Graph n) (i : Fin n) (c : Config n) : Config n
  ≔ k ↦
    nat_add (update Nat n i (nat_sub (c i) (degree n G i)) c k)
      (G .edge i k)

{` A toppling sequence is a list of vertices. It is legal when each
vertex in turn can topple. `}
def Legal (n : Nat) (G : Graph n) (c : Config n) (w : List (Fin n)) : Type
  ≔ match w [
| nil. ↦ Unit
| cons. i w ↦ Prod (CanTopple n G c i) (Legal n G (topple n G i c) w)]

def endpoint (n : Nat) (G : Graph n) (c : Config n) (w : List (Fin n))
  : Config n
  ≔ match w [ nil. ↦ c | cons. i w ↦ endpoint n G (topple n G i c) w ]

def Stable (n : Nat) (G : Graph n) (c : Config n) : Type
  ≔ (i : Fin n) → CanTopple n G c i → Empty

{` Stability is a proposition: its proofs are functions into Empty. `}
def stable_is_prop (n : Nat) (G : Graph n) (c : Config n)
  : IsProp (Stable n G c)
  ≔ h h' ↦ i x ⤇ match h i.0 x.0 [ ]

def legal_from_id (n : Nat) (G : Graph n) (c d : Config n)
  (w : List (Fin n)) (p : Id (Config n) c d) (l : Legal n G c w)
  : Legal n G d w
  ≔ tr (Config n) (x ↦ Legal n G x w) c d p l

{` A legal toppling exchanges degree i grains at i for one grain at the
far end of each edge out of i: c + A eᵢ = topple i c + D eᵢ. `}
def topple_exchange (n : Nat) (G : Graph n) (i : Fin n) (c : Config n)
  (h : CanTopple n G c i)
  : Id (Config n) (vadd n c (G .edge i))
      (vadd n (topple n G i c) (point n i (degree n G i)))
  ≔ funext (Fin n) Nat (vadd n c (G .edge i))
      (vadd n (topple n G i c) (point n i (degree n G i)))
      (k ↦
       calc
         nat_add (c k) (G .edge i k)
         = nat_add
             (nat_add (update Nat n i (nat_sub (c i) (degree n G i)) c k)
                (point n i (degree n G i) k)) (G .edge i k)
             by ← ap (x ↦ nat_add x (G .edge i k))
                    (update_add_point n i (nat_sub (c i) (degree n G i))
                       (degree n G i) c
                       (sub_add_from_le (c i) (degree n G i) h) k)
         = nat_add
             (nat_add (update Nat n i (nat_sub (c i) (degree n G i)) c k)
                (G .edge i k)) (point n i (degree n G i) k)
             by nat_add_right_comm
                  (update Nat n i (nat_sub (c i) (degree n G i)) c k)
                  (point n i (degree n G i) k) (G .edge i k) ∎)

{` Toppling as a relation: c topples at i to d when c = b + D eᵢ and
d = b + A eᵢ for some b. The legal topplings computed by topple are
exactly these, and the relation is deterministic. `}
def Topples (n : Nat) (G : Graph n) (i : Fin n) (c d : Config n) : Type
  ≔ Pair (Config n)
      (b ↦
       Prod (Id (Config n) c (vadd n b (point n i (degree n G i))))
         (Id (Config n) d (vadd n b (G .edge i))))

def topples_from_can_topple (n : Nat) (G : Graph n) (i : Fin n)
  (c : Config n) (h : CanTopple n G c i)
  : Topples n G i c (topple n G i c)
  ≔
  let b : Config n ≔ update Nat n i (nat_sub (c i) (degree n G i)) c in
  (b,
   (funext (Fin n) Nat c (vadd n b (point n i (degree n G i)))
      (k ↦
       inv Nat (nat_add (b k) (point n i (degree n G i) k)) (c k)
         (update_add_point n i (nat_sub (c i) (degree n G i))
            (degree n G i) c (sub_add_from_le (c i) (degree n G i) h) k)),
    refl (topple n G i c)))

def can_topple_from_topples (n : Nat) (G : Graph n) (i : Fin n)
  (c d : Config n) (t : Topples n G i c d)
  : CanTopple n G c i
  ≔ le_from_id_upper (degree n G i) (nat_add (t .fst i) (degree n G i))
      (c i)
      (calc
         nat_add (t .fst i) (degree n G i)
         = nat_add (t .fst i) (point n i (degree n G i) i)
             by ← ap (nat_add (t .fst i))
                    (update_at Nat n i (degree n G i) (_ ↦ zero.))
         = c i
             by ← happly (Fin n) Nat c
                    (vadd n (t .fst) (point n i (degree n G i)))
                    (t .snd .fst) i ∎)
      (le_add_left (t .fst i) (degree n G i))

def id_from_topples (n : Nat) (G : Graph n) (i : Fin n)
  (c d0 d1 : Config n) (t0 : Topples n G i c d0) (t1 : Topples n G i c d1)
  : Id (Config n) d0 d1
  ≔
  let base : Id (Config n) (t0 .fst) (t1 .fst)
    ≔ vadd_cancel_right n (t0 .fst) (t1 .fst) (point n i (degree n G i))
        (calc
           vadd n (t0 .fst) (point n i (degree n G i))
           = c
               by ← t0 .snd .fst
           = vadd n (t1 .fst) (point n i (degree n G i))
               by t1 .snd .fst ∎) in
  calc
    d0
    = vadd n (t0 .fst) (G .edge i)
        by t0 .snd .snd
    = vadd n (t1 .fst) (G .edge i)
        by ap (b ↦ vadd n b (G .edge i)) base
    = d1
        by ← t1 .snd .snd ∎

def topple_from_topples (n : Nat) (G : Graph n) (i : Fin n)
  (c d : Config n) (t : Topples n G i c d)
  : Id (Config n) d (topple n G i c)
  ≔ id_from_topples n G i c d (topple n G i c) t
      (topples_from_can_topple n G i c
         (can_topple_from_topples n G i c d t))

{` The local abelian property. Toppling i does not lower the grains at
any other vertex, so a vertex j ≠ i that could topple still can. Both
orders then end at the same configuration: each adds A eᵢ + A eⱼ and
removes D eᵢ + D eⱼ. `}
def can_topple_after (n : Nat) (G : Graph n) (i j : Fin n) (c : Config n)
  (hj : CanTopple n G c j) (q : Not (Id (Fin n) i j))
  : CanTopple n G (topple n G i c) j
  ≔ le_from_id_upper (degree n G j) (nat_add (c j) (G .edge i j))
      (topple n G i c j)
      (ap (x ↦ nat_add x (G .edge i j))
         (inv Nat (update Nat n i (nat_sub (c i) (degree n G i)) c j) (c j)
            (update_away Nat n i j (nat_sub (c i) (degree n G i)) c q)))
      (le_add_right (degree n G j) (c j) (G .edge i j) hj)

def legal_pair (n : Nat) (G : Graph n) (i j : Fin n) (c : Config n)
  (hi : CanTopple n G c i) (hj : CanTopple n G c j)
  (q : Not (Id (Fin n) i j))
  : Legal n G c (cons. i (cons. j nil.))
  ≔ (hi, (can_topple_after n G i j c hj q, ()))

def topple_twice (n : Nat) (G : Graph n) (i j : Fin n) (c : Config n)
  (hi : CanTopple n G c i) (hj : CanTopple n G c j)
  (q : Not (Id (Fin n) i j))
  : Id (Config n)
      (vadd n
         (vadd n (topple n G j (topple n G i c)) (point n j (degree n G j)))
         (point n i (degree n G i)))
      (vadd n (vadd n c (G .edge i)) (G .edge j))
  ≔ calc
  vadd n
    (vadd n (topple n G j (topple n G i c)) (point n j (degree n G j)))
    (point n i (degree n G i))
  = vadd n (vadd n (topple n G i c) (G .edge j)) (point n i (degree n G i))
      by ← ap (x ↦ vadd n x (point n i (degree n G i)))
             (topple_exchange n G j (topple n G i c)
                (can_topple_after n G i j c hj q))
  = vadd n (vadd n (topple n G i c) (point n i (degree n G i))) (G .edge j)
      by vadd_right_comm n (topple n G i c) (G .edge j)
           (point n i (degree n G i))
  = vadd n (vadd n c (G .edge i)) (G .edge j)
      by ← ap (x ↦ vadd n x (G .edge j)) (topple_exchange n G i c hi) ∎

def topple_comm (n : Nat) (G : Graph n) (i j : Fin n) (c : Config n)
  (hi : CanTopple n G c i) (hj : CanTopple n G c j)
  (q : Not (Id (Fin n) i j))
  : Id (Config n) (topple n G j (topple n G i c))
      (topple n G i (topple n G j c))
  ≔ vadd_cancel_right n (topple n G j (topple n G i c))
      (topple n G i (topple n G j c))
      (vadd n (point n j (degree n G j)) (point n i (degree n G i)))
      (calc
         vadd n (topple n G j (topple n G i c))
           (vadd n (point n j (degree n G j)) (point n i (degree n G i)))
         = vadd n
             (vadd n (topple n G j (topple n G i c))
                (point n j (degree n G j))) (point n i (degree n G i))
             by ← vadd_assoc n (topple n G j (topple n G i c))
                    (point n j (degree n G j)) (point n i (degree n G i))
         = vadd n (vadd n c (G .edge i)) (G .edge j)
             by topple_twice n G i j c hi hj q
         = vadd n (vadd n c (G .edge j)) (G .edge i)
             by vadd_right_comm n c (G .edge i) (G .edge j)
         = vadd n
             (vadd n (topple n G i (topple n G j c))
                (point n i (degree n G i))) (point n j (degree n G j))
             by ← topple_twice n G j i c hj hi (p ↦ q (inv (Fin n) j i p))
         = vadd n (topple n G i (topple n G j c))
             (vadd n (point n i (degree n G i)) (point n j (degree n G j)))
             by vadd_assoc n (topple n G i (topple n G j c))
                  (point n i (degree n G i)) (point n j (degree n G j))
         = vadd n (topple n G i (topple n G j c))
             (vadd n (point n j (degree n G j)) (point n i (degree n G i)))
             by ap (vadd n (topple n G i (topple n G j c)))
                  (vadd_comm n (point n i (degree n G i))
                     (point n j (degree n G j))) ∎)

{` Adding grains. A vertex that can topple still can after grains d are
added, and toppling it then gives the old result plus d: if c = b + D eᵢ
then c + d = (b + d) + D eᵢ. So a sequence that is legal from c is legal
from c + d, and it ends at its endpoint from c plus d. `}
def can_topple_add (n : Nat) (G : Graph n) (c d : Config n) (i : Fin n)
  (h : CanTopple n G c i)
  : CanTopple n G (vadd n c d) i
  ≔ le_add_right (degree n G i) (c i) (d i) h

def topple_add (n : Nat) (G : Graph n) (i : Fin n) (c d : Config n)
  (h : CanTopple n G c i)
  : Id (Config n) (vadd n (topple n G i c) d) (topple n G i (vadd n c d))
  ≔
  let t : Topples n G i c (topple n G i c)
    ≔ topples_from_can_topple n G i c h in
  topple_from_topples n G i (vadd n c d) (vadd n (topple n G i c) d)
    (vadd n (t .fst) d,
     (calc
        vadd n c d
        = vadd n (vadd n (t .fst) (point n i (degree n G i))) d
            by ap (x ↦ vadd n x d) (t .snd .fst)
        = vadd n (vadd n (t .fst) d) (point n i (degree n G i))
            by vadd_right_comm n (t .fst) (point n i (degree n G i)) d ∎,
      calc
        vadd n (topple n G i c) d
        = vadd n (vadd n (t .fst) (G .edge i)) d
            by ap (x ↦ vadd n x d) (t .snd .snd)
        = vadd n (vadd n (t .fst) d) (G .edge i)
            by vadd_right_comm n (t .fst) (G .edge i) d ∎))

def legal_add (n : Nat) (G : Graph n) (c d : Config n) (w : List (Fin n))
  (l : Legal n G c w)
  : Legal n G (vadd n c d) w
  ≔ match w [
| nil. ↦ ()
| cons. i w ↦ (
    can_topple_add n G c d i (l .fst),
    legal_from_id n G (vadd n (topple n G i c) d)
      (topple n G i (vadd n c d)) w (topple_add n G i c d (l .fst))
      (legal_add n G (topple n G i c) d w (l .snd)))]

def endpoint_add (n : Nat) (G : Graph n) (c d : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  : Id (Config n) (vadd n (endpoint n G c w) d)
      (endpoint n G (vadd n c d) w)
  ≔ match w [
| nil. ↦ refl (vadd n c d)
| cons. i w ↦ calc
    vadd n (endpoint n G (topple n G i c) w) d
    = endpoint n G (vadd n (topple n G i c) d) w
        by endpoint_add n G (topple n G i c) d w (l .snd)
    = endpoint n G (topple n G i (vadd n c d)) w
        by ap (x ↦ endpoint n G x w) (topple_add n G i c d (l .fst)) ∎]

{` Joining sequences: u followed by v is legal from c when u is legal from
c and v is legal from the endpoint of u, and it ends where v ends from
there. `}
def legal_append (n : Nat) (G : Graph n) (c : Config n)
  (u v : List (Fin n)) (lu : Legal n G c u)
  (lv : Legal n G (endpoint n G c u) v)
  : Legal n G c (append (Fin n) u v)
  ≔ match u [
| nil. ↦ lv
| cons. i u ↦ (lu .fst, legal_append n G (topple n G i c) u v (lu .snd) lv)]

def endpoint_append (n : Nat) (G : Graph n) (c : Config n)
  (u v : List (Fin n))
  : Id (Config n) (endpoint n G c (append (Fin n) u v))
      (endpoint n G (endpoint n G c u) v)
  ≔ match u [
| nil. ↦ refl (endpoint n G c v)
| cons. i u ↦ endpoint_append n G (topple n G i c) u v]

{` The Laplacian conservation law. Along a sequence, push adds up the
grains sent along edges and pull the grains removed at the toppled
vertices. `}
def push (n : Nat) (G : Graph n) (w : List (Fin n)) : Config n ≔ match w [
| nil. ↦ vzero n
| cons. i w ↦ vadd n (G .edge i) (push n G w)]

def pull (n : Nat) (G : Graph n) (w : List (Fin n)) : Config n ≔ match w [
| nil. ↦ vzero n
| cons. i w ↦ vadd n (point n i (degree n G i)) (pull n G w)]

def conservation_from_legal (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  : Id (Config n) (vadd n c (push n G w))
      (vadd n (endpoint n G c w) (pull n G w))
  ≔ match w [
| nil. ↦ refl _
| cons. i w ↦ calc
    vadd n c (vadd n (G .edge i) (push n G w))
    = vadd n (vadd n c (G .edge i)) (push n G w)
        by ← vadd_assoc n c (G .edge i) (push n G w)
    = vadd n (vadd n (topple n G i c) (point n i (degree n G i)))
        (push n G w)
        by ap (x ↦ vadd n x (push n G w))
             (topple_exchange n G i c (l .fst))
    = vadd n (vadd n (topple n G i c) (push n G w))
        (point n i (degree n G i))
        by vadd_right_comm n (topple n G i c) (point n i (degree n G i))
             (push n G w)
    = vadd n (vadd n (endpoint n G (topple n G i c) w) (pull n G w))
        (point n i (degree n G i))
        by ap (x ↦ vadd n x (point n i (degree n G i)))
             (conservation_from_legal n G (topple n G i c) w (l .snd))
    = vadd n (endpoint n G (topple n G i c) w)
        (vadd n (pull n G w) (point n i (degree n G i)))
        by vadd_assoc n (endpoint n G (topple n G i c) w) (pull n G w)
             (point n i (degree n G i))
    = vadd n (endpoint n G (topple n G i c) w)
        (vadd n (point n i (degree n G i)) (pull n G w))
        by ap (vadd n (endpoint n G (topple n G i c) w))
             (vadd_comm n (pull n G w) (point n i (degree n G i))) ∎]

{` The same law in matrix form. A vector u of toppling counts acts by
A·u, with (A·u) k = Σᵢ u i · edge i k, and by D·u, with
(D·u) k = u k · degree k. The counts of a sequence form count_vector. `}
def adj_apply (n : Nat) (G : Graph n) (u : Fin n → Nat) (k : Fin n) : Nat
  ≔ fin_sum n (i ↦ nat_mul (u i) (G .edge i k))

def deg_apply (n : Nat) (G : Graph n) (u : Fin n → Nat) (k : Fin n) : Nat
  ≔ nat_mul (u k) (degree n G k)

def count_vector (n : Nat) (w : List (Fin n)) : Fin n → Nat ≔ match w [
| nil. ↦ vzero n
| cons. i w ↦ vadd n (point n i 1) (count_vector n w)]

def adj_apply_zero (n : Nat) (G : Graph n)
  : Id (Config n) (adj_apply n G (vzero n)) (vzero n)
  ≔ funext (Fin n) Nat (adj_apply n G (vzero n)) (vzero n)
      (k ↦
       cat Nat (fin_sum n (i ↦ nat_mul zero. (G .edge i k)))
         (fin_sum n (vzero n)) zero.
         (fin_sum_ext n (i ↦ nat_mul zero. (G .edge i k)) (vzero n)
            (i ↦ nat_mul_zero_left (G .edge i k))) (fin_sum_zero n))

def deg_apply_zero (n : Nat) (G : Graph n)
  : Id (Config n) (deg_apply n G (vzero n)) (vzero n)
  ≔ funext (Fin n) Nat (deg_apply n G (vzero n)) (vzero n)
      (k ↦ nat_mul_zero_left (degree n G k))

def adj_apply_add (n : Nat) (G : Graph n) (u v : Fin n → Nat)
  : Id (Config n) (adj_apply n G (vadd n u v))
      (vadd n (adj_apply n G u) (adj_apply n G v))
  ≔ funext (Fin n) Nat (adj_apply n G (vadd n u v))
      (vadd n (adj_apply n G u) (adj_apply n G v))
      (k ↦
       cat Nat
         (fin_sum n (i ↦ nat_mul (nat_add (u i) (v i)) (G .edge i k)))
         (fin_sum n
            (vadd n (i ↦ nat_mul (u i) (G .edge i k))
               (i ↦ nat_mul (v i) (G .edge i k))))
         (nat_add (adj_apply n G u k) (adj_apply n G v k))
         (fin_sum_ext n (i ↦ nat_mul (nat_add (u i) (v i)) (G .edge i k))
            (vadd n (i ↦ nat_mul (u i) (G .edge i k))
               (i ↦ nat_mul (v i) (G .edge i k)))
            (i ↦ nat_mul_add_right (u i) (v i) (G .edge i k)))
         (fin_sum_add n (i ↦ nat_mul (u i) (G .edge i k))
            (i ↦ nat_mul (v i) (G .edge i k))))

def deg_apply_add (n : Nat) (G : Graph n) (u v : Fin n → Nat)
  : Id (Config n) (deg_apply n G (vadd n u v))
      (vadd n (deg_apply n G u) (deg_apply n G v))
  ≔ funext (Fin n) Nat (deg_apply n G (vadd n u v))
      (vadd n (deg_apply n G u) (deg_apply n G v))
      (k ↦ nat_mul_add_right (u k) (v k) (degree n G k))

def push_eq_adj_apply (n : Nat) (G : Graph n) (w : List (Fin n))
  : Id (Config n) (push n G w) (adj_apply n G (count_vector n w))
  ≔ match w [
| nil. ↦
    inv (Config n) (adj_apply n G (vzero n)) (vzero n) (adj_apply_zero n G)
| cons. i w ↦ calc
    vadd n (G .edge i) (push n G w)
    = vadd n (G .edge i) (adj_apply n G (count_vector n w))
        by ap (vadd n (G .edge i)) (push_eq_adj_apply n G w)
    = vadd n (adj_apply n G (point n i 1))
        (adj_apply n G (count_vector n w))
        by ap (x ↦ vadd n x (adj_apply n G (count_vector n w)))
             (funext (Fin n) Nat (G .edge i) (adj_apply n G (point n i 1))
                (k ↦
                 inv Nat (adj_apply n G (point n i 1) k) (G .edge i k)
                   (fin_sum_point_mul n i (j ↦ G .edge j k))))
    = adj_apply n G (vadd n (point n i 1) (count_vector n w))
        by ← adj_apply_add n G (point n i 1) (count_vector n w) ∎]

def pull_eq_deg_apply (n : Nat) (G : Graph n) (w : List (Fin n))
  : Id (Config n) (pull n G w) (deg_apply n G (count_vector n w))
  ≔ match w [
| nil. ↦
    inv (Config n) (deg_apply n G (vzero n)) (vzero n) (deg_apply_zero n G)
| cons. i w ↦ calc
    vadd n (point n i (degree n G i)) (pull n G w)
    = vadd n (point n i (degree n G i)) (deg_apply n G (count_vector n w))
        by ap (vadd n (point n i (degree n G i))) (pull_eq_deg_apply n G w)
    = vadd n (deg_apply n G (point n i 1))
        (deg_apply n G (count_vector n w))
        by ap (x ↦ vadd n x (deg_apply n G (count_vector n w)))
             (funext (Fin n) Nat (point n i (degree n G i))
                (deg_apply n G (point n i 1))
                (k ↦
                 inv Nat (deg_apply n G (point n i 1) k)
                   (point n i (degree n G i) k)
                   (point_mul n i (degree n G) k)))
    = deg_apply n G (vadd n (point n i 1) (count_vector n w))
        by ← deg_apply_add n G (point n i 1) (count_vector n w) ∎]

{` c - d = Δu for every legal sequence from c to d with counts u. `}
def laplacian_from_legal (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  : Id (Config n) (vadd n c (adj_apply n G (count_vector n w)))
      (vadd n (endpoint n G c w) (deg_apply n G (count_vector n w)))
  ≔ calc
  vadd n c (adj_apply n G (count_vector n w))
  = vadd n c (push n G w)
      by ← ap (vadd n c) (push_eq_adj_apply n G w)
  = vadd n (endpoint n G c w) (pull n G w)
      by conservation_from_legal n G c w l
  = vadd n (endpoint n G c w) (deg_apply n G (count_vector n w))
      by ap (vadd n (endpoint n G c w)) (pull_eq_deg_apply n G w) ∎

{` The critical group as the cokernel of the reduced Laplacian. Two
configurations lie in the same class when c - d = Δ(u - v) for some
u, v : ℕⁿ, that is c + A·u + D·v = d + D·u + A·v, so c - d lies in the
image Δℤⁿ. Narya 900e3a0 has no quotient types or higher inductive
types, so the critical group ℤⁿ/Δℤⁿ is not formed as a type: what is
formed is this equivalence relation on configurations. It is
proof-relevant: a witness is a pair (u, v), and (u + w, v + w) witnesses
the same pair of configurations, so SameClass c d need not be a
proposition. With the configurations it is a setoid, a presentation of
the quotient. When the sink is global, critical_group.ny constructs the
quotient of configurations by the relation from recurrent
configurations. `}
def lattice (n : Nat) (G : Graph n) (u v : Fin n → Nat) : Config n
  ≔ vadd n (adj_apply n G u) (deg_apply n G v)

def SameClass (n : Nat) (G : Graph n) (c d : Config n) : Type
  ≔ Pair (Fin n → Nat)
      (u ↦
       Pair (Fin n → Nat)
         (v ↦
          Id (Config n) (vadd n c (lattice n G u v))
            (vadd n d (lattice n G v u))))

def lattice_add (n : Nat) (G : Graph n) (u0 v0 u1 v1 : Fin n → Nat)
  : Id (Config n) (lattice n G (vadd n u0 u1) (vadd n v0 v1))
      (vadd n (lattice n G u0 v0) (lattice n G u1 v1))
  ≔ calc
  vadd n (adj_apply n G (vadd n u0 u1)) (deg_apply n G (vadd n v0 v1))
  = vadd n (vadd n (adj_apply n G u0) (adj_apply n G u1))
      (deg_apply n G (vadd n v0 v1))
      by ap (x ↦ vadd n x (deg_apply n G (vadd n v0 v1)))
           (adj_apply_add n G u0 u1)
  = vadd n (vadd n (adj_apply n G u0) (adj_apply n G u1))
      (vadd n (deg_apply n G v0) (deg_apply n G v1))
      by ap (vadd n (vadd n (adj_apply n G u0) (adj_apply n G u1)))
           (deg_apply_add n G v0 v1)
  = vadd n (vadd n (adj_apply n G u0) (deg_apply n G v0))
      (vadd n (adj_apply n G u1) (deg_apply n G v1))
      by vadd_interchange n (adj_apply n G u0) (adj_apply n G u1)
           (deg_apply n G v0) (deg_apply n G v1) ∎

def same_class_refl (n : Nat) (G : Graph n) (c : Config n)
  : SameClass n G c c
  ≔ (vzero n, (vzero n, refl _))

def same_class_from_id (n : Nat) (G : Graph n) (c d : Config n)
  (p : Id (Config n) c d)
  : SameClass n G c d
  ≔ tr (Config n) (x ↦ SameClass n G c x) c d p (same_class_refl n G c)

def same_class_sym (n : Nat) (G : Graph n) (c d : Config n)
  (s : SameClass n G c d)
  : SameClass n G d c
  ≔ (
  s .snd .fst,
  (s .fst,
   inv (Config n) (vadd n c (lattice n G (s .fst) (s .snd .fst)))
     (vadd n d (lattice n G (s .snd .fst) (s .fst))) (s .snd .snd)))

def same_class_trans (n : Nat) (G : Graph n) (c d e : Config n)
  (s0 : SameClass n G c d) (s1 : SameClass n G d e)
  : SameClass n G c e
  ≔
  let u0 : Fin n → Nat ≔ s0 .fst in
  let v0 : Fin n → Nat ≔ s0 .snd .fst in
  let u1 : Fin n → Nat ≔ s1 .fst in
  let v1 : Fin n → Nat ≔ s1 .snd .fst in
  (vadd n u0 u1,
   (vadd n v0 v1,
    calc
      vadd n c (lattice n G (vadd n u0 u1) (vadd n v0 v1))
      = vadd n c (vadd n (lattice n G u0 v0) (lattice n G u1 v1))
          by ap (vadd n c) (lattice_add n G u0 v0 u1 v1)
      = vadd n (vadd n c (lattice n G u0 v0)) (lattice n G u1 v1)
          by ← vadd_assoc n c (lattice n G u0 v0) (lattice n G u1 v1)
      = vadd n (vadd n d (lattice n G v0 u0)) (lattice n G u1 v1)
          by ap (x ↦ vadd n x (lattice n G u1 v1)) (s0 .snd .snd)
      = vadd n (vadd n d (lattice n G u1 v1)) (lattice n G v0 u0)
          by vadd_right_comm n d (lattice n G v0 u0) (lattice n G u1 v1)
      = vadd n (vadd n e (lattice n G v1 u1)) (lattice n G v0 u0)
          by ap (x ↦ vadd n x (lattice n G v0 u0)) (s1 .snd .snd)
      = vadd n e (vadd n (lattice n G v1 u1) (lattice n G v0 u0))
          by vadd_assoc n e (lattice n G v1 u1) (lattice n G v0 u0)
      = vadd n e (vadd n (lattice n G v0 u0) (lattice n G v1 u1))
          by ap (vadd n e)
               (vadd_comm n (lattice n G v1 u1) (lattice n G v0 u0))
      = vadd n e (lattice n G (vadd n v0 v1) (vadd n u0 u1))
          by ← ap (vadd n e) (lattice_add n G v0 u0 v1 u1) ∎))

{` Classes are respected by addition. `}
def same_class_add (n : Nat) (G : Graph n) (c0 d0 c1 d1 : Config n)
  (s0 : SameClass n G c0 d0) (s1 : SameClass n G c1 d1)
  : SameClass n G (vadd n c0 c1) (vadd n d0 d1)
  ≔
  let u0 : Fin n → Nat ≔ s0 .fst in
  let v0 : Fin n → Nat ≔ s0 .snd .fst in
  let u1 : Fin n → Nat ≔ s1 .fst in
  let v1 : Fin n → Nat ≔ s1 .snd .fst in
  (vadd n u0 u1,
   (vadd n v0 v1,
    calc
      vadd n (vadd n c0 c1) (lattice n G (vadd n u0 u1) (vadd n v0 v1))
      = vadd n (vadd n c0 c1)
          (vadd n (lattice n G u0 v0) (lattice n G u1 v1))
          by ap (vadd n (vadd n c0 c1)) (lattice_add n G u0 v0 u1 v1)
      = vadd n (vadd n c0 (lattice n G u0 v0))
          (vadd n c1 (lattice n G u1 v1))
          by vadd_interchange n c0 c1 (lattice n G u0 v0)
               (lattice n G u1 v1)
      = vadd n (vadd n d0 (lattice n G v0 u0))
          (vadd n c1 (lattice n G u1 v1))
          by ap (x ↦ vadd n x (vadd n c1 (lattice n G u1 v1)))
               (s0 .snd .snd)
      = vadd n (vadd n d0 (lattice n G v0 u0))
          (vadd n d1 (lattice n G v1 u1))
          by ap (vadd n (vadd n d0 (lattice n G v0 u0))) (s1 .snd .snd)
      = vadd n (vadd n d0 d1)
          (vadd n (lattice n G v0 u0) (lattice n G v1 u1))
          by vadd_interchange n d0 (lattice n G v0 u0) d1
               (lattice n G v1 u1)
      = vadd n (vadd n d0 d1) (lattice n G (vadd n v0 v1) (vadd n u0 u1))
          by ← ap (vadd n (vadd n d0 d1)) (lattice_add n G v0 u0 v1 u1) ∎))

{` Toppling preserves the class: a legal sequence from c ends in the class
of c. `}
def same_class_from_legal (n : Nat) (G : Graph n) (c : Config n)
  (w : List (Fin n)) (l : Legal n G c w)
  : SameClass n G c (endpoint n G c w)
  ≔
  let u : Fin n → Nat ≔ count_vector n w in
  (u,
   (vzero n,
    calc
      vadd n c (vadd n (adj_apply n G u) (deg_apply n G (vzero n)))
      = vadd n c (vadd n (adj_apply n G u) (vzero n))
          by ap (x ↦ vadd n c (vadd n (adj_apply n G u) x))
               (deg_apply_zero n G)
      = vadd n c (adj_apply n G u)
          by ap (vadd n c) (vadd_zero_right n (adj_apply n G u))
      = vadd n (endpoint n G c w) (deg_apply n G u)
          by laplacian_from_legal n G c w l
      = vadd n (endpoint n G c w) (vadd n (vzero n) (deg_apply n G u))
          by ← ap (vadd n (endpoint n G c w))
                 (vadd_zero_left n (deg_apply n G u))
      = vadd n (endpoint n G c w)
          (vadd n (adj_apply n G (vzero n)) (deg_apply n G u))
          by ← ap
                 (x ↦
                  vadd n (endpoint n G c w) (vadd n x (deg_apply n G u)))
                 (adj_apply_zero n G) ∎))

def same_class_from_topple (n : Nat) (G : Graph n) (i : Fin n)
  (c : Config n) (h : CanTopple n G c i)
  : SameClass n G c (topple n G i c)
  ≔ same_class_from_legal n G c (cons. i nil.) (h, ())

{` Firing a vector. The sequence firing_word n u topples each vertex i
exactly u i times (firing_word_count): u at the first vertex copies of
that vertex, then the firing word of the other vertices. Any sequence w
is legal from y + pull w, which holds the grains that w removes, and it
ends at y + push w: toppling one vertex never lowers the grains at the
others, so each vertex keeps the grains of its remaining topplings
(legal_from_pull, endpoint_from_pull). So from y + D·u, toppling each
vertex i u i times is legal and ends at y + A·u (legal_firing_word,
endpoint_firing_word). `}
def count_vector_append (n : Nat) (w0 w1 : List (Fin n))
  : Id (Fin n → Nat) (count_vector n (append (Fin n) w0 w1))
      (vadd n (count_vector n w0) (count_vector n w1))
  ≔ match w0 [
| nil. ↦
    inv (Fin n → Nat) (vadd n (vzero n) (count_vector n w1))
      (count_vector n w1) (vadd_zero_left n (count_vector n w1))
| cons. i w0 ↦ calc
    vadd n (point n i 1) (count_vector n (append (Fin n) w0 w1))
    = vadd n (point n i 1) (vadd n (count_vector n w0) (count_vector n w1))
        by ap (vadd n (point n i 1)) (count_vector_append n w0 w1)
    = vadd n (vadd n (point n i 1) (count_vector n w0)) (count_vector n w1)
        by ← vadd_assoc n (point n i 1) (count_vector n w0)
               (count_vector n w1) ∎]

def count_replicate_head (n k : Nat)
  : Id Nat
      (count_vector (suc. n) (list_replicate (Fin (suc. n)) k none.) none.)
      k
  ≔ match k [
| zero. ↦ refl zero.
| suc. k ↦
    cat Nat
      (nat_add 1
         (count_vector (suc. n) (list_replicate (Fin (suc. n)) k none.)
            none.)) (nat_add 1 k) (suc. k)
      (ap (nat_add 1) (count_replicate_head n k)) (nat_add_comm 1 k)]

def count_replicate_tail (n k : Nat) (j : Fin n)
  : Id Nat
      (count_vector (suc. n) (list_replicate (Fin (suc. n)) k none.)
         (some. j)) zero.
  ≔ match k [
| zero. ↦ refl zero.
| suc. k ↦ ap (nat_add zero.) (count_replicate_tail n k j)]

def count_map_some_head (n : Nat) (w : List (Fin n))
  : Id Nat
      (count_vector (suc. n)
         (list_map (Fin n) (Fin (suc. n)) (k ↦ some. k) w) none.) zero.
  ≔ match w [
| nil. ↦ refl zero.
| cons. _ w ↦ ap (nat_add zero.) (count_map_some_head n w)]

def count_map_some_tail (n : Nat) (w : List (Fin n)) (j : Fin n)
  : Id Nat
      (count_vector (suc. n)
         (list_map (Fin n) (Fin (suc. n)) (k ↦ some. k) w) (some. j))
      (count_vector n w j)
  ≔ match w [
| nil. ↦ refl zero.
| cons. i w ↦ ap (nat_add (point n i 1 j)) (count_map_some_tail n w j)]

def firing_word (n : Nat) (u : Fin n → Nat) : List (Fin n) ≔ match n [
| zero. ↦ nil.
| suc. n ↦
    append (Fin (suc. n)) (list_replicate (Fin (suc. n)) (u none.) none.)
      (list_map (Fin n) (Fin (suc. n)) (k ↦ some. k)
         (firing_word n (k ↦ u (some. k))))]

def firing_word_count (n : Nat) (u : Fin n → Nat)
  : Id (Fin n → Nat) (count_vector n (firing_word n u)) u
  ≔ match n [
| zero. ↦
    funext (Fin zero.) Nat (count_vector zero. nil.) u (k ↦ match k [ ])
| suc. n ↦
    let w : List (Fin n) ≔ firing_word n (k ↦ u (some. k)) in
    let a : List (Fin (suc. n))
      ≔ list_replicate (Fin (suc. n)) (u none.) none. in
    let b : List (Fin (suc. n))
      ≔ list_map (Fin n) (Fin (suc. n)) (k ↦ some. k) w in
    cat (Fin (suc. n) → Nat)
      (count_vector (suc. n) (append (Fin (suc. n)) a b))
      (vadd (suc. n) (count_vector (suc. n) a) (count_vector (suc. n) b)) u
      (count_vector_append (suc. n) a b)
      (funext (Fin (suc. n)) Nat
         (vadd (suc. n) (count_vector (suc. n) a) (count_vector (suc. n) b))
         u
         (k ↦
          match k [
          | none. ↦
              cat Nat
                (nat_add (count_vector (suc. n) a none.)
                   (count_vector (suc. n) b none.))
                (count_vector (suc. n) a none.) (u none.)
                (ap (nat_add (count_vector (suc. n) a none.))
                   (count_map_some_head n w))
                (count_replicate_head n (u none.))
          | some. j ↦ calc
              nat_add (count_vector (suc. n) a (some. j))
                (count_vector (suc. n) b (some. j))
              = nat_add zero. (count_vector (suc. n) b (some. j))
                  by ap (x ↦ nat_add x (count_vector (suc. n) b (some. j)))
                       (count_replicate_tail n (u none.) j)
              = count_vector (suc. n) b (some. j)
                  by nat_add_zero_left (count_vector (suc. n) b (some. j))
              = count_vector n w j
                  by count_map_some_tail n w j
              = u (some. j)
                  by happly (Fin n) Nat (count_vector n w)
                       (k ↦ u (some. k))
                       (firing_word_count n (k ↦ u (some. k))) j ∎]))]

def topples_from_pull (n : Nat) (G : Graph n) (y : Config n) (i : Fin n)
  (w : List (Fin n))
  : Topples n G i (vadd n y (pull n G (cons. i w)))
      (vadd n (vadd n y (G .edge i)) (pull n G w))
  ≔ (
  vadd n y (pull n G w),
  (calc
     vadd n y (vadd n (point n i (degree n G i)) (pull n G w))
     = vadd n y (vadd n (pull n G w) (point n i (degree n G i)))
         by ap (vadd n y)
              (vadd_comm n (point n i (degree n G i)) (pull n G w))
     = vadd n (vadd n y (pull n G w)) (point n i (degree n G i))
         by ← vadd_assoc n y (pull n G w) (point n i (degree n G i)) ∎,
   vadd_right_comm n y (G .edge i) (pull n G w)))

def legal_from_pull (n : Nat) (G : Graph n) (y : Config n)
  (w : List (Fin n))
  : Legal n G (vadd n y (pull n G w)) w
  ≔ match w [
| nil. ↦ ()
| cons. i w ↦ (
    can_topple_from_topples n G i (vadd n y (pull n G (cons. i w)))
      (vadd n (vadd n y (G .edge i)) (pull n G w))
      (topples_from_pull n G y i w),
    legal_from_id n G (vadd n (vadd n y (G .edge i)) (pull n G w))
      (topple n G i (vadd n y (pull n G (cons. i w)))) w
      (topple_from_topples n G i (vadd n y (pull n G (cons. i w)))
         (vadd n (vadd n y (G .edge i)) (pull n G w))
         (topples_from_pull n G y i w))
      (legal_from_pull n G (vadd n y (G .edge i)) w))]

def endpoint_from_pull (n : Nat) (G : Graph n) (y : Config n)
  (w : List (Fin n))
  : Id (Config n) (endpoint n G (vadd n y (pull n G w)) w)
      (vadd n y (push n G w))
  ≔ match w [
| nil. ↦ refl (vadd n y (vzero n))
| cons. i w ↦ calc
    endpoint n G (topple n G i (vadd n y (pull n G (cons. i w)))) w
    = endpoint n G (vadd n (vadd n y (G .edge i)) (pull n G w)) w
        by ← ap (x ↦ endpoint n G x w)
               (topple_from_topples n G i (vadd n y (pull n G (cons. i w)))
                  (vadd n (vadd n y (G .edge i)) (pull n G w))
                  (topples_from_pull n G y i w))
    = vadd n (vadd n y (G .edge i)) (push n G w)
        by endpoint_from_pull n G (vadd n y (G .edge i)) w
    = vadd n y (vadd n (G .edge i) (push n G w))
        by vadd_assoc n y (G .edge i) (push n G w) ∎]

def pull_firing_word (n : Nat) (G : Graph n) (u : Fin n → Nat)
  : Id (Config n) (pull n G (firing_word n u)) (deg_apply n G u)
  ≔ cat (Config n) (pull n G (firing_word n u))
      (deg_apply n G (count_vector n (firing_word n u))) (deg_apply n G u)
      (pull_eq_deg_apply n G (firing_word n u))
      (ap (deg_apply n G) (firing_word_count n u))

def push_firing_word (n : Nat) (G : Graph n) (u : Fin n → Nat)
  : Id (Config n) (push n G (firing_word n u)) (adj_apply n G u)
  ≔ cat (Config n) (push n G (firing_word n u))
      (adj_apply n G (count_vector n (firing_word n u))) (adj_apply n G u)
      (push_eq_adj_apply n G (firing_word n u))
      (ap (adj_apply n G) (firing_word_count n u))

def legal_firing_word (n : Nat) (G : Graph n) (y : Config n)
  (u : Fin n → Nat)
  : Legal n G (vadd n y (deg_apply n G u)) (firing_word n u)
  ≔ legal_from_id n G (vadd n y (pull n G (firing_word n u)))
      (vadd n y (deg_apply n G u)) (firing_word n u)
      (ap (vadd n y) (pull_firing_word n G u))
      (legal_from_pull n G y (firing_word n u))

def endpoint_firing_word (n : Nat) (G : Graph n) (y : Config n)
  (u : Fin n → Nat)
  : Id (Config n)
      (endpoint n G (vadd n y (deg_apply n G u)) (firing_word n u))
      (vadd n y (adj_apply n G u))
  ≔ calc
  endpoint n G (vadd n y (deg_apply n G u)) (firing_word n u)
  = endpoint n G (vadd n y (pull n G (firing_word n u))) (firing_word n u)
      by ← ap (x ↦ endpoint n G (vadd n y x) (firing_word n u))
             (pull_firing_word n G u)
  = vadd n y (push n G (firing_word n u))
      by endpoint_from_pull n G y (firing_word n u)
  = vadd n y (adj_apply n G u)
      by ap (vadd n y) (push_firing_word n G u) ∎

{` Grains added to both sides can be cancelled: if c + e and d + e lie
in the same class, so do c and d. `}
def same_class_cancel_right (n : Nat) (G : Graph n) (c d e : Config n)
  (s : SameClass n G (vadd n c e) (vadd n d e))
  : SameClass n G c d
  ≔
  let u : Fin n → Nat ≔ s .fst in
  let v : Fin n → Nat ≔ s .snd .fst in
  (u,
   (v,
    vadd_cancel_right n (vadd n c (lattice n G u v))
      (vadd n d (lattice n G v u)) e
      (calc
         vadd n (vadd n c (lattice n G u v)) e
         = vadd n (vadd n c e) (lattice n G u v)
             by vadd_right_comm n c (lattice n G u v) e
         = vadd n (vadd n d e) (lattice n G v u)
             by s .snd .snd
         = vadd n (vadd n d (lattice n G v u)) e
             by vadd_right_comm n d e (lattice n G v u) ∎)))

{` Every configuration c is the sum of single grains, one for each
toppling in firing_word n c. So if a single grain at each vertex lies in
the class of 0, every configuration does. `}
def same_class_count_zero (n : Nat) (G : Graph n)
  (h : (i : Fin n) → SameClass n G (point n i 1) (vzero n))
  (w : List (Fin n))
  : SameClass n G (count_vector n w) (vzero n)
  ≔ match w [
| nil. ↦ same_class_refl n G (vzero n)
| cons. i w ↦
    same_class_add n G (point n i 1) (vzero n) (count_vector n w) (vzero n)
      (h i) (same_class_count_zero n G h w)]

def same_class_zero_from_points (n : Nat) (G : Graph n)
  (h : (i : Fin n) → SameClass n G (point n i 1) (vzero n)) (c : Config n)
  : SameClass n G c (vzero n)
  ≔ tr (Config n) (x ↦ SameClass n G x (vzero n))
      (count_vector n (firing_word n c)) c (firing_word_count n c)
      (same_class_count_zero n G h (firing_word n c))

{` The global abelian property, after Björner, Lovász and Shor. Let i be
able to topple at c, and let w be legal from c. Toppling other vertices
never removes grains from i, so either i can still topple at the end of
w, or w can be reordered to start with i: there is v such that i v is
legal from c with the same endpoint as w, and w topples each vertex as
often as i v does. `}
def Front (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (w : List (Fin n))
  : Type
  ≔ Sum (CanTopple n G (endpoint n G c w) i)
      (Pair (List (Fin n))
         (v ↦
          Prod (Legal n G (topple n G i c) v)
            (Prod
               (Id (Config n) (endpoint n G (topple n G i c) v)
                  (endpoint n G c w))
               (Id (Fin n → Nat) (count_vector n w)
                  (vadd n (point n i 1) (count_vector n v))))))

def front_step (n : Nat) (G : Graph n) (c : Config n) (i j : Fin n)
  (w : List (Fin n)) (hi : CanTopple n G c i) (l : Legal n G c (cons. j w))
  (q : Not (Id (Fin n) i j)) (r : Front n G (topple n G j c) i w)
  : Front n G c i (cons. j w)
  ≔ match r [
| inl. h ↦ inl. h
| inr. f ↦
    inr.
      (cons. j (f .fst),
       ((can_topple_after n G i j c (l .fst) q,
         legal_from_id n G (topple n G i (topple n G j c))
           (topple n G j (topple n G i c)) (f .fst)
           (inv (Config n) (topple n G j (topple n G i c))
              (topple n G i (topple n G j c))
              (topple_comm n G i j c hi (l .fst) q)) (f .snd .fst)),
        (cat (Config n)
           (endpoint n G (topple n G j (topple n G i c)) (f .fst))
           (endpoint n G (topple n G i (topple n G j c)) (f .fst))
           (endpoint n G (topple n G j c) w)
           (ap (x ↦ endpoint n G x (f .fst))
              (topple_comm n G i j c hi (l .fst) q)) (f .snd .snd .fst),
         calc
           vadd n (point n j 1) (count_vector n w)
           = vadd n (point n j 1)
               (vadd n (point n i 1) (count_vector n (f .fst)))
               by ap (vadd n (point n j 1)) (f .snd .snd .snd)
           = vadd n (vadd n (point n j 1) (point n i 1))
               (count_vector n (f .fst))
               by ← vadd_assoc n (point n j 1) (point n i 1)
                      (count_vector n (f .fst))
           = vadd n (vadd n (point n i 1) (point n j 1))
               (count_vector n (f .fst))
               by ap (x ↦ vadd n x (count_vector n (f .fst)))
                    (vadd_comm n (point n j 1) (point n i 1))
           = vadd n (point n i 1)
               (vadd n (point n j 1) (count_vector n (f .fst)))
               by vadd_assoc n (point n i 1) (point n j 1)
                    (count_vector n (f .fst)) ∎)))]

def front_cons (n : Nat) (G : Graph n) (c : Config n) (i j : Fin n)
  (w : List (Fin n)) (hi : CanTopple n G c i) (l : Legal n G c (cons. j w))
  (ih : CanTopple n G (topple n G j c) i → Front n G (topple n G j c) i w)
  (d : Dec (Id (Fin n) i j))
  : Front n G c i (cons. j w)
  ≔ match d [
| inl. p ↦
    inr.
      (w,
       (legal_from_id n G (topple n G j c) (topple n G i c) w
          (ap (k ↦ topple n G k c) (inv (Fin n) i j p)) (l .snd),
        (ap (k ↦ endpoint n G (topple n G k c) w) p,
         ap (k ↦ vadd n (point n k 1) (count_vector n w))
           (inv (Fin n) i j p))))
| inr. q ↦
    front_step n G c i j w hi l q
      (ih (can_topple_after n G j i c hi (p ↦ q (inv (Fin n) j i p))))]

def front_from_can_topple (n : Nat) (G : Graph n) (c : Config n)
  (i : Fin n) (w : List (Fin n)) (hi : CanTopple n G c i)
  (l : Legal n G c w)
  : Front n G c i w
  ≔ match w [
| nil. ↦ inl. hi
| cons. j w ↦
    front_cons n G c i j w hi l
      (h ↦ front_from_can_topple n G (topple n G j c) i w h (l .snd))
      (fin_dec n i j)]

{` Strong convergence. If w' is legal from c and ends in a stable
configuration, then every legal sequence w from c topples each vertex at
most as often as w' does, and so is at most as long. The least action
principle of stabilisation.ny is stronger: it compares with every u such
that c - Δu is stable, legal or not. VecLe is the order on vectors:
u ≤ v when v = u + r for some r. `}
def VecLe (n : Nat) (u v : Fin n → Nat) : Type
  ≔ Pair (Fin n → Nat) (r ↦ Id (Fin n → Nat) v (vadd n u r))

def count_le_step (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (w w' : List (Fin n)) (h' : Stable n G (endpoint n G c w'))
  (ih : (v : List (Fin n)) → Legal n G (topple n G i c) v →
        Stable n G (endpoint n G (topple n G i c) v)
        → VecLe n (count_vector n w) (count_vector n v))
  (fr : Front n G c i w')
  : VecLe n (count_vector n (cons. i w)) (count_vector n w')
  ≔ match fr [
| inl. hi ↦ match h' i hi [ ]
| inr. f ↦
    let r : VecLe n (count_vector n w) (count_vector n (f .fst))
      ≔ ih (f .fst) (f .snd .fst)
          (tr (Config n) (Stable n G) (endpoint n G c w')
             (endpoint n G (topple n G i c) (f .fst))
             (inv (Config n) (endpoint n G (topple n G i c) (f .fst))
                (endpoint n G c w') (f .snd .snd .fst)) h') in
    (r .fst,
     calc
       count_vector n w'
       = vadd n (point n i 1) (count_vector n (f .fst))
           by f .snd .snd .snd
       = vadd n (point n i 1) (vadd n (count_vector n w) (r .fst))
           by ap (vadd n (point n i 1)) (r .snd)
       = vadd n (vadd n (point n i 1) (count_vector n w)) (r .fst)
           by ← vadd_assoc n (point n i 1) (count_vector n w) (r .fst) ∎)]

def count_le_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w w' : List (Fin n)) (l : Legal n G c w) (l' : Legal n G c w')
  (h' : Stable n G (endpoint n G c w'))
  : VecLe n (count_vector n w) (count_vector n w')
  ≔ match w [
| nil. ↦ (
    count_vector n w',
    inv (Fin n → Nat) (vadd n (vzero n) (count_vector n w'))
      (count_vector n w') (vadd_zero_left n (count_vector n w')))
| cons. i w ↦
    count_le_step n G c i w w' h'
      (v lv hv ↦
       count_le_from_legal_stable n G (topple n G i c) w v (l .snd) lv hv)
      (front_from_can_topple n G c i w' (l .fst) l')]

def fin_sum_count_vector (n : Nat) (w : List (Fin n))
  : Id Nat (fin_sum n (count_vector n w)) (length (Fin n) w)
  ≔ match w [
| nil. ↦ fin_sum_zero n
| cons. i w ↦ calc
    fin_sum n (vadd n (point n i 1) (count_vector n w))
    = nat_add (fin_sum n (point n i 1)) (fin_sum n (count_vector n w))
        by fin_sum_add n (point n i 1) (count_vector n w)
    = nat_add 1 (length (Fin n) w)
        by refl nat_add (fin_sum_point n i 1) (fin_sum_count_vector n w)
    = suc. (nat_add zero. (length (Fin n) w))
        by nat_add_suc_left zero. (length (Fin n) w)
    = suc. (length (Fin n) w)
        by suc. (nat_add_zero_left (length (Fin n) w)) ∎]

def length_le_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w w' : List (Fin n)) (l : Legal n G c w) (l' : Legal n G c w')
  (h' : Stable n G (endpoint n G c w'))
  : Le (length (Fin n) w) (length (Fin n) w')
  ≔
  let r : VecLe n (count_vector n w) (count_vector n w')
    ≔ count_le_from_legal_stable n G c w w' l l' h' in
  le_from_id_upper (length (Fin n) w)
    (nat_add (length (Fin n) w) (fin_sum n (r .fst))) (length (Fin n) w')
    (calc
       nat_add (length (Fin n) w) (fin_sum n (r .fst))
       = nat_add (fin_sum n (count_vector n w)) (fin_sum n (r .fst))
           by ← ap (x ↦ nat_add x (fin_sum n (r .fst)))
                  (fin_sum_count_vector n w)
       = fin_sum n (vadd n (count_vector n w) (r .fst))
           by ← fin_sum_add n (count_vector n w) (r .fst)
       = fin_sum n (count_vector n w')
           by ← ap (fin_sum n) (r .snd)
       = length (Fin n) w'
           by fin_sum_count_vector n w' ∎)
    (le_add_right (length (Fin n) w) (length (Fin n) w)
       (fin_sum n (r .fst)) (le_refl (length (Fin n) w)))

{` The abelian property: two legal sequences from c that both end in
stable configurations topple each vertex equally often and end at the
same configuration. `}
def abelian_step (n : Nat) (G : Graph n) (c : Config n) (i : Fin n)
  (w w' : List (Fin n)) (h' : Stable n G (endpoint n G c w'))
  (ih : (v : List (Fin n)) → Legal n G (topple n G i c) v →
        Stable n G (endpoint n G (topple n G i c) v)
        → Prod (Id (Fin n → Nat) (count_vector n w) (count_vector n v))
            (Id (Config n) (endpoint n G (topple n G i c) w)
               (endpoint n G (topple n G i c) v))) (fr : Front n G c i w')
  : Prod
      (Id (Fin n → Nat) (count_vector n (cons. i w)) (count_vector n w'))
      (Id (Config n) (endpoint n G c (cons. i w)) (endpoint n G c w'))
  ≔ match fr [
| inl. hi ↦ match h' i hi [ ]
| inr. f ↦
    let r
      : Prod
          (Id (Fin n → Nat) (count_vector n w) (count_vector n (f .fst)))
          (Id (Config n) (endpoint n G (topple n G i c) w)
             (endpoint n G (topple n G i c) (f .fst)))
      ≔ ih (f .fst) (f .snd .fst)
          (tr (Config n) (Stable n G) (endpoint n G c w')
             (endpoint n G (topple n G i c) (f .fst))
             (inv (Config n) (endpoint n G (topple n G i c) (f .fst))
                (endpoint n G c w') (f .snd .snd .fst)) h') in
    (calc
       vadd n (point n i 1) (count_vector n w)
       = vadd n (point n i 1) (count_vector n (f .fst))
           by ap (vadd n (point n i 1)) (r .fst)
       = count_vector n w'
           by ← f .snd .snd .snd ∎,
     cat (Config n) (endpoint n G (topple n G i c) w)
       (endpoint n G (topple n G i c) (f .fst)) (endpoint n G c w')
       (r .snd) (f .snd .snd .fst))]

def abelian_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w w' : List (Fin n)) (l : Legal n G c w)
  (h : Stable n G (endpoint n G c w)) (l' : Legal n G c w')
  (h' : Stable n G (endpoint n G c w'))
  : Prod (Id (Fin n → Nat) (count_vector n w) (count_vector n w'))
      (Id (Config n) (endpoint n G c w) (endpoint n G c w'))
  ≔ match w [
| nil. ↦ match w' [
  | nil. ↦ (refl _, refl _)
  | cons. j _ ↦ match h j (l' .fst) [ ]]
| cons. i w ↦
    abelian_step n G c i w w' h'
      (v lv hv ↦
       abelian_from_legal_stable n G (topple n G i c) w v (l .snd) h lv hv)
      (front_from_can_topple n G c i w' (l .fst) l')]

def count_eq_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w w' : List (Fin n)) (l : Legal n G c w)
  (h : Stable n G (endpoint n G c w)) (l' : Legal n G c w')
  (h' : Stable n G (endpoint n G c w'))
  : Id (Fin n → Nat) (count_vector n w) (count_vector n w')
  ≔ abelian_from_legal_stable n G c w w' l h l' h' .fst

def endpoint_eq_from_legal_stable (n : Nat) (G : Graph n) (c : Config n)
  (w w' : List (Fin n)) (l : Legal n G c w)
  (h : Stable n G (endpoint n G c w)) (l' : Legal n G c w')
  (h' : Stable n G (endpoint n G c w'))
  : Id (Config n) (endpoint n G c w) (endpoint n G c w')
  ≔ abelian_from_legal_stable n G c w w' l h l' h' .snd

{` The complete graph on n vertices: one edge from each vertex to each
other vertex, and one to the sink. `}
def complete_graph (n : Nat) : Graph n ≔ (
  edge ≔ i j ↦ dec_elim (Id (Fin n) i j) Nat (fin_dec n i j) zero. 1,
  sink ≔ _ ↦ 1)
