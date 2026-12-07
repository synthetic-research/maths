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
configurations respected by toppling and by addition; and two legal
sequences from c that end in stable configurations topple each vertex
equally often and end at the same configuration, while no legal sequence
from c topples any vertex more often than they do. Whether a stabilising
sequence exists depends on the graph: stabilisation.ny proves that it
does when every vertex has a path to the sink, and proves the least
action principle. At the end, the triangle of triangle.ny and
triangle_cokernel.ny is an instance, and for it the quotient is
constructed: ℤ/3 with the residue has the universal property of the
quotient by the relation.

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
import "triangle" | renaming . tri
import "triangle_cokernel" | renaming . tri

{` A loop at i returns its grain to i. `}
def Graph (n : Nat) : Type ≔ sig (
  edge : Fin n → Fin n → Nat,
  sink : Fin n → Nat )

def degree (n : Nat) (G : Graph n) (i : Fin n) : Nat
  ≔ nat_add (fin_sum n (G .edge i)) (G .sink i)

def Config (n : Nat) : Type ≔ Fin n → Nat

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
image Δℤⁿ. Narya 900e3a0 has no quotient types or higher inductive types,
so the critical group ℤⁿ/Δℤⁿ is not formed as a type: what is formed is
this equivalence relation on configurations. It is proof-relevant: a
witness is a pair (u, v), and (u + w, v + w) witnesses the same pair of
configurations, so SameClass c d is not a proposition. With the
configurations it is a setoid, a presentation of the quotient rather
than the quotient itself. `}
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

{` The triangle of triangle.ny and triangle_cokernel.ny is an instance: it
is the complete graph on two vertices and the sink. Its vertices A and B
are vertex_a and vertex_b, and a configuration pile. a b is the vector
chips_of (pile. a b). Under this correspondence toppling agrees with
fire_a and fire_b; legality, endpoints and stability agree; and two
configurations lie in the same class exactly when they have the same
residue in ℤ/3. `}
def complete_graph (n : Nat) : Graph n ≔ (
  edge ≔ i j ↦ dec_elim (Id (Fin n) i j) Nat (fin_dec n i j) zero. 1,
  sink ≔ _ ↦ 1)

def triangle_graph : Graph 2 ≔ complete_graph 2

def vertex_a : Fin 2 ≔ none.

def vertex_b : Fin 2 ≔ some. none.

def chips_of (c : tri.Config) (k : Fin 2) : Nat ≔ match c [
| pile. a b ↦ match k [
  | none. ↦ a
  | some. none. ↦ b
  | some. (some. e) ↦ match e [ ]]]

def pile_of (x : Config 2) : tri.Config ≔ pile. (x vertex_a) (x vertex_b)

def pile_of_chips_of (c : tri.Config)
  : Id tri.Config (pile_of (chips_of c)) c
  ≔ match c [ pile. a b ↦ refl _ ]

def chips_of_pile_of (x : Config 2)
  : Id (Config 2) (chips_of (pile_of x)) x
  ≔ funext (Fin 2) Nat (chips_of (pile_of x)) x
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

{` One toppling. A blocked move of triangle.ny is an illegal toppling, and
a move to d is a legal toppling with result chips_of d. `}
def tri_vertex (v : tri.Vertex) : Fin 2 ≔ match v [
| va. ↦ vertex_a
| vb. ↦ vertex_b]

def topple_a_agrees (a b : Nat)
  : Id (Config 2)
      (topple 2 triangle_graph vertex_a
         (chips_of (pile. (suc. (suc. a)) b)))
      (chips_of (pile. a (suc. b)))
  ≔ funext (Fin 2) Nat
      (topple 2 triangle_graph vertex_a
         (chips_of (pile. (suc. (suc. a)) b)))
      (chips_of (pile. a (suc. b)))
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def topple_b_agrees (a b : Nat)
  : Id (Config 2)
      (topple 2 triangle_graph vertex_b
         (chips_of (pile. a (suc. (suc. b)))))
      (chips_of (pile. (suc. a) b))
  ≔ funext (Fin 2) Nat
      (topple 2 triangle_graph vertex_b
         (chips_of (pile. a (suc. (suc. b)))))
      (chips_of (pile. (suc. a) b))
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def Agrees (v : tri.Vertex) (c : tri.Config) (m : tri.Move) : Type
  ≔ match m [
| blocked. ↦ Not (CanTopple 2 triangle_graph (chips_of c) (tri_vertex v))
| moved. d ↦
    Prod (CanTopple 2 triangle_graph (chips_of c) (tri_vertex v))
      (Id (Config 2) (topple 2 triangle_graph (tri_vertex v) (chips_of c))
         (chips_of d))]

def fire_agrees (v : tri.Vertex) (c : tri.Config)
  : Agrees v c (tri.fire v c)
  ≔ match v, c [
| va., pile. zero. _ ↦ h ↦ h
| va., pile. (suc. zero.) _ ↦ h ↦ h
| va., pile. (suc. (suc. a)) b ↦ ((), topple_a_agrees a b)
| vb., pile. _ zero. ↦ h ↦ h
| vb., pile. _ (suc. zero.) ↦ h ↦ h
| vb., pile. a (suc. (suc. b)) ↦ ((), topple_b_agrees a b)]

{` Toppling sequences. A word of triangle_cokernel.ny is legal exactly
when its image is legal in the instance, and then the endpoints agree. `}
def tri_word (w : tri.Word) : List (Fin 2) ≔ match w [
| nil. ↦ nil.
| cons. v w ↦ cons. (tri_vertex v) (tri_word w)]

def legal_from_tri_legal (c : tri.Config) (w : tri.Word)
  (l : tri.Legal c w)
  : Legal 2 triangle_graph (chips_of c) (tri_word w)
  ≔ match w [
| nil. ↦ ()
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦ (
      (),
      legal_from_id 2 triangle_graph (chips_of (pile. a (suc. b)))
        (topple 2 triangle_graph vertex_a
           (chips_of (pile. (suc. (suc. a)) b))) (tri_word w)
        (inv (Config 2)
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b)))
           (chips_of (pile. a (suc. b))) (topple_a_agrees a b))
        (legal_from_tri_legal (pile. a (suc. b)) w l))
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦ (
      (),
      legal_from_id 2 triangle_graph (chips_of (pile. (suc. a) b))
        (topple 2 triangle_graph vertex_b
           (chips_of (pile. a (suc. (suc. b))))) (tri_word w)
        (inv (Config 2)
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b)))))
           (chips_of (pile. (suc. a) b)) (topple_b_agrees a b))
        (legal_from_tri_legal (pile. (suc. a) b) w l))]]

def tri_legal_from_legal (c : tri.Config) (w : tri.Word)
  (l : Legal 2 triangle_graph (chips_of c) (tri_word w))
  : tri.Legal c w
  ≔ match w [
| nil. ↦ ()
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l .fst [ ]
  | va., pile. (suc. zero.) _ ↦ match l .fst [ ]
  | va., pile. (suc. (suc. a)) b ↦
      tri_legal_from_legal (pile. a (suc. b)) w
        (legal_from_id 2 triangle_graph
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b)))
           (chips_of (pile. a (suc. b))) (tri_word w) (topple_a_agrees a b)
           (l .snd))
  | vb., pile. _ zero. ↦ match l .fst [ ]
  | vb., pile. _ (suc. zero.) ↦ match l .fst [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      tri_legal_from_legal (pile. (suc. a) b) w
        (legal_from_id 2 triangle_graph
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b)))))
           (chips_of (pile. (suc. a) b)) (tri_word w) (topple_b_agrees a b)
           (l .snd))]]

def endpoint_from_tri_legal (c : tri.Config) (w : tri.Word)
  (l : tri.Legal c w)
  : Id (Config 2) (endpoint 2 triangle_graph (chips_of c) (tri_word w))
      (chips_of (tri.endpoint c w))
  ≔ match w [
| nil. ↦ refl _
| cons. v w ↦ match v, c [
  | va., pile. zero. _ ↦ match l [ ]
  | va., pile. (suc. zero.) _ ↦ match l [ ]
  | va., pile. (suc. (suc. a)) b ↦
      cat (Config 2)
        (endpoint 2 triangle_graph
           (topple 2 triangle_graph vertex_a
              (chips_of (pile. (suc. (suc. a)) b))) (tri_word w))
        (endpoint 2 triangle_graph (chips_of (pile. a (suc. b)))
           (tri_word w)) (chips_of (tri.endpoint (pile. a (suc. b)) w))
        (ap (x ↦ endpoint 2 triangle_graph x (tri_word w))
           (topple_a_agrees a b))
        (endpoint_from_tri_legal (pile. a (suc. b)) w l)
  | vb., pile. _ zero. ↦ match l [ ]
  | vb., pile. _ (suc. zero.) ↦ match l [ ]
  | vb., pile. a (suc. (suc. b)) ↦
      cat (Config 2)
        (endpoint 2 triangle_graph
           (topple 2 triangle_graph vertex_b
              (chips_of (pile. a (suc. (suc. b))))) (tri_word w))
        (endpoint 2 triangle_graph (chips_of (pile. (suc. a) b))
           (tri_word w)) (chips_of (tri.endpoint (pile. (suc. a) b) w))
        (ap (x ↦ endpoint 2 triangle_graph x (tri_word w))
           (topple_b_agrees a b))
        (endpoint_from_tri_legal (pile. (suc. a) b) w l)]]

def stable_from_tri_stable (c : tri.Config) (h : tri.Stable c)
  : Stable 2 triangle_graph (chips_of c)
  ≔ i t ↦ match i [
| none. ↦ h va. (tri_legal_from_legal c (cons. va. nil.) (t, ()))
| some. none. ↦ h vb. (tri_legal_from_legal c (cons. vb. nil.) (t, ()))
| some. (some. e) ↦ match e [ ]]

def tri_stable_from_stable (c : tri.Config)
  (h : Stable 2 triangle_graph (chips_of c))
  : tri.Stable c
  ≔ v l ↦ match v [
| va. ↦ h vertex_a (legal_from_tri_legal c (cons. va. nil.) l .fst)
| vb. ↦ h vertex_b (legal_from_tri_legal c (cons. vb. nil.) l .fst)]

{` The classes of the instance. Every configuration lies in the class of
its stabilisation, and the empty configuration lies in the class of the
neutral representative pile. 1 1, so configurations with the same residue
lie in the same class. `}
def same_class_stab (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of c) (chips_of (tri.stab c))
  ≔
  let w : tri.Word ≔ tri.stab_word c in
  let l : tri.Legal c w ≔ tri.legal_stab_word c in
  same_class_trans 2 triangle_graph (chips_of c)
    (endpoint 2 triangle_graph (chips_of c) (tri_word w))
    (chips_of (tri.stab c))
    (same_class_from_legal 2 triangle_graph (chips_of c) (tri_word w)
       (legal_from_tri_legal c w l))
    (same_class_from_id 2 triangle_graph
       (endpoint 2 triangle_graph (chips_of c) (tri_word w))
       (chips_of (tri.stab c))
       (cat (Config 2)
          (endpoint 2 triangle_graph (chips_of c) (tri_word w))
          (chips_of (tri.endpoint c w)) (chips_of (tri.stab c))
          (endpoint_from_tri_legal c w l)
          (ap chips_of (tri.endpoint_stab_word c))))

def same_class_empty_neutral
  : SameClass 2 triangle_graph (chips_of (pile. 0 0))
      (chips_of (pile. 1 1))
  ≔ (
  vzero 2,
  (_ ↦ 1,
   funext (Fin 2) Nat
     (vadd 2 (chips_of (pile. 0 0))
        (lattice 2 triangle_graph (vzero 2) (_ ↦ 1)))
     (vadd 2 (chips_of (pile. 1 1))
        (lattice 2 triangle_graph (_ ↦ 1) (vzero 2)))
     (k ↦
      match k [
      | none. ↦ refl _
      | some. none. ↦ refl _
      | some. (some. e) ↦ match e [ ]])))

def rep_of (t : tri.Z3) : Config 2
  ≔ chips_of (tri.represent (tri.classify t))

def same_class_stab_rep (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of (tri.stab c))
      (rep_of (tri.residue c))
  ≔ match c [
| pile. zero. zero. ↦ same_class_empty_neutral
| pile. zero. (suc. b) ↦
    same_class_refl 2 triangle_graph
      (rep_of (tri.residue (pile. zero. (suc. b))))
| pile. (suc. a) b ↦
    same_class_refl 2 triangle_graph
      (rep_of (tri.residue (pile. (suc. a) b)))]

def same_class_rep (c : tri.Config)
  : SameClass 2 triangle_graph (chips_of c) (rep_of (tri.residue c))
  ≔ same_class_trans 2 triangle_graph (chips_of c) (chips_of (tri.stab c))
      (rep_of (tri.residue c)) (same_class_stab c) (same_class_stab_rep c)

def same_class_from_residue (c d : tri.Config)
  (p : Id tri.Z3 (tri.residue c) (tri.residue d))
  : SameClass 2 triangle_graph (chips_of c) (chips_of d)
  ≔ same_class_trans 2 triangle_graph (chips_of c) (rep_of (tri.residue c))
      (chips_of d) (same_class_rep c)
      (same_class_trans 2 triangle_graph (rep_of (tri.residue c))
         (rep_of (tri.residue d)) (chips_of d)
         (same_class_from_id 2 triangle_graph (rep_of (tri.residue c))
            (rep_of (tri.residue d)) (ap rep_of p))
         (same_class_sym 2 triangle_graph (chips_of d)
            (rep_of (tri.residue d)) (same_class_rep d)))

{` Conversely the residue is an invariant of the classes. Read off a
vector, it takes the same value on A·u and on D·u for every u, because
the weight a + 2b of each column of Δ is divisible by three. `}
def class_residue (x : Config 2) : tri.Z3 ≔ tri.residue (pile_of x)

def class_residue_add (x y : Config 2)
  : Id tri.Z3 (class_residue (vadd 2 x y))
      (tri.z3_add (class_residue x) (class_residue y))
  ≔ tri.residue_add (pile_of x) (pile_of y)

def z3_laplacian (x y : tri.Z3)
  : Id tri.Z3 (tri.z3_add y (tri.z3_double x))
      (tri.z3_add (tri.z3_add x x) (tri.z3_double (tri.z3_add y y)))
  ≔ match x, y [
| z0., z0. ↦ refl _
| z0., z1. ↦ refl _
| z0., z2. ↦ refl _
| z1., z0. ↦ refl _
| z1., z1. ↦ refl _
| z1., z2. ↦ refl _
| z2., z0. ↦ refl _
| z2., z1. ↦ refl _
| z2., z2. ↦ refl _]

def adj_apply_a (u : Fin 2 → Nat)
  : Id Nat (adj_apply 2 triangle_graph u vertex_a) (u vertex_b)
  ≔ cat Nat (nat_add zero. (nat_add zero. (u vertex_b)))
      (nat_add zero. (u vertex_b)) (u vertex_b)
      (ap (nat_add zero.) (nat_add_zero_left (u vertex_b)))
      (nat_add_zero_left (u vertex_b))

def adj_apply_b (u : Fin 2 → Nat)
  : Id Nat (adj_apply 2 triangle_graph u vertex_b) (u vertex_a)
  ≔ nat_add_zero_left (u vertex_a)

def deg_apply_a (u : Fin 2 → Nat)
  : Id Nat (deg_apply 2 triangle_graph u vertex_a)
      (nat_add (u vertex_a) (u vertex_a))
  ≔ ap (x ↦ nat_add x (u vertex_a)) (nat_add_zero_left (u vertex_a))

def deg_apply_b (u : Fin 2 → Nat)
  : Id Nat (deg_apply 2 triangle_graph u vertex_b)
      (nat_add (u vertex_b) (u vertex_b))
  ≔ ap (x ↦ nat_add x (u vertex_b)) (nat_add_zero_left (u vertex_b))

def class_residue_adj_deg (u : Fin 2 → Nat)
  : Id tri.Z3 (class_residue (adj_apply 2 triangle_graph u))
      (class_residue (deg_apply 2 triangle_graph u))
  ≔ calc
  class_residue (adj_apply 2 triangle_graph u)
  = tri.residue (pile. (u vertex_b) (u vertex_a))
      by ap tri.residue
           (pile. (adj_apply_a u) (adj_apply_b u)
            : Id tri.Config (pile_of (adj_apply 2 triangle_graph u))
                (pile. (u vertex_b) (u vertex_a)))
  = tri.z3_add (tri.z3_add (tri.mod3 (u vertex_a)) (tri.mod3 (u vertex_a)))
      (tri.z3_double
         (tri.z3_add (tri.mod3 (u vertex_b)) (tri.mod3 (u vertex_b))))
      by z3_laplacian (tri.mod3 (u vertex_a)) (tri.mod3 (u vertex_b))
  = tri.residue
      (pile. (nat_add (u vertex_a) (u vertex_a))
         (nat_add (u vertex_b) (u vertex_b)))
      by ← refl tri.z3_add (tri.mod3_add (u vertex_a) (u vertex_a))
             (ap tri.z3_double (tri.mod3_add (u vertex_b) (u vertex_b)))
  = class_residue (deg_apply 2 triangle_graph u)
      by ← ap tri.residue
             (pile. (deg_apply_a u) (deg_apply_b u)
              : Id tri.Config (pile_of (deg_apply 2 triangle_graph u))
                  (pile. (nat_add (u vertex_a) (u vertex_a))
                     (nat_add (u vertex_b) (u vertex_b)))) ∎

def lattice_class_residue (u v : Fin 2 → Nat)
  : Id tri.Z3 (class_residue (lattice 2 triangle_graph v u))
      (class_residue (lattice 2 triangle_graph u v))
  ≔ calc
  class_residue (lattice 2 triangle_graph v u)
  = tri.z3_add (class_residue (adj_apply 2 triangle_graph v))
      (class_residue (deg_apply 2 triangle_graph u))
      by class_residue_add (adj_apply 2 triangle_graph v)
           (deg_apply 2 triangle_graph u)
  = tri.z3_add (class_residue (deg_apply 2 triangle_graph v))
      (class_residue (adj_apply 2 triangle_graph u))
      by refl tri.z3_add (class_residue_adj_deg v)
           (inv tri.Z3 (class_residue (adj_apply 2 triangle_graph u))
              (class_residue (deg_apply 2 triangle_graph u))
              (class_residue_adj_deg u))
  = tri.z3_add (class_residue (adj_apply 2 triangle_graph u))
      (class_residue (deg_apply 2 triangle_graph v))
      by tri.z3_add_comm (class_residue (deg_apply 2 triangle_graph v))
           (class_residue (adj_apply 2 triangle_graph u))
  = class_residue (lattice 2 triangle_graph u v)
      by ← class_residue_add (adj_apply 2 triangle_graph u)
             (deg_apply 2 triangle_graph v) ∎

def residue_from_same_class (c d : tri.Config)
  (s : SameClass 2 triangle_graph (chips_of c) (chips_of d))
  : Id tri.Z3 (tri.residue c) (tri.residue d)
  ≔
  let u : Fin 2 → Nat ≔ s .fst in
  let v : Fin 2 → Nat ≔ s .snd .fst in
  let t : tri.Z3 ≔ class_residue (lattice 2 triangle_graph u v) in
  calc
    tri.residue c
    = class_residue (chips_of c)
        by ← ap tri.residue (pile_of_chips_of c)
    = class_residue (chips_of d)
        by tri.z3_cancel_right (class_residue (chips_of c))
             (class_residue (chips_of d)) t
             (calc
                tri.z3_add (class_residue (chips_of c)) t
                = class_residue
                    (vadd 2 (chips_of c) (lattice 2 triangle_graph u v))
                    by ← class_residue_add (chips_of c)
                           (lattice 2 triangle_graph u v)
                = class_residue
                    (vadd 2 (chips_of d) (lattice 2 triangle_graph v u))
                    by ap class_residue (s .snd .snd)
                = tri.z3_add (class_residue (chips_of d))
                    (class_residue (lattice 2 triangle_graph v u))
                    by class_residue_add (chips_of d)
                         (lattice 2 triangle_graph v u)
                = tri.z3_add (class_residue (chips_of d)) t
                    by ap (tri.z3_add (class_residue (chips_of d)))
                         (lattice_class_residue u v) ∎)
    = tri.residue d
        by ap tri.residue (pile_of_chips_of d) ∎

{` So on all of Config 2 the classes are exactly the fibres of the
residue, which takes every value in ℤ/3: as a setoid, the critical group
of the triangle is ℤ/3. `}
def class_residue_rep (t : tri.Z3) : Id tri.Z3 (class_residue (rep_of t)) t
  ≔ match t [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]

def same_class_from_class_residue (x y : Config 2)
  (p : Id tri.Z3 (class_residue x) (class_residue y))
  : SameClass 2 triangle_graph x y
  ≔ same_class_trans 2 triangle_graph x (chips_of (pile_of x)) y
      (same_class_from_id 2 triangle_graph x (chips_of (pile_of x))
         (inv (Config 2) (chips_of (pile_of x)) x (chips_of_pile_of x)))
      (same_class_trans 2 triangle_graph (chips_of (pile_of x))
         (chips_of (pile_of y)) y
         (same_class_from_residue (pile_of x) (pile_of y) p)
         (same_class_from_id 2 triangle_graph (chips_of (pile_of y)) y
            (chips_of_pile_of y)))

def class_residue_from_same_class (x y : Config 2)
  (s : SameClass 2 triangle_graph x y)
  : Id tri.Z3 (class_residue x) (class_residue y)
  ≔ residue_from_same_class (pile_of x) (pile_of y)
      (same_class_trans 2 triangle_graph (chips_of (pile_of x)) x
         (chips_of (pile_of y))
         (same_class_from_id 2 triangle_graph (chips_of (pile_of x)) x
            (chips_of_pile_of x))
         (same_class_trans 2 triangle_graph x y (chips_of (pile_of y)) s
            (same_class_from_id 2 triangle_graph y (chips_of (pile_of y))
               (inv (Config 2) (chips_of (pile_of y)) y
                  (chips_of_pile_of y)))))

{` The triangle's quotient, constructed. For a general graph the critical
group is the quotient of configurations by SameClass, which cannot be
formed here: Narya has no quotient types. For the triangle it can be
built from representatives. class_residue is a surjection onto ℤ/3 whose
fibres are exactly the classes, and ℤ/3 with class_residue has the
universal property of the quotient: every map that respects SameClass
factors through class_residue, the factor is unique, and it preserves
addition when the map does. Into a set, the type of factorisations is
contractible, which is the universal property in its homotopy-theoretic
form. This constructs one particular quotient; it does not provide
quotient types in general. `}
def Respects (X : Type) (f : Config 2 → X) : Type
  ≔ (x y : Config 2) → SameClass 2 triangle_graph x y → Id X (f x) (f y)

def quotient_lift (X : Type) (f : Config 2 → X) (t : tri.Z3) : X
  ≔ f (rep_of t)

def quotient_lift_factor (X : Type) (f : Config 2 → X) (h : Respects X f)
  (x : Config 2)
  : Id X (f x) (quotient_lift X f (class_residue x))
  ≔ h x (rep_of (class_residue x))
      (same_class_from_class_residue x (rep_of (class_residue x))
         (inv tri.Z3 (class_residue (rep_of (class_residue x)))
            (class_residue x) (class_residue_rep (class_residue x))))

def quotient_lift_unique (X : Type) (f : Config 2 → X) (g : tri.Z3 → X)
  (k : (x : Config 2) → Id X (f x) (g (class_residue x))) (t : tri.Z3)
  : Id X (g t) (quotient_lift X f t)
  ≔ cat X (g t) (g (class_residue (rep_of t))) (f (rep_of t))
      (ap g (inv tri.Z3 (class_residue (rep_of t)) t (class_residue_rep t)))
      (inv X (f (rep_of t)) (g (class_residue (rep_of t))) (k (rep_of t)))

def quotient_lift_add (X : Type) (add : X → X → X) (f : Config 2 → X)
  (h : Respects X f)
  (m : (x y : Config 2) → Id X (f (vadd 2 x y)) (add (f x) (f y)))
  (t u : tri.Z3)
  : Id X (quotient_lift X f (tri.z3_add t u))
      (add (quotient_lift X f t) (quotient_lift X f u))
  ≔
  let sum
    : Id tri.Z3 (class_residue (vadd 2 (rep_of t) (rep_of u)))
        (tri.z3_add t u)
    ≔ cat tri.Z3 (class_residue (vadd 2 (rep_of t) (rep_of u)))
        (tri.z3_add (class_residue (rep_of t)) (class_residue (rep_of u)))
        (tri.z3_add t u) (class_residue_add (rep_of t) (rep_of u))
        (refl tri.z3_add (class_residue_rep t) (class_residue_rep u)) in
  calc
    f (rep_of (tri.z3_add t u))
    = f (rep_of (class_residue (vadd 2 (rep_of t) (rep_of u))))
        by ← ap (z ↦ f (rep_of z)) sum
    = f (vadd 2 (rep_of t) (rep_of u))
        by ← quotient_lift_factor X f h (vadd 2 (rep_of t) (rep_of u))
    = add (f (rep_of t)) (f (rep_of u))
        by m (rep_of t) (rep_of u) ∎

def Factorisation (X : Type) (f : Config 2 → X) : Type
  ≔ Pair (tri.Z3 → X)
      (g ↦ (x : Config 2) → Id X (f x) (g (class_residue x)))

def quotient_universal (X : Type) (s : IsSet X) (f : Config 2 → X)
  (h : Respects X f)
  : Contr (Factorisation X f)
  ≔ (
  centre ≔ (quotient_lift X f, quotient_lift_factor X f h),
  contract ≔ v ↦
    let e : Id (tri.Z3 → X) (v .fst) (quotient_lift X f)
      ≔ funext tri.Z3 X (v .fst) (quotient_lift X f)
          (quotient_lift_unique X f (v .fst) (v .snd)) in
    (e,
     x ⤇
       is_set_square X s (f x.0) (f x.1) (v .fst (class_residue x.0))
         (quotient_lift X f (class_residue x.1)) (refl f x.2)
         (e (refl class_residue x.2)) (v .snd x.0)
         (quotient_lift_factor X f h x.1)))

{` For example, the residue read in the library's ℤ/3 respects the
classes, so it factors uniquely through the quotient, and the factor is
z3_fin. `}
def residue_fin_respects
  : Respects (Fin 3) (x ↦ tri.z3_fin (class_residue x))
  ≔ x y s ↦ ap tri.z3_fin (class_residue_from_same_class x y s)

def residue_fin_universal
  : Contr (Factorisation (Fin 3) (x ↦ tri.z3_fin (class_residue x)))
  ≔ quotient_universal (Fin 3) (fin_is_set 3)
      (x ↦ tri.z3_fin (class_residue x)) residue_fin_respects

def residue_fin_factor (t : tri.Z3)
  : Id (Fin 3) (residue_fin_universal .centre .fst t) (tri.z3_fin t)
  ≔ match t [ z0. ↦ refl _ | z1. ↦ refl _ | z2. ↦ refl _ ]
