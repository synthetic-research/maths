{` The critical group of a graph whose sink is global: adding and
stabilising, then recurrence and the group.

On a graph whose sink is global, every configuration c has a
stabilisation, and every legal sequence from c that ends in a stable
configuration ends at stab c (stabilisation.ny). Adding two stable
configurations and stabilising, c ⊕ d = stab (c + d), makes the stable
configurations a commutative monoid, whose unit is the configuration
with no grains (stable_monoid). Commutativity comes from that of
addition, the unit law from stab fixing stable configurations, and
associativity from stab (stab c + d) = stab (c + d): both bracketings of
a ⊕ b ⊕ c are stab (a + b + c). For the same reason stab turns sums of
configurations into stabilised sums: stab (c + d) = stab c ⊕ stab d
(stable_of_add). The stable configurations form a set, as a family of
propositions over the set of configurations (stable_config_is_set).

The monoid need not be a group. On the triangle, one grain at each
vertex is idempotent, (1, 1) ⊕ (1, 1) = (1, 1), and it is not the
unit, so it has no negative (no_triangle_stable_inverse).

Recurrence and the group. Write δ for the vector of degrees, m = stab 2δ
and ε = 2δ - m. A configuration σ is recurrent when stab (σ + ε) = σ
(Recurrent): a proposition, decided by one stabilisation
(recurrent_dec). m is recurrent, and stab (σ + x) is recurrent whenever
σ is. Recurrence has maps both ways to accessibility, which says that
every configuration reaches σ by adding grains and stabilising, the
definition of recurrence that triangle_cokernel.ny uses for the
triangle. Accessibility carries the grains as data: for a recurrent
configuration on a graph with a vertex besides the sink, it is not a
proposition (no_accessible_is_prop). The recurrent configurations form
an abelian group under stabilised addition, with unit stab ε and
negative stab (2ε - σ) (recurrent_group). This follows §2 of Holroyd,
Levine, Mészáros, Peres, Propp and Wilson, Chip-firing and rotor-routing
on directed graphs (arXiv:0801.3306). None of this depends on the paths
to the sink that a witness of SinkReachable lists
(recurrent_config_from_reachable_equiv).

Examples. On the graph with no vertex besides the sink, the stable and
the recurrent configurations each form a contractible type
(empty_stable_contr, empty_recurrent_contr), and accessibility is a
proposition. On the path of stabilisation.ny, on the triangle, and on a
directed graph on two vertices that is not symmetric and has a loop
(loop_graph), stabilised sums, ε and the unit of the group are computed
and checked by refl. On the triangle, the unit is the idempotent of
no_triangle_stable_inverse.

No definition here is recursive. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/arith"
import "../../lib/fin"
import "../../lib/hlevel"
import "../../lib/group"
import "chip_firing"
import "stabilisation"

{` A stable configuration is a configuration with a proof that it is
stable, a proposition, so two of them are identified as soon as their
configurations are. `}
def StableConfig (n : Nat) (G : Graph n) : Type
  ≔ Pair (Config n) (Stable n G)

def stable_config_id (n : Nat) (G : Graph n) (x y : StableConfig n G)
  (e : Id (Config n) (x .fst) (y .fst))
  : Id (StableConfig n G) x y
  ≔ pair_id_from_fst (Config n) (Stable n G) (stable_is_prop n G) x y e

def stable_config_is_set (n : Nat) (G : Graph n) : IsSet (StableConfig n G)
  ≔ pair_is_set (Config n) (config_is_set n) (Stable n G)
      (stable_is_prop n G)

{` Stabilised addition, and its unit. `}
def stable_of (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : StableConfig n G
  ≔ (stab n G r c, stable_stab n G r c)

def stable_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : StableConfig n G)
  : StableConfig n G
  ≔ stable_of n G r (vadd n (x .fst) (y .fst))

def stable_unit (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : StableConfig n G
  ≔ (vzero n, stable_zero n G r)

def stable_add_unit_left (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : StableConfig n G)
  : Id (StableConfig n G) (stable_add n G r (stable_unit n G r) x) x
  ≔ stable_config_id n G (stable_add n G r (stable_unit n G r) x) x
      (calc
         stab n G r (vadd n (vzero n) (x .fst))
         = stab n G r (x .fst)
             by ap (stab n G r) (vadd_zero_left n (x .fst))
         = x .fst
             by stab_from_stable n G r (x .fst) (x .snd) ∎)

def stable_add_comm (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : StableConfig n G)
  : Id (StableConfig n G) (stable_add n G r x y) (stable_add n G r y x)
  ≔ stable_config_id n G (stable_add n G r x y) (stable_add n G r y x)
      (ap (stab n G r) (vadd_comm n (x .fst) (y .fst)))

def stable_add_assoc (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y z : StableConfig n G)
  : Id (StableConfig n G) (stable_add n G r (stable_add n G r x y) z)
      (stable_add n G r x (stable_add n G r y z))
  ≔
  let a : Config n ≔ x .fst in
  let b : Config n ≔ y .fst in
  let c : Config n ≔ z .fst in
  stable_config_id n G (stable_add n G r (stable_add n G r x y) z)
    (stable_add n G r x (stable_add n G r y z))
    (calc
       stab n G r (vadd n (stab n G r (vadd n a b)) c)
       = stab n G r (vadd n (vadd n a b) c)
           by stab_stab_add n G r (vadd n a b) c
       = stab n G r (vadd n a (vadd n b c))
           by ap (stab n G r) (vadd_assoc n a b c)
       = stab n G r (vadd n (vadd n b c) a)
           by ap (stab n G r) (vadd_comm n a (vadd n b c))
       = stab n G r (vadd n (stab n G r (vadd n b c)) a)
           by ← stab_stab_add n G r (vadd n b c) a
       = stab n G r (vadd n a (stab n G r (vadd n b c)))
           by ap (stab n G r) (vadd_comm n (stab n G r (vadd n b c)) a) ∎)

def stable_monoid (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : CommMonoid (StableConfig n G)
  ≔ (
  is_set ≔ stable_config_is_set n G,
  add ≔ stable_add n G r,
  zero ≔ stable_unit n G r,
  unit_left ≔ stable_add_unit_left n G r,
  assoc ≔ stable_add_assoc n G r,
  comm ≔ stable_add_comm n G r)

{` Stabilisation turns sums into stabilised sums. `}
def stable_of_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c d : Config n)
  : Id (StableConfig n G) (stable_of n G r (vadd n c d))
      (stable_add n G r (stable_of n G r c) (stable_of n G r d))
  ≔ stable_config_id n G (stable_of n G r (vadd n c d))
      (stable_add n G r (stable_of n G r c) (stable_of n G r d))
      (calc
         stab n G r (vadd n c d)
         = stab n G r (vadd n (stab n G r c) d)
             by ← stab_stab_add n G r c d
         = stab n G r (vadd n d (stab n G r c))
             by ap (stab n G r) (vadd_comm n (stab n G r c) d)
         = stab n G r (vadd n (stab n G r d) (stab n G r c))
             by ← stab_stab_add n G r d (stab n G r c)
         = stab n G r (vadd n (stab n G r c) (stab n G r d))
             by ap (stab n G r) (vadd_comm n (stab n G r d) (stab n G r c)) ∎)

{` The graph with no vertex besides the sink has one configuration, so
its stable configurations form a contractible type. `}
def empty_graph : Graph 0 ≔ (
  edge ≔ i ↦ match i [ ],
  sink ≔ i ↦ match i [ ])

def empty_reachable : SinkReachable 0 empty_graph ≔ x ↦ match x [ ]

def empty_stable_contr : Contr (StableConfig 0 empty_graph) ≔ (
  centre ≔ stable_unit 0 empty_graph empty_reachable,
  contract ≔ x ↦
    stable_config_id 0 empty_graph x
      (stable_unit 0 empty_graph empty_reachable)
      (funext (Fin 0) Nat (x .fst) (vzero 0) (k ↦ match k [ ])))

{` Vectors on two vertices, the first a and the second b. `}
def vector2 (a b : Nat) (i : Fin 2) : Nat ≔ match i [
| none. ↦ a
| some. _ ↦ b]

{` On the path v0 - v1 - v2 of stabilisation.ny, one grain at each of v0
and v1, added to itself, stabilises back to itself. `}
def line_stable_example
  : Id (Config 3)
      (stab 3 line_graph line_reachable
         (vadd 3 (line_vector 1 1 0) (line_vector 1 1 0)))
      (line_vector 1 1 0)
  ≔ funext (Fin 3) Nat
      (stab 3 line_graph line_reachable
         (vadd 3 (line_vector 1 1 0) (line_vector 1 1 0)))
      (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])

{` On the triangle, complete_graph 2, one grain at each vertex is stable
and idempotent. It is not the unit, so it has no negative, and the
stable configurations of the triangle do not form a group. `}
def triangle_stable_one : Stable 2 (complete_graph 2) (vector2 1 1)
  ≔ i h ↦ match i [
| none. ↦ h
| some. none. ↦ h
| some. (some. e) ↦ match e [ ]]

def triangle_stable_example
  : Id (Config 2)
      (stab 2 (complete_graph 2) (complete_graph_reachable 2)
         (vadd 2 (vector2 1 1) (vector2 1 1))) (vector2 1 1)
  ≔ funext (Fin 2) Nat
      (stab 2 (complete_graph 2) (complete_graph_reachable 2)
         (vadd 2 (vector2 1 1) (vector2 1 1))) (vector2 1 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def no_triangle_stable_inverse (y : StableConfig 2 (complete_graph 2))
  (h : Id (StableConfig 2 (complete_graph 2))
         (stable_add 2 (complete_graph 2) (complete_graph_reachable 2) y
            (vector2 1 1, triangle_stable_one))
         (stable_unit 2 (complete_graph 2) (complete_graph_reachable 2)))
  : Empty
  ≔
  let G : Graph 2 ≔ complete_graph 2 in
  let r : SinkReachable 2 G ≔ complete_graph_reachable 2 in
  let x : StableConfig 2 G ≔ (vector2 1 1, triangle_stable_one) in
  let p : Id (StableConfig 2 G) x (stable_unit 2 G r)
    ≔ comm_monoid_zero_from_idempotent (StableConfig 2 G)
        (stable_monoid 2 G r) x y
        (stable_config_id 2 G (stable_add 2 G r x x) x
           triangle_stable_example) h in
  no_suc_eq_zero 0
    (happly (Fin 2) Nat (vector2 1 1) (vzero 2) (p .fst) none.)

{` A directed graph with a loop, on two vertices a and b. Vertex a has a
loop, an edge to b and two edges to the sink; vertex b has two edges to
a and none to the sink, so it reaches the sink only through a. The graph
is not symmetric: one edge goes from a to b, and two go back. Three
grains at a and one at b, added to themselves, stabilise to one grain at
each vertex, after toppling a three times and b twice. `}
def loop_edge (i j : Fin 2) : Nat ≔ match i [
| none. ↦ 1
| some. _ ↦ match j [ none. ↦ 2 | some. _ ↦ 0 ]]

def loop_sink (i : Fin 2) : Nat ≔ match i [ none. ↦ 2 | some. _ ↦ 0 ]

def loop_graph : Graph 2 ≔ (edge ≔ loop_edge, sink ≔ loop_sink)

def loop_reachable : SinkReachable 2 loop_graph ≔ x ↦ match x [
| none. ↦ (nil., ())
| some. none. ↦ (cons. none. nil., ((), ()))
| some. (some. e) ↦ match e [ ]]

def loop_stable_example
  : Id (Config 2)
      (stab 2 loop_graph loop_reachable
         (vadd 2 (vector2 3 1) (vector2 3 1))) (vector2 1 1)
  ≔ funext (Fin 2) Nat
      (stab 2 loop_graph loop_reachable
         (vadd 2 (vector2 3 1) (vector2 3 1))) (vector2 1 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def loop_odometer_example
  : Id (Fin 2 → Nat)
      (odometer 2 loop_graph loop_reachable
         (vadd 2 (vector2 3 1) (vector2 3 1))) (vector2 3 2)
  ≔ funext (Fin 2) Nat
      (odometer 2 loop_graph loop_reachable
         (vadd 2 (vector2 3 1) (vector2 3 1))) (vector2 3 2)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

{` Recurrence. Write δ for the vector of degrees, m = stab 2δ and
ε = 2δ - m, the configuration of Lemma 2.14 in Holroyd, Levine,
Mészáros, Peres, Propp and Wilson, Chip-firing and rotor-routing on
directed graphs (arXiv:0801.3306). Since m is stable, m < δ at every
vertex, so m + ε = 2δ and ε > δ (degree_lt_epsilon). A configuration σ
is recurrent when stab (σ + ε) = σ (Recurrent). That is a proposition,
as configurations form a set, and one stabilisation decides it
(recurrent_dec). A recurrent configuration is stable, being a
stabilisation. `}
def degrees (n : Nat) (G : Graph n) : Config n ≔ i ↦ degree n G i

def twice_degrees (n : Nat) (G : Graph n) : Config n
  ≔ vadd n (degrees n G) (degrees n G)

def stab_twice_degrees (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : Config n
  ≔ stab n G r (twice_degrees n G)

def epsilon (n : Nat) (G : Graph n) (r : SinkReachable n G) : Config n
  ≔ vsub n (twice_degrees n G) (stab_twice_degrees n G r)

def lt_degree_from_stable (n : Nat) (G : Graph n) (c : Config n)
  (h : Stable n G c) (i : Fin n)
  : Le (suc. (c i)) (degree n G i)
  ≔ lt_from_not_le (degree n G i) (c i) (h i)

def le_degree_from_stable (n : Nat) (G : Graph n) (c : Config n)
  (h : Stable n G c) (i : Fin n)
  : Le (c i) (degree n G i)
  ≔ le_trans (c i) (suc. (c i)) (degree n G i) (le_suc (c i))
      (lt_degree_from_stable n G c h i)

def stab_twice_degrees_le (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (i : Fin n)
  : Le (stab_twice_degrees n G r i) (twice_degrees n G i)
  ≔ le_add_right (stab_twice_degrees n G r i) (degree n G i) (degree n G i)
      (le_degree_from_stable n G (stab_twice_degrees n G r)
         (stable_stab n G r (twice_degrees n G)) i)

def epsilon_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : Id (Config n) (vadd n (epsilon n G r) (stab_twice_degrees n G r))
      (twice_degrees n G)
  ≔ vsub_add_from_le n (twice_degrees n G) (stab_twice_degrees n G r)
      (stab_twice_degrees_le n G r)

def degree_lt_epsilon (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (i : Fin n)
  : Le (suc. (degree n G i)) (epsilon n G r i)
  ≔ lt_from_add_id_double (stab_twice_degrees n G r i) (degree n G i)
      (epsilon n G r i)
      (lt_degree_from_stable n G (stab_twice_degrees n G r)
         (stable_stab n G r (twice_degrees n G)) i)
      (happly (Fin n) Nat
         (vadd n (epsilon n G r) (stab_twice_degrees n G r))
         (twice_degrees n G) (epsilon_add n G r) i)

def le_epsilon_from_stable (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n) (h : Stable n G c) (i : Fin n)
  : Le (c i) (epsilon n G r i)
  ≔ le_trans (c i) (suc. (degree n G i)) (epsilon n G r i)
      (le_trans (c i) (degree n G i) (suc. (degree n G i))
         (le_degree_from_stable n G c h i) (le_suc (degree n G i)))
      (degree_lt_epsilon n G r i)

def Recurrent (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s : Config n)
  : Type
  ≔ Id (Config n) (stab n G r (vadd n s (epsilon n G r))) s

def recurrent_is_prop (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s : Config n)
  : IsProp (Recurrent n G r s)
  ≔ config_is_set n (stab n G r (vadd n s (epsilon n G r))) s

def recurrent_dec (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s : Config n)
  : Dec (Recurrent n G r s)
  ≔ vec_dec n (stab n G r (vadd n s (epsilon n G r))) s

def stable_from_recurrent (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s : Config n) (h : Recurrent n G r s)
  : Stable n G s
  ≔ tr (Config n) (Stable n G) (stab n G r (vadd n s (epsilon n G r))) s h
      (stable_stab n G r (vadd n s (epsilon n G r)))

{` m is recurrent, since m + ε = 2δ. If σ is recurrent, so is
stab (σ + x): stab (stab (σ + x) + ε) = stab ((σ + ε) + x) =
stab (stab (σ + ε) + x) = stab (σ + x). So stab x is recurrent whenever
x ≥ m, as then x = m + (x - m). `}
def stab_twice_degrees_recurrent (n : Nat) (G : Graph n)
  (r : SinkReachable n G)
  : Recurrent n G r (stab_twice_degrees n G r)
  ≔ ap (stab n G r)
      (cat (Config n) (vadd n (stab_twice_degrees n G r) (epsilon n G r))
         (vadd n (epsilon n G r) (stab_twice_degrees n G r))
         (twice_degrees n G)
         (vadd_comm n (stab_twice_degrees n G r) (epsilon n G r))
         (epsilon_add n G r))

def recurrent_stab_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s x : Config n) (h : Recurrent n G r s)
  : Recurrent n G r (stab n G r (vadd n s x))
  ≔
  let e : Config n ≔ epsilon n G r in
  calc
    stab n G r (vadd n (stab n G r (vadd n s x)) e)
    = stab n G r (vadd n (vadd n s x) e)
        by stab_stab_add n G r (vadd n s x) e
    = stab n G r (vadd n (vadd n s e) x)
        by ap (stab n G r) (vadd_right_comm n s x e)
    = stab n G r (vadd n (stab n G r (vadd n s e)) x)
        by ← stab_stab_add n G r (vadd n s e) x
    = stab n G r (vadd n s x)
        by ap (y ↦ stab n G r (vadd n y x)) h ∎

def recurrent_stab_from_le (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : Config n) (h : (i : Fin n) → Le (stab_twice_degrees n G r i) (x i))
  : Recurrent n G r (stab n G r x)
  ≔
  let m : Config n ≔ stab_twice_degrees n G r in
  let y : Config n ≔ vsub n x m in
  tr (Config n) (z ↦ Recurrent n G r (stab n G r z)) (vadd n m y) x
    (cat (Config n) (vadd n m y) (vadd n y m) x (vadd_comm n m y)
       (vsub_add_from_le n x m h))
    (recurrent_stab_add n G r m y (stab_twice_degrees_recurrent n G r))

{` Accessibility, the definition of recurrence that triangle_cokernel.ny
uses for the triangle (IsRecurrent), for every graph: every
configuration d reaches σ by adding grains x and stabilising. It has
maps both ways to Recurrent σ. One way, σ is reached from m, so it is
recurrent; this corresponds to Lemma 2.14 of the paper, whose
accessibility fires vertices selectively instead of stabilising. The
other way, for every d take x = (σ + ε) - stab d, defined as
stab d < δ < ε; then stab (d + x) = stab (stab d + x) = stab (σ + ε) =
σ. `}
def Accessible (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (s : Config n)
  : Type
  ≔ (d : Config n)
    → Pair (Config n) (x ↦ Id (Config n) (stab n G r (vadd n d x)) s)

def recurrent_from_accessible (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (s : Config n) (a : Accessible n G r s)
  : Recurrent n G r s
  ≔
  let m : Config n ≔ stab_twice_degrees n G r in
  tr (Config n) (Recurrent n G r) (stab n G r (vadd n m (a m .fst))) s
    (a m .snd)
    (recurrent_stab_add n G r m (a m .fst)
       (stab_twice_degrees_recurrent n G r))

def accessible_from_recurrent (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (s : Config n) (h : Recurrent n G r s)
  : Accessible n G r s
  ≔ d ↦
  let e : Config n ≔ epsilon n G r in
  let t : Config n ≔ stab n G r d in
  let x : Config n ≔ vsub n (vadd n s e) t in
  (x,
   calc
     stab n G r (vadd n d x)
     = stab n G r (vadd n t x)
         by ← stab_stab_add n G r d x
     = stab n G r (vadd n x t)
         by ap (stab n G r) (vadd_comm n t x)
     = stab n G r (vadd n s e)
         by ap (stab n G r)
              (vsub_add_from_le n (vadd n s e) t
                 (i ↦
                  le_trans (t i) (e i) (nat_add (s i) (e i))
                    (le_epsilon_from_stable n G r t (stable_stab n G r d) i)
                    (le_add_left (s i) (e i))))
     = s
         by h ∎)

{` Accessibility carries the grains as data, so it need not be a
proposition. On a graph with a vertex v besides the sink, if x takes d
to a recurrent σ, then so does x + ε, and x + ε differs from x at v, as
ε is positive there. `}
def no_accessible_is_prop (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (v : Fin n) (s : Config n) (h : Recurrent n G r s)
  (p : IsProp (Accessible n G r s))
  : Empty
  ≔
  let e : Config n ≔ epsilon n G r in
  let a : Accessible n G r s ≔ accessible_from_recurrent n G r s h in
  let a' : Accessible n G r s ≔ d ↦ (
    vadd n (a d .fst) e,
    calc
      stab n G r (vadd n d (vadd n (a d .fst) e))
      = stab n G r (vadd n (vadd n d (a d .fst)) e)
          by ← ap (stab n G r) (vadd_assoc n d (a d .fst) e)
      = stab n G r (vadd n (stab n G r (vadd n d (a d .fst))) e)
          by ← stab_stab_add n G r (vadd n d (a d .fst)) e
      = stab n G r (vadd n s e)
          by ap (y ↦ stab n G r (vadd n y e)) (a d .snd)
      = s
          by h ∎) in
  let x : Config n ≔ a (vzero n) .fst in
  nat_neq_add_pos (x v) (e v)
    (le_trans 1 (suc. (degree n G v)) (e v) () (degree_lt_epsilon n G r v))
    (happly (Fin n) Nat x (vadd n x e) (p a a' (refl (vzero n)) .fst) v)

{` The group. The recurrent configurations form an abelian group under
stabilised addition (recurrent_group), with unit stab ε and negative
stab ((ε - σ) + ε), which is stab (2ε - σ). The paper obtains this group
from Lemmas 2.13 to 2.15, with one recurrent configuration in each class
(Corollary 2.16); here its laws are checked directly. Recurrent
configurations are stable and add as stable configurations do, so
associativity and commutativity come from the monoid of stable
configurations. The unit: stab ε is recurrent as ε ≥ m, and
stab (stab ε + σ) = stab (σ + ε) = σ. The negative: σ ≤ ε as σ is
stable, so stab (stab ((ε - σ) + ε) + σ) = stab (ε + ε) =
stab (stab ε + ε) = stab ε. `}
def RecurrentConfig (n : Nat) (G : Graph n) (r : SinkReachable n G) : Type
  ≔ Pair (Config n) (Recurrent n G r)

def recurrent_config_id (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : RecurrentConfig n G r) (e : Id (Config n) (x .fst) (y .fst))
  : Id (RecurrentConfig n G r) x y
  ≔ pair_id_from_fst (Config n) (Recurrent n G r) (recurrent_is_prop n G r)
      x y e

def recurrent_config_is_set (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : IsSet (RecurrentConfig n G r)
  ≔ pair_is_set (Config n) (config_is_set n) (Recurrent n G r)
      (recurrent_is_prop n G r)

def stable_config_from_recurrent (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (x : RecurrentConfig n G r)
  : StableConfig n G
  ≔ (x .fst, stable_from_recurrent n G r (x .fst) (x .snd))

def recurrent_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : RecurrentConfig n G r)
  : RecurrentConfig n G r
  ≔ (
  stab n G r (vadd n (x .fst) (y .fst)),
  recurrent_stab_add n G r (x .fst) (y .fst) (x .snd))

def recurrent_unit (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : RecurrentConfig n G r
  ≔ (
  stab n G r (epsilon n G r),
  recurrent_stab_from_le n G r (epsilon n G r)
    (le_epsilon_from_stable n G r (stab_twice_degrees n G r)
       (stable_stab n G r (twice_degrees n G))))

def recurrent_neg (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : RecurrentConfig n G r)
  : RecurrentConfig n G r
  ≔
  let e : Config n ≔ epsilon n G r in
  let m : Config n ≔ stab_twice_degrees n G r in
  let y : Config n ≔ vadd n (vsub n e (x .fst)) e in
  (stab n G r y,
   recurrent_stab_from_le n G r y
     (i ↦
      le_trans (m i) (e i) (y i)
        (le_epsilon_from_stable n G r m
           (stable_stab n G r (twice_degrees n G)) i)
        (le_add_left (vsub n e (x .fst) i) (e i))))

def recurrent_add_unit_left (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r)
      (recurrent_add n G r (recurrent_unit n G r) x) x
  ≔ recurrent_config_id n G r
      (recurrent_add n G r (recurrent_unit n G r) x) x
      (calc
         stab n G r (vadd n (stab n G r (epsilon n G r)) (x .fst))
         = stab n G r (vadd n (epsilon n G r) (x .fst))
             by stab_stab_add n G r (epsilon n G r) (x .fst)
         = stab n G r (vadd n (x .fst) (epsilon n G r))
             by ap (stab n G r) (vadd_comm n (epsilon n G r) (x .fst))
         = x .fst
             by x .snd ∎)

def recurrent_add_inverse_left (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (x : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r)
      (recurrent_add n G r (recurrent_neg n G r x) x)
      (recurrent_unit n G r)
  ≔
  let e : Config n ≔ epsilon n G r in
  let s : Config n ≔ x .fst in
  let u : Config n ≔ vsub n e s in
  recurrent_config_id n G r (recurrent_add n G r (recurrent_neg n G r x) x)
    (recurrent_unit n G r)
    (calc
       stab n G r (vadd n (stab n G r (vadd n u e)) s)
       = stab n G r (vadd n (vadd n u e) s)
           by stab_stab_add n G r (vadd n u e) s
       = stab n G r (vadd n (vadd n u s) e)
           by ap (stab n G r) (vadd_right_comm n u e s)
       = stab n G r (vadd n e e)
           by ap (y ↦ stab n G r (vadd n y e))
                (vsub_add_from_le n e s
                   (le_epsilon_from_stable n G r s
                      (stable_from_recurrent n G r s (x .snd))))
       = stab n G r (vadd n (stab n G r e) e)
           by ← stab_stab_add n G r e e
       = stab n G r e
           by recurrent_unit n G r .snd ∎)

def recurrent_add_assoc (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y z : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r)
      (recurrent_add n G r (recurrent_add n G r x y) z)
      (recurrent_add n G r x (recurrent_add n G r y z))
  ≔ recurrent_config_id n G r
      (recurrent_add n G r (recurrent_add n G r x y) z)
      (recurrent_add n G r x (recurrent_add n G r y z))
      (stable_add_assoc n G r (stable_config_from_recurrent n G r x)
         (stable_config_from_recurrent n G r y)
         (stable_config_from_recurrent n G r z) .fst)

def recurrent_add_comm (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r) (recurrent_add n G r x y)
      (recurrent_add n G r y x)
  ≔ recurrent_config_id n G r (recurrent_add n G r x y)
      (recurrent_add n G r y x)
      (stable_add_comm n G r (stable_config_from_recurrent n G r x)
         (stable_config_from_recurrent n G r y) .fst)

def recurrent_group (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : AbelianGroup (RecurrentConfig n G r)
  ≔ (
  is_set ≔ recurrent_config_is_set n G r,
  add ≔ recurrent_add n G r,
  zero ≔ recurrent_unit n G r,
  neg ≔ recurrent_neg n G r,
  unit_left ≔ recurrent_add_unit_left n G r,
  inverse_left ≔ recurrent_add_inverse_left n G r,
  assoc ≔ recurrent_add_assoc n G r,
  comm ≔ recurrent_add_comm n G r)

{` The group belongs to the graph, not to the paths to the sink. A
witness of SinkReachable lists a path from each vertex to the sink, and
such paths need not be unique. stab is computed from a witness, but its
value does not depend on the witness (stab_eq_from_reachable in
stabilisation.ny). So for two witnesses r0 and r1, stabilised sums of
stable configurations agree, ε agrees, and a configuration recurrent
for r0 is recurrent for r1. The map from the recurrent configurations
for r0 to those for r1 that keeps the configuration has contractible
fibres, so it is an equivalence (recurrent_config_from_reachable_equiv),
and it preserves sums, and so the unit and negatives. `}
def stable_add_eq_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (x y : StableConfig n G)
  : Id (StableConfig n G) (stable_add n G r0 x y) (stable_add n G r1 x y)
  ≔ stable_config_id n G (stable_add n G r0 x y) (stable_add n G r1 x y)
      (stab_eq_from_reachable n G r0 r1 (vadd n (x .fst) (y .fst)))

def epsilon_eq_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G)
  : Id (Config n) (epsilon n G r0) (epsilon n G r1)
  ≔ ap (vsub n (twice_degrees n G))
      (stab_eq_from_reachable n G r0 r1 (twice_degrees n G))

def recurrent_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (s : Config n) (h : Recurrent n G r0 s)
  : Recurrent n G r1 s
  ≔ calc
  stab n G r1 (vadd n s (epsilon n G r1))
  = stab n G r1 (vadd n s (epsilon n G r0))
      by ← ap (y ↦ stab n G r1 (vadd n s y))
             (epsilon_eq_from_reachable n G r0 r1)
  = stab n G r0 (vadd n s (epsilon n G r0))
      by ← stab_eq_from_reachable n G r0 r1 (vadd n s (epsilon n G r0))
  = s
      by h ∎

def recurrent_config_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (x : RecurrentConfig n G r0)
  : RecurrentConfig n G r1
  ≔ (x .fst, recurrent_from_reachable n G r0 r1 (x .fst) (x .snd))

def recurrent_config_from_reachable_equiv (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (y : RecurrentConfig n G r1)
  : Contr
      (Fibre (RecurrentConfig n G r0) (RecurrentConfig n G r1)
         (recurrent_config_from_reachable n G r0 r1) y)
  ≔ contr_fibre_from_inverse (RecurrentConfig n G r0)
      (RecurrentConfig n G r1) (recurrent_config_is_set n G r1)
      (recurrent_config_from_reachable n G r0 r1)
      (recurrent_config_from_reachable n G r1 r0)
      (x ↦
       recurrent_config_id n G r0
         (recurrent_config_from_reachable n G r1 r0
            (recurrent_config_from_reachable n G r0 r1 x)) x
         (refl (x .fst)))
      (z ↦
       recurrent_config_id n G r1
         (recurrent_config_from_reachable n G r0 r1
            (recurrent_config_from_reachable n G r1 r0 z)) z
         (refl (z .fst))) y

def recurrent_add_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (x y : RecurrentConfig n G r0)
  : Id (RecurrentConfig n G r1)
      (recurrent_config_from_reachable n G r0 r1 (recurrent_add n G r0 x y))
      (recurrent_add n G r1 (recurrent_config_from_reachable n G r0 r1 x)
         (recurrent_config_from_reachable n G r0 r1 y))
  ≔ recurrent_config_id n G r1
      (recurrent_config_from_reachable n G r0 r1 (recurrent_add n G r0 x y))
      (recurrent_add n G r1 (recurrent_config_from_reachable n G r0 r1 x)
         (recurrent_config_from_reachable n G r0 r1 y))
      (stab_eq_from_reachable n G r0 r1 (vadd n (x .fst) (y .fst)))

def recurrent_unit_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G)
  : Id (RecurrentConfig n G r1)
      (recurrent_config_from_reachable n G r0 r1 (recurrent_unit n G r0))
      (recurrent_unit n G r1)
  ≔ group_hom_zero (RecurrentConfig n G r0) (RecurrentConfig n G r1)
      (recurrent_group n G r0) (recurrent_group n G r1)
      (recurrent_config_from_reachable n G r0 r1)
      (recurrent_add_from_reachable n G r0 r1)

def recurrent_neg_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (x : RecurrentConfig n G r0)
  : Id (RecurrentConfig n G r1)
      (recurrent_config_from_reachable n G r0 r1 (recurrent_neg n G r0 x))
      (recurrent_neg n G r1 (recurrent_config_from_reachable n G r0 r1 x))
  ≔ group_hom_neg (RecurrentConfig n G r0) (RecurrentConfig n G r1)
      (recurrent_group n G r0) (recurrent_group n G r1)
      (recurrent_config_from_reachable n G r0 r1)
      (recurrent_add_from_reachable n G r0 r1) x

{` On the graph with no vertex besides the sink, the group is trivial,
and accessibility is a proposition. `}
def empty_recurrent_contr
  : Contr (RecurrentConfig 0 empty_graph empty_reachable)
  ≔ (
  centre ≔ recurrent_unit 0 empty_graph empty_reachable,
  contract ≔ x ↦
    recurrent_config_id 0 empty_graph empty_reachable x
      (recurrent_unit 0 empty_graph empty_reachable)
      (funext (Fin 0) Nat (x .fst)
         (recurrent_unit 0 empty_graph empty_reachable .fst)
         (k ↦ match k [ ])))

def empty_accessible_is_prop (s : Config 0)
  : IsProp (Accessible 0 empty_graph empty_reachable s)
  ≔ pi_is_prop (Config 0)
      (d ↦
       Pair (Config 0)
         (x ↦
          Id (Config 0) (stab 0 empty_graph empty_reachable (vadd 0 d x)) s))
      (d ↦
       pair_is_prop (Config 0)
         (c c' ↦ funext (Fin 0) Nat c c' (k ↦ match k [ ]))
         (x ↦
          Id (Config 0) (stab 0 empty_graph empty_reachable (vadd 0 d x)) s)
         (x ↦
          config_is_set 0 (stab 0 empty_graph empty_reachable (vadd 0 d x))
            s))

{` On the path of stabilisation.ny, ε = (3, 3, 2), and the unit is
(1, 1, 0), the configuration that line_stable_example adds to itself. `}
def line_epsilon_example
  : Id (Config 3) (epsilon 3 line_graph line_reachable) (line_vector 3 3 2)
  ≔ funext (Fin 3) Nat (epsilon 3 line_graph line_reachable)
      (line_vector 3 3 2)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])

def line_unit_example
  : Id (Config 3) (recurrent_unit 3 line_graph line_reachable .fst)
      (line_vector 1 1 0)
  ≔ funext (Fin 3) Nat (recurrent_unit 3 line_graph line_reachable .fst)
      (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])

{` On the triangle, ε = (3, 3), and the unit of the group is (1, 1), the
idempotent that has no negative in the monoid of stable configurations
(no_triangle_stable_inverse). One grain at the first vertex is
recurrent, with negative one grain at the second, and the configuration
with no grains is not recurrent. `}
def triangle_epsilon_example
  : Id (Config 2)
      (epsilon 2 (complete_graph 2) (complete_graph_reachable 2))
      (vector2 3 3)
  ≔ funext (Fin 2) Nat
      (epsilon 2 (complete_graph 2) (complete_graph_reachable 2))
      (vector2 3 3)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def triangle_unit_example
  : Id (Config 2)
      (recurrent_unit 2 (complete_graph 2) (complete_graph_reachable 2)
         .fst) (vector2 1 1)
  ≔ funext (Fin 2) Nat
      (recurrent_unit 2 (complete_graph 2) (complete_graph_reachable 2)
         .fst) (vector2 1 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def triangle_recurrent_example
  : Recurrent 2 (complete_graph 2) (complete_graph_reachable 2)
      (vector2 1 0)
  ≔ funext (Fin 2) Nat
      (stab 2 (complete_graph 2) (complete_graph_reachable 2)
         (vadd 2 (vector2 1 0)
            (epsilon 2 (complete_graph 2) (complete_graph_reachable 2))))
      (vector2 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def triangle_neg_example
  : Id (Config 2)
      (recurrent_neg 2 (complete_graph 2) (complete_graph_reachable 2)
         (vector2 1 0, triangle_recurrent_example) .fst) (vector2 0 1)
  ≔ funext (Fin 2) Nat
      (recurrent_neg 2 (complete_graph 2) (complete_graph_reachable 2)
         (vector2 1 0, triangle_recurrent_example) .fst) (vector2 0 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def no_triangle_zero_recurrent
  (h : Recurrent 2 (complete_graph 2) (complete_graph_reachable 2)
         (vzero 2))
  : Empty
  ≔ no_suc_eq_zero 0
      (happly (Fin 2) Nat
         (stab 2 (complete_graph 2) (complete_graph_reachable 2)
            (vadd 2 (vzero 2)
               (epsilon 2 (complete_graph 2) (complete_graph_reachable 2))))
         (vzero 2) h none.)

{` On loop_graph, ε = (7, 3), and the unit is (1, 1). Two grains at a and
one at b is recurrent, and added to itself it gives (3, 1), which added
to itself gives the unit (loop_stable_example). So (2, 1) has order 4. `}
def loop_epsilon_example
  : Id (Config 2) (epsilon 2 loop_graph loop_reachable) (vector2 7 3)
  ≔ funext (Fin 2) Nat (epsilon 2 loop_graph loop_reachable) (vector2 7 3)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def loop_unit_example
  : Id (Config 2) (recurrent_unit 2 loop_graph loop_reachable .fst)
      (vector2 1 1)
  ≔ funext (Fin 2) Nat (recurrent_unit 2 loop_graph loop_reachable .fst)
      (vector2 1 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def loop_recurrent_example
  : Recurrent 2 loop_graph loop_reachable (vector2 2 1)
  ≔ funext (Fin 2) Nat
      (stab 2 loop_graph loop_reachable
         (vadd 2 (vector2 2 1) (epsilon 2 loop_graph loop_reachable)))
      (vector2 2 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])

def loop_double_example
  : Id (Config 2)
      (stab 2 loop_graph loop_reachable
         (vadd 2 (vector2 2 1) (vector2 2 1))) (vector2 3 1)
  ≔ funext (Fin 2) Nat
      (stab 2 loop_graph loop_reachable
         (vadd 2 (vector2 2 1) (vector2 2 1))) (vector2 3 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])
