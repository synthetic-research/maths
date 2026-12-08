{` Adding and stabilising.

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

Examples: the graph with no vertex besides the sink, whose stable
configurations form a contractible type (empty_stable_contr); and
stabilised sums, computed and checked by refl, on the path of
stabilisation.ny, on the triangle, and on a directed graph on two
vertices that is not symmetric and has a loop (loop_graph).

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
  ≔ (
  e,
  is_prop_over (Config n) (Stable n G) (stable_is_prop n G) (x .fst)
    (y .fst) e (x .snd) (y .snd))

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
