{` The critical group of a graph whose sink is global: adding and
stabilising, recurrence and the group, and the group as the quotient of
configurations by their classes.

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

One recurrent configuration in each class, and the quotient. Write
rec c = stab (c + ε) (recurrent_of): it is recurrent and lies in the
class of c. Two recurrent configurations in the same class are equal
(recurrent_unique, the statement of Lemma 2.15 of the paper): adding the
grains of a witness to both and stabilising gives the same
configuration, and rec of those grains cancels in the group. So
SameClass c d, which carries witnesses, has maps both ways to the
proposition rec c = rec d, and for every family of propositions with
maps both ways to SameClass, the recurrent configurations related to c
form a contractible type (recurrent_in_class_contr). rec sends sums to
stabilised sums (recurrent_of_add), and the recurrent configurations
with rec have the universal property of the quotient of configurations
by SameClass (recurrent_universal): this constructs the quotient for
every graph whose sink is global, without quotient types. rec does not
depend on the paths to the sink either (recurrent_of_from_reachable).

Examples. On the graph with no vertex besides the sink, the stable and
the recurrent configurations each form a contractible type
(empty_stable_contr, empty_recurrent_contr), and accessibility is a
proposition. On the path of stabilisation.ny, on the triangle, and on a
directed graph on two vertices that is not symmetric and has a loop
(loop_graph), stabilised sums, ε and the unit of the group are computed
and checked by refl. On the triangle, the unit is the idempotent of
no_triangle_stable_inverse. A single grain at each vertex of the path
lies in the class of 0, so the group of the path is trivial
(line_recurrent_contr), as is the group of the graph with no vertex
besides the sink (empty_recurrent_contr_from_points); on loop_graph,
(5, 0) and (0, 3) lie in one class, whose recurrent configuration is
(2, 1). triangle_graph.ny shows that the group of the triangle is ℤ/3.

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

{` One recurrent configuration in each class. Write
rec c = stab (c + ε); the definition is named recurrent_of, as Narya
does not accept rec as a name. It is recurrent, as c + ε ≥ ε ≥ m. It
lies in the class of c, as ε lies in the class of 0: stabilising
2δ = ε + m gives m, so ε + m and 0 + m lie in the same class, and m
cancels (epsilon_same_class_zero). `}
def recurrent_of (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : RecurrentConfig n G r
  ≔
  let e : Config n ≔ epsilon n G r in
  let m : Config n ≔ stab_twice_degrees n G r in
  (stab n G r (vadd n c e),
   recurrent_stab_from_le n G r (vadd n c e)
     (i ↦
      le_trans (m i) (e i) (nat_add (c i) (e i))
        (le_epsilon_from_stable n G r m
           (stable_stab n G r (twice_degrees n G)) i)
        (le_add_left (c i) (e i))))

def epsilon_same_class_zero (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : SameClass n G (epsilon n G r) (vzero n)
  ≔
  let e : Config n ≔ epsilon n G r in
  let m : Config n ≔ stab_twice_degrees n G r in
  same_class_cancel_right n G e (vzero n) m
    (same_class_trans n G (vadd n e m) (twice_degrees n G)
       (vadd n (vzero n) m)
       (same_class_from_id n G (vadd n e m) (twice_degrees n G)
          (epsilon_add n G r))
       (same_class_trans n G (twice_degrees n G) m (vadd n (vzero n) m)
          (same_class_stab n G r (twice_degrees n G))
          (same_class_from_id n G m (vadd n (vzero n) m)
             (inv (Config n) (vadd n (vzero n) m) m (vadd_zero_left n m)))))

def same_class_recurrent_of (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c : Config n)
  : SameClass n G c (recurrent_of n G r c .fst)
  ≔ same_class_trans n G c (vadd n c (epsilon n G r))
      (recurrent_of n G r c .fst)
      (same_class_add n G c c (vzero n) (epsilon n G r)
         (same_class_refl n G c)
         (same_class_sym n G (epsilon n G r) (vzero n)
            (epsilon_same_class_zero n G r)))
      (same_class_stab n G r (vadd n c (epsilon n G r)))

{` rec fixes recurrent configurations. `}
def recurrent_of_recurrent (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r) (recurrent_of n G r (x .fst)) x
  ≔ recurrent_config_id n G r (recurrent_of n G r (x .fst)) x (x .snd)

{` Adding grains z to a recurrent σ adds rec z in the group:
rec z ⊕ σ = stab (stab (z + ε) + σ) = stab ((σ + z) + ε) =
stab (stab (σ + z) + ε) = stab (σ + z), the last because stab (σ + z)
is recurrent. `}
def stab_recurrent_of_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x : RecurrentConfig n G r) (z : Config n)
  : Id (Config n) (recurrent_add n G r (recurrent_of n G r z) x .fst)
      (stab n G r (vadd n (x .fst) z))
  ≔
  let e : Config n ≔ epsilon n G r in
  calc
    stab n G r (vadd n (stab n G r (vadd n z e)) (x .fst))
    = stab n G r (vadd n (vadd n z e) (x .fst))
        by stab_stab_add n G r (vadd n z e) (x .fst)
    = stab n G r (vadd n (vadd n (x .fst) z) e)
        by ap (stab n G r)
             (cat (Config n) (vadd n (vadd n z e) (x .fst))
                (vadd n (vadd n z (x .fst)) e)
                (vadd n (vadd n (x .fst) z) e)
                (vadd_right_comm n z e (x .fst))
                (ap (y ↦ vadd n y e) (vadd_comm n z (x .fst))))
    = stab n G r (vadd n (stab n G r (vadd n (x .fst) z)) e)
        by ← stab_stab_add n G r (vadd n (x .fst) z) e
    = stab n G r (vadd n (x .fst) z)
        by recurrent_stab_add n G r (x .fst) z (x .snd) ∎

{` Stabilisation forgets the class, up to added grains. If c and d lie
in the same class, with witness (u, v), add D·u + D·v to both: firing u
from c + D·v + D·u and v from d + D·u + D·v is legal, and reaches
c + A·u + D·v = d + A·v + D·u (firing_word in chip_firing.ny). So c and
d with these grains added have the same stabilisation. `}
def class_grains (n : Nat) (G : Graph n) (c d : Config n)
  (s : SameClass n G c d)
  : Config n
  ≔ vadd n (deg_apply n G (s .fst)) (deg_apply n G (s .snd .fst))

def stab_same_class (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c d : Config n) (s : SameClass n G c d)
  : Id (Config n) (stab n G r (vadd n c (class_grains n G c d s)))
      (stab n G r (vadd n d (class_grains n G c d s)))
  ≔
  let u : Fin n → Nat ≔ s .fst in
  let v : Fin n → Nat ≔ s .snd .fst in
  let du : Config n ≔ deg_apply n G u in
  let dv : Config n ≔ deg_apply n G v in
  let au : Config n ≔ adj_apply n G u in
  let av : Config n ≔ adj_apply n G v in
  calc
    stab n G r (vadd n c (vadd n du dv))
    = stab n G r (vadd n (vadd n c dv) du)
        by ap (stab n G r)
             (cat (Config n) (vadd n c (vadd n du dv))
                (vadd n c (vadd n dv du)) (vadd n (vadd n c dv) du)
                (ap (vadd n c) (vadd_comm n du dv))
                (inv (Config n) (vadd n (vadd n c dv) du)
                   (vadd n c (vadd n dv du)) (vadd_assoc n c dv du)))
    = stab n G r (endpoint n G (vadd n (vadd n c dv) du) (firing_word n u))
        by ← stab_endpoint n G r (vadd n (vadd n c dv) du)
               (firing_word n u) (legal_firing_word n G (vadd n c dv) u)
    = stab n G r (vadd n (vadd n c dv) au)
        by ap (stab n G r) (endpoint_firing_word n G (vadd n c dv) u)
    = stab n G r (vadd n c (vadd n au dv))
        by ap (stab n G r)
             (cat (Config n) (vadd n (vadd n c dv) au)
                (vadd n (vadd n c au) dv) (vadd n c (vadd n au dv))
                (vadd_right_comm n c dv au) (vadd_assoc n c au dv))
    = stab n G r (vadd n d (vadd n av du))
        by ap (stab n G r) (s .snd .snd)
    = stab n G r (vadd n (vadd n d du) av)
        by ← ap (stab n G r)
               (cat (Config n) (vadd n (vadd n d du) av)
                  (vadd n (vadd n d av) du) (vadd n d (vadd n av du))
                  (vadd_right_comm n d du av) (vadd_assoc n d av du))
    = stab n G r (endpoint n G (vadd n (vadd n d du) dv) (firing_word n v))
        by ← ap (stab n G r) (endpoint_firing_word n G (vadd n d du) v)
    = stab n G r (vadd n (vadd n d du) dv)
        by stab_endpoint n G r (vadd n (vadd n d du) dv) (firing_word n v)
             (legal_firing_word n G (vadd n d du) v)
    = stab n G r (vadd n d (vadd n du dv))
        by ap (stab n G r) (vadd_assoc n d du dv) ∎

{` Uniqueness, the statement of Lemma 2.15 of the paper: two recurrent
configurations in the same class are equal. Adding the grains e of a
witness and stabilising gives the same configuration, so
rec e ⊕ σ = rec e ⊕ τ, and rec e cancels in the group. The paper obtains
its group from uniqueness (Corollary 2.16); here the group comes first,
and gives uniqueness. `}
def recurrent_unique (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (x y : RecurrentConfig n G r) (s : SameClass n G (x .fst) (y .fst))
  : Id (RecurrentConfig n G r) x y
  ≔
  let e : Config n ≔ class_grains n G (x .fst) (y .fst) s in
  group_add_cancel_left (RecurrentConfig n G r) (recurrent_group n G r)
    (recurrent_of n G r e) x y
    (recurrent_config_id n G r
       (recurrent_add n G r (recurrent_of n G r e) x)
       (recurrent_add n G r (recurrent_of n G r e) y)
       (calc
          recurrent_add n G r (recurrent_of n G r e) x .fst
          = stab n G r (vadd n (x .fst) e)
              by stab_recurrent_of_add n G r x e
          = stab n G r (vadd n (y .fst) e)
              by stab_same_class n G r (x .fst) (y .fst) s
          = recurrent_add n G r (recurrent_of n G r e) y .fst
              by ← stab_recurrent_of_add n G r y e ∎))

{` So SameClass c d, which carries witnesses, has maps both ways to the
proposition rec c = rec d. `}
def recurrent_of_from_same_class (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c d : Config n) (s : SameClass n G c d)
  : Id (RecurrentConfig n G r) (recurrent_of n G r c)
      (recurrent_of n G r d)
  ≔ recurrent_unique n G r (recurrent_of n G r c) (recurrent_of n G r d)
      (same_class_trans n G (recurrent_of n G r c .fst) c
         (recurrent_of n G r d .fst)
         (same_class_sym n G c (recurrent_of n G r c .fst)
            (same_class_recurrent_of n G r c))
         (same_class_trans n G c d (recurrent_of n G r d .fst) s
            (same_class_recurrent_of n G r d)))

def same_class_from_recurrent_of (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c d : Config n)
  (p : Id (RecurrentConfig n G r) (recurrent_of n G r c)
         (recurrent_of n G r d))
  : SameClass n G c d
  ≔ same_class_trans n G c (recurrent_of n G r c .fst) d
      (same_class_recurrent_of n G r c)
      (same_class_trans n G (recurrent_of n G r c .fst)
         (recurrent_of n G r d .fst) d
         (same_class_from_id n G (recurrent_of n G r c .fst)
            (recurrent_of n G r d .fst) (p .fst))
         (same_class_sym n G d (recurrent_of n G r d .fst)
            (same_class_recurrent_of n G r d)))

{` Exactly one recurrent configuration in each class, as a contractible
type, without truncation. For every family of propositions P c d with
maps both ways to SameClass c d, the recurrent configurations σ with
P c σ form a contractible type, with centre rec c. For example, P c d
may be rec c = rec d (recurrent_of_class_contr). `}
def recurrent_in_class_contr (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (P : Config n → Config n → Type)
  (hP : (c d : Config n) → IsProp (P c d))
  (f : (c d : Config n) → P c d → SameClass n G c d)
  (g : (c d : Config n) → SameClass n G c d → P c d) (c : Config n)
  : Contr (Pair (RecurrentConfig n G r) (x ↦ P c (x .fst)))
  ≔
  let z : Pair (RecurrentConfig n G r) (x ↦ P c (x .fst)) ≔ (
    recurrent_of n G r c,
    g c (recurrent_of n G r c .fst) (same_class_recurrent_of n G r c)) in
  (centre ≔ z,
   contract ≔ y ↦
     pair_id_from_fst (RecurrentConfig n G r) (x ↦ P c (x .fst))
       (x ↦ hP c (x .fst)) y z
       (recurrent_unique n G r (y .fst) (recurrent_of n G r c)
          (same_class_trans n G (y .fst .fst) c (recurrent_of n G r c .fst)
             (same_class_sym n G c (y .fst .fst)
                (f c (y .fst .fst) (y .snd)))
             (same_class_recurrent_of n G r c))))

def recurrent_of_class_contr (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (c : Config n)
  : Contr
      (Pair (RecurrentConfig n G r)
         (x ↦
          Id (RecurrentConfig n G r) (recurrent_of n G r c)
            (recurrent_of n G r (x .fst))))
  ≔ recurrent_in_class_contr n G r
      (c d ↦
       Id (RecurrentConfig n G r) (recurrent_of n G r c)
         (recurrent_of n G r d))
      (c d ↦
       recurrent_config_is_set n G r (recurrent_of n G r c)
         (recurrent_of n G r d)) (same_class_from_recurrent_of n G r)
      (recurrent_of_from_same_class n G r) c

{` The quotient. rec sends 0 to the unit and sums to stabilised sums:
rec c ⊕ rec d = stab (stab (d + ε) + c) = stab ((c + d) + ε), as
stab_recurrent_of_add shows with σ = rec d. `}
def recurrent_of_zero (n : Nat) (G : Graph n) (r : SinkReachable n G)
  : Id (RecurrentConfig n G r) (recurrent_of n G r (vzero n))
      (recurrent_unit n G r)
  ≔ recurrent_config_id n G r (recurrent_of n G r (vzero n))
      (recurrent_unit n G r)
      (ap (stab n G r) (vadd_zero_left n (epsilon n G r)))

def recurrent_of_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (c d : Config n)
  : Id (RecurrentConfig n G r) (recurrent_of n G r (vadd n c d))
      (recurrent_add n G r (recurrent_of n G r c) (recurrent_of n G r d))
  ≔ recurrent_config_id n G r (recurrent_of n G r (vadd n c d))
      (recurrent_add n G r (recurrent_of n G r c) (recurrent_of n G r d))
      (inv (Config n)
         (recurrent_add n G r (recurrent_of n G r c) (recurrent_of n G r d)
            .fst) (stab n G r (vadd n (vadd n c d) (epsilon n G r)))
         (calc
            recurrent_add n G r (recurrent_of n G r c)
              (recurrent_of n G r d) .fst
            = stab n G r (vadd n (recurrent_of n G r d .fst) c)
                by stab_recurrent_of_add n G r (recurrent_of n G r d) c
            = stab n G r (vadd n (vadd n d (epsilon n G r)) c)
                by stab_stab_add n G r (vadd n d (epsilon n G r)) c
            = stab n G r (vadd n (vadd n c d) (epsilon n G r))
                by ap (stab n G r)
                     (cat (Config n) (vadd n (vadd n d (epsilon n G r)) c)
                        (vadd n (vadd n d c) (epsilon n G r))
                        (vadd n (vadd n c d) (epsilon n G r))
                        (vadd_right_comm n d (epsilon n G r) c)
                        (ap (y ↦ vadd n y (epsilon n G r))
                           (vadd_comm n d c))) ∎))

{` The universal property of the quotient. A map f from configurations
to a set X that respects the classes factors through rec, as
f c = f (rec c), and the factor is unique, as rec fixes recurrent
configurations: the factorisations form a contractible type, as
quotient_universal shows for the triangle in triangle_graph.ny. The
factor of an additive map preserves addition (recurrent_lift_add), so
the factor of a map into an abelian group that preserves sums is a
homomorphism (recurrent_lift_hom). `}
def RespectsClasses (n : Nat) (G : Graph n) (X : Type) (f : Config n → X)
  : Type
  ≔ (c d : Config n) → SameClass n G c d → Id X (f c) (f d)

def recurrent_lift (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (f : Config n → X) (x : RecurrentConfig n G r)
  : X
  ≔ f (x .fst)

def recurrent_lift_factor (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (f : Config n → X) (h : RespectsClasses n G X f)
  (c : Config n)
  : Id X (f c) (recurrent_lift n G r X f (recurrent_of n G r c))
  ≔ h c (recurrent_of n G r c .fst) (same_class_recurrent_of n G r c)

def recurrent_lift_unique (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (f : Config n → X) (g : RecurrentConfig n G r → X)
  (k : (c : Config n) → Id X (f c) (g (recurrent_of n G r c)))
  (x : RecurrentConfig n G r)
  : Id X (g x) (recurrent_lift n G r X f x)
  ≔ cat X (g x) (g (recurrent_of n G r (x .fst))) (f (x .fst))
      (ap g
         (inv (RecurrentConfig n G r) (recurrent_of n G r (x .fst)) x
            (recurrent_of_recurrent n G r x)))
      (inv X (f (x .fst)) (g (recurrent_of n G r (x .fst))) (k (x .fst)))

def RecurrentFactorisation (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (f : Config n → X)
  : Type
  ≔ Pair (RecurrentConfig n G r → X)
      (g ↦ (c : Config n) → Id X (f c) (g (recurrent_of n G r c)))

def recurrent_universal (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (s : IsSet X) (f : Config n → X) (h : RespectsClasses n G X f)
  : Contr (RecurrentFactorisation n G r X f)
  ≔ (
  centre ≔ (recurrent_lift n G r X f, recurrent_lift_factor n G r X f h),
  contract ≔ v ↦
    let e
      : Id (RecurrentConfig n G r → X) (v .fst) (recurrent_lift n G r X f)
      ≔ funext (RecurrentConfig n G r) X (v .fst)
          (recurrent_lift n G r X f)
          (recurrent_lift_unique n G r X f (v .fst) (v .snd)) in
    (e,
     c ⤇
       is_set_square X s (f c.0) (f c.1) (v .fst (recurrent_of n G r c.0))
         (recurrent_lift n G r X f (recurrent_of n G r c.1)) (refl f c.2)
         (e (refl (recurrent_of n G r) c.2)) (v .snd c.0)
         (recurrent_lift_factor n G r X f h c.1)))

def recurrent_lift_add (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (X : Type) (add : X → X → X) (f : Config n → X)
  (h : RespectsClasses n G X f)
  (m : (c d : Config n) → Id X (f (vadd n c d)) (add (f c) (f d)))
  (x y : RecurrentConfig n G r)
  : Id X (recurrent_lift n G r X f (recurrent_add n G r x y))
      (add (recurrent_lift n G r X f x) (recurrent_lift n G r X f y))
  ≔
  let s : Config n ≔ vadd n (x .fst) (y .fst) in
  cat X (f (stab n G r s)) (f s) (add (f (x .fst)) (f (y .fst)))
    (inv X (f s) (f (stab n G r s))
       (h s (stab n G r s) (same_class_stab n G r s)))
    (m (x .fst) (y .fst))

def recurrent_lift_hom (n : Nat) (G : Graph n) (r : SinkReachable n G)
  (Y : Type) (H : AbelianGroup Y) (f : Config n → Y)
  (h : RespectsClasses n G Y f)
  (m : (c d : Config n) → Id Y (f (vadd n c d)) (H .add (f c) (f d)))
  : GroupHom (RecurrentConfig n G r) Y (recurrent_group n G r) H
  ≔ (
  map ≔ recurrent_lift n G r Y f,
  map_add ≔ recurrent_lift_add n G r Y (H .add) f h m)

{` rec does not depend on the witness of SinkReachable either: the map
that keeps the configuration takes rec c for r0 to rec c for r1
(recurrent_of_from_reachable). These maps are homomorphisms
(recurrent_hom_from_reachable) with contractible fibres, so
isomorphisms; from a witness to itself the map is the identity, and the
maps from r0 to r1 and from r1 to r2 compose to the map from r0 to r2
(recurrent_config_from_reachable_refl,
recurrent_config_from_reachable_trans). `}
def recurrent_of_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G) (c : Config n)
  : Id (RecurrentConfig n G r1)
      (recurrent_config_from_reachable n G r0 r1 (recurrent_of n G r0 c))
      (recurrent_of n G r1 c)
  ≔ recurrent_config_id n G r1
      (recurrent_config_from_reachable n G r0 r1 (recurrent_of n G r0 c))
      (recurrent_of n G r1 c)
      (calc
         stab n G r0 (vadd n c (epsilon n G r0))
         = stab n G r1 (vadd n c (epsilon n G r0))
             by stab_eq_from_reachable n G r0 r1
                  (vadd n c (epsilon n G r0))
         = stab n G r1 (vadd n c (epsilon n G r1))
             by ap (y ↦ stab n G r1 (vadd n c y))
                  (epsilon_eq_from_reachable n G r0 r1) ∎)

def recurrent_hom_from_reachable (n : Nat) (G : Graph n)
  (r0 r1 : SinkReachable n G)
  : GroupHom (RecurrentConfig n G r0) (RecurrentConfig n G r1)
      (recurrent_group n G r0) (recurrent_group n G r1)
  ≔ (
  map ≔ recurrent_config_from_reachable n G r0 r1,
  map_add ≔ recurrent_add_from_reachable n G r0 r1)

def recurrent_config_from_reachable_refl (n : Nat) (G : Graph n)
  (r : SinkReachable n G) (x : RecurrentConfig n G r)
  : Id (RecurrentConfig n G r) (recurrent_config_from_reachable n G r r x)
      x
  ≔ recurrent_config_id n G r (recurrent_config_from_reachable n G r r x) x
      (refl (x .fst))

def recurrent_config_from_reachable_trans (n : Nat) (G : Graph n)
  (r0 r1 r2 : SinkReachable n G) (x : RecurrentConfig n G r0)
  : Id (RecurrentConfig n G r2)
      (recurrent_config_from_reachable n G r1 r2
         (recurrent_config_from_reachable n G r0 r1 x))
      (recurrent_config_from_reachable n G r0 r2 x)
  ≔ recurrent_config_id n G r2
      (recurrent_config_from_reachable n G r1 r2
         (recurrent_config_from_reachable n G r0 r1 x))
      (recurrent_config_from_reachable n G r0 r2 x) (refl (x .fst))

{` If a single grain at each vertex lies in the class of 0, the group is
trivial: then every configuration lies in the class of 0
(same_class_zero_from_points in chip_firing.ny), so every recurrent σ is
rec σ = rec 0, the unit. `}
def recurrent_contr_from_points (n : Nat) (G : Graph n)
  (r : SinkReachable n G)
  (h : (i : Fin n) → SameClass n G (point n i 1) (vzero n))
  : Contr (RecurrentConfig n G r)
  ≔ (
  centre ≔ recurrent_unit n G r,
  contract ≔ x ↦ calc
    x
    = recurrent_of n G r (x .fst)
        by ← recurrent_of_recurrent n G r x
    = recurrent_of n G r (vzero n)
        by recurrent_of_from_same_class n G r (x .fst) (vzero n)
             (same_class_zero_from_points n G h (x .fst))
    = recurrent_unit n G r
        by recurrent_of_zero n G r ∎)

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

{` On the graph with no vertex besides the sink there is no single grain
to place, so every configuration lies in the class of 0, and the group
is trivial again (empty_recurrent_contr_from_points). `}
def empty_recurrent_contr_from_points
  : Contr (RecurrentConfig 0 empty_graph empty_reachable)
  ≔ recurrent_contr_from_points 0 empty_graph empty_reachable
      (i ↦ match i [ ])

{` On the path, a single grain at any vertex has rec equal to the unit
(1, 1, 0) (line_point_recurrent_of), so it lies in the class of 0
(line_point_same_class). So the group of the path is trivial
(line_recurrent_contr). `}
def line_point_recurrent_of (i : Fin 3)
  : Id (Config 3)
      (recurrent_of 3 line_graph line_reachable (point 3 i 1) .fst)
      (line_vector 1 1 0)
  ≔ match i [
| none. ↦
    funext (Fin 3) Nat
      (recurrent_of 3 line_graph line_reachable (point 3 none. 1) .fst)
      (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])
| some. none. ↦
    funext (Fin 3) Nat
      (recurrent_of 3 line_graph line_reachable (point 3 (some. none.) 1)
         .fst) (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])
| some. (some. none.) ↦
    funext (Fin 3) Nat
      (recurrent_of 3 line_graph line_reachable
         (point 3 (some. (some. none.)) 1) .fst) (line_vector 1 1 0)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. none.) ↦ refl _
       | some. (some. (some. e)) ↦ match e [ ]])
| some. (some. (some. e)) ↦ match e [ ]]

def line_point_same_class (i : Fin 3)
  : SameClass 3 line_graph (point 3 i 1) (vzero 3)
  ≔ same_class_from_recurrent_of 3 line_graph line_reachable (point 3 i 1)
      (vzero 3)
      (recurrent_config_id 3 line_graph line_reachable
         (recurrent_of 3 line_graph line_reachable (point 3 i 1))
         (recurrent_of 3 line_graph line_reachable (vzero 3))
         (cat (Config 3)
            (recurrent_of 3 line_graph line_reachable (point 3 i 1) .fst)
            (line_vector 1 1 0)
            (recurrent_of 3 line_graph line_reachable (vzero 3) .fst)
            (line_point_recurrent_of i)
            (inv (Config 3)
               (recurrent_of 3 line_graph line_reachable (vzero 3) .fst)
               (line_vector 1 1 0)
               (cat (Config 3)
                  (recurrent_of 3 line_graph line_reachable (vzero 3) .fst)
                  (recurrent_unit 3 line_graph line_reachable .fst)
                  (line_vector 1 1 0)
                  (recurrent_of_zero 3 line_graph line_reachable .fst)
                  line_unit_example))))

def line_recurrent_contr
  : Contr (RecurrentConfig 3 line_graph line_reachable)
  ≔ recurrent_contr_from_points 3 line_graph line_reachable
      line_point_same_class

{` On loop_graph, (5, 0) and (0, 3) lie in the same class: toppling a in
(5, 0) and b in (0, 3) both give (2, 1). So they have the same recurrent
representative (loop_recurrent_of_example), which is (2, 1)
(loop_recurrent_of_value_example). `}
def loop_same_class_example
  : SameClass 2 loop_graph (vector2 5 0) (vector2 0 3)
  ≔ (
  vector2 1 0,
  (vector2 0 1,
   funext (Fin 2) Nat
     (vadd 2 (vector2 5 0)
        (lattice 2 loop_graph (vector2 1 0) (vector2 0 1)))
     (vadd 2 (vector2 0 3)
        (lattice 2 loop_graph (vector2 0 1) (vector2 1 0)))
     (k ↦
      match k [
      | none. ↦ refl _
      | some. none. ↦ refl _
      | some. (some. e) ↦ match e [ ]])))

def loop_recurrent_of_example
  : Id (RecurrentConfig 2 loop_graph loop_reachable)
      (recurrent_of 2 loop_graph loop_reachable (vector2 5 0))
      (recurrent_of 2 loop_graph loop_reachable (vector2 0 3))
  ≔ recurrent_of_from_same_class 2 loop_graph loop_reachable (vector2 5 0)
      (vector2 0 3) loop_same_class_example

def loop_recurrent_of_value_example
  : Id (Config 2)
      (recurrent_of 2 loop_graph loop_reachable (vector2 0 3) .fst)
      (vector2 2 1)
  ≔ funext (Fin 2) Nat
      (recurrent_of 2 loop_graph loop_reachable (vector2 0 3) .fst)
      (vector2 2 1)
      (k ↦
       match k [
       | none. ↦ refl _
       | some. none. ↦ refl _
       | some. (some. e) ↦ match e [ ]])
