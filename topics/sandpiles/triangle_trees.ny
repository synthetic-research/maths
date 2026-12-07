{` SPDX-License-Identifier: GPL-3.0-or-later

This file builds on lib/univalence.ny, which is adapted from GPL-licensed
code, and is distributed under the same licence; see
LICENSES/GPL-3.0-or-later.txt. `}

{` Spanning trees of the triangle and Dhar's burning bijection.

The triangle with its sink is the complete graph K₃. Its spanning trees,
oriented towards the sink, are the choices of a parent edge at each of
the two vertices such that following parents never cycles. Dhar's burning
algorithm, computed here, sends each recurrent configuration to such a
tree, and the correspondence is one-to-one. By univalence it is an
identification of types, Id Type Recurrent Tree. Transport along it
computes, so the sandpile group moves to spanning trees: its addition
there is a closed function whose table is checked by computation, and
its laws come with it. The cokernel ℤ²/Δℤ² of triangle_cokernel.ny is
identified with the spanning trees in the same way: three residues, three
recurrent configurations and three spanning trees, where det Δ = 3. This
is the matrix-tree theorem for this one graph, not in general. `}

import "../../lib/prelude"
import "../../lib/id"
import "../../lib/nat"
import "../../lib/fin"
import "../../lib/group"
import "../../lib/hlevel"
import "../../lib/univalence"
import "triangle"
import "triangle_cokernel"

{` The triangle as a graph: the sink and the two vertices. Two nodes are
joined by one edge exactly when they are distinct. `}
def Node : Type ≔ data [ sink. | node. (v : Vertex) ]

def Adjacent (x y : Node) : Type ≔ match x, y [
| sink., sink. ↦ Empty
| sink., node. _ ↦ Unit
| node. va., sink. ↦ Unit
| node. va., node. va. ↦ Empty
| node. va., node. vb. ↦ Unit
| node. vb., sink. ↦ Unit
| node. vb., node. va. ↦ Unit
| node. vb., node. vb. ↦ Empty]

{` Spanning trees oriented towards the sink. Each vertex chooses an edge to
its parent, and following parents from either vertex reaches the sink in
two steps, the number of vertices, so the parents form no cycle. `}
def Parent (v : Vertex) : Type ≔ Pair Node (u ↦ Adjacent (node. v) u)

def up (x y : Node) (n : Node) : Node ≔ match n [
| sink. ↦ sink.
| node. va. ↦ x
| node. vb. ↦ y]

def AtSink (n : Node) : Type ≔ match n [ sink. ↦ Unit | node. _ ↦ Empty ]

def Acyclic (x y : Node) : Type
  ≔ Prod (AtSink (up x y (up x y (node. va.))))
      (AtSink (up x y (up x y (node. vb.))))

def Tree : Type ≔ sig (
  parent_a : Parent va.,
  parent_b : Parent vb.,
  acyclic : Acyclic (parent_a .fst) (parent_b .fst) )

def tree (x : Node) (hx : Adjacent (node. va.) x) (y : Node)
  (hy : Adjacent (node. vb.) y) (h : Acyclic x y)
  : Tree
  ≔ (parent_a ≔ (x, hx), parent_b ≔ (y, hy), acyclic ≔ h)

{` The three spanning trees, each named by the edge of K₃ it leaves out. `}
def tree_omit_ab : Tree ≔ (
  parent_a ≔ (sink., ()),
  parent_b ≔ (sink., ()),
  acyclic ≔ ((), ()))

def tree_omit_b_sink : Tree ≔ (
  parent_a ≔ (sink., ()),
  parent_b ≔ (node. va., ()),
  acyclic ≔ ((), ()))

def tree_omit_a_sink : Tree ≔ (
  parent_a ≔ (node. vb., ()),
  parent_b ≔ (sink., ()),
  acyclic ≔ ((), ()))

{` The fourth choice of parents, A to B and B to A, is a cycle. `}
def no_acyclic_cycle (h : Acyclic (node. vb.) (node. va.)) : Empty ≔ h .fst

{` Every spanning tree is one of the three. `}
def TreeCases (t : Tree) : Type
  ≔ Sum (Id Tree t tree_omit_ab)
      (Sum (Id Tree t tree_omit_b_sink) (Id Tree t tree_omit_a_sink))

def tree_cases_from_parents (x : Node) (hx : Adjacent (node. va.) x)
  (y : Node) (hy : Adjacent (node. vb.) y) (h : Acyclic x y)
  : TreeCases (tree x hx y hy h)
  ≔ match x, y [
| sink., sink. ↦ inl. (refl _)
| sink., node. va. ↦ inr. (inl. (refl _))
| sink., node. vb. ↦ match hy [ ]
| node. va., _ ↦ match hx [ ]
| node. vb., sink. ↦ inr. (inr. (refl _))
| node. vb., node. va. ↦ match no_acyclic_cycle h [ ]
| node. vb., node. vb. ↦ match hy [ ]]

def tree_cases (t : Tree) : TreeCases t
  ≔ tree_cases_from_parents (t .parent_a .fst) (t .parent_a .snd)
      (t .parent_b .fst) (t .parent_b .snd) (t .acyclic)

{` Dhar's burning algorithm. The fire starts at the sink. In each round an
unburnt vertex catches fire when its grains are at least the number of
its edges to unburnt vertices other than the sink, judged by the statuses
of the round before. Its parent is a neighbour that caught fire in the
round before. In general a rule must choose between several such
neighbours; on this graph there is exactly one, the sink in the first
round and the other vertex in the second, and the rule is that choice. A
round that burns nothing ends the process, and every other round burns
at least one of the two vertices, so two rounds reach the end. `}
def Status (v : Vertex) : Type ≔ data [ unburnt. | burnt. (p : Parent v) ]

def other (v : Vertex) : Vertex ≔ match v [ va. ↦ vb. | vb. ↦ va. ]

def grains (v : Vertex) (c : Config) : Nat ≔ match v, c [
| va., pile. a _ ↦ a
| vb., pile. _ b ↦ b]

def to_sink (v : Vertex) : Parent v ≔ match v [
| va. ↦ (sink., ())
| vb. ↦ (sink., ())]

def to_other (v : Vertex) : Parent v ≔ match v [
| va. ↦ (node. vb., ())
| vb. ↦ (node. va., ())]

{` The edges from v to unburnt vertices other than the sink: one while the
other vertex is unburnt, none afterwards. `}
def unburnt_edges (v : Vertex) (s : Status (other v)) : Nat ≔ match s [
| unburnt. ↦ 1
| burnt. _ ↦ 0]

{` at_least n m says whether n ≥ m. `}
def at_least (n m : Nat) : Bool ≔ match m, n [
| zero., _ ↦ true.
| suc. _, zero. ↦ false.
| suc. m, suc. n ↦ at_least n m]

def ignite (v : Vertex) (n : Nat) (s : Status (other v)) (via : Parent v)
  (self : Status v)
  : Status v
  ≔ match self [
| burnt. p ↦ burnt. p
| unburnt. ↦
    bool_case (Status v) (at_least n (unburnt_edges v s)) (burnt. via)
      unburnt.]

def round_one (v : Vertex) (c : Config) : Status v
  ≔ ignite v (grains v c) unburnt. (to_sink v) unburnt.

def round_two (v : Vertex) (c : Config) : Status v
  ≔ ignite v (grains v c) (round_one (other v) c) (to_other v)
      (round_one v c)

{` When both vertices burn, their parents form a spanning tree: the cycle
cannot occur, but the check is made rather than assumed. `}
def tree_from_parents (x : Node) (hx : Adjacent (node. va.) x) (y : Node)
  (hy : Adjacent (node. vb.) y)
  : Option Tree
  ≔ match x, y [
| sink., sink. ↦ some. (tree sink. hx sink. hy ((), ()))
| sink., node. va. ↦ some. (tree sink. hx (node. va.) hy ((), ()))
| sink., node. vb. ↦ match hy [ ]
| node. va., _ ↦ match hx [ ]
| node. vb., sink. ↦ some. (tree (node. vb.) hx sink. hy ((), ()))
| node. vb., node. va. ↦ none.
| node. vb., node. vb. ↦ match hy [ ]]

def assemble (sa : Status va.) (sb : Status vb.) : Option Tree
  ≔ match sa, sb [
| burnt. pa, burnt. pb ↦
    tree_from_parents (pa .fst) (pa .snd) (pb .fst) (pb .snd)
| burnt. _, unburnt. ↦ none.
| unburnt., _ ↦ none.]

def burn (c : Config) : Option Tree
  ≔ assemble (round_two va. c) (round_two vb. c)

{` The tree that a recurrent representative burns to, read off the burning
algorithm itself. Burning succeeds on every representative, by
burn_represent, so the default of option_get is never used. Burning the
empty configuration fails. `}
def burn_tree (r : Recurrent) : Tree
  ≔ option_get Tree tree_omit_ab (burn (represent r))

def burn_represent (r : Recurrent)
  : Id (Option Tree) (burn (represent r)) (some. (burn_tree r))
  ≔ match r [ neutral. ↦ refl _ | first. ↦ refl _ | second. ↦ refl _ ]

def burn_tree_neutral : Id Tree (burn_tree neutral.) tree_omit_ab ≔ refl _

def burn_tree_first : Id Tree (burn_tree first.) tree_omit_b_sink ≔ refl _

def burn_tree_second : Id Tree (burn_tree second.) tree_omit_a_sink
  ≔ refl _

def burn_empty : Id (Option Tree) (burn (pile. 0 0)) none. ≔ refl _

{` The burning test: a stable configuration is recurrent exactly when
burning it gives a tree. `}
def recurrent_from_burn (c : Config) (h : Stable c) (t : Tree)
  (p : Id (Option Tree) (burn c) (some. t))
  : IsRecurrent c
  ≔ match c [
| pile. (suc. (suc. _)) _ ↦ match h va. () [ ]
| pile. zero. (suc. (suc. _)) ↦ match h vb. () [ ]
| pile. (suc. zero.) (suc. (suc. _)) ↦ match h vb. () [ ]
| pile. zero. zero. ↦ match no_none_eq_some Tree t p [ ]
| pile. zero. (suc. zero.) ↦ recurrent_represent second.
| pile. (suc. zero.) zero. ↦ recurrent_represent first.
| pile. (suc. zero.) (suc. zero.) ↦ recurrent_represent neutral.]

def burn_from_recurrent (c : Config) (h : IsRecurrent c)
  : Pair Tree (t ↦ Id (Option Tree) (burn c) (some. t))
  ≔
  let r ≔ represent_from_recurrent c h .fst in
  (burn_tree r,
   cat (Option Tree) (burn c) (burn (represent r)) (some. (burn_tree r))
     (ap burn (represent_from_recurrent c h .snd)) (burn_represent r))

{` The burning correspondence as a relation. Reading the parents of a tree
gives back the recurrent configuration that burns to it, and r is related
to t when that reading is r. Both sides are computed, so the relation is
Unit or Empty on closed arguments. `}
def SameRecurrent (r s : Recurrent) : Type ≔ match r, s [
| neutral., neutral. ↦ Unit
| neutral., first. ↦ Empty
| neutral., second. ↦ Empty
| first., neutral. ↦ Empty
| first., first. ↦ Unit
| first., second. ↦ Empty
| second., neutral. ↦ Empty
| second., first. ↦ Empty
| second., second. ↦ Unit]

def same_recurrent_refl (r : Recurrent) : SameRecurrent r r ≔ match r [
| neutral. ↦ ()
| first. ↦ ()
| second. ↦ ()]

{` The recurrent classes form a set, by encode–decode with SameRecurrent
as the code. Decoding after encoding is the identity by matching on the
identification itself, so no path induction is needed. `}
def same_recurrent_prop (r s : Recurrent) : IsProp (SameRecurrent r s)
  ≔ match r, s [
| neutral., neutral. ↦ c d ↦ refl ()
| neutral., first. ↦ c ↦ match c [ ]
| neutral., second. ↦ c ↦ match c [ ]
| first., neutral. ↦ c ↦ match c [ ]
| first., first. ↦ c d ↦ refl ()
| first., second. ↦ c ↦ match c [ ]
| second., neutral. ↦ c ↦ match c [ ]
| second., first. ↦ c ↦ match c [ ]
| second., second. ↦ c d ↦ refl ()]

def recurrent_encode (r s : Recurrent) (p : Id Recurrent r s)
  : SameRecurrent r s
  ≔ match p [ neutral. ⤇ () | first. ⤇ () | second. ⤇ () ]

def recurrent_decode (r s : Recurrent) (c : SameRecurrent r s)
  : Id Recurrent r s
  ≔ match r, s [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ match c [ ]
| neutral., second. ↦ match c [ ]
| first., neutral. ↦ match c [ ]
| first., first. ↦ refl _
| first., second. ↦ match c [ ]
| second., neutral. ↦ match c [ ]
| second., first. ↦ match c [ ]
| second., second. ↦ refl _]

def recurrent_decode_encode (r s : Recurrent) (p : Id Recurrent r s)
  : Id (Id Recurrent r s) (recurrent_decode r s (recurrent_encode r s p)) p
  ≔ match p [ neutral. ⤇ refl _ | first. ⤇ refl _ | second. ⤇ refl _ ]

def recurrent_is_set : IsSet Recurrent
  ≔ is_set_from_codes Recurrent SameRecurrent same_recurrent_prop
      recurrent_encode recurrent_decode recurrent_decode_encode

def code_from_parents (x y : Node) : Option Recurrent ≔ match x, y [
| sink., sink. ↦ some. neutral.
| sink., node. va. ↦ some. first.
| sink., node. vb. ↦ none.
| node. va., _ ↦ none.
| node. vb., sink. ↦ some. second.
| node. vb., node. va. ↦ none.
| node. vb., node. vb. ↦ none.]

def Matches (r : Recurrent) (o : Option Recurrent) : Type ≔ match o [
| none. ↦ Empty
| some. s ↦ SameRecurrent r s]

def Burns (r : Recurrent) (t : Tree) : Type
  ≔ Matches r (code_from_parents (t .parent_a .fst) (t .parent_b .fst))

def burns_burn_tree (r : Recurrent) : Burns r (burn_tree r) ≔ match r [
| neutral. ↦ ()
| first. ↦ ()
| second. ↦ ()]

{` The forward fibres are contractible: a tree related to r is the tree
that r burns to. The tree is taken apart into its parents, so that the
match on them refines the relation. `}
def burns_contract (r : Recurrent) (x : Node) (hx : Adjacent (node. va.) x)
  (y : Node) (hy : Adjacent (node. vb.) y) (h : Acyclic x y)
  (k : Matches r (code_from_parents x y))
  : Id (Pair Tree (t ↦ Burns r t)) (tree x hx y hy h, k)
      (burn_tree r, burns_burn_tree r)
  ≔ match x, y [
| sink., sink. ↦ match r [
  | neutral. ↦ refl _
  | first. ↦ match k [ ]
  | second. ↦ match k [ ]]
| sink., node. va. ↦ match r [
  | neutral. ↦ match k [ ]
  | first. ↦ refl _
  | second. ↦ match k [ ]]
| sink., node. vb. ↦ match hy [ ]
| node. va., _ ↦ match hx [ ]
| node. vb., sink. ↦ match r [
  | neutral. ↦ match k [ ]
  | first. ↦ match k [ ]
  | second. ↦ refl _]
| node. vb., node. va. ↦ match no_acyclic_cycle h [ ]
| node. vb., node. vb. ↦ match hy [ ]]

{` The backward fibres are contractible: the recurrent configuration
related to a tree is the one read off its parents. `}
def matches_contract (s r : Recurrent) (k : SameRecurrent r s)
  : Id (Pair Recurrent (q ↦ Matches q (some. s))) (r, k)
      (s, same_recurrent_refl s)
  ≔ match s, r [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ match k [ ]
| neutral., second. ↦ match k [ ]
| first., neutral. ↦ match k [ ]
| first., first. ↦ refl _
| first., second. ↦ match k [ ]
| second., neutral. ↦ match k [ ]
| second., first. ↦ match k [ ]
| second., second. ↦ refl _]

def contr_matches (s : Recurrent)
  : Contr (Pair Recurrent (q ↦ Matches q (some. s)))
  ≔ (
  centre ≔ (s, same_recurrent_refl s),
  contract ≔ v ↦ matches_contract s (v .fst) (v .snd))

def burns_contr_left (x : Node) (hx : Adjacent (node. va.) x) (y : Node)
  (hy : Adjacent (node. vb.) y) (h : Acyclic x y)
  : Contr (Pair Recurrent (q ↦ Matches q (code_from_parents x y)))
  ≔ match x, y [
| sink., sink. ↦ contr_matches neutral.
| sink., node. va. ↦ contr_matches first.
| sink., node. vb. ↦ match hy [ ]
| node. va., _ ↦ match hx [ ]
| node. vb., sink. ↦ contr_matches second.
| node. vb., node. va. ↦ match no_acyclic_cycle h [ ]
| node. vb., node. vb. ↦ match hy [ ]]

def burns_one_to_one : OneToOne Recurrent Tree Burns ≔ (
  right ≔ r ↦ (
    centre ≔ (burn_tree r, burns_burn_tree r),
    contract ≔ v ↦
      burns_contract r (v .fst .parent_a .fst) (v .fst .parent_a .snd)
        (v .fst .parent_b .fst) (v .fst .parent_b .snd) (v .fst .acyclic)
        (v .snd)),
  left ≔ t ↦
    burns_contr_left (t .parent_a .fst) (t .parent_a .snd)
      (t .parent_b .fst) (t .parent_b .snd) (t .acyclic))

{` The relation is the graph of burning: r is related to t exactly when
burning the representative of r gives t. `}
def BurnsSome (r : Recurrent) (o : Option Tree) : Type ≔ match o [
| none. ↦ Empty
| some. t ↦ Burns r t]

def burns_from_burn (r : Recurrent) (t : Tree)
  (p : Id (Option Tree) (burn (represent r)) (some. t))
  : Burns r t
  ≔ tr (Option Tree) (BurnsSome r) (some. (burn_tree r)) (some. t)
      (cat (Option Tree) (some. (burn_tree r)) (burn (represent r))
         (some. t)
         (inv (Option Tree) (burn (represent r)) (some. (burn_tree r))
            (burn_represent r)) p) (burns_burn_tree r)

def burn_from_burns (r : Recurrent) (t : Tree) (k : Burns r t)
  : Id (Option Tree) (burn (represent r)) (some. t)
  ≔ cat (Option Tree) (burn (represent r)) (some. (burn_tree r)) (some. t)
      (burn_represent r)
      (some.
         (inv Tree t (burn_tree r)
            (burns_one_to_one .right r .contract (t, k) .fst)))

{` Univalence: recurrent configurations and spanning trees are identified
as types. Transport forwards is the burning algorithm, by computation,
for every r and not only closed ones. `}
def tree_eq : Id Type Recurrent Tree
  ≔ ua_from_one_to_one Recurrent Tree Burns burns_one_to_one

def trr_tree_eq (r : Recurrent)
  : Id Tree (tree_eq .trr r)
      (option_get Tree tree_omit_ab (burn (represent r)))
  ≔ refl _

def burn_trr_tree_eq (r : Recurrent)
  : Id (Option Tree) (burn (represent r)) (some. (tree_eq .trr r))
  ≔ burn_represent r

{` The sandpile group law, transported to spanning trees. Transport in a
function type computes, and so does transport along glue, so the addition
of trees is a closed function whose table holds by computation. Each
entry is the tree that burning gives on the stabilised sum of the
recurrent configurations that the two trees come from. `}
def tree_add : Tree → Tree → Tree
  ≔ refl ((X ↦ X → X → X) : Type → Type) tree_eq .trr group_add

def tree_add_burn (x y : Recurrent)
  : Id Tree (tree_add (burn_tree x) (burn_tree y))
      (burn_tree (group_add x y))
  ≔ match x, y [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ refl _
| neutral., second. ↦ refl _
| first., neutral. ↦ refl _
| first., first. ↦ refl _
| first., second. ↦ refl _
| second., neutral. ↦ refl _
| second., first. ↦ refl _
| second., second. ↦ refl _]

def tree_add_stab (x y : Recurrent)
  : Id (Option Tree) (some. (tree_add (burn_tree x) (burn_tree y)))
      (burn (stab (pile_add (represent x) (represent y))))
  ≔ match x, y [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ refl _
| neutral., second. ↦ refl _
| first., neutral. ↦ refl _
| first., first. ↦ refl _
| first., second. ↦ refl _
| second., neutral. ↦ refl _
| second., first. ↦ refl _
| second., second. ↦ refl _]

{` The table on trees, with the tree that leaves out the edge A–B as
identity. `}
def tree_add_b_sink_b_sink
  : Id Tree (tree_add tree_omit_b_sink tree_omit_b_sink) tree_omit_a_sink
  ≔ refl _

def tree_add_b_sink_a_sink
  : Id Tree (tree_add tree_omit_b_sink tree_omit_a_sink) tree_omit_ab
  ≔ refl _

def tree_add_a_sink_a_sink
  : Id Tree (tree_add tree_omit_a_sink tree_omit_a_sink) tree_omit_b_sink
  ≔ refl _

{` For all trees, not only closed ones, the transported addition unfolds by
computation: read the recurrent classes off the two trees, add them, and
burn the representative of the sum. `}
def tree_add_eq (t u : Tree)
  : Id Tree (tree_add t u)
      (burn_tree (group_add (tree_eq .trl t) (tree_eq .trl u)))
  ≔ refl _

{` The whole group, laws included, moves in one transport, in the family
AbelianGroup of lib/group.ny. Its addition is tree_add and its identity
is the tree that leaves out A–B, by computation, and its laws hold for
every tree with no case analysis. Their values on closed trees are not
computed: they stop at transport in a two-dimensional identity type of
the datatype Node, which this version of Narya leaves stuck. `}
def recurrent_group : AbelianGroup Recurrent ≔ (
  is_set ≔ recurrent_is_set,
  add ≔ group_add,
  zero ≔ neutral.,
  neg ≔ group_inv,
  unit_left ≔ left_unit,
  inverse_left ≔ left_inverse,
  assoc ≔ associative,
  comm ≔ commutative)

def tree_group : AbelianGroup Tree
  ≔ refl AbelianGroup tree_eq .trr recurrent_group

def tree_group_add : Id (Tree → Tree → Tree) (tree_group .add) tree_add
  ≔ refl _

def tree_group_zero : Id Tree (tree_group .zero) tree_omit_ab ≔ refl _

def tree_group_neg (t : Tree)
  : Id Tree (tree_group .neg t) (tree_eq .trr (group_inv (tree_eq .trl t)))
  ≔ refl _

{` Spanning trees form a set: the proof arrives with the rest of the
transported group, from recurrent_is_set. `}
def tree_is_set : IsSet Tree ≔ tree_group .is_set

def tree_add_unit_left (t : Tree) : Id Tree (tree_add tree_omit_ab t) t
  ≔ tree_group .unit_left t

def tree_add_assoc (t u v : Tree)
  : Id Tree (tree_add (tree_add t u) v) (tree_add t (tree_add u v))
  ≔ tree_group .assoc t u v

def tree_add_comm (t u : Tree) : Id Tree (tree_add t u) (tree_add u t)
  ≔ tree_group .comm t u

{` The count. There are exactly three spanning trees: every tree is one of
the three, by tree_cases, and the three are distinct, as transport back
to recurrent configurations shows. The cokernel ℤ²/Δℤ² of
triangle_cokernel.ny, of order det Δ = 2·2 - 1·1 = 3, is identified with
the spanning trees as well: a residue is related to the tree that its
representative burns to. The addition of ℤ/3, transported to trees,
agrees with the transported sandpile addition. `}
def no_neutral_eq_first (q : Id Recurrent neutral. first.) : Empty
  ≔ tr Recurrent (SameRecurrent neutral.) neutral. first. q ()

def no_neutral_eq_second (q : Id Recurrent neutral. second.) : Empty
  ≔ tr Recurrent (SameRecurrent neutral.) neutral. second. q ()

def no_first_eq_second (q : Id Recurrent first. second.) : Empty
  ≔ tr Recurrent (SameRecurrent first.) first. second. q ()

def no_omit_ab_eq_omit_b_sink (p : Id Tree tree_omit_ab tree_omit_b_sink)
  : Empty
  ≔ no_neutral_eq_first (ap (tree_eq .trl) p)

def no_omit_ab_eq_omit_a_sink (p : Id Tree tree_omit_ab tree_omit_a_sink)
  : Empty
  ≔ no_neutral_eq_second (ap (tree_eq .trl) p)

def no_omit_b_sink_eq_omit_a_sink
  (p : Id Tree tree_omit_b_sink tree_omit_a_sink)
  : Empty
  ≔ no_first_eq_second (ap (tree_eq .trl) p)

def ResidueBurns (z : Z3) (t : Tree) : Type ≔ Burns (classify z) t

def same_classify_residue (s : Recurrent)
  : SameRecurrent (classify (residue (represent s))) s
  ≔ match s [ neutral. ↦ () | first. ↦ () | second. ↦ () ]

def classify_contract (s : Recurrent) (z : Z3)
  (k : SameRecurrent (classify z) s)
  : Id (Pair Z3 (w ↦ Matches (classify w) (some. s))) (z, k)
      (residue (represent s), same_classify_residue s)
  ≔ match s, z [
| neutral., z0. ↦ refl _
| neutral., z1. ↦ match k [ ]
| neutral., z2. ↦ match k [ ]
| first., z0. ↦ match k [ ]
| first., z1. ↦ refl _
| first., z2. ↦ match k [ ]
| second., z0. ↦ match k [ ]
| second., z1. ↦ match k [ ]
| second., z2. ↦ refl _]

def contr_classify (s : Recurrent)
  : Contr (Pair Z3 (w ↦ Matches (classify w) (some. s)))
  ≔ (
  centre ≔ (residue (represent s), same_classify_residue s),
  contract ≔ v ↦ classify_contract s (v .fst) (v .snd))

def residue_burns_contr_left (x : Node) (hx : Adjacent (node. va.) x)
  (y : Node) (hy : Adjacent (node. vb.) y) (h : Acyclic x y)
  : Contr (Pair Z3 (w ↦ Matches (classify w) (code_from_parents x y)))
  ≔ match x, y [
| sink., sink. ↦ contr_classify neutral.
| sink., node. va. ↦ contr_classify first.
| sink., node. vb. ↦ match hy [ ]
| node. va., _ ↦ match hx [ ]
| node. vb., sink. ↦ contr_classify second.
| node. vb., node. va. ↦ match no_acyclic_cycle h [ ]
| node. vb., node. vb. ↦ match hy [ ]]

def residue_burns_one_to_one : OneToOne Z3 Tree ResidueBurns ≔ (
  right ≔ z ↦ burns_one_to_one .right (classify z),
  left ≔ t ↦
    residue_burns_contr_left (t .parent_a .fst) (t .parent_a .snd)
      (t .parent_b .fst) (t .parent_b .snd) (t .acyclic))

def cokernel_tree_eq : Id Type Z3 Tree
  ≔ ua_from_one_to_one Z3 Tree ResidueBurns residue_burns_one_to_one

def cokernel_tree_add : Tree → Tree → Tree
  ≔ refl ((X ↦ X → X → X) : Type → Type) cokernel_tree_eq .trr z3_add

def cokernel_tree_add_burn (x y : Recurrent)
  : Id Tree (cokernel_tree_add (burn_tree x) (burn_tree y))
      (tree_add (burn_tree x) (burn_tree y))
  ≔ match x, y [
| neutral., neutral. ↦ refl _
| neutral., first. ↦ refl _
| neutral., second. ↦ refl _
| first., neutral. ↦ refl _
| first., first. ↦ refl _
| first., second. ↦ refl _
| second., neutral. ↦ refl _
| second., first. ↦ refl _
| second., second. ↦ refl _]
