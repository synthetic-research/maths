# Abelian sandpiles

The first mathematical exploration formalised here is chip-firing: in detail on a triangle with a sink, whose two ordinary vertices have degree two, and in general on any finite graph with a sink.

## Model

A configuration is a pair of natural numbers. A legal toppling at A is
`(a+2,b) ↦ (a,b+1)`; at B it is `(a,b+2) ↦ (a+1,b)`.
There is no operation that fires a blocked vertex. The sink absorbs the lost grain.

## Proofs in `triangle.ny`

- **Local diamond** (`ab_endpoint`, `ba_endpoint`, `local_diamond`): both orders of firing two enabled vertices end at the same specified pair, uniformly in their initial grain counts.
- **Executable stabilisation**: a fuel-bounded, left-first algorithm distinguishes stability from exhaustion. The two-grain example from the exploration is represented, including insufficient fuel.
- **Recurrent addition**: all nine entries of the three-element addition table are related to the actual stabiliser, not just defined independently.
- **Group laws**: unit, inverses, commutativity and associativity for all elements of the three-element type. The identity is represented by (1,1), not (0,0).
- **Single-grain actions**: both additions preserve the three-state subset, and adding one grain at A takes the empty configuration into it.

Mathematically, the three representatives are the recurrent class for the triangle; the operation is cyclic of order three. `triangle.ny` checks the concrete table and group laws; `triangle_cokernel.ny` proves the general Markov-chain characterisation of recurrence.

## Proofs in `triangle_cokernel.ny`

The reduced Laplacian Δ = [[2, -1], [-1, 2]] has cokernel ℤ²/Δℤ² ≅ ℤ/3, and its quotient map is the residue φ(a,b) = a + 2b mod 3. Both topplings preserve φ, and φ determines every non-empty stable configuration. The results below follow for every configuration and every legal toppling sequence, not only the left-first schedule.

A toppling sequence is a word in the two vertices (`Word`). It is legal from c (`Legal c w`) when each vertex in turn has at least two grains, and its endpoint is `endpoint c w`. Both are computed with `fire_a` and `fire_b` of `triangle.ny`, so the dynamics are those of that file.

- **Closed-form stabiliser** (`stab`, `stable_stab`): the empty configuration is stable, and every other configuration goes to the representative of its residue.
- **Global confluence** (`stab_from_legal`, `endpoint_eq_from_legal_stable`): every legal sequence that ends in a stable configuration ends at `stab c`. The proof uses the invariant, not the local diamond.
- **Termination** (`total_from_legal`, `length_le_from_legal`): each toppling sends one grain to the sink, so every legal sequence has exactly as many topplings as grains lost, and none is longer than the number of grains.
- **Existence** (`schedule`, `legal_schedule`, `endpoint_schedule`, `stab_word`): the left-first schedule is legal and, with fuel at least the number of grains, reaches `stab c`.
- **Fuel** (`stabilise_from_le`, `stabilise_total`): `stabilise` returns `stable. (stab c)` whenever its fuel is at least the number of grains.
- **Toppling counts** (`count_eq_from_legal_stable`): every legal sequence that ends in a stable configuration topples each vertex the same number of times. The weights 2a + b and a + 2b are the rows of adj Δ = [[2, 1], [1, 2]]. A toppling at A lowers the first by exactly three and leaves the second unchanged; a toppling at B does the reverse. Reduced mod 3, a + 2b is φ (`residue_eq_weight_b`).
- **Recurrence** (`recurrent_represent`, `represent_from_recurrent`, `no_recurrent_empty`): the configurations that every configuration can reach by adding grains and stabilising are exactly the three representatives, so the empty configuration is not recurrent.
- **Group** (`residue_oplus`, `oplus_represent`, `residue_group_add`): φ turns addition followed by stabilisation into addition in ℤ/3, for all configurations. On the representatives it gives the table of `triangle.ny` without fuel.
- **The library's ℤ/3** (`z3_fin`, `fin_z3`, `z3_fin_add`, `residue_fin`): the three-element `Z3` used here is `Fin 3` with `zmod_add 2` of `lib/zmod.ny`, through mutually inverse maps that preserve addition, and under them φ(a, b) is a + 2b reduced mod 3 there.

Statements use Narya's identity type `Id`; see `lib/README.md`. Every recursion is structural, on a natural number, a word or a configuration.

## Coherence in `triangle_coherence.ny`

Read the toppling system as a two-dimensional cell complex. Configurations are points, legal topplings are edges, and the local diamonds of `triangle.ny` are 2-cells. `triangle_cokernel.ny` shows that two stabilising sequences end at the same configuration; this file shows that the square they form is filled, and that so is every loop.

- **Forward coherence** (`Hom`, `hom_from_legal_stable`, `hom_stab_word`): any two legal sequences from c that end in stable configurations are joined by a composite of 2-cells, that is, of diamonds prefixed by common topplings, inverted and composed. This is the proof-relevant form of Newman's lemma.
- **Every loop is filled** (`Zig`, `ZHom`, `zhom_loop`): a zig-zag may also traverse a toppling backwards. Every closed legal zig-zag is joined to the empty one by diamonds and by cancellations of a step against its inverse. So the diamonds form a coherent presentation of the toppling groupoid, in the sense of Squier's rewriting theory. The proof follows the normal path to the stable configuration: a forward step is absorbed by forward coherence, and a backward step is turned forward by coherence at its source and then cancelled.
- **Soundness** (`legal_from_hom`, `endpoint_from_hom`, `count_from_hom`, `zig_legal_from_zhom`, `zig_end_from_zhom`): the 2-cells relate only sequences that are legal together and have the same endpoint; forward 2-cells also preserve the toppling counts.

In homotopy type theory, the complex would be a higher inductive type with configurations as points, topplings as paths and diamonds as 2-cells. `zhom_loop` is then the statement that every loop in it is null-homotopic, the situation that Kraus and von Raumer study for rewriting systems. Narya 900e3a0 has no higher inductive types, so that type cannot be formed here: the 2-cells are an inductive family, `ZHom`, and the theorem is stated combinatorially. This is a limitation of the current implementation, whose documentation lists higher inductive types as not yet implemented, not of HOTT; what the sandpile contributes is a concrete construction that needs them.

## Spanning trees in `triangle_trees.ny`

The triangle with its sink is the complete graph K₃. A spanning tree is oriented towards the sink: A and B each choose an edge to a parent, and following parents from either vertex must reach the sink (`Tree`). Acyclicity is computed from the parents, so the trees are not a bare list of three.

- **Spanning trees** (`tree_cases`, `no_acyclic_cycle`, `no_omit_ab_eq_omit_b_sink`, …): K₃ has exactly three spanning trees, each named by the edge it leaves out. The fourth choice of parents, A to B and B to A, is a cycle.
- **Burning** (`burn`, `burn_tree_neutral`, `burn_tree_first`, `burn_tree_second`, `burn_empty`): Dhar's burning algorithm, computed in rounds from the sink. A vertex catches fire when its grains are at least its edges to unburnt vertices, and its parent is the neighbour that caught fire in the round before. On this graph that neighbour is always unique, so no tie-breaking rule is needed. Burning sends (1,1) to the tree without A–B, (1,0) to the tree without B–sink and (0,1) to the tree without A–sink, and fails on (0,0).
- **Burning test** (`recurrent_from_burn`, `burn_from_recurrent`): a stable configuration is recurrent exactly when burning it gives a tree.
- **Univalence** (`burns_one_to_one`, `tree_eq`, `trr_tree_eq`): the burning correspondence is one-to-one, so `lib/univalence.ny` turns it into `tree_eq : Id Type Recurrent Tree`. Transport along it is the burning algorithm, by computation, for a variable as well as for each closed element, and the correspondence is exactly the graph of burning (`burns_from_burn`, `burn_from_burns`).
- **Transported group** (`tree_add`, `tree_add_burn`, `tree_add_stab`, `tree_add_eq`): transporting `group_add` along `tree_eq` gives an addition of trees that computes. All nine entries hold by `refl`, and each is the tree that burning gives on the stabilised sum.
- **Transported laws** (`tree_group`, `tree_is_set`, `tree_add_unit_left`, `tree_add_assoc`, `tree_add_comm`): one transport in the family of abelian group structures moves the laws as well, for every tree, with no case analysis, and with them the proof that the carrier is a set: `tree_is_set` comes from `recurrent_is_set` this way. Its addition is `tree_add`, by computation.
- **Count** (`cokernel_tree_eq`, `cokernel_tree_add_burn`): the cokernel ℤ/3 of `triangle_cokernel.ny` is identified with the trees too, and its transported addition agrees with the sandpile's. Three residues, three recurrent configurations and three spanning trees, where det Δ = 3: the matrix-tree theorem, for this graph only.

Narya's documentation says that transport is not yet implemented for every type: it computes on functions, records and glue but not on datatypes. Applied to closed trees, the transported laws stop at a transport in a two-dimensional identity type of the datatype of nodes, so they do not reduce to `refl`; the tables are checked through `tree_add`, which does compute. Like the missing higher inductive types, this is a limit of the implementation at this revision.

## Proofs in `chip_firing.ny`

`chip_firing.ny` treats any finite graph with a sink. A graph on the vertices `Fin n` (`Graph n`) records `edge i j`, the number of edges from i to j, and `sink i`, the number of edges from i to the sink; directed graphs, parallel edges and loops are allowed. A configuration is a vector `Fin n → Nat` (`Config n`), so two configurations are identified exactly when they agree at every vertex: `Id` of a function type is pointwise. Toppling (`topple`) is computed with truncated subtraction, so closed instances reduce, and it is legal (`CanTopple`) when the vertex holds at least its degree. Write D for the diagonal matrix of degrees and A for the matrix whose entry in row k and column i is `edge i k`; the reduced Laplacian is Δ = D − A.

- **Determinism** (`Topples`, `topples_from_can_topple`, `id_from_topples`, `topple_from_topples`): toppling i takes b + D eᵢ to b + A eᵢ. This relation is functional, and its instances are exactly the legal topplings computed by `topple`.
- **Local abelian property** (`can_topple_after`, `legal_pair`, `topple_comm`): if different vertices i and j can both topple, both orders are legal and end at the same configuration.
- **Conservation law** (`conservation_from_legal`, `laplacian_from_legal`): along a legal sequence from c to d with toppling counts u (`count_vector`), c + A·u = d + D·u, that is c − d = Δu.
- **Cokernel relation** (`SameClass`, `same_class_refl`, `same_class_sym`, `same_class_trans`, `same_class_add`, `same_class_from_legal`): c and d lie in the same class when c + A·u + D·v = d + A·v + D·u for some u and v, that is c − d ∈ Δℤⁿ. This is an equivalence relation on configurations, respected by addition and by every legal sequence. It is proof-relevant: (u + w, v + w) witnesses the same pair as (u, v), so `SameClass c d` need not be a proposition. Narya 900e3a0 has no quotient types, so for a general graph the critical group ℤⁿ/Δℤⁿ is not formed: the relation is a presentation of the quotient, not the quotient itself.
- **Strong convergence** (`front_from_can_topple`, `count_le_from_legal_stable`, `length_le_from_legal_stable`, `count_eq_from_legal_stable`, `endpoint_eq_from_legal_stable`), after Björner, Lovász and Shor: if a legal sequence from c ends in a stable configuration, every legal sequence from c topples each vertex at most as often and is at most as long, and any two such sequences have the same toppling counts and the same endpoint.
- **Adding grains** (`can_topple_add`, `topple_add`, `legal_add`, `endpoint_add`): a sequence that is legal from c is legal from c + d, and its endpoint moves by d.
- **Joining sequences** (`legal_append`, `endpoint_append`): u followed by v is legal from c when u is legal from c and v is legal from the endpoint of u, and it ends where v ends from there.
- **A set and a proposition** (`config_is_set`, `stable_is_prop`): configurations form a set, and stability is a proposition.

Every recursion is structural, on a natural number or a list.

## Proofs in `stabilisation.ny`

`stabilisation.ny` answers, for every finite graph with a sink, when a legal sequence that ends in a stable configuration exists, and how its toppling counts compare with every other way of stabilising. Firing a vector v ∈ ℕⁿ of toppling counts, legally or not, takes c to c − Δv, which may have negative entries; v is stabilising for c (`StabilisingVector`) when c − Δv is stable. The integer vector c − Δv is not formed: it is the difference (c + A·v) − D·v of two configurations (`StableDifference`).

- **Least action principle** (`no_stabilising_zero`, `stabilising_after_topple`, `least_action`), in the strong form of Fey, Levine and Peres: every legal sequence from c topples each vertex at most as often as any stabilising vector for c says, whether or not that vector comes from a legal sequence. The proof follows the sequence. A vertex that can topple has a positive entry in every stabilising vector, and once it has toppled, the vector with that entry lowered by one is stabilising for the new configuration.
- **The least stabilising vector** (`stabilising_from_legal_stable`, `least_stabilising_from_stabilisation`): the toppling counts of a legal sequence that ends in a stable configuration are themselves stabilising, so they are the least stabilising vector.
- **When c stabilises** (`Stabilisation`, `run`, `stabilisation_from_bound`, `stabilisation_from_stabilising`, `stabilising_from_stabilisation`): c has a stabilisation, a legal sequence that ends in a stable configuration, exactly when it has a stabilising vector. One direction is the previous point. For the other, no legal sequence from c is longer than the sum of the vector's entries, so toppling the first vertex that can topple, with one more step of fuel than that, stops at a stable configuration.
- **Grains** (`sent_to_sink`, `total_from_topple`, `total_from_legal`): along a legal sequence, the grains at the end and the grains sent to the sink add up to the grains at the start.
- **Termination** (`PathToSink`, `SinkReachable`, `count_le_from_sink`, `count_le_from_edge`, `count_le_path_bound`, `legal_bound`, `length_le_from_reachable`, `stabilisation_from_reachable`): suppose every vertex has a path to the sink, that is, the sink is global, and c has N grains. A vertex with an edge to the sink topples at most N times, because each of its topplings sends a grain there. A vertex x with an edge to y sends y a grain at each of its topplings, while y gives away degree y grains at each of its own and ends with at most N, so x topples at most N + (topplings of y) · degree y times. Along each path these bounds compose, so no legal sequence from c is longer than `legal_bound`, and every configuration has a stabilisation. Without the hypothesis termination can fail: two vertices joined only to each other pass a grain back and forth forever.
- **The stabilisation map** (`stab`, `odometer`, `stable_stab`, `stab_from_legal_stable`, `odometer_from_legal_stable`, `stabilising_odometer`, `odometer_le_from_stabilising`): when the sink is global, every legal sequence from c that ends in a stable configuration ends at `stab c` and topples each vertex as often as `odometer c` says, and the odometer is the least stabilising vector for c.
- **Uniqueness** (`stabilising_is_prop`, `LeastStabilising`, `least_stabilising_is_prop`, `Odometer`, `odometer_is_prop`, `odometer_from_stabilisation`, `stabilisation_from_odometer`, `odometer_contr`, `odometer_eq_from_reachable`, `stab_eq_from_reachable`): a vector that stabilises c and is at most every vector that does is unique. The type `Odometer c` of such vectors is a proposition: two of them are each at most the other, and the proofs that a vector stabilises and is least carry no information. It has maps to and from the type `Stabilisation c`, and when the sink is global it is contractible, with centre `odometer c`. So `odometer c` does not depend on the paths to the sink from which `legal_bound` was computed, and neither does `stab c`.
- **Stabilisation and addition** (`stab_endpoint`, `stab_from_stable`, `stab_stab_add`, `same_class_stab`): when the sink is global, `stab` is constant along legal sequences and fixes stable configurations, stab (stab c + d) = stab (c + d), and stab c lies in the class of c.
- **No grains** (`degree_pos_from_path`, `stable_zero`): when the sink is global, every vertex has an edge, so the configuration with no grains is stable.
- **Instances** (`complete_graph_reachable`, `line_graph`, `line_reachable`, `line_stab_example`, `line_odometer_example`): in every complete graph each vertex has an edge to the sink. On a path v0 – v1 – v2 with the sink attached to v0 only, three grains at v2 stabilise to one grain at each of v0 and v1, after toppling v0 once, v1 three times and v2 six times; both are computed and checked by `refl`. The triangle is treated in `triangle_graph.ny`.

Every recursion is structural, on a natural number or a list. The new library lemmas are in `lib/arith.ny` (`le_dec`, `add_le_add`, `mul_le_mul_right`, `le_antisym`, `le_is_prop`, …), `lib/fin.ny` (`fin_search`, `le_fin_sum`, `fin_sum_le`, `point_le`) and `lib/hlevel.ny` (`is_prop_over`).

## Adding and stabilising in `critical_group.ny`

`critical_group.ny` treats the stable configurations of a graph whose sink is global.

- **Stable configurations** (`StableConfig`, `stable_config_id`, `stable_config_is_set`): a stable configuration is a configuration with a proof that it is stable. That proof is a proposition, so two stable configurations are identified as soon as their configurations are, and they form a set.
- **A commutative monoid** (`stable_of`, `stable_add`, `stable_unit`, `stable_add_unit_left`, `stable_add_assoc`, `stable_add_comm`, `stable_monoid`): adding two stable configurations and stabilising, c ⊕ d = stab (c + d), makes the stable configurations a commutative monoid (`CommMonoid` in `lib/group.ny`), whose unit is the configuration with no grains. Both bracketings of a ⊕ b ⊕ c are stab (a + b + c).
- **Stabilising sums** (`stable_of_add`): stab (c + d) = stab c ⊕ stab d.
- **Not a group** (`triangle_stable_one`, `triangle_stable_example`, `no_triangle_stable_inverse`): on the triangle, one grain at each vertex is idempotent and is not the unit, so it has no negative (`comm_monoid_zero_from_idempotent` in `lib/group.ny`).
- **Instances** (`empty_graph`, `empty_reachable`, `empty_stable_contr`, `vector2`, `line_stable_example`, `loop_graph`, `loop_reachable`, `loop_stable_example`, `loop_odometer_example`): the graph with no vertex besides the sink has a contractible type of stable configurations. On the path of `stabilisation.ny` and on the triangle, one stabilised sum each is computed. `loop_graph` is directed, not symmetric, and has a loop: vertex a has a loop, an edge to b and two edges to the sink, and b has two edges to a and none to the sink. There three grains at a and one at b, added to themselves, stabilise to one grain at each vertex, after toppling a three times and b twice. The sums and the toppling counts are computed and checked by `refl`.

No definition in `critical_group.ny` is recursive.

## The triangle as a graph in `triangle_graph.ny`

`chip_firing.ny` and `stabilisation.ny` import nothing about the triangle; `triangle_graph.ny` compares them with `triangle.ny` and `triangle_cokernel.ny`.

- **The triangle as an instance** (`triangle_graph`, `chips_of`, `pile_of`, `fire_agrees`, `legal_from_tri_legal`, `tri_legal_from_legal`, `endpoint_from_tri_legal`, `stable_from_tri_stable`, `tri_stable_from_stable`): the triangle is `complete_graph 2`. Under the mutually inverse maps `chips_of` and `pile_of`, a move `fire_a` or `fire_b` is blocked exactly when its vertex cannot topple in the instance, and is otherwise that toppling; legality and stability agree with `triangle_cokernel.ny`, and so do the endpoints of legal words.
- **Its stabilisation** (`triangle_reachable`, `stab_triangle`): the stabilisation map of `stabilisation.ny` is the closed-form stabiliser of `triangle_cokernel.ny`, for every configuration.
- **Stabilisations need not be unique** (`first_vertex`, `no_stabilisation_is_prop`): from two grains at each vertex, toppling A then B and toppling B then A are different legal sequences that both end with one grain at each vertex, so for that configuration c the type `Stabilisation c` is not a proposition, while `Odometer c` is a proposition for every c.
- **Its critical group** (`same_class_from_class_residue`, `class_residue_from_same_class`, `class_residue_rep`): two vectors on the triangle lie in the same class exactly when their residues in ℤ/3 agree, and every element of ℤ/3 is a residue.
- **The triangle's quotient, constructed** (`Respects`, `quotient_lift`, `quotient_lift_factor`, `quotient_lift_unique`, `quotient_lift_add`, `quotient_universal`): ℤ/3 with the residue has the universal property of the quotient of configurations by the classes. Every map that respects the classes factors through the residue, the factor is unique, and it preserves addition when the map does; into a set, the type of factorisations is contractible. So for the triangle the critical group is constructed, as the `zmod_group 2` of `lib/zmod.ny` through `z3_fin` (`residue_fin_universal`, `residue_fin_factor`), without quotient types. This builds one particular quotient from representatives; it does not supply quotient types in general.

Every recursion is structural, on a word.

## What this shows about homotopy type theory

- **Univalence reorganises the mathematics.** The burning bijection is an identification of types, `tree_eq : Id Type Recurrent Tree`, and one transport moves the whole sandpile group to spanning trees, laws and set proof included (`tree_group`, `tree_is_set`). Transport along it computes: forwards it is the burning algorithm (`trr_tree_eq`), and the transported addition is `tree_add` (`tree_group_add`).
- **Observational identity replaces an axiom and path induction.** Function extensionality holds by definition rather than as an axiom, so configurations are identified pointwise (`topple_exchange`). They also form a set without an axiom: an identification between identifications of functions is a function from squares to squares, and every square in a set fills (`fun_is_set`, `config_is_set`). Finite types are sets by matching on their identifications, where the HoTT book's encode–decode proofs use path induction (`fin_is_set`, `recurrent_is_set`). An identification of pairs is a pair of identifications, and one of functions acts on identifications, so the contraction in the quotient's universal property is an identification of functions together with a family of squares, which fill because the target is a set (`quotient_universal`, `is_set_square`).
- **A quotient with representatives needs no quotient type.** For the triangle the residue picks a representative of each class, so the critical group is constructed and has the universal property of the quotient (`quotient_universal`): a definable quotient in the usual sense. For a general graph no representatives are chosen, and `SameClass` remains a proof-relevant presentation of the quotient rather than the quotient itself.
- **A least witness needs no truncation.** Different toppling orders can give different legal sequences, so the type `Stabilisation c` of stabilising sequences need not be a proposition (`no_stabilisation_is_prop`, for two grains at each vertex of the triangle). Least stabilising vectors are unique, so their type `Odometer c` is a proposition (`odometer_is_prop`), and there are maps both ways between it and `Stabilisation c` (`odometer_from_stabilisation`, `stabilisation_from_odometer`). A proposition with maps both ways to a type is equivalent to the type's propositional truncation, so `Odometer c` does the work of that truncation without a higher inductive type, as the residue gives the triangle's quotient without a quotient type. When the sink is global, `Odometer c` is contractible (`odometer_contr`), which is how homotopy type theory states unique existence, and so the odometer does not depend on the paths to the sink used to compute it (`odometer_eq_from_reachable`). Like the rest of `stabilisation.ny`, this needs only dependent type theory with function extensionality.
- **Where the implementation stops.** Narya's documentation lists higher inductive types as not yet implemented, so the complex of topplings and diamonds is an inductive family whose loops are filled combinatorially (`ZHom`, `zhom_loop`), and there are no quotient types. Transport does not yet compute in datatypes, so a transported law applied to a particular tree stops at a transport in the datatype `Node` instead of reducing to reflexivity (`tree_add_unit_left`). Because trees form a set, that identification still equals reflexivity (`tree_is_set`).
- **Where HoTT adds nothing.** The toppling dynamics (`topple_comm`), the conservation law (`conservation_from_legal`), strong convergence (`count_le_from_legal_stable`), the least action principle (`least_action`), termination (`stabilisation_from_reachable`) and the monoid of stable configurations (`stable_monoid`) need only dependent type theory with function extensionality.
- **What a check establishes.** Narya checks types and the coverage of matches, but not termination, productivity or strict positivity, and it has `Type : Type`; `lib/README.md` records what was checked by reading instead.
- **What is reusable.** Finite types and vectors (`Fin`, `vadd`), ℤ/n with its group laws (`zmod_group`), abelian groups on sets (`AbelianGroup`), propositions and sets (`IsProp`, `IsSet`, `is_prop_over`), and identifications of types from one-to-one correspondences (`ua_from_one_to_one`), in `lib/`.

## Scope and verification

`triangle.ny` and its companions treat one graph in detail. `chip_firing.ny` and `stabilisation.ny` prove the general results above for every finite graph with a sink, except that termination and the stabilisation map need the sink to be global, and `triangle_graph.ny` shows that the triangle is an instance. `critical_group.ny` makes the stable configurations of a graph whose sink is global a commutative monoid under stabilised addition. Still outside: recurrent configurations of general graphs, the critical group of a general graph as a group rather than the relation `SameClass`, the burning bijection and the matrix-tree theorem beyond the triangle, abelian networks, and graph Riemann–Roch.

None of the files uses axioms or holes. CI checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0 and rejects axiom and hole syntax. To run the same check locally, use `bash scripts/check-narya.sh`; set `NARYA` to reuse a downloaded binary. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; `lib/README.md` lists what was checked by reading instead. Narya's ambient theory is experimental.

## Reading

- Caroline J. Klivans, *The Mathematics of Chip-Firing* (2018), [open book](https://www.dam.brown.edu/people/cklivans/Chip-Firing.pdf).
- Deepak Dhar, *Self-Organized Critical State of Sandpile Automaton Models*, Physical Review Letters 64 (1990) 1613–1616, [doi:10.1103/PhysRevLett.64.1613](https://doi.org/10.1103/PhysRevLett.64.1613).
- S. N. Majumdar and Deepak Dhar, *Equivalence between the Abelian Sandpile Model and the q → 0 Limit of the Potts Model*, Physica A 185 (1992) 129–145, [doi:10.1016/0378-4371(92)90447-X](https://doi.org/10.1016/0378-4371%2892%2990447-X).
- Anders Björner, László Lovász and Peter W. Shor, *Chip-Firing Games on Graphs*, European Journal of Combinatorics 12 (1991) 283–291, [doi:10.1016/S0195-6698(13)80111-4](https://doi.org/10.1016/S0195-6698%2813%2980111-4).
- N. L. Biggs, *Chip-Firing and the Critical Group of a Graph*, Journal of Algebraic Combinatorics 9 (1999) 25–45, [doi:10.1023/A:1018611014097](https://doi.org/10.1023/A:1018611014097).
- Anne Fey, Lionel Levine and Yuval Peres, *Growth Rates and Explosions in Sandpiles*, Journal of Statistical Physics 138 (2010) 143–159, [doi:10.1007/s10955-009-9899-6](https://doi.org/10.1007/s10955-009-9899-6).
- Bond and Levine, *Abelian Networks I: Foundations and Examples*, [arXiv:1309.3445](https://arxiv.org/abs/1309.3445).
- Baker and Norine, *Riemann–Roch and Abel–Jacobi Theory on a Finite Graph*, [arXiv:math/0608360](https://arxiv.org/abs/math/0608360).
- Nicolai Kraus and Jakob von Raumer, *A Rewriting Coherence Theorem with Applications in Homotopy Type Theory*, Mathematical Structures in Computer Science 32 (2022), [arXiv:2107.01594](https://arxiv.org/abs/2107.01594).

This exploration is foundational research conducted through concrete mathematics, as the root README describes: it connects dynamics, algebra, combinatorics and homotopy, and uses them to test what homotopy type theory can express.
