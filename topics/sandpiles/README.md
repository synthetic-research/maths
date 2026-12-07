# Abelian sandpiles

The first mathematical exploration formalised here is chip-firing on a triangle with a sink. The two ordinary vertices have degree two.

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

Statements use Narya's identity type `Id`; see `lib/README.md`. Every recursion is structural, on a natural number, a word or a configuration.

## Coherence in `triangle_coherence.ny`

Read the toppling system as a two-dimensional cell complex. Configurations are points, legal topplings are edges, and the local diamonds of `triangle.ny` are 2-cells. `triangle_cokernel.ny` shows that two stabilising sequences end at the same configuration; this file shows that the square they form is filled, and that so is every loop.

- **Forward coherence** (`Hom`, `hom_from_legal_stable`, `hom_stab_word`): any two legal sequences from c that end in stable configurations are joined by a composite of 2-cells, that is, of diamonds prefixed by common topplings, inverted and composed. This is the proof-relevant form of Newman's lemma.
- **Every loop is filled** (`Zig`, `ZHom`, `zhom_loop`): a zig-zag may also traverse a toppling backwards. Every closed legal zig-zag is joined to the empty one by diamonds and by cancellations of a step against its inverse. So the diamonds form a coherent presentation of the toppling groupoid, in the sense of Squier's rewriting theory. The proof follows the normal path to the stable configuration: a forward step is absorbed by forward coherence, and a backward step is turned forward by coherence at its source and then cancelled.
- **Soundness** (`legal_from_hom`, `endpoint_from_hom`, `count_from_hom`, `zig_legal_from_zhom`, `zig_end_from_zhom`): the 2-cells relate only sequences that are legal together and have the same endpoint; forward 2-cells also preserve the toppling counts.

In homotopy type theory, the complex would be a higher inductive type with configurations as points, topplings as paths and diamonds as 2-cells. `zhom_loop` is then the statement that every loop in it is null-homotopic, the situation that Kraus and von Raumer study for rewriting systems. Narya 900e3a0 has no higher inductive types, so that type cannot be formed here: the 2-cells are an inductive family, `ZHom`, and the theorem is stated combinatorially. This is a finding about the current implementation, not about HOTT.

## Spanning trees in `triangle_trees.ny`

The triangle with its sink is the complete graph K₃. A spanning tree is oriented towards the sink: A and B each choose an edge to a parent, and following parents from either vertex must reach the sink (`Tree`). Acyclicity is computed from the parents, so the trees are not a bare list of three.

- **Spanning trees** (`tree_cases`, `no_acyclic_cycle`, `no_omit_ab_eq_omit_b_sink`, …): K₃ has exactly three spanning trees, each named by the edge it leaves out. The fourth choice of parents, A to B and B to A, is a cycle.
- **Burning** (`burn`, `burn_tree_neutral`, `burn_tree_first`, `burn_tree_second`, `burn_empty`): Dhar's burning algorithm, computed in rounds from the sink. A vertex catches fire when its grains are at least its edges to unburnt vertices, and its parent is the neighbour that caught fire in the round before. On this graph that neighbour is always unique, so no tie-breaking rule is needed. Burning sends (1,1) to the tree without A–B, (1,0) to the tree without B–sink and (0,1) to the tree without A–sink, and fails on (0,0).
- **Burning test** (`recurrent_from_burn`, `burn_from_recurrent`): a stable configuration is recurrent exactly when burning it gives a tree.
- **Univalence** (`burns_one_to_one`, `tree_eq`, `trr_tree_eq`): the burning correspondence is one-to-one, so `lib/univalence.ny` turns it into `tree_eq : Id Type Recurrent Tree`. Transport along it is the burning algorithm, by computation, for a variable as well as for each closed element, and the correspondence is exactly the graph of burning (`burns_from_burn`, `burn_from_burns`).
- **Transported group** (`tree_add`, `tree_add_burn`, `tree_add_stab`, `tree_add_eq`): transporting `group_add` along `tree_eq` gives an addition of trees that computes. All nine entries hold by `refl`, and each is the tree that burning gives on the stabilised sum.
- **Transported laws** (`tree_group`, `tree_add_unit_left`, `tree_add_assoc`, `tree_add_comm`): one transport in the family of abelian group structures moves the laws as well, for every tree, with no case analysis. Its addition is `tree_add`, by computation.
- **Count** (`cokernel_tree_eq`, `cokernel_tree_add_burn`): the cokernel ℤ/3 of `triangle_cokernel.ny` is identified with the trees too, and its transported addition agrees with the sandpile's. Three residues, three recurrent configurations and three spanning trees, where det Δ = 3: the matrix-tree theorem, for this graph only.

Narya's documentation says that transport is not yet implemented for every type: it computes on functions, records and glue but not on datatypes. Applied to closed trees, the transported laws stop at a transport in a two-dimensional identity type of the datatype of nodes, so they do not reduce to `refl`; the tables are checked through `tree_add`, which does compute. Like the missing higher inductive types, this is a limit of the implementation at this revision.

## Scope and verification

This is a bounded formalisation for one graph, not the full sandpile theory. Still outside: arbitrary finite graphs, the least-action principle (that the toppling counts of a legal sequence are the least of all stabilising toppling vectors, legal or not), the burning bijection and the matrix-tree theorem beyond this graph, and graph Riemann–Roch.

None of the files uses axioms or holes. CI checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0 and rejects axiom and hole syntax. To run the same check locally, use `bash scripts/check-narya.sh`; set `NARYA` to reuse a downloaded binary. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; `lib/README.md` lists what was checked by reading instead. Narya's ambient theory is experimental.

## Reading

- Caroline J. Klivans, *The Mathematics of Chip-Firing* (2018), [open book](https://www.dam.brown.edu/people/cklivans/Chip-Firing.pdf).
- Deepak Dhar, *Self-Organized Critical State of Sandpile Automaton Models*, Physical Review Letters 64 (1990) 1613–1616, [doi:10.1103/PhysRevLett.64.1613](https://doi.org/10.1103/PhysRevLett.64.1613).
- S. N. Majumdar and Deepak Dhar, *Equivalence between the Abelian Sandpile Model and the q → 0 Limit of the Potts Model*, Physica A 185 (1992) 129–145, [doi:10.1016/0378-4371(92)90447-X](https://doi.org/10.1016/0378-4371%2892%2990447-X).
- Bond and Levine, *Abelian Networks I: Foundations and Examples*, [arXiv:1309.3445](https://arxiv.org/abs/1309.3445).
- Baker and Norine, *Riemann–Roch and Abel–Jacobi Theory on a Finite Graph*, [arXiv:math/0608360](https://arxiv.org/abs/math/0608360).
- Nicolai Kraus and Jakob von Raumer, *A Rewriting Coherence Theorem with Applications in Homotopy Type Theory*, Mathematical Structures in Computer Science 32 (2022), [arXiv:2107.01594](https://arxiv.org/abs/2107.01594).

The mathematical exposition and Narya source here are independent of any foundational research programme.
