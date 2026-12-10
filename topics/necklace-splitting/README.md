# Necklace splitting

This exploration studies fair division. A string of beads in k colours can be cut in at most k places, and the pieces shared between two recipients, so that each recipient gets half of the beads of every colour, rounded up or down, and the bound k is sharp. The proofs of the bound rest on topology: it follows from the Borsuk–Ulam theorem, or combinatorially from the octahedral Tucker lemma, a discrete form of it. The topology enters through one symmetry, exchanging the two recipients, and here that symmetry is to be an identification of types: the swap of `Bool`, built with Narya's `glue` in `lib/swap.ny`. So every notion is written for an abstract pair of recipients, on which the identification can act. The files so far cover allocations and fairness, the maximum number of cuts of a partial allocation, Pálvölgyi's labels, and the optimality of the bound k. They also obtain the symmetry under the swap from that identification, compare it with two proofs that do without it, and study recipients with neither of them chosen. The octahedral Tucker lemma is proved in `lib/tucker.ny`, but the bound itself is not proved here.

## Model

A string of N beads in k colours is a colouring c : `Fin N → Fin k` (`BeadString`), with a_j beads of colour j (`colour_count`). A recipient structure on a type T is a swap T → T together with an equality test T → T → `Bool` (`Recipients`). It names no recipient and does not list the elements of T, since either would break the symmetry between the recipients. `Bool`, with negation and its equality test, is the instance (`bool_recipients`).

An allocation gives each bead a recipient, x : `Fin N → T` (`Allocation`). Recipient t gets share(j, t) beads of colour j (`share`), and the allocation is fair when every recipient gets ⌊a_j/2⌋ or ⌈a_j/2⌉ beads of each colour j (`Fair`). Its cuts are the pairs of adjacent beads with different recipients (`cuts`). A fair split with at most b cuts is an allocation together with proofs that it is fair and that it has at most b cuts (`FairSplit`). A partial allocation gives some beads a recipient, x : `Fin N → Option T` (`PartialAllocation`). y extends x when y gives every bead that x assigns the same recipient (`Extends`), and an allocation completes x when it extends it (`Completes`).

These notions, the alternating allocation, the maximum number of cuts M and the sign σ below, and Pálvölgyi's labels are written for an arbitrary recipient structure. The proofs are at `Bool`, and so are the allocations built for them: the completion that attains M and the allocations of the block string.

## Results in `allocations.ny`

- **Fairness without division.** `Fair` asks 2·share ≤ a_j + 1 and a_j ≤ 2·share + 1 (`Balanced`). This says that the share is ⌊a_j/2⌋ or ⌈a_j/2⌉, computed by recursion (`half`, `half_up`), in both directions (`halves_from_balanced`, `balanced_from_halves`).
- **At most N − 1 cuts** (`cuts_le`).
- **No beads.** For N = 0 the empty allocation is a fair split with no cuts, for every recipient structure (`fair_split_empty`).
- **Many cuts.** Giving the beads of each colour alternately to a recipient and its swap (`alternate`) is fair at `Bool` (`alternate_fair`), so for k ≥ N − 1 there is a fair split with at most k cuts (`fair_split_from_le`).

## Results in `max_cuts.ny`

Let the beads that a partial allocation x assigns be i_1 < … < i_r, counted from 0, with recipients t_1, …, t_r, and let s be the swap.

- **The closed form.** M(x) = N − 1 − #{j : t_{j+1} ≠ s^(i_{j+1} − i_j)(t_j)} (`max_cuts`) and σ(x) = s^(i_1)(t_1) (`first_sign`), which is none when x assigns no bead. Both are defined for every recipient structure, with the swap and the equality test alone. The count is computed in one pass from the left (`mismatches`), which carries s^(i − i_j)(t_j) from the last assigned bead i_j and compares it with the next assigned recipient.
- **The maximum, at `Bool`.** Every completion of x has at most M(x) cuts (`cuts_le_max_cuts`). The completion that cuts wherever it can, starting from σ(x), or from `true` when x assigns no bead, has exactly M(x) cuts (`max_completion`, `max_cuts_attained`). Every completion with M(x) cuts gives bead 0 the recipient σ(x) (`first_bead_from_max_cuts`). The proof bounds the mismatches and the cuts of every suffix together (`suffix_bound`), and those of the whole string together with the gap between bead 0 and σ(x) (`prefix_bound`).
- **Monotonicity and sign stability.** If y extends x then M(y) ≤ M(x) (`max_cuts_le_from_extends`). If moreover M(y) = M(x) and x assigns a bead, then σ(y) = σ(x) (`sign_from_max_cuts_eq`). The hypothesis that x assigns a bead is needed. On two beads, the partial allocation that assigns nothing and the one that gives bead 0 to `true` both have M = 1, and their signs are none and `true` (`sign_stability_needs_a_bead`).
- **Checks by computation.** M and σ on closed partial allocations (`max_cuts_examples`). For every partial allocation of four beads, M agrees with the largest number of cuts over its completions, found by brute force (`best`), and every completion with M(x) cuts gives bead 0 the recipient σ(x) when x assigns a bead (`best_examples`).
- **Pálvölgyi's m(A, B).** By these results, the signed maximum number of alternations of his Definition 2.1 is M with the sign of σ, counting beads from 1, with A the beads given to `true` and B those given to `false`. His examples m({2}, ∅) = −(n − 1), m({3}, {5, 6}) = n − 3 and m([n], ∅) = 0 hold for every n at which they are stated (`palvolgyi_first_example`, `palvolgyi_second_example`, `palvolgyi_third_example`), and for n = 5 the completion that attains M is his A′ = {2, 4}, B′ = {1, 3, 5} (`palvolgyi_completion`).

## Results in `pairs.ny`

- **The closed form as written.** The count over pairs of consecutive assigned beads, which compares s^(i_{j+1} − i_j)(t_j) with t_{j+1} (`max_cuts_pairs`), agrees with the scan of `max_cuts.ny` for every recipient structure, with no law on the swap or the equality test (`max_cuts_pairs_agrees`). The induction carries the position of the last assigned bead, which stays at most the current one (`pairs_after_agree`).

## Results in `labels.ny`

- **The colour label.** For the first colour j of which some recipient holds more than half the beads, 2·share > a_j, the label is j with that recipient (`colour_label`). The shares are those of a partial allocation (`partial_share`).
- **Pálvölgyi's labelling.** A colour label j with recipient t gives the value j + 1 with t. Otherwise, M(x) ≥ k + 1 gives M(x) with σ(x), and the other partial allocations get no label (`palvolgyi_label`). The colours give the values 1 to k, and the cuts the values k + 1 to N − 1. Pálvölgyi checks M first; both orders leave the same partial allocations unlabelled. On the string 0 0 1 1, a colour label, a cut label and no label are computed (`label_examples`).

## Results in `equivariance.ny`

- **Symmetry from identity.** At `Bool`, M is invariant under the swap of partial allocations (`max_cuts_invariant`), and σ, the colour labels and Pálvölgyi's labelling are equivariant (`first_sign_equivariant`, `colour_label_equivariant`, `palvolgyi_label_equivariant`). So is the second algorithm for M (`max_cuts_pairs_invariant`). Each is `refl` of the function along `bool_swap`, through `invariant_from_swap` or `equivariant_from_swap` of `lib/swap.ny`, with no lemma about the function.
- **What it needs.** The recipient structure of `Bool` over `bool_swap` (`recipients_over`), each partial allocation over its swap (`swap_partial_over`), and the reading of identifications over `bool_swap` in the output types as statements at `Bool` (`option_map_from_over`, `option_label_from_over`).
- **Computation.** On closed partial allocations, the identifications for σ, M and Pálvölgyi's labelling compute to `refl` (`sign_closed_is_refl`, `max_cuts_closed_is_refl`, `label_closed_is_refl`).

## Results in `controls.ny`

- **Version 1: definitions on `Bool`, with direct proofs.** M and σ are written again for `Bool` alone (`bool_max_cuts`, `bool_first_sign`), and their symmetry is proved by induction on the beads (`bool_max_cuts_invariant`, `bool_first_sign_equivariant`). On every partial allocation of four beads, they agree with `max_cuts.ny` (`versions_agree`).
- **Version 2: abstract recipients, with explicit proofs.** A symmetry of a recipient structure commutes with the swap and keeps the equality test (`Symmetry`). M is invariant under every symmetry, and σ is equivariant (`max_cuts_map`, `first_sign_map`). Negation is a symmetry of `Bool` (`bnot_symmetry`), which gives the statements of `equivariance.ny` (`max_cuts_invariant_explicit`, `first_sign_equivariant_explicit`). The second algorithm for M follows through its agreement with M (`max_cuts_pairs_invariant_explicit`).

## The cost of symmetry

The three versions, measured in lines of code as formatted by Narya, without docstrings or blank lines, with the number of definitions in parentheses.

| | Version 1: `Bool`, direct proofs | Version 2: abstract recipients, explicit proofs | Version 3: `glue` and `refl` |
|---|---|---|---|
| Fixed cost | 2 (1): the swap of partial allocations at `Bool` | 24 (4): `Symmetry`, and negation as one | 71 (9): p, in `lib/swap.ny`, with the lemmas that Part 0 added to `lib/hlevel.ny` and `lib/bool.ny`; 42 (12): the interface over p and the bridge, 25 of them in `lib/swap.ny` |
| M | 51 (8): 17 (4) defining it again, 34 (4) of proof | 68 (6) | 7 (1) |
| σ | 25 (4): 10 (2) defining it again, 15 (2) of proof | 41 (3) | 11 (1) |
| Total for M and σ | 78 (13) | 133 (13) | 131 (23) |
| Second algorithm for M | not written | 23 (1), through the agreement of `pairs.ny`, 65 (8) | 7 (1) |
| Colour labels | not written | not written | 15 (1), after 22 (6) to read labels in the output |
| Pálvölgyi's labelling | not written | not written | 14 (1) |

- **For M and σ alone, symmetry from identity saves nothing.** Version 3 costs as much as version 2, and more than version 1, because p, its interface and the bridge are a fixed cost of 113 lines. 96 of them are in `lib/` and serve every use of the swap of `Bool`; this topic adds 17. The versions do not prove equally general statements: version 2 proves invariance under every symmetry of every recipient structure, and versions 1 and 3 under negation at `Bool`.
- **Each further function costs version 3 its statement and one use of the bridge**, 7 to 15 lines, with no lemma about the function. Version 2 needs a proof for each: for the second algorithm, 23 lines through the agreement with M, which version 3 does not need for symmetry. With M, σ and the second algorithm, version 3 has 138 lines and version 2 has 156. Versions 1 and 2 were not written for the labels, so the saving there is not measured.
- **Version 1 defines each function again for `Bool`**, as the plan describes it. Its agreement with `max_cuts.ny` is checked on four beads, not proved. Direct proofs about the general functions at `Bool` would not need the second definitions.
- **Version 2's proofs are longer than version 1's** because they hold for every symmetry of every recipient structure: at each bead, the symmetry has to commute with the swap (`option_map_swap`). Version 1's proofs compute at `Bool`.

## Results in `optimality.ny`

- **The block string.** Two beads of each colour, placed together: 0 0 1 1 … (k − 1) (k − 1) (`block`). At `Bool` every fair allocation of it has at least k cuts (`block_needs_k_cuts`). So it has no fair split with fewer than k cuts (`no_fair_split_below`), and no bound below k holds for every string in k colours. It has a fair split with exactly k cuts, t ¬t ¬t t t ¬t … (`block_split_fair`, `block_split_cuts`, `block_fair_split`).
- **The proof** reads the first pair. Fairness at colour 0 gives its two beads different recipients (`first_pair_cut`), and fairness at the other colours passes to the rest of the string, which is the block string with one colour fewer (`fair_rest`).

## Results in `unlabelled.ny`

A foundational experiment, independent of the proof of the bound: two recipients, with neither of them chosen.

- **Recipient types.** A recipient type is a type T with a swap s whose laws are propositions (`TwoLaws`, `two_laws_is_prop`): T is a set, s has no fixed point, every element is a given one or its swap, and T is not empty, by double negation (`RecipientType`). `Bool` with negation is one (`bool_recipient_type`). There is no truncation and no impredicative encoding.
- **The swap loop.** `bool_swap`, with negation and the laws over it, is a loop at `Bool` in the type of recipient types (`swap_loop`). It is not `refl` (`no_swap_loop_eq_refl`), so the type of recipient types is not a set (`recipient_type_not_set`). No function chooses a recipient in every recipient type (`no_recipient_choice`): at `Bool`, the choice would have to equal its own negation.
- **Splits.** A split of n beads is a recipient type with an allocation of the beads to it (`Split`). An allocation at `Bool` and its swap are identified as splits, over the swap loop (`swap_split`). With no beads, the swap loop lifts to a loop of splits (`empty_split_loop`), so the splits of the empty string do not form a set (`empty_splits_not_set`). With at least one bead it does not lift: a loop of splits over the swap loop would make the recipient of bead 0 equal to its own swap (`no_lift_from_bead`).
- **Open.** Whether the splits of a non-empty string form a set, and whether p·p = `refl Bool`, where p is `bool_swap`. Both ask whether an identification of types is determined by its transport, part of full univalence ([issue #4](https://github.com/synthetic-research/maths/issues/4)), here at `Bool`. In Narya 900e3a0, composing identifications in the universe does not compute: p·p stays `Type⁽ᵉᵉ⁾ Bool⁽ᵉ⁾ p .trr p`, and transport along it is stuck as well, although transport along p twice computes to the identity (`bool_swap_trr_trr`). And `glue⁽ᵉ⁾` identifies only identifications built by `glue`, which neither p·p nor `refl Bool` is.
- **Not BZ/2.** The type of recipient types is not claimed to be the classifying type BZ/2: double negation stands in for the truncation, which would need an impredicative encoding.

## The octahedral Tucker lemma, in `lib/tucker.ny`

The lemma is in `lib/`, with the standard antipodal hypothesis and no recipients, so that it can be reused. Its proof was chosen after a [design study](https://github.com/synthetic-research/maths/issues/26#issuecomment-7593122136).

- **Statement.** For N ≥ 1, let λ give each sign vector x ∈ {−, 0, +}^N a label in {±1, …, ±(N − 1)}, with λ(−x) = −λ(x) for every nonzero x. Then some nonzero x and some y extending x have λ(y) = −λ(x) (`tucker_octahedral`). Sign vectors are maps `Fin N → Option Bool`, the type of the partial allocations of `max_cuts.ny` at `Bool`, and extension `SvExtends N` unfolds to the same type as `Extends Bool N` there. The value of λ at 0 is never used.
- **Ball form.** Let λ give each sign vector, 0 included, a label in {±1, …, ±N}, antipodally on the nonzero vectors. Then some x, possibly 0, and some y extending x have λ(y) = −λ(x) (`tucker_ball`). Giving 0 the label +N, which no nonzero vector gets, yields the octahedral form (`octa_label`, `edge_from_ball`).
- **Proof.** Freund and Todd's argument, restated on flags: chains 0 = x₀ ≺ x₁ ≺ … ≺ x_k that set one coordinate at each step. A code is a flag with a door, a position of the chain or a label to append, and it is valid when the labels along the chain are the flag's signed coordinates and one more, the label at the door or the label to append. Two involutions act on the codes, and both leave the invalid ones alone. R goes through the door and turns round, and fixes no valid code (`r_invol`, `r_moves_valid`). T moves to the flag's other door, and fixes a valid code only at the empty flag and at flags with a complementary pair (`t_invol`, `t_step`). Two involutions of a finite set fix numbers of points of the same parity, so T fixes a second code, one that R moves (`another_fixed_point` in `lib/parity.ny`).
- **Sharpness.** With labels in {±1, …, ±N}, labelling each nonzero vector by its first nonzero coordinate and the sign there is antipodal and leaves no complementary edge (`first_label_anti`, `first_label_no_edge`), so the bound N − 1 on the labels is needed. Keeping only that sign gives a labelling to which the lemma applies, for every N ≥ 2 (`first_sign_edge`).
- **Computation.** The proof is a term that computes. For N = 1, with 0 and − labelled +1 and + labelled −1, `tucker_ball` finds the one complementary pair, 0 and +, as `one_pair_computes` checks by `refl`. For N = 2, normalizing `first_sign_edge`, which goes through the ball form on 525 codes, was stopped after 7 minutes, with its memory use past 9 GB and still growing. That run was under x86 emulation, in which checking every file here takes 41 minutes, against under 3 in CI.
- **Cost.** `lib/tucker.ny` has 3264 lines and `lib/parity.ny` 488, 3752 in all, against the design study's estimate of 1000 to 2000. The largest part, about 990 lines, shows how the four moves change prefixes, ranks, labels and door conditions; R takes about 480 lines, and T about 440.

## What this shows about homotopy type theory

- **Symmetry from identity.** The notions here take an abstract recipient structure, with no distinguished recipient. For a function written this way, `refl` of the function along `bool_swap` gives its invariance or its equivariance under the swap, with no lemma about the function (`equivariance.ny`). Measured against two controls (`controls.ny`), this has a fixed cost and almost no cost per function: for M and σ alone it saves nothing, with the second algorithm for M it is 18 lines shorter than explicit proofs, and each further function, such as Pálvölgyi's labelling, costs only its statement and one use of the bridge.
- **Unlabelled recipients.** In `unlabelled.ny`, the type of recipient types has a loop that is not `refl`, so it is not a set, and no recipient can be chosen in it. The splits of the empty string inherit the loop. For a non-empty string, the loop identifies an allocation with its swap, not with itself. These statements need identifications of types that are not unique, which a foundation with uniqueness of identity proofs rules out.
- **Three kinds of gain.**
  - From univalence: the symmetry of every function written for abstract recipients follows from one identification of `Bool` with itself, built from negation. Book HoTT gives the same through transport along ua(¬) and lemmas that compute that transport, which hold there only up to identification.
  - Specific to Narya's higher observational type theory: an identification of functions is a map from related inputs to related outputs, so the bridge is `refl` of the function applied to the related structure and input, with no transport lemma; transport along `glue` computes, so the identifications compute to `refl` at closed inputs; and there is no interval.
  - Ordinary constructive mathematics: M, σ, the labels, the agreement of the two algorithms for M, the two controls, and the octahedral Tucker lemma.
- **Where HoTT adds nothing.** Everything proved in `allocations.ny`, `max_cuts.ny`, `pairs.ny`, `labels.ny`, `controls.ny` and `optimality.ny` is finite combinatorics of Booleans and natural numbers, proved by hand, at `Bool` or for every recipient structure. It uses neither univalence nor function extensionality. `lib/tucker.ny` and `lib/parity.ny` do not use univalence either; `lib/tucker.ny` identifies flags, stored as functions, by function extensionality, which holds by definition in Narya's higher observational type theory.

The parts of the exploration that use homotopy type theory so far are `lib/swap.ny`, which `lib/README.md` describes, `equivariance.ny` and `unlabelled.ny`. In `lib/swap.ny` the swap of `Bool` is an identification of types, along which transport computes to negation, and which is not `refl Bool`, so that the universe is not a set. `equivariance.ny` and `unlabelled.ny` apply it.

## Scope and verification

`allocations.ny` covers bead strings, recipient structures, allocations, fairness in both forms, cuts, fair splits, and the cases N = 0 and k ≥ N − 1. `max_cuts.ny` covers partial allocations, extension, completions and the swap acting on partial allocations, the closed form of the maximum number of cuts and of the sign of the first bead, and, at `Bool`, the maximum, the first bead of a completion that attains it, monotonicity and sign stability. `pairs.ny` covers the closed form written as a count over pairs of assigned beads, and its agreement with the scan. `labels.ny` covers the shares of partial allocations, the colour labels and Pálvölgyi's labelling. `equivariance.ny` covers the symmetry of M, σ, the second algorithm for M, the colour labels and Pálvölgyi's labelling, obtained from `bool_swap`, and `controls.ny` the two controls for M and σ. `optimality.ny` covers the block string, and `unlabelled.ny` the foundational experiment: recipient types, the swap loop, and its lifts to splits. `lib/tucker.ny` covers the octahedral Tucker lemma, its ball form and its sharpness, with the parity argument of `lib/parity.ny`. Not covered: the bound k for every string (Pálvölgyi's Theorem 2.2), controls for the labels, the open questions of `unlabelled.ny`, BZ/2 itself, more than two recipients, and continuous necklaces.

None of the files uses axioms or holes. CI checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0 and rejects axiom and hole syntax. To run the same check locally, use `bash scripts/check-narya.sh`; set `NARYA` to reuse a downloaded binary. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; `lib/README.md` lists what was checked by reading instead. `python3 scripts/recursion-audit.py`, a reading aid, accepts every recursive definition here.

- **Recursion**: every recursive definition but those below calls itself only on a smaller value of one parameter, bound by a match on it: a number or a list. `half` and `half_up` call each other on the predecessor of their argument. Eighteen groups of definitions call each other, the first passing the first bead of a string to the second, which calls the first on the rest, directly or through a third, so every cycle of calls drops a bead:
  - in `max_cuts.ny`: `mismatches` and `mismatches_step`, `first_sign` and `first_sign_step`, `suffix_bound` and `suffix_bound_step`, `prefix_bound` and `prefix_step`, `greedy_suffix` and `greedy_suffix_step`, `greedy_prefix` and `greedy_prefix_step`, `sign_is_some_from_extends` and `sign_is_some_step`, and `best_after` and `best_after_step`;
  - in `pairs.ny`: `assigned` and `assigned_step`, `pairs_agree` and `pairs_agree_step`, and `pairs_after_agree`, `pairs_after_agree_step` and `pairs_after_first`;
  - in `labels.ny`: `first_some` and `first_some_step`;
  - in `controls.ny`: `bool_mismatches` and `bool_mismatches_step`, `bool_first_sign` and `bool_first_sign_step`, `bool_mismatches_negate` and `bool_mismatches_negate_step`, `bool_first_sign_equivariant` and `bool_first_sign_equivariant_step`, `mismatches_map` and `mismatches_map_step`, and `first_sign_map` and `first_sign_map_step`.
- **Corecursion and positivity**: no definition here is corecursive, and no datatype is defined here.

## Reading

- Dömötör Pálvölgyi, *Combinatorial necklace splitting*, The Electronic Journal of Combinatorics 16 (2009) #R79.
- Charles H. Goldberg and Douglas B. West, *Bisection of circle colorings*, SIAM Journal on Algebraic and Discrete Methods 6 (1985) 93–106.
- Noga Alon and Douglas B. West, *The Borsuk–Ulam theorem and bisection of necklaces*, Proceedings of the American Mathematical Society 98 (1986) 623–628.

This exploration is foundational research conducted through concrete mathematics, as the root README describes: it connects fair division with topology through the symmetry that exchanges the recipients, and uses that symmetry to test what homotopy type theory can express.
