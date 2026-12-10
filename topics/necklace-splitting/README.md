# Necklace splitting

This exploration studies fair division. A string of beads in k colours can be cut in at most k places, and the pieces shared between two recipients, so that each recipient gets half of the beads of every colour, rounded up or down, and the bound k is sharp. The proofs of the bound rest on topology: it follows from the Borsuk–Ulam theorem, or combinatorially from the octahedral Tucker lemma, a discrete form of it. The topology enters through one symmetry, exchanging the two recipients, and here that symmetry is to be an identification of types: the swap of `Bool`, built with Narya's `glue` in `lib/swap.ny`. So every notion is written for an abstract pair of recipients, on which the identification can act. The files so far are the combinatorial part: allocations and fairness, the maximum number of cuts of a partial allocation, and the optimality of the bound k. The bound itself is not proved here.

## Model

A string of N beads in k colours is a colouring c : `Fin N → Fin k` (`BeadString`), with a_j beads of colour j (`colour_count`). A recipient structure on a type T is a swap T → T together with an equality test T → T → `Bool` (`Recipients`). It names no recipient and does not list the elements of T, since either would break the symmetry between the recipients. `Bool`, with negation and its equality test, is the instance (`bool_recipients`).

An allocation gives each bead a recipient, x : `Fin N → T` (`Allocation`). Recipient t gets share(j, t) beads of colour j (`share`), and the allocation is fair when every recipient gets ⌊a_j/2⌋ or ⌈a_j/2⌉ beads of each colour j (`Fair`). Its cuts are the pairs of adjacent beads with different recipients (`cuts`). A fair split with at most b cuts is an allocation together with proofs that it is fair and that it has at most b cuts (`FairSplit`). A partial allocation gives some beads a recipient, x : `Fin N → Option T` (`PartialAllocation`). y extends x when y gives every bead that x assigns the same recipient (`Extends`), and an allocation completes x when it extends it (`Completes`).

These notions, the alternating allocation, and the maximum number of cuts M and the sign σ below are written for an arbitrary recipient structure. The proofs are at `Bool`, and so are the allocations built for them: the completion that attains M and the allocations of the block string.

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

## Results in `optimality.ny`

- **The block string.** Two beads of each colour, placed together: 0 0 1 1 … (k − 1) (k − 1) (`block`). At `Bool` every fair allocation of it has at least k cuts (`block_needs_k_cuts`). So it has no fair split with fewer than k cuts (`no_fair_split_below`), and no bound below k holds for every string in k colours. It has a fair split with exactly k cuts, t ¬t ¬t t t ¬t … (`block_split_fair`, `block_split_cuts`, `block_fair_split`).
- **The proof** reads the first pair. Fairness at colour 0 gives its two beads different recipients (`first_pair_cut`), and fairness at the other colours passes to the rest of the string, which is the block string with one colour fewer (`fair_rest`).

## What this shows about homotopy type theory

- **Symmetry prepared, not yet used.** The notions here take an abstract recipient structure, with no distinguished recipient. That is the form on which the identification `bool_swap` of `lib/swap.ny` acts: there, for a function written this way, `refl` of the function along `bool_swap` gives its invariance or its equivariance under the swap, with no lemma about the function (`invariant_from_swap`, `equivariant_from_swap`). These files do not apply it yet: nothing here is proved by transport along `bool_swap`.
- **Where HoTT adds nothing.** Everything proved in `allocations.ny`, `max_cuts.ny` and `optimality.ny` is finite combinatorics of Booleans and natural numbers, proved by hand at `Bool`. It uses neither univalence nor function extensionality.

The part of the exploration that uses homotopy type theory so far is `lib/swap.ny`, which `lib/README.md` describes: the swap of `Bool` as an identification of types, along which transport computes to negation, and which is not `refl Bool`, so that the universe is not a set.

## Scope and verification

`allocations.ny` covers bead strings, recipient structures, allocations, fairness in both forms, cuts, fair splits, and the cases N = 0 and k ≥ N − 1. `max_cuts.ny` covers partial allocations, extension, completions and the swap acting on partial allocations, the closed form of the maximum number of cuts and of the sign of the first bead, and, at `Bool`, the maximum, the first bead of a completion that attains it, monotonicity and sign stability. `optimality.ny` covers the block string. The closed form is computed by the scan, not written as a count over pairs of assigned beads; the scan is that count, read bead by bead, and no statement here identifies the two. Not covered: the bound k for every string (Pálvölgyi's Theorem 2.2), the octahedral Tucker lemma, the symmetry of M and σ obtained from `bool_swap`, a type of all recipient structures, more than two recipients, and continuous necklaces.

None of the files uses axioms or holes. CI checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0 and rejects axiom and hole syntax. To run the same check locally, use `bash scripts/check-narya.sh`; set `NARYA` to reuse a downloaded binary. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; `lib/README.md` lists what was checked by reading instead. `python3 scripts/recursion-audit.py`, a reading aid, accepts every recursive definition here.

- **Recursion**: every recursive definition but those below calls itself only on a smaller value of one parameter, bound by a match on it: a number or a list. `half` and `half_up` call each other on the predecessor of their argument. In `max_cuts.ny`, eight pairs of definitions call each other, the first passing the first bead of a string to the second and the second calling the first on the rest, so every cycle of calls drops a bead: `mismatches` and `mismatches_step`, `first_sign` and `first_sign_step`, `suffix_bound` and `suffix_bound_step`, `prefix_bound` and `prefix_step`, `greedy_suffix` and `greedy_suffix_step`, `greedy_prefix` and `greedy_prefix_step`, `sign_is_some_from_extends` and `sign_is_some_step`, and `best_after` and `best_after_step`.
- **Corecursion and positivity**: no definition here is corecursive, and no datatype is defined here.

## Reading

- Dömötör Pálvölgyi, *Combinatorial necklace splitting*, The Electronic Journal of Combinatorics 16 (2009) #R79.
- Charles H. Goldberg and Douglas B. West, *Bisection of circle colorings*, SIAM Journal on Algebraic and Discrete Methods 6 (1985) 93–106.
- Noga Alon and Douglas B. West, *The Borsuk–Ulam theorem and bisection of necklaces*, Proceedings of the American Mathematical Society 98 (1986) 623–628.

This exploration is foundational research conducted through concrete mathematics, as the root README describes: it connects fair division with topology through the symmetry that exchanges the recipients, and uses that symmetry to test what homotopy type theory can express.
