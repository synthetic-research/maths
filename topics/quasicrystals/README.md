# Quasicrystals and aperiodic order

This exploration studies the Fibonacci substitution, the simplest model of aperiodic order, and the tilings it is compared with. Long and short tiles are symbols in a word. Their lengths, the golden ratio φ and 1, enter only where the geometry does.

## Results in `fibonacci.ny`: finite words

- **Substitution**: L → LS, S → L is a substitution in the sense of `lib/list.ny`. Words are lists of tiles, so the concatenation law is the general one: substituting into u v gives the substituted u followed by the substituted v.
- **Counts**: a word has as many tiles as long plus short ones. After substitution there are l + s long tiles and l short ones, which is the substitution matrix with rows (1, 1) and (1, 0). Generation n, the n-th substitute of L, has `fib (n + 1)` long tiles, `fib n` short ones and `fib (n + 2)` tiles in all, for every n.
- **Recurrence**: W(n + 2) = W(n + 1) W(n) for every n, so each generation is a prefix of the next and they converge to one infinite word.
- **The LS ↔ SL flip**: W(n) W(n + 1) and W(n + 1) W(n) differ only in their last two letters, which are LS in one and SL in the other.
- **Forbidden factor**: the output of substitution never contains SS. The induction proves a stronger pair of properties, for the output and for the output preceded by S, so every generation avoids SS.
- **Concrete computations**: the first generations, and the counts 13, 8 and 21 at generation six.

## Coverage of the exploration

| Section | Status |
| --- | --- |
| §2 fivefold symmetry ruled out for 2D lattices | not yet |
| §3 substitution, counts and the matrix | the finite words, as above; the limiting ratio φ not yet |
| §4 aperiodicity | not yet |
| §5 projection from ℤ² and ℤ[φ] | not yet |
| §6 n + 1 patterns of length n | not yet |
| §7 Penrose tilings | not yet |
| §8 diffraction | not yet |
| §9 phasons | the LS ↔ SL flip in word form, above; window shifts not yet |

Avoiding SS does not imply aperiodicity: LSLSLS… avoids it too.

## Verification

The sources use no axioms or holes, and take `Nat`, `Bool`, `List` and the Fibonacci numbers `fib` from the shared `lib/`. CI checks them, together with `lib/`, with the pinned Narya 900e3a0; to run the same check locally, use `bash scripts/check-narya.sh`. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; every recursive call here is on a structurally smaller word or number. See `lib/README.md` for details. Narya's ambient theory is experimental.

## Reading

- Michael Baake and Uwe Grimm, *Aperiodic Order, Volume 1: A Mathematical Invitation* (2013), [DOI](https://doi.org/10.1017/CBO9781139025256).
- Michael Baake, *A Guide to Mathematical Quasicrystals*, [arXiv:math-ph/9901014](https://arxiv.org/abs/math-ph/9901014).

This exploration is foundational research conducted through concrete mathematics: aperiodic order connects combinatorics on words, symbolic dynamics, number theory and the physics of quasicrystals, and formalising it in Narya tests what homotopy type theory can express.
