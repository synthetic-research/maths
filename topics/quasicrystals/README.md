# Quasicrystals and aperiodic order

This first formalisation studies the Fibonacci substitution, a one-dimensional model of aperiodic order. Long and short tiles are represented symbolically by a finite word. Their geometric lengths may be chosen as the golden ratio and 1 respectively, but this source works solely with the combinatorics.

## Results in `fibonacci.ny`

- **Substitution**: the recursive map L → LS, S → L and its iterates from L.
- **Concatenation law**: substitution preserves concatenation for all finite words, proved by structural induction.
- **Counting laws**: after substitution there is exactly one L per input tile, and exactly one S per input L. The two identities are proved for arbitrary words and specialised to every generation, not only computed for a finite sample.
- **Forbidden factor**: the output of substitution never contains SS. The induction establishes a stronger pair of properties, covering both the output and an extra S preceding that output. Consequently every generated word avoids SS.
- **Concrete computations**: the first generations and the counts (13 L, 8 S) at generation six.

These are finite combinatorial results. The usual substitution matrix has rows (1,1) and (1,0); deriving the arithmetic identity relating total count to the two letter counts, the irrational limiting ratio, the existence and aperiodicity of a bi-infinite tiling, the cut-and-project construction, Penrose tilings and pure-point diffraction remain outside this PR. Absence of SS by itself does not imply aperiodicity.

## Verification

The source uses no axioms or holes, and takes `Nat` and `Bool` from the shared `lib/`. CI checks it, together with `lib/`, with the pinned Narya 900e3a0; to run the same check locally, use `bash scripts/check-narya.sh`. Narya checks neither termination nor strict positivity, so a passing check shows that the source type-checks; every recursive call here is on a structurally smaller word or number, and `Word` is strictly positive. See `lib/README.md` in the sandpile PR for details. Narya's ambient theory is experimental.

## Reading

- Michael Baake and Uwe Grimm, *Aperiodic Order, Volume 1: A Mathematical Invitation* (2013), [DOI](https://doi.org/10.1017/CBO9781139025256).
- Michael Baake, *A Guide to Mathematical Quasicrystals*, [arXiv:math-ph/9901014](https://arxiv.org/abs/math-ph/9901014).

This exploration is foundational research conducted through concrete mathematics: aperiodic order connects combinatorics on words, symbolic dynamics, number theory and the physics of quasicrystals, and formalising it in Narya tests what homotopy type theory can express. The results so far are structural inductions on words, stated with Narya's identity type.
