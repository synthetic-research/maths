# Quasicrystals and aperiodic order

This exploration studies why crystals cannot have fivefold symmetry, and the Fibonacci substitution, the simplest model of the aperiodic order that quasicrystals have instead. Long and short tiles are symbols in a word. Their lengths, the golden ratio φ and 1, enter only where the geometry does, in `cut_and_project.ny`, through the comparisons of `lib/golden.ny`.

## Results in `crystallographic.ny`: orders 1, 2, 3, 4 and 6 only

- **Integer matrices**: a symmetry of a lattice ℤ v₁ + ℤ v₂ is, in the basis v₁, v₂, a 2 × 2 integer matrix. Its trace does not depend on the basis: if Q P = I, then P M Q has the trace of M (`trace_change_of_basis`).
- **Orders 1, 2, 3, 4 and 6 occur**: the rotations of ℤ² by π and π / 2 and of the hexagonal lattice by 2π / 3 and π / 3 have these orders (`order_two`, `order_three`, `order_four`, `order_six`), and their traces 2, −2, −1, 0 and 1 are the values of 2 cos θ (`traces`).
- **Order five does not**: if M⁵ = I for a 2 × 2 integer matrix M, then M = I (`no_order_five`). By the Cayley–Hamilton theorem M² = t M − d I, where t is the trace and d the determinant, so M⁵ = α M + β I with integers α and β computed from t and d (`mpow_comb`). Modulo 2, α = t + d t + d and β = d t, so α is not 0. Then M⁵ = I forces M to be diagonal, with fifth powers 1 on the diagonal, so M = I.
- **The exploration's argument**: a rotation by 2π / 5 would have trace 2 cos(2π / 5) = φ − 1, a root of t² + t − 1, and no integer is one (`no_integer_root` in `lib/int.ny`, by parity). That a rotation of the plane has trace 2 cos θ needs the real numbers, and is not formalised.
- **Fivefold symmetry in four dimensions**: multiplication by ζ = e^{2πi/5} on ℤ[ζ], a lattice of rank four, has order five (`zeta_order`). In the basis 1, ζ, ζ², ζ³ its matrix is the companion matrix of 1 + x + x² + x³ + x⁴. The vertices of a Penrose tiling lie in ℤ[ζ], and multiplication by ζ rotates it by 2π / 5.
- **No other order**: if Mⁿ = I for a 2 × 2 integer matrix M and some n ≥ 1, then M⁴ = I or M⁶ = I (`crystallographic`), so the order of M is 1, 2, 3, 4 or 6 (`order_values`). The determinant is multiplicative, so d = ±1. If αₙ ≠ 0, M is diagonal with ±1 on the diagonal. Otherwise, when d = 1 and |t| ≥ 2 the coefficients grow, |α_{k+1}| ≥ |α_k| + 1, so αₙ ≠ 0; hence t is −1, 0 or 1, and M⁶ = I or M⁴ = I. When d = −1 and t ≠ 0, M² would have determinant 1, finite order and trace t² + 2 ≥ 3, which the case d = 1 excludes; so t = 0 and M² = I.
- **Algebra by computation**: Narya has no ring tactic, so `lib/poly.ny` and `lib/int.ny` prove identities between polynomial expressions by reflection. Each expression is normalised to a polynomial, and the comparison of the two normal forms evaluates to true. Each matrix identity above is four such checks.

## Results in `fibonacci.ny`: finite words

- **Substitution**: L → LS, S → L is a substitution in the sense of `lib/list.ny`. Words are lists of tiles, so the concatenation law is the general one: substituting into u v gives the substituted u followed by the substituted v.
- **Counts**: a word has as many tiles as long plus short ones. After substitution there are l + s long tiles and l short ones, which is the substitution matrix with rows (1, 1) and (1, 0). Generation n, the n-th substitute of L, has `fib (n + 1)` long tiles, `fib n` short ones and `fib (n + 2)` tiles in all, for every n.
- **Recurrence**: W(n + 2) = W(n + 1) W(n) for every n, so each generation is a prefix of the next and they converge to one infinite word.
- **The LS ↔ SL flip**: W(n) W(n + 1) and W(n + 1) W(n) differ only in their last two letters, which are LS in one and SL in the other.
- **Forbidden factor**: the output of substitution never contains SS. The induction proves a stronger pair of properties, for the output and for the output preceded by S, so every generation avoids SS.
- **Concrete computations**: the first generations, and the counts 13, 8 and 21 at generation six.

## Results in `cut_and_project.ny`: the model set

- **Window and strip**: a point (l, s) of ℕ², the end of l long and s short tiles, sits at x = s + l φ. Its conjugate x* = (s + l) − l φ lies in the window [−1, φ − 1) exactly when s φ < l + 1 and l < (s + 1) φ, the strip (`strip_window`, `window_strip`). The converse uses the irrationality of φ.
- **The walk**: from the origin, take a long step when it stays in the strip and a short step otherwise. Every point of the walk lies in the strip, and every point of the strip in ℕ² lies on the walk (`strip_on_walk`), because the strip meets each antidiagonal l + s = k only once (`strip_unique`). So the vertices of the tiling are exactly the model set in the quadrant.
- **Substitution is projection**: the map (l, s) ↦ (s + l, l) multiplies x by φ, and sends the word read by the walk from a point of the strip to its substitute, read from the image point (`inflate_legal`). So the walk reads every generation: its first fib (n + 2) tiles are generation n (`walk_reads_generation`).
- **Concrete computations**: evaluating the comparisons gives the first 21 and 55 tiles, generations six and eight.

## Results in `infinite_word.ny`: the infinite word

- **The stream**: unfolding the walk corecursively gives the infinite Fibonacci word as a stream of tiles, `fib_stream`. Its first fib (n + 2) entries are generation n, and its entries are the letters `fib_word` of the walk.
- **Self-similarity**: the substitution acts on streams, and it fixes `fib_stream` (`sigma_fixes_fib_stream`). In Narya an identification of two streams is, by definition, a bisimulation, a stream of identifications of their entries. The proof is therefore a corecursive definition, with no axiom: from each point of the strip, the substitute of the walk is the walk from the image point.
- **Uniqueness**: `fib_stream` is the only fixed point of the substitution that begins with a long tile (`fixed_point_unique`), so it is the limit of the generations. Streams with the same finite prefixes are equal (`stream_ext` in `lib/stream.ny`), again by a corecursive bisimulation.
- **Concrete computations**: the first 21 entries of the stream are generation six, and the substitution fixes the first 55.

## Results in `ratio.ny`: the ratio φ

- **Eigenvector**: with long tiles of length φ and short ones of length 1, substitution multiplies the length of every word by φ (`length_after_inflate`): (φ, 1) is an eigenvector of the substitution matrix, for the eigenvalue φ.
- **The ratio tends to φ**: a point (l, s) of the strip has l − s φ between −1 and φ, so l / s is within φ / s of φ. For every M ≥ 1, once s ≥ 2 M, M l < s + M s φ and M s φ < M l + s, that is |l / s − φ| < 1 / M (`ratio_close`). This holds for every point of the walk (`walk_ratio`), and for consecutive Fibonacci numbers, the counts of each generation (`fib_strip`, `fib_ratio`).

## Results in `aperiodicity.ny`: no period

- **Not eventually periodic**: there are no p ≥ 1 and N with w (n + p) = w n for every n ≥ N (`not_eventually_periodic`), and the same holds for the stream (`fib_stream_not_eventually_periodic`).
- **The argument**: with such a period the walk would move by the same vector (a, b) in every period, so the points P_N + i (a, b) would all lie in the strip. Along (a, b) the internal coordinate l − s φ moves by a − b φ, which is not 0 because φ is irrational, while the strip is bounded; the Archimedean property of the order (`phi_archimedes` in `lib/golden.ny`) gives an i for which the point has left the strip. This is the exploration's frequency argument in projected form: a period would make the frequency of long tiles rational.
- **An explicit failure**: for every proposed period p ≥ 1 and every N, `period_fails` computes a position n ≥ N with w(n + p) ≠ w(n), and `stream_period_fails` does the same for the stream. The argument above uses the period only before step N + p i, where i is the index that the Archimedean property computes, so a search of those steps finds the failure. With N = 0 this is the constructive statement that every proposed period fails somewhere. By computation, period 5 first fails at position 6, period 8 at 11 and period 13 at 19.

## Results in `complexity.ny`: n + 1 factors of length n

- **Factors**: a factor is a word that the walk reads from a point of the strip (`IsFactor`). These are exactly the words that occur in the infinite word (`factor_position`, `position_factor`).
- **Balance**: two factors of the same length differ by at most one in their numbers of long tiles (`factor_balance`). The walk reads a factor with a long and b short tiles between two points of the strip, so a − b φ lies strictly between −1 − φ and 1 + φ, and a difference of two in the long tiles would force a difference of at least 2 + 2 φ. In particular SS is not a factor of the infinite word, since LL is (`no_ss`).
- **One right special factor of each length**: u is right special when uL and uS are both factors. Two right special factors of the same length are equal, by balance (`rs_unique`). There is one of every length (`right_special`): W(n) W(n + 1) and W(n + 1) W(n) are factors that differ only in their last two letters, so their common stem is right special, and so are its suffixes.
- **p(n) = n + 1**: for every n there is a list of n + 1 factors of length n, without repetition, that contains every factor of length n (`complexity`). The list for n + 1 comes from the list for n: each factor of length n other than the right special one has exactly one extension, and the right special one has two. For n = 2 the list is LL, LS, SL (`factors_two`), and for n = 4 it is LSLL, SLLS, LLSL, LSLS, SLSL (`factors_four`).
- **Not formalised**: the Morse–Hedlund theorem, that a word that is not eventually periodic has at least n + 1 factors of each length n, is cited by the exploration but not proved here. Without it, the statement that the Fibonacci word is as simple as an aperiodic word can be rests on the literature.

`lib/golden.ny` compares numbers a + b φ with a and b natural numbers without real numbers: x ≤ y when φᵏ x ≤ φᵏ y coordinatewise for some k. Comparing n with m φ is Euclid's algorithm on n and m, and it never finds equality, which is the irrationality of φ.

## Coverage of the exploration

| Section | Status |
| --- | --- |
| §2 fivefold symmetry ruled out for 2D lattices | covered in integer-matrix form: the finite orders of 2 × 2 integer matrices are exactly 1, 2, 3, 4 and 6, so none is five; the matrices of these orders, with traces 2 cos θ; the trace does not depend on the basis; φ − 1 is not an integer; order five occurs in rank four. Not formalised: the passage from rotations of the real plane to integer matrices with trace 2 cos θ, which needs the real numbers |
| §3 substitution, counts and the matrix | covered: the finite words, the matrix and its eigenvector (φ, 1), the infinite word as the unique fixed point beginning with L, and the ratio of counts tending to φ with an explicit bound |
| §4 aperiodicity | not eventually periodic, for the letters and for the stream, by the drift of the internal coordinate, which is the frequency argument in projected form; constructively, an explicit position where any proposed period fails. Recurrence with bounded gaps ("local repetition survives") not yet |
| §5 projection from ℤ² and ℤ[φ] | the window, the strip and the walk for the one-sided word, in the quadrant l, s ≥ 0, and substitution as the action of (l, s) ↦ (s + l, l); the two-sided model set, with integer coordinates, not yet |
| §6 n + 1 patterns of length n | p(n) = n + 1 for the infinite word, as an explicit list without repetition that contains every factor; SS is not a factor; balance; one right special factor of each length. The Morse–Hedlund lower bound for aperiodic words in general is not formalised |
| §7 Penrose tilings | not yet |
| §8 diffraction | not yet |
| §9 phasons | the LS ↔ SL flip in word form, above; window shifts not yet |

Avoiding SS does not imply aperiodicity: LSLSLS… avoids it too.

## Verification

The sources use no axioms or holes, and take `Nat`, `Bool`, `List`, `Stream`, the integers, the Fibonacci numbers `fib` and the comparisons with φ from the shared `lib/`. CI checks them, together with `lib/`, with the pinned Narya 900e3a0; to run the same check locally, use `bash scripts/check-narya.sh`. Narya checks neither termination, nor productivity, nor strict positivity, so a passing check shows that the sources type-check. Every recursive call here is on a structurally smaller word or number, and every corecursive call in `infinite_word.ny` (in `sigma`, `walk_stream` and `sigma_walk`) is the whole value of a field of a comatch. See `lib/README.md` for details. Narya's ambient theory is experimental.

## Reading

- Michael Baake and Uwe Grimm, *Aperiodic Order, Volume 1: A Mathematical Invitation* (2013), [DOI](https://doi.org/10.1017/CBO9781139025256).
- Michael Baake, *A Guide to Mathematical Quasicrystals*, [arXiv:math-ph/9901014](https://arxiv.org/abs/math-ph/9901014).

This exploration is foundational research conducted through concrete mathematics: aperiodic order connects combinatorics on words, symbolic dynamics, number theory and the physics of quasicrystals, and formalising it in Narya tests what homotopy type theory can express.
