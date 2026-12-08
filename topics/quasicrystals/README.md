# Quasicrystals and aperiodic order

This exploration studies why crystals cannot have fivefold symmetry, and the Fibonacci tiling, the simplest model of the aperiodic order that quasicrystals have instead: its substitution, its cut-and-project description from ℤ² and ℤ[φ], its aperiodicity, recurrence and complexity, and its phasons. It ends with the arithmetic of the Penrose rhombs. Long and short tiles are symbols in a word. Their lengths, the golden ratio φ and 1, enter only where the geometry does, in `cut_and_project.ny`, through the comparisons of `lib/golden.ny`.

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

## Results in `model_set.ny`: the two-sided model set

- **Λ in integer coordinates**: x = s + l φ, with integers l and s, lies in Λ = {x ∈ ℤ[φ] : x* ∈ [−1, φ − 1)} when l φ ≤ s + l + 1 and s + l + 1 < (l + 1) φ. Moving the negative parts across makes these comparisons of numbers a + b φ with natural a and b (`ModelSet`). For natural l and s this is the strip.
- **Three kinds of points**: the strip in the quadrant, which is the walk; the point (0, −1), at x = −1; and the reflections (−1 − l, −1 − s) of the points of the strip, which send x to −φ² − x (`model_set_cases`, `left_in`, `left_out`). With l ≥ 0 > s only (0, −1) is kept, and with l < 0 ≤ s nothing (`middle_only`, `no_upper_left`). The end points of the window matter only at x = −1, which is kept, and at x = −φ, which is not.
- **The two-sided walk**: the points of Λ are exactly those of a walk indexed by ℤ (`two_sided_point`, `model_set_point`, `model_set_onto`). Its steps are the tiles L = (1, 0) and S = (0, 1) of the two-sided word: the Fibonacci word read backwards, then L S, then the word (`two_sided_word`, `two_sided_step`). That word is not periodic (`two_sided_aperiodic`).
- **Not formalised**: the order on ℤ[φ]. Each step adds φ or 1 to x, so the walk lists Λ in increasing order with neighbours φ or 1 apart; this is argued, not proved. Nor are the two embeddings of ℚ(√5) in ℝ, which need the real numbers.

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

## Results in `recurrence.ny`: local repetition survives

- **Uniform recurrence**: for every factor u there is a G such that after every position k₀ an occurrence of u begins at some m with k₀ ≤ m ≤ k₀ + G (`uniform_recurrence`). Here G = fib (n + 3) + p, where p is the position of one occurrence of u and n = |u| + p.
- **The argument**: the map ψ (l, s) = (s + l, l) sends the strip to itself, and the word read from a point to its substitute (`inflate_legal`). Applied n + 1 times to the k-th point of the walk, it gives a point of the walk from which the walk reads the substitute of one letter, generation n + 1 or generation n, so generation n, which contains u at position p (`legal_block`, `same_reading`). The sum of the coordinates of ψʲ (l, s) is fib (j + 2) l + fib (j + 1) s (`psum_psi_pow`), so consecutive such points are between 1 and fib (n + 3) apart along the walk (`block_step`), and every position is followed within fib (n + 3) by one of them (`reach`).

## Results in `complexity.ny`: n + 1 factors of length n

- **Factors**: a factor is a word that the walk reads from a point of the strip (`IsFactor`). These are exactly the words that occur in the infinite word (`factor_position`, `position_factor`).
- **Balance**: two factors of the same length differ by at most one in their numbers of long tiles (`factor_balance`). The walk reads a factor with a long and b short tiles between two points of the strip, so a − b φ lies strictly between −1 − φ and 1 + φ, and a difference of two in the long tiles would force a difference of at least 2 + 2 φ. In particular SS is not a factor of the infinite word, since LL is (`no_ss`).
- **One right special factor of each length**: u is right special when uL and uS are both factors. Two right special factors of the same length are equal, by balance (`rs_unique`). There is one of every length (`right_special`): W(n) W(n + 1) and W(n + 1) W(n) are factors that differ only in their last two letters, so their common stem is right special, and so are its suffixes.
- **p(n) = n + 1**: for every n there is a list of n + 1 factors of length n, without repetition, that contains every factor of length n (`complexity`). The list for n + 1 comes from the list for n: each factor of length n other than the right special one has exactly one extension, and the right special one has two. For n = 2 the list is LL, LS, SL (`factors_two`), and for n = 4 it is LSLL, SLLS, LLSL, LSLS, SLSL (`factors_four`).

## Results in `morse_hedlund.ny`: no aperiodic word is simpler

- **The Morse–Hedlund theorem**: if a word w : ℕ → A, over an alphabet with decidable equality, is not eventually periodic, then every list that contains all its windows of length n has at least n + 1 entries (`morse_hedlund`). The list may repeat entries and contain words that are not factors, so the statement p(n) ≥ n + 1 needs no count of the factors, which for a general word cannot be computed.
- **The proof**: the classical one, carried out under double negation, which suffices because the conclusion is a decidable inequality. If the list had at most n entries, two of the windows at positions 0, …, n would be equal, by the pigeonhole principle (`nodup_length`). If moreover some length m ≤ n had no right special factor, every window of length m would determine the letter after it, and the two equal windows would make the word eventually periodic (`det_periodic`). So there is a right special factor of each length m ≤ n. Extending each factor once and the right special one twice turns m + 1 distinct factors of length m into m + 2 of length m + 1 (`extend`), which gives n + 1 distinct windows of length n in a list of at most n entries.
- **The Fibonacci word attains the bound**: the n + 1 distinct factors of `complexity` contain every window of length n of the Fibonacci word, and no shorter list does (`sturmian`).
- **Two-sided words**: the version the exploration cites. If a word w : ℤ → A is not periodic, every list that contains all its windows of length n has at least n + 1 entries (`morse_hedlund_two_sided`). The halves of w may still be eventually periodic, as in … a a b a a …, so the one-sided theorem does not apply to them; instead its proof runs on the one-sided views of w from each −K. Without a right special factor of length m, each view repeats a window by position n, found by search (`get_rep`), so each view is periodic from n on with period n!, and so is w (`det_periodic2`). Otherwise the right special factors of the lengths below n lie in one common view (`specials_nn`), where the one-sided extension applies.
- **The two-sided Fibonacci word** of `model_set.ny` is not periodic, so it has at least n + 1 factors of each length n (`two_sided_fib_bound`).
- **Not formalised**: that the two-sided Fibonacci word has exactly n + 1 factors of each length n, those of the one-sided word.

## Results in `penrose.ny`: Penrose rhombs

- **The inflation matrix**: under the standard inflation a thick rhomb becomes two thick and one thin, and a thin rhomb one of each (exactly so for the half rhombs, the Robinson triangles). The counts (thick, thin) change by the matrix with rows (2, 1) and (1, 1) (`penrose_matrix`), the square of the Fibonacci matrix: the step is the Fibonacci step taken twice (`penrose_step`). From one thick rhomb, after k inflations, there are fib (2k + 1) thick and fib (2k) thin rhombs (`penrose_counts_fib`).
- **The ratio tends to φ**: with the explicit bound of `ratio.ny`, |t / n − φ| < 1 / M after k + 1 inflations once 2 M ≤ 2 k + 1 (`penrose_ratio`).
- **The eigenvalue φ²**: in units of the thin rhomb, with the thick rhomb of area φ, inflation multiplies the total area n + t φ by φ² (`area_after_inflation`), and φ² is a root of λ² − 3 λ + 1, the characteristic polynomial of the matrix (`phi_squared_root`). That φ² is the dominant eigenvalue, the other root being 1 / φ², is not formalised.
- **The areas are in the golden ratio**: with unit edges along the powers of ζ = e^{2πi/5}, the thick rhomb is spanned by 1 and ζ and the thin one by 1 and ζ², so their areas are (ζ − ζ⁴) / 2i and (ζ² − ζ³) / 2i. In ℤ[ζ], the lattice of `crystallographic.ny`, g = −(ζ² + ζ³) satisfies g² = g + 1 (`golden_square`) and ζ − ζ⁴ = g (ζ² − ζ³) (`area_ratio`). The trace of the rotation by 2π / 5 is ζ + ζ⁴ = g − 1 (`trace_golden`), a root of t² + t − 1 (`trace_root`). These are identities in ℤ[ζ]: the embedding ζ ↦ e^{2πi/5}, under which g is 2 cos(π / 5) = φ, needs the complex numbers and is not formalised.
- **Not formalised**: the tilings themselves; that the two rhombs alone tile the plane periodically; the matching rules, and that they force aperiodicity; de Bruijn's projection from five dimensions, and the formulations with the root lattice A₄.

## Results in `phasons.ny`: shifting the window

- **The shifted window**: a point (l, s) is kept when its internal coordinate l − s φ lies in (−1, φ), which is the strip. Shifting the window down by c = a − b φ, with natural numbers a and b and 0 ≤ c < 1 (`Shift`), keeps (l, s) when (a + l, b + s) lies in the strip. These points are those of the walk from step a + b on, translated back by (a, b) (`shifted_window`), so the shifted window reads the Fibonacci word from position a + b.
- **Points leave and enter**: on each antidiagonal the shifted window keeps either the point P_k of the walk or its neighbour P_k + (−1, 1), whose internal coordinate is lower by φ² (`stays_or_moves`). A vertex moves only if it lies high in the window, (s + 1) φ < l + 1 (`moves_high`); then the walk leaves it by a short step and the next vertex stays (`moves_isolated`).
- **LS ↔ SL**: where the vertex of step k + 1 moves, the vertices of steps k and k + 2 stay, the walk reads LS and the shifted walk SL (`phason_flip`). Everywhere else the two read the same letter (`phason_agree`), so at every position the letters agree or belong to one such flip (`phason`). For c = 2 − φ the first 18 letters differ at positions 3, 4, 11, 12, 16 and 17 (`example_flips`).
- **Not formalised**: shifts by other real numbers (the shifts above are dense in [0, 1), which is not formalised either); shifts by b φ − a, which need the points of the strip outside the quadrant; and shifts by 1 or more, under which neighbouring vertices can move together.

`lib/golden.ny` compares numbers a + b φ with a and b natural numbers without real numbers: x ≤ y when φᵏ x ≤ φᵏ y coordinatewise for some k. Comparing n with m φ is Euclid's algorithm on n and m, and it never finds equality, which is the irrationality of φ.

## Coverage of the exploration

| Section | Status |
| --- | --- |
| §2 fivefold symmetry ruled out for 2D lattices | covered in integer-matrix form: the finite orders of 2 × 2 integer matrices are exactly 1, 2, 3, 4 and 6, so none is five; the matrices of these orders, with traces 2 cos θ; the trace does not depend on the basis; φ − 1 is not an integer; order five occurs in rank four. Not formalised: the passage from rotations of the real plane to integer matrices with trace 2 cos θ, which needs the real numbers |
| §3 substitution, counts and the matrix | covered: the finite words, the matrix and its eigenvector (φ, 1), the infinite word as the unique fixed point beginning with L, and the ratio of counts tending to φ with an explicit bound |
| §4 aperiodicity | covered: not eventually periodic, for the letters and for the stream, by the drift of the internal coordinate, which is the frequency argument in projected form; constructively, an explicit position where any proposed period fails; and "local repetition survives": every factor recurs with gaps bounded in terms of the factor |
| §5 projection from ℤ² and ℤ[φ] | covered in integer coordinates: the window, the strip and the walk in the quadrant, and substitution as the action of (l, s) ↦ (s + l, l); the two-sided model set Λ = {x ∈ ℤ[φ] : x* ∈ [−1, φ − 1)}, traced by a two-sided walk whose steps are the tiles of a two-sided word that is not periodic. Not formalised: the order on ℤ[φ], so that "neighbours are φ or 1 apart" is argued from the steps rather than proved, and the two embeddings of ℚ(√5) in ℝ |
| §6 n + 1 patterns of length n | covered: p(n) = n + 1 for the infinite word, as an explicit list without repetition that contains every factor; SS is not a factor; balance; one right special factor of each length; the Morse–Hedlund theorem for two-sided words without a period, as the exploration cites it, and for one-sided words without an eventual period, so that the Fibonacci word attains the bound. Not formalised: that the two-sided Fibonacci word, which has at least n + 1 factors of each length n, has exactly n + 1 |
| §7 Penrose tilings | partial: the inflation matrix as the square of the Fibonacci matrix, the counts from one thick rhomb as Fibonacci numbers, their ratio tending to φ, the area multiplied by φ² with φ² a root of λ² − 3 λ + 1, and the areas and the trace as identities in ℤ[ζ]. Not formalised: the tilings, the matching rules and the aperiodicity they force, de Bruijn's projection and A₄, the embedding of ℤ[ζ] in ℂ, and the dominance of φ² |
| §8 diffraction | not yet |
| §9 phasons | window shifts by c = a − b φ with 0 ≤ c < 1: on each antidiagonal a point leaves the window and its neighbour enters, or nothing changes; the moving vertices are isolated, and each turns LS into SL with the neighbouring vertices fixed. Also the LS ↔ SL flip in word form. Not formalised: shifts by other real numbers, shifts by b φ − a, and shifts by 1 or more |

Avoiding SS does not imply aperiodicity: LSLSLS… avoids it too.

## Verification

The sources use no axioms or holes, and take `Nat`, `Bool`, `List`, `Stream`, the integers, the Fibonacci numbers `fib` and the comparisons with φ from the shared `lib/`. CI checks them, together with `lib/`, with the pinned Narya 900e3a0; to run the same check locally, use `bash scripts/check-narya.sh`. Narya checks neither termination, nor productivity, nor strict positivity, so a passing check shows that the sources type-check. Every recursive call here is on a structurally smaller list or number, and every corecursive call in `infinite_word.ny` (in `sigma`, `walk_stream` and `sigma_walk`) is the whole value of a field of a comatch. See `lib/README.md` for details. Narya's ambient theory is experimental.

## Reading

- Michael Baake and Uwe Grimm, *Aperiodic Order, Volume 1: A Mathematical Invitation* (2013), [DOI](https://doi.org/10.1017/CBO9781139025256).
- Michael Baake, *A Guide to Mathematical Quasicrystals*, [arXiv:math-ph/9901014](https://arxiv.org/abs/math-ph/9901014).

This exploration is foundational research conducted through concrete mathematics: aperiodic order connects combinatorics on words, symbolic dynamics, number theory and the physics of quasicrystals, and formalising it in Narya tests what homotopy type theory can express.
