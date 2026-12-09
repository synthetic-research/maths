# Juggling

This exploration studies juggling patterns in siteswap notation, which records a pattern as the heights of its throws. Whether a pattern can be juggled is a test on residues, and its number of balls is its average throw.

## Model

A siteswap of period n = m + 1 is a vector a : `Fin n → ℕ` of throw heights (`Siteswap m`), repeated over the beats: the throw at beat t is a(t mod n) (`throw`). The ball thrown at beat t is caught and thrown again at beat t + a(t mod n) (`land`), and a throw of 0 is an empty beat. The pattern is valid when no two throws land at the same beat, that is, when the landing map is injective (`Valid`). Writing the period as m + 1 keeps it positive, as in ℤ/(m + 1) of `lib/zmod.ny`, which supplies the residues.

Beats are natural numbers. The balls in the air at beat 0 were thrown before it: looking back d + 1 beats from a beat of residue r reaches the residue r − (d + 1) mod n (`back`), so the pattern has been running forever. Validity is stated for natural beats. The usual setting has integer beats, where injectivity of the landing map is the same residue test; that version is not stated here.

## Results in `siteswap.ny`

- **Validity is a proposition** (`valid_is_prop`): ℕ is a set, so injectivity of the landing map is a proposition.
- **The permutation test** (`landing_residue`, `zmod_land`, `valid_from_injective`, `injective_from_valid`, `valid_dec`): the throw at residue r lands at the residue of r + a(r), and the landing beat of t reduces to the landing residue of t mod n. The landing map is injective exactly when the landing residues are, so validity, a statement about all beats, has maps both ways to a test on n residues, which finite search decides. One direction cancels the throw. The other takes residues r and r′ with the same landing residue and, by Euclidean division, finds beats of residues r and r′ that land at the same beat.
- **A permutation, by counting** (`landing_residue_onto_from_valid`, `bijective_from_valid`, `valid_from_bijective`): for a valid siteswap the landing residues are onto as well as injective. This follows from the count of balls below rather than from the pigeonhole principle: exactly one ball lands at each beat whose throw is not 0, and a residue whose throw is 0 is its own landing residue. So validity has maps both ways to the landing residues being a bijection (`Bijective`), a permutation of the residues.
- **States** (`history`, `state`, `window`, `throw_le`, `history_le`, `state_beyond`, `state_succ`): the state at beat t counts, for each e, the balls in the air at t that land at beat t + e. The throw made d + 1 beats before t lands at t + e exactly when it is d + 1 + e. The state looks back as many beats as the sum of the throws, which no throw exceeds. So a throw made earlier has landed before t, and no ball lands that many beats after t or later. For every siteswap the state moves on by one beat by shifting and adding the new ball: the number of balls in the air at t + 1 that land at t + 1 + e is the number in the air at t that land there, plus one if a(t) = e + 1. For a siteswap that is not valid the state is a multiset: in the state of 432 at beat 0, three balls land at beat 1 (`state_432`).
- **No collisions** (`landing_residue_back`, `no_collision_from_valid`, `state_le_one_from_valid`, `no_landing_from_zero`, `state_zero_le_from_valid`): for a valid siteswap, two balls in the air never land at the same beat, so the state is a set of beats, and no ball lands at a beat whose throw is 0.
- **The number of balls** (`balls`, `balls_succ`, `balls_period`, `balls_le_succ_from_valid`, `balls_succ_from_valid`, `balls_from_valid`, `landing_from_valid`): for every siteswap, the size of the state one beat later plus the number of balls landing now is the size now plus 1 if the throw now is not 0. For a valid siteswap at most one ball lands, and none when the throw is 0, so the size never decreases. It has period n, so it is constant: this is the number of balls, b. Then a ball lands at t exactly when the throw at t is not 0.
- **The number of balls is the average throw** (`air_time`, `air_time_succ`, `air_time_period`, `air_time_succ_from_valid`, `sum_balls`, `average_from_valid`, `divides_sum_from_valid`): for every siteswap, the remaining air time of the balls in the air at t + 1, plus their number, is the remaining air time at t plus the throw at t. For a valid siteswap this says that the remaining air time loses b and gains the throw at each beat. It returns to its value after a period, so summing over a period telescopes. The sizes of the states at the n beats of a period add up to the sum of the throws, for every siteswap, and for a valid one n·b = Σ a. So the number of balls is the average throw, and n divides the sum of the throws, with quotient b.
- **Examples** (`valid_3`, `valid_51`, `valid_441`, `valid_531`, `balls_examples`, `landing_residue_531`, `states_531`, `average_531`, `sum_432`, `no_valid_432`, `state_432`, `balls_432`): 3, 51, 441 and 531 are valid with three balls; validity is decided by the test. The throws of 531 at residues 0, 1 and 2 land at residues 2, 1 and 0, and the balls in the air at its beats 0, 1 and 2 land at beats 0, 1, 2, then 1, 2, 5, then 2, 4, 5. 432 also has average 3, but the balls thrown at beats 0 and 1 both land at beat 4, so it is not valid. The numbers of balls in the air at its beats 0, 1 and 2 are 3, 4 and 2, and over a period they still add up to the sum of the throws, 9.

Statements use Narya's identity type `Id`; see `lib/README.md`. Every recursion is structural, on a natural number, here and in the new library lemmas. Those are in `lib/arith.ny` (`nat_mul_cancel_left`, `nat_delta`, `nat_sign`, `const_from_le_period`, …), `lib/fin.ny` (`Injective`, `fin_injective_dec`, `nat_sum`, `nat_sum_pos`, `nat_sum_telescope`, …) and `lib/zmod.ny` (`zmod_of_nat_period`, `zmod_pred`, `nat_div`, `nat_div_mod`, `nat_div_euclid`, …).

## What this shows about homotopy type theory

- **A proposition with a decision.** Validity quantifies over all beats. It is a proposition because ℕ is a set (`valid_is_prop`), and it has maps both ways to a decided test on finitely many residues, so the examples are proved by running the decision (`valid_dec`).
- **Where HoTT adds nothing.** Everything in `siteswap.ny` needs only dependent type theory with function extensionality: the permutation test, the states and the average theorem are statements about natural numbers, finite sums and residues.

## Scope and verification

`siteswap.ny` covers validity, the permutation test, states and the number of balls. Still outside: affine permutations, the count of patterns with at most b balls, balls as orbits of the landing map, and bounded patterns and Grassmann necklaces.

None of the files uses axioms or holes. CI checks every source under `lib/` and `topics/` with the pinned Narya 900e3a0 and rejects axiom and hole syntax. To run the same check locally, use `bash scripts/check-narya.sh`; set `NARYA` to reuse a downloaded binary. Narya checks neither termination nor strict positivity, so a passing check shows that the sources type-check; `lib/README.md` lists what was checked by reading instead. Narya's ambient theory is experimental.

## Reading

- Joe Buhler, David Eisenbud, Ron Graham and Colin Wright, *Juggling Drops and Descents*, The American Mathematical Monthly 101 (1994) 507–519, [preprint](https://www.cecm.sfu.ca/organics/papers/buhler/index.html).

This exploration is foundational research conducted through concrete mathematics, as the root README describes: it connects juggling with permutations and modular arithmetic, and uses them to test what homotopy type theory can express.
