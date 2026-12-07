# Library

Narya definitions shared by the topics in this repository. CI checks every file here with the pinned Narya 900e3a0 in its default mode, higher observational type theory (HOTT).

| File | Contents |
| --- | --- |
| `prelude.ny` | `Empty`, `Unit`, `Bool`, the dependent pair `Pair`, `Prod`, `Sum`, `Option`, `List` |
| `id.ny` | transport `tr`, inverse `inv`, composition `cat`, function extensionality `funext` and its converse `happly`, `Contr`, `Fibre` |
| `nat.ny` | `Nat`, addition and its laws, encode–decode for `Id Nat`, the order `Le`, `length` |
| `arith.ny` | rearranging sums, truncated subtraction `nat_sub` and its laws under `Le`, multiplication `nat_mul` and distributivity, `le_add_right`, `le_from_id_upper` |
| `fin.ny` | `Fin n` by recursion on `n`, disjointness and injectivity for `Option`, decidable equality `fin_dec` and `dec_elim`, vectors `Fin n → A` with `update` and `point`, pointwise addition `vadd` and its laws, finite sums `fin_sum` and their laws |
| `univalence.ny` | one-to-one correspondences `OneToOne`, their lift to identity types `one_to_one_id`, the bisimulation `bisim_from_one_to_one`, and identifications of types `ua_from_one_to_one` and `ua` through the built-in `glue`, along which transport computes |

## Equality

Statements use Narya's identity type `Id`. In the default mode it is observational: an identification of two pairs is a pair of identifications, an identification of two functions sends identified inputs to identified outputs, and an identification of two numbers is a datatype computed from their constructors. Function extensionality therefore holds by definition, and constructors act on identifications directly: if `p : Id Nat m n` then `suc. p : Id Nat (suc. m) (suc. n)`. Congruence for functions is the built-in `ap f p`, and transport along `p` in a family `P` is `refl P p .trr`. At this Narya revision transport computes on function types, records and glue types but not yet on datatypes, so no proof relies on transport in a datatype computing.

Univalence computes too. `univalence.ny` builds `Id Type A B` from a one-to-one correspondence with the built-in `glue`, and transport along it is the correspondence, by computation.

## Conventions

- Terms and file names are in snake_case and types in PascalCase, with UK spelling.
- Theorems are named `conclusion_from_hypothesis`, and refutations `no_…`.
- Layout is Narya's own formatter.
- Each file imports what it uses, relative to its own location: Narya's imports are not transitive.

## What a passing check means

Narya 900e3a0 checks types and the coverage of every match. It checks neither termination of recursive definitions, nor productivity of corecursive ones, nor strict positivity of datatypes; its documentation says so. Run with the flags that CI uses, it accepts both `def boom : Empty ≔ boom` and a datatype with a negative occurrence that yields an element of `Empty`. A passing check therefore shows that the sources type-check, not that they are proofs, and the remaining conditions are checked by reading:

- every recursive call, here and in the topics, is on a structurally smaller argument: a constructor argument of a natural number, list, word or configuration, also when the call sits inside a function passed as an induction hypothesis to a helper lemma;
- every datatype is strictly positive;
- the one corecursive definition, `bisim_from_one_to_one` in `univalence.ny`, into Narya's built-in codatatype `isBisim`, is guarded: its corecursive call is the whole value of the higher field `id`.

Narya also has `Type : Type`, so it is not a consistency proof of anything stated here.

## Sources

`univalence.ny` is adapted from Narya's univalence example, [`test/black/hott.t/univalence.ny`](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t/univalence.ny) at the pinned commit, which is distributed under the GNU General Public License, version 3. The other files were written for this repository.
