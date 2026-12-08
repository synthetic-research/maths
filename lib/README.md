# Library

Narya definitions shared by the topics in this repository. CI checks every file here with the pinned Narya 900e3a0 in its default mode, higher observational type theory (HOTT).

| File | Contents |
| --- | --- |
| `prelude.ny` | `Empty`, `Unit`, `Bool`, the dependent pair `Pair`, `Prod`, `Sum`, `Option`, `List` |
| `id.ny` | transport `tr`, inverse `inv`, composition `cat`, function extensionality `funext` and its converse `happly`, `Contr`, `Fibre` |
| `nat.ny` | `Nat`, addition and its laws, encode–decode for `Id Nat`, `nat_neq_suc`: no number is its own successor, the order `Le`, `length` |
| `hlevel.ny` | propositions `IsProp` and sets `IsSet`, the encode–decode criterion `is_set_from_codes`, filling squares in a set `is_set_square`, and identifications over an identification in a family of propositions `is_prop_over` |
| `arith.ny` | rearranging sums, truncated subtraction `nat_sub` and its laws under `Le`, multiplication `nat_mul`, distributivity on both sides, commutativity `nat_mul_comm` and associativity `nat_mul_assoc`, `le_add_right`, `le_from_id_upper`, decidability of `Le` (`le_dec`), monotonicity of addition and multiplication (`add_le_add`, `mul_le_mul_right`), cancellation (`le_from_add_le_add_right`), antisymmetry (`le_antisym`) and uniqueness of proofs of `Le`, also over identifications (`le_is_prop`, `le_is_prop_over`), the Fibonacci numbers `fib`, with `fib_pos` and `fib_gt` |
| `bool.ny` | negation `bnot`, conjunction `band` and exclusive or `bxor`, with the laws that parity arguments use, and `no_false_eq_true` |
| `poly.ny` | identities between polynomial expressions in natural numbers, proved by computation: an expression `Expr` is normalised to a polynomial in Horner form (`norm`, `norm_sound`), a computed comparison `peq` tests two normal forms, and `poly_eq` turns a comparison that evaluates to `true.` into an identification that holds in every environment. Only soundness is proved: that the comparison succeeds on every identity that holds is not formalised |
| `int.ny` | the integers `Int`, with constructors `pos. n` and `negsuc. n`, differences `sub_nat`, sums, negatives and products; identities between integer expressions by computation (`int_eq`, through `poly_eq` on positive and negative parts); decidable equality `int_eqb`; parity `ipar`, a ring homomorphism to the booleans; the absolute value `iabs` with `abs_mul`, so that a product is zero only if a factor is (`int_mul_eq_zero`); powers `ipow`, `fifth_root_one`, and `no_integer_root`: no integer t satisfies t² + t = 1 |
| `list.ny` | concatenation `append` and its laws, `length_append`, `list_head` and `list_tail`, prefixes `IsPrefix` and `list_take`, substitutions `substitute`, which preserve concatenation (`substitute_append`), appending at the end `snoc`, which is injective (`snoc_injective`) and gives every non-empty list (`snoc_view`), decidable equality `list_dec`, maps `list_map` and `map_map`, membership `Elem`, lists without repetition `NoDup`, and their transfer along maps (`elem_map_reflect`, `nodup_map_reflect`) |
| `stream.ny` | the codatatype `Stream`, its prefixes `take` and entries `nth`, `take_take`, and `stream_ext`: streams with the same finite prefixes are equal, by a corecursive bisimulation |
| `golden.ny` | numbers a + b φ with a, b natural (`NPhi`), multiplication by φ (`np_phi`), and their order without real numbers: `PhiLe` and `PhiLt` compare φᵏ x and φᵏ y coordinatewise for some k; transitivity, addition and cancellation, multiplication and division by φ, irreflexivity, Euclid's algorithm `phi_compare`, which decides n < m φ or m φ < n and never finds equality, scaling by natural numbers `np_scale`, which preserves the order, the Archimedean property `phi_archimedes`, and the bounds 1 < φ < 2. A certificate of a comparison is data: its exponent k is part of it, and raising k by one gives a different certificate (`phi_le_next`), so `PhiLe x y` and `PhiLt x y` are not propositions (`phi_le_not_prop`, `phi_lt_not_prop`). Rewriting a comparison keeps its exponent k, so that indices computed from comparisons evaluate |
| `fin.ny` | `Fin n` by recursion on `n`, disjointness and injectivity for `Option` with `option_get`, decidable equality `fin_dec` with `dec_elim`, search for an element with a decidable property `fin_search`, `bool_case`, vectors `Fin n → A` with `update` and `point`, pointwise addition `vadd` and its laws, finite sums `fin_sum` and their laws and bounds (`le_fin_sum`, `fin_sum_le`), the value `fin_val` of an element and the last element `fin_last`, and `fin_is_set`: every `Fin n` is a set |
| `group.ny` | the structure `AbelianGroup` on a set, with the laws as fields, so that transport along an identification of types moves a whole group |
| `zmod.ny` | ℤ/(m + 1) on `Fin (suc. m)`: the successor and its order, reduction `zmod_of_nat`, addition `zmod_add` and negation `zmod_neg`, the abelian group laws for every m by induction, packaged as `zmod_group`, and `zmod_of_nat_add` |
| `univalence.ny` | one-to-one correspondences `OneToOne`, their lift to identity types `one_to_one_id`, the bisimulation `bisim_from_one_to_one`, and identifications of types `ua_from_one_to_one` and `ua` through the built-in `glue`, along which transport computes |

## Equality

Statements use Narya's identity type `Id`. In the default mode it is observational: an identification of two pairs is a pair of identifications, an identification of two functions sends identified inputs to identified outputs, and an identification of two numbers is a datatype computed from their constructors. Function extensionality therefore holds by definition, and constructors act on identifications directly: if `p : Id Nat m n` then `suc. p : Id Nat (suc. m) (suc. n)`. Congruence for functions is the built-in `ap f p`, and transport along `p` in a family `P` is `refl P p .trr`. At this Narya revision transport computes on function types, records and glue types but not yet on datatypes, so no proof relies on transport in a datatype computing.

Identifications in a datatype can be matched on directly: their cases are the constructors acting on identifications. `fin_is_set` uses this to prove that finite types are sets: decoding after encoding is the identity by matching on the identification, where the HoTT book's encode–decode proofs use path induction.

Univalence computes too. `univalence.ny` builds `Id Type A B` from a one-to-one correspondence with the built-in `glue`, and transport along it is the correspondence, by computation.

## Conventions

- Terms and file names are in snake_case and types in PascalCase, with UK spelling.
- Theorems are named `conclusion_from_hypothesis`, and refutations `no_…`.
- Layout is Narya's own formatter.
- Each file imports what it uses, relative to its own location: Narya's imports are not transitive.

## What a passing check means

Narya 900e3a0 checks types and the coverage of every match. It checks neither termination of recursive definitions, nor productivity of corecursive ones, nor strict positivity of datatypes; its documentation says so. Run with the flags that CI uses, it accepts both `def boom : Empty ≔ boom` and a datatype with a negative occurrence that yields an element of `Empty`. A passing check therefore shows that the sources type-check, not that they are proofs. The other three conditions were checked outside Narya, here and in the topics, and CI does not enforce them.

`python3 scripts/recursion-audit.py` lists the recursive definitions and the datatypes with what makes each acceptable; with `--list` it names every definition. It reads the sources with its own parser and trusts that parse, so it is a reading aid, not a checker. The groups named below were also read by hand.

- **Recursion.** A recursive definition is accepted when every cycle of calls makes some parameter smaller, the size-change principle. A value is smaller than a parameter when a match on the parameter binds it in a constructor pattern, such as `n` in `suc. n` or `p` in `cons. a p`, or a match on a smaller value does; `suc. k` also counts as smaller when the parameter matched `suc. (suc. k)`, as in `fib`.
  - Almost every recursive definition calls itself on a smaller value of one fixed parameter: a number, list, word, expression, polynomial, configuration or identification, sometimes inside a function passed to a helper lemma. `phi_compare_fuel` in `golden.ny` recurses on its fuel, not on the numbers that Euclid's algorithm compares, and its hypothesis `Le n f` rules out running out of fuel.
  - In `poly.ny`, the operations `peval`, `padd`, `pmul`, `pzero_test` and `peq`, and the proofs that follow them (`peval_padd`, `peval_pmul`, `pzero_sound`, `peq_sound`), each call a list version. The operation on `Poly (suc. n)` calls its list version at index n, which calls itself on the tail of its list and the operation at index n on an entry; `pmul_list` also calls `pscale`, which calls itself on the tail of its list and `pmul` at index n. So every cycle through an operation on polynomials lowers the index, and every other cycle shortens a list.
  - In `int.ny`, `tpos` and `tneg` call each other on the parts of an integer expression.
  - The groups of definitions that call each other in `topics/quasicrystals` are listed in its README; the sandpiles topic has none.
  - The script accepts every recursive definition but `residue_add` in `topics/sandpiles/triangle_cokernel.ny`. It calls itself on its first configuration and on the second with one grain fewer, `pile. 0 y` for `pile. zero. (suc. y)` and `pile. x y` for `pile. (suc. x) y`, which the script does not recognise as smaller.
- **Corecursion.** A corecursive definition is accepted when each of its calls is the whole value of a field of a comatch, or the whole body of a definition after its matches, and every cycle of calls passes through such a field, so that each observation takes finitely many steps. In `stream_ext` in `stream.ny`, the corecursive call is the whole value of the field `tail`. In `bisim_from_one_to_one` in `univalence.ny`, into Narya's built-in codatatype `isBisim`, it is the whole value of the higher field `id`, under that field's variables. Those of `topics/quasicrystals` are listed in its README; the sandpiles topic has none.
- **Positivity.** Wherever a datatype occurs in the arguments of its own constructors, it is the whole type of the argument, never to the left of an arrow or inside another type. So every datatype is strictly positive.

Narya also has `Type : Type`, so it is not a consistency proof of anything stated here.

## Sources

`univalence.ny` is adapted from Narya's univalence example, [`test/black/hott.t/univalence.ny`](https://github.com/gwaithimirdain/narya/blob/900e3a04910c3abcc1fd84d68b1f447d6572acdb/test/black/hott.t/univalence.ny) at the pinned commit, by Michael Shulman. Like Narya, it is distributed under the GNU General Public License, version 3 or later (`LICENSES/GPL-3.0-or-later.txt`), and so is `topics/sandpiles/triangle_trees.ny`, which builds on it. The other files were written for this repository and are licensed under Apache-2.0; see the root README.
