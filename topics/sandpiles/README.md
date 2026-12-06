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

Mathematically, the three representatives are the recurrent class for the triangle; the operation is cyclic of order three. The source checks the concrete table and group laws, not yet the general Markov-chain characterisation of recurrence.

## Scope and verification

This is the first bounded formalisation, not the full sandpile theory. Still outside this PR: arbitrary finite graphs, the global termination and least-action theorem, independence of the toppling vector, the Laplacian cokernel, the burning bijection, matrix-tree theorem and graph Riemann–Roch. The local diamond does not on its own prove global confluence.

No user axioms or proof holes are intended. The source was written against Narya's pinned upstream syntax examples; compiler execution is pending. See the repository's Narya check workflow or use `bash scripts/check-narya.sh`. Narya's ambient theory is experimental.

## Reading

- Caroline J. Klivans, *The Mathematics of Chip-Firing* (2018), [open book](https://www.dam.brown.edu/people/cklivans/Chip-Firing.pdf).
- Bond and Levine, *Abelian Networks I: Foundations and Examples*, [arXiv:1309.3445](https://arxiv.org/abs/1309.3445).
- Baker and Norine, *Riemann–Roch and Abel–Jacobi Theory on a Finite Graph*, [arXiv:math/0608360](https://arxiv.org/abs/math/0608360).

The mathematical exposition and Narya source here are independent of any foundational research programme.
