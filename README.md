# Erdős problem 530

A Lean 4 formalization of [Erdős problem 530](https://www.erdosproblems.com/530) on Sidon subsets of finite sets of real numbers.

Write ℓ(N) for the largest integer k such that every N-element set of reals contains a Sidon subset of size at least k. In a Sidon subset, equal pair sums come from the same unordered pair, allowing repeated summands.

[**Erdos530.erdos_530**](Erdos530/Main.lean#L132) proves both conclusions.

- ℓ(N) has order √N.
- ℓ(N) / √N does not tend to 1. For some fixed δ > 0, infinitely many N satisfy ℓ(N) ≤ (1 − δ)√N.

## Correspondence with formal-conjectures

[FormalConjectures.lean](Erdos530/FormalConjectures.lean) copies the definitions of the [formal-conjectures statement of problem 530](https://github.com/google-deepmind/formal-conjectures/blob/88ee53e668beb0dfa063e39193ea00347f5ea9b5/FormalConjectures/ErdosProblems/530.lean) and derives `erdos_530.parts.i` and the negation of `erdos_530.parts.ii` in that wording from `Erdos530.erdos_530`.

## Sources

- Order of growth: J. Komlós, M. Sulyok and E. Szemerédi, [Linear problems in combinatorial number theory](https://doi.org/10.1007/BF01895954), 1975.
- Negative answer to ℓ(N) ∼ √N: gus, [mathematical argument and result](https://erdosproblems.ai/wiki/problems/additive_bases/E0530/claims/2026_11_27_gus), 27 November 2026.
- Lean formalization of both conclusions: [max-ng](https://github.com/max-ng). The project imports only Mathlib and its own modules.

## Verification

Use Lean 4.36.0 with the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json). From a fresh checkout with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the theorem, its definitions and the axiom dependencies of the main results and of the two formal-conjectures statements. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.
