# Erdős problem 530

A Lean 4 formalization of [Erdős problem 530](https://www.erdosproblems.com/530) on Sidon subsets of finite sets of real numbers.

Write ℓ(N) for the largest integer k such that every N-element set of reals contains a Sidon subset of size at least k. In a Sidon subset, equal pair sums come from the same unordered pair, allowing repeated summands.

[**Erdos530.erdos_530**](Erdos530/Main.lean#L132) proves both conclusions.

- ℓ(N) has order √N.
- ℓ(N) / √N does not tend to 1. For some fixed δ > 0, infinitely many N satisfy ℓ(N) ≤ (1 − δ)√N.

## Verification

Use Lean 4.36.0 with the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json). From a fresh checkout with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the theorem, its definitions and its axiom dependencies. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.
