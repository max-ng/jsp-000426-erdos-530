import Mathlib

/-!
# Erdős Problem 530: shared definitions

`ell N` is the largest `k` such that every set of `N` real numbers contains a Sidon subset with at
least `k` elements.
-/

namespace Erdos530

/-- A set is Sidon if `a + b = c + d` with all four terms in the set forces `{a, b} = {c, d}`.
Repeated summands are allowed. -/
def IsSidon {G : Type*} [Add G] (A : Set G) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A → ∀ ⦃d⦄, d ∈ A →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `k` is guaranteed at size `N` if every `N`-element set of reals has a Sidon subset with at
least `k` elements. -/
def Guaranteed (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → ∃ S ⊆ A, IsSidon (S : Set ℝ) ∧ k ≤ S.card

/-- The function `ℓ(N)` of Erdős Problem 530. -/
noncomputable def ell (N : ℕ) : ℕ := sSup {k | Guaranteed N k}

/-! ### Integer tools for the negative answer -/

/-- The integer interval `[0, n²)`. -/
def box (n : ℕ) : Finset ℤ := Finset.Ico (0 : ℤ) ((n : ℤ) ^ 2)

/-- The number of points of `X` in the window `[z, z + H)`. -/
def win (X : Finset ℤ) (H : ℕ) (z : ℤ) : ℕ := (X.filter fun x => z ≤ x ∧ x < z + H).card

/-- The number of points of `X` in `[a, b)`. -/
def cnt (X : Finset ℤ) (a b : ℤ) : ℕ := (X.filter fun x => a ≤ x ∧ x < b).card

/-- The set of nonzero differences of `S`. -/
def diffs (S : Finset ℤ) : Finset ℤ := S.offDiag.image fun p => p.1 - p.2

/-- The number of pairs `(u, s)` in `U × S` whose difference is already a difference of `S`. -/
def overlap (S U : Finset ℤ) : ℕ := ((U ×ˢ S).filter fun p => p.1 - p.2 ∈ diffs S).card

/-- `W` is a label of `S` at scale `m`: every outside point of the box with at least `m ^ 7`
conflicts with `S` already has a conflict inside `W`. -/
def IsLabel (m : ℕ) (S W : Finset ℤ) : Prop :=
  W ⊆ S ∧ W.card ≤ 2 * m ^ 7 ∧ ∀ x ∈ box (m ^ 8), x ∉ S →
    m ^ 7 ≤ (S.filter fun a => x - a ∈ diffs S).card →
      ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, b ≠ c ∧ x - a = b - c

end Erdos530
