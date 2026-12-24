import Erdos530.Main

/-!
# Erdős problem 530: correspondence with the `formal-conjectures` statement

The definitions `IsSidon`, `HasSidonSubsetOfCard`, `UniformSidonSubsetSize` and `ell` below are
copied from `google-deepmind/formal-conjectures` (Apache License 2.0):
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` and
`FormalConjectures/ErdosProblems/530.lean`, as of commit
`88ee53e668beb0dfa063e39193ea00347f5ea9b5`. They are placed in the namespace
`Erdos530.FormalConjectures` so that they do not clash with the definitions of this project.

The theorems `parts_i` and `parts_ii_false` state `erdos_530.parts.i` and the negation of
`erdos_530.parts.ii` in exactly that wording, and derive them from `Erdos530.erdos_530`.
-/

open Filter Asymptotics

namespace Erdos530.FormalConjectures

/-- `formal-conjectures`: a Sidon set. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- `formal-conjectures`: `A` contains a Sidon subset of cardinality exactly `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- `formal-conjectures`: every `N`-element finite set of reals contains a Sidon subset of
cardinality `k`. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- `formal-conjectures`: the largest `k` such that every `N`-element finite set of reals contains
a Sidon subset of cardinality `k`. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

/-- The two notions of "every `N`-element set has a Sidon subset of size `k`" agree. -/
theorem uniformSidonSubsetSize_iff (N k : ℕ) :
    UniformSidonSubsetSize N k ↔ Erdos530.Guaranteed N k := by
  constructor
  · intro h A hA
    obtain ⟨S, hS, hs, hk⟩ := h A hA
    exact ⟨S, hS, fun a ha b hb c hc d hd e => hs a ha c hc b hb d hd e, hk.ge⟩
  · intro h A hA
    obtain ⟨S, hS, hs, hk⟩ := h A hA
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hk
    refine ⟨T, hT.trans hS, ?_, hTc⟩
    intro a ha c hc b hb d hd e
    exact hs (hT ha) (hT hb) (hT hc) (hT hd) e

/-- The two definitions of `ℓ(N)` agree. -/
theorem ell_eq (N : ℕ) : ell N = Erdos530.ell N := by
  classical
  unfold ell
  have hg := Erdos530.ell_isGreatest N
  apply le_antisymm
  · apply hg.2
    show Erdos530.Guaranteed N _
    rw [← uniformSidonSubsetSize_iff]
    exact Nat.findGreatest_spec (P := UniformSidonSubsetSize N) (Nat.zero_le N)
      ((uniformSidonSubsetSize_iff N 0).2 (Erdos530.guaranteed_zero N))
  · exact Nat.le_findGreatest (Erdos530.Guaranteed.le hg.1)
      ((uniformSidonSubsetSize_iff N _).2 hg.1)

/-- `erdos_530.parts.i` in the `formal-conjectures` wording. -/
theorem parts_i :
    (fun N : ℕ => (ell N : ℝ)) =Θ[atTop] (fun N : ℕ => (N : ℝ).sqrt) := by
  have he : (fun N : ℕ => (ell N : ℝ)) = fun N : ℕ => (Erdos530.ell N : ℝ) := by
    funext N; rw [ell_eq]
  rw [he]; exact Erdos530.erdos_530.1

/-- The negation of `erdos_530.parts.ii` in the `formal-conjectures` wording. -/
theorem parts_ii_false :
    ¬ ((fun N : ℕ => (ell N : ℝ)) ~[atTop] (fun N : ℕ => (N : ℝ).sqrt)) := by
  have he : (fun N : ℕ => (ell N : ℝ)) = fun N : ℕ => (Erdos530.ell N : ℝ) := by
    funext N; rw [ell_eq]
  rw [he]; exact Erdos530.erdos_530.2

end Erdos530.FormalConjectures
