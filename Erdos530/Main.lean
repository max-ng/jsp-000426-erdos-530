import Erdos530.Lower
import Erdos530.BadSet

/-!
# Erdős Problem 530

`ell N` has order `√N` but is not asymptotic to `√N`.
-/

namespace Erdos530
open Finset Asymptotics

/-! ### The definition of `ell` gives the intended maximum -/

theorem guaranteed_zero (N : ℕ) : Guaranteed N 0 := fun _ _ =>
  ⟨∅, empty_subset _, fun a ha => by simp at ha, Nat.zero_le _⟩

theorem Guaranteed.le {N k : ℕ} (h : Guaranteed N k) : k ≤ N := by
  have hc : ((range N).map (Nat.castEmbedding (R := ℝ))).card = N := by simp
  obtain ⟨S, hS, -, hk⟩ := h _ hc
  exact hk.trans ((card_le_card hS).trans hc.le)

/-- `ell N` is the largest `k` such that every `N`-element set of reals has a Sidon subset with at
least `k` elements. -/
theorem ell_isGreatest (N : ℕ) : IsGreatest {k | Guaranteed N k} (ell N) :=
  have hb : BddAbove {k | Guaranteed N k} := ⟨N, fun _ hk => Guaranteed.le hk⟩
  ⟨Nat.sSup_mem ⟨0, guaranteed_zero N⟩ hb, fun _ hk => le_csSup hb hk⟩

/-! ### Upper bounds from integer sets -/

/-- A set of `N` integers whose Sidon subsets all have at most `K` elements bounds `ell N`. -/
theorem ell_le_of_int {N : ℕ} {K : ℝ} (A : Finset ℤ) (hA : A.card = N)
    (h : ∀ S ⊆ A, IsSidon (S : Set ℤ) → (S.card : ℝ) ≤ K) : (ell N : ℝ) ≤ K := by
  have hinj : Function.Injective (fun x : ℤ => (x : ℝ)) := Int.cast_injective
  have hc : (A.image fun x : ℤ => (x : ℝ)).card = N := by
    rw [card_image_of_injective _ hinj, hA]
  obtain ⟨S, hS, hs, hk⟩ := (ell_isGreatest N).1 _ hc
  obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp hS
  rw [card_image_of_injective _ hinj] at hk
  have hTs : IsSidon (T : Set ℤ) := by
    intro a ha b hb c hc d hd he
    have hmem : ∀ x ∈ (T : Set ℤ), (x : ℝ) ∈ ((T.image fun x : ℤ => (x : ℝ) : Finset ℝ) : Set ℝ) :=
      fun x hx => mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx))
    have := hs (hmem a ha) (hmem b hb) (hmem c hc) (hmem d hd) (by exact_mod_cast he)
    exact_mod_cast this
  exact (Nat.cast_le.mpr hk).trans (h T hT hTs)

/-- A Sidon subset of an interval of `N` integers has at most `2 √N` elements. -/
theorem sidon_interval_sq_le {N : ℕ} {S : Finset ℤ} (hS : S ⊆ Ico (0 : ℤ) N)
    (hs : IsSidon (S : Set ℤ)) : S.card ^ 2 ≤ 4 * N := by
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (S.offDiag : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    simp only [mem_coe, mem_offDiag] at hab hcd
    simp only at he
    rcases hs (mem_coe.mpr hab.1) (mem_coe.mpr hcd.2.1) (mem_coe.mpr hcd.1) (mem_coe.mpr hab.2.1)
      (by linarith) with h | h
    · rw [h.1, h.2]
    · exact absurd h.1 hab.2.2
  have hmaps : ∀ p ∈ S.offDiag, p.1 - p.2 ∈ Ioo (-(N : ℤ)) N := by
    rintro ⟨a, b⟩ hab
    simp only [mem_offDiag] at hab
    have ha := mem_Ico.mp (hS hab.1)
    have hb := mem_Ico.mp (hS hab.2.1)
    exact mem_Ioo.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [offDiag_card, Int.card_Ioo] at hcard
  have h1 : S.card * S.card ≤ 2 * N + S.card := by omega
  have h2 : S.card ≤ N := by simpa using card_le_card hS
  by_contra hcon
  have h3 : S.card < 2 := by nlinarith
  interval_cases hk : S.card <;> omega

/-- The upper bound `ell N ≤ 2 √N`. -/
theorem ell_le_two_mul_sqrt (N : ℕ) : (ell N : ℝ) ≤ 2 * √(N : ℝ) := by
  refine ell_le_of_int (Ico (0 : ℤ) N) (by simp) fun S hS hs => ?_
  have h1 : ((S.card : ℝ)) ^ 2 ≤ 4 * N := by exact_mod_cast sidon_interval_sq_le hS hs
  have h2 : (2 * √(N : ℝ)) ^ 2 = 4 * N := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; norm_num
  exact le_of_sq_le_sq (h1.trans h2.ge) (by positivity)

/-! ### The lower bound -/

/-- The lower bound `c √N ≤ ell N`. -/
theorem exists_mul_sqrt_le_ell : ∃ c > (0 : ℝ), ∀ N : ℕ, c * √(N : ℝ) ≤ ell N := by
  obtain ⟨c, hc, h⟩ := exists_large_sidon
  refine ⟨c, hc, fun N => ?_⟩
  have hg : Guaranteed N ⌈c * √(N : ℝ)⌉₊ := by
    intro A hA
    obtain ⟨S, hS, hs, hle⟩ := h A
    exact ⟨S, hS, hs, Nat.ceil_le.mpr (by rwa [hA] at hle)⟩
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((ell_isGreatest N).2 hg))

/-! ### The final theorems -/

/-- `ell N` has order of magnitude `√N`. -/
theorem ell_isTheta_sqrt :
    (fun N : ℕ => (ell N : ℝ)) =Θ[Filter.atTop] fun N : ℕ => √(N : ℝ) := by
  obtain ⟨c, hc, h⟩ := exists_mul_sqrt_le_ell
  constructor
  · refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun N => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ell_le_two_mul_sqrt N
  · refine IsBigO.of_bound c⁻¹ (Filter.Eventually.of_forall fun N => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h N

/-- For infinitely many `N`, `ell N` is smaller than `√N` by a fixed factor. -/
theorem erdos_530_frequently_le :
    ∃ δ > (0 : ℝ), ∃ᶠ N : ℕ in Filter.atTop, (ell N : ℝ) ≤ (1 - δ) * √(N : ℝ) := by
  obtain ⟨δ, hδ, -, h⟩ := exists_bad_set
  refine ⟨δ, hδ, Filter.frequently_atTop.mpr fun N₀ => ?_⟩
  obtain ⟨A, hA, hb⟩ := h N₀
  exact ⟨A.card, hA, ell_le_of_int A rfl hb⟩

/-- `ell N` is not asymptotic to `√N`. -/
theorem ell_not_isEquivalent_sqrt :
    ¬ ((fun N : ℕ => (ell N : ℝ)) ~[Filter.atTop] fun N : ℕ => √(N : ℝ)) := by
  intro he
  obtain ⟨δ, hδ, hf⟩ := erdos_530_frequently_le
  have h1 := he.isLittleO.def (half_pos hδ)
  obtain ⟨N, hN, h2, h3⟩ := (hf.and_eventually (h1.and (Filter.eventually_ge_atTop 1))).exists
  have hpos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h3)
  simp only [Pi.sub_apply] at h2
  rw [Real.norm_of_nonneg hpos.le, Real.norm_eq_abs] at h2
  have h4 := (abs_le.mp h2).1
  have h5 := mul_pos hδ hpos
  linarith

/-- **Erdős Problem 530.** The largest Sidon subset guaranteed in every set of `N` reals has order
of magnitude `√N`, but it is not asymptotic to `√N`. -/
theorem erdos_530 :
    ((fun N : ℕ => (ell N : ℝ)) =Θ[Filter.atTop] fun N : ℕ => √(N : ℝ)) ∧
    ¬ ((fun N : ℕ => (ell N : ℝ)) ~[Filter.atTop] fun N : ℕ => √(N : ℝ)) :=
  ⟨ell_isTheta_sqrt, ell_not_isEquivalent_sqrt⟩

end Erdos530
