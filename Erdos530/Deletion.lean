import Erdos530.Defs

/-!
# Random deletion

A random subset `D` of `I`, keeping each point independently with probability `p`, is not much
larger than `p |I|` and meets every set of a small family in nearly the expected number of points.
The probability is written as a finite weighted sum over the subsets of `I`.
-/

namespace Erdos530
open Finset

/-- The probability that the random subset of `I` equals `D`. -/
private noncomputable def delW (I : Finset ℤ) (p : ℝ) (D : Finset ℤ) : ℝ :=
  (∏ _i ∈ D, p) * ∏ _i ∈ I \ D, (1 - p)

private lemma delW_nonneg {I D : Finset ℤ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ delW I p D :=
  mul_nonneg (prod_nonneg fun _ _ => hp0.le) (prod_nonneg fun _ _ => by linarith)

private lemma delW_sum (I : Finset ℤ) (p : ℝ) : ∑ D ∈ I.powerset, delW I p D = 1 := by
  unfold delW
  rw [← prod_add]
  simp

/-- The generating function of the size of `X ∩ D`. -/
private lemma delW_pow {I X : Finset ℤ} (hX : X ⊆ I) (p t : ℝ) :
    ∑ D ∈ I.powerset, delW I p D * t ^ (X ∩ D).card = (p * t + (1 - p)) ^ X.card := by
  have h1 : ∀ D ∈ I.powerset, delW I p D * t ^ (X ∩ D).card
      = (∏ i ∈ D, p * (if i ∈ X then t else 1)) * ∏ _i ∈ I \ D, (1 - p) := by
    intro D _
    have h2 : ∏ i ∈ D, (if i ∈ X then t else 1) = t ^ (X ∩ D).card := by
      rw [prod_ite_mem, prod_const, inter_comm]
    rw [prod_mul_distrib, h2, delW]
    ring
  rw [sum_congr rfl h1, ← prod_add]
  have h3 : ∀ i ∈ I, p * (if i ∈ X then t else 1) + (1 - p)
      = if i ∈ X then (p * t + (1 - p)) else 1 := by
    intro i _
    split_ifs
    · rfl
    · ring
  rw [prod_congr rfl h3, prod_ite_mem, prod_const, inter_eq_right.mpr hX]

/-- The expected size of the random subset. -/
private lemma delW_card (I : Finset ℤ) (p : ℝ) :
    ∑ D ∈ I.powerset, delW I p D * (D.card : ℝ) = p * I.card := by
  have h1 : ∀ D ∈ I.powerset, delW I p D * (D.card : ℝ)
      = ∑ i ∈ I, (delW I p D - delW I p D * 0 ^ (({i} : Finset ℤ) ∩ D).card) := by
    intro D hD
    have h2 : ∀ i ∈ I, delW I p D - delW I p D * 0 ^ (({i} : Finset ℤ) ∩ D).card
        = delW I p D * (if i ∈ D then 1 else 0) := by
      intro i _
      by_cases hi : i ∈ D
      · simp [hi]
      · simp [hi, singleton_inter_of_notMem hi]
    rw [sum_congr rfl h2, ← mul_sum, sum_ite_mem, inter_eq_right.mpr (mem_powerset.mp hD)]
    simp
  rw [sum_congr rfl h1, sum_comm]
  have h3 : ∀ i ∈ I, ∑ D ∈ I.powerset,
      (delW I p D - delW I p D * 0 ^ (({i} : Finset ℤ) ∩ D).card) = p := by
    intro i hi
    rw [sum_sub_distrib, delW_sum, delW_pow (singleton_subset_iff.mpr hi)]
    simp
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, mul_comm]

private lemma del_exp_neg_le {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.exp (-ρ) ≤ 1 - ρ + ρ ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hρ
  have h2 : Real.exp (-ρ) * Real.exp ρ = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-ρ)
  have h4 : 0 < 1 + ρ + ρ ^ 2 / 2 := by positivity
  have h5 : Real.exp (-ρ) * (1 + ρ + ρ ^ 2 / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h1 h3.le).trans h2.le
  have h6 : (1:ℝ) ≤ (1 - ρ + ρ ^ 2 / 2) * (1 + ρ + ρ ^ 2 / 2) := by
    have h7 : (1 - ρ + ρ ^ 2 / 2) * (1 + ρ + ρ ^ 2 / 2) = 1 + ρ ^ 4 / 4 := by ring
    rw [h7]
    have : 0 ≤ ρ ^ 4 := by positivity
    linarith
  exact le_of_mul_le_mul_right (h5.trans h6) h4

/-- One exponential moment. -/
private lemma del_moment {I X : Finset ℤ} {n : ℕ} {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : 0 < ρ) (hX : X ⊆ I) (hn : X.card ≤ n) :
    ∑ D ∈ I.powerset, delW I p D *
        Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ))
      ≤ Real.exp (-(ρ ^ 2 * n / 2)) := by
  have h1 : ∀ D ∈ I.powerset, delW I p D *
        Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ))
      = Real.exp (ρ * (p * X.card - ρ * n)) *
        (delW I p D * Real.exp (-ρ) ^ (X ∩ D).card) := by
    intro D _
    have h2 : Real.exp (-ρ) ^ (X ∩ D).card = Real.exp (-(ρ * ((X ∩ D).card : ℝ))) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h2, sub_eq_add_neg, Real.exp_add]
    ring
  rw [sum_congr rfl h1, ← mul_sum, delW_pow hX]
  have hexp := del_exp_neg_le hρ.le
  have hpos := Real.exp_pos (-ρ)
  have h3 : p * Real.exp (-ρ) + (1 - p) ≤ Real.exp (p * (-ρ + ρ ^ 2 / 2)) := by
    have h4 := Real.add_one_le_exp (p * (-ρ + ρ ^ 2 / 2))
    have h5 := mul_le_mul_of_nonneg_left hexp hp0.le
    linarith
  have h6 : 0 ≤ p * Real.exp (-ρ) + (1 - p) := by
    have := mul_pos hp0 hpos
    linarith
  have h7 := pow_le_pow_left₀ h6 h3 X.card
  rw [← Real.exp_nat_mul] at h7
  refine (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hn' : (X.card : ℝ) ≤ n := by exact_mod_cast hn
  have h8 : p * (X.card : ℝ) ≤ n := by
    have h9 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    have h10 := mul_le_mul_of_nonneg_right hp1.le h9
    linarith
  have h11 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ρ)
  have h12 : ρ * (p * X.card - ρ * n) + X.card * (p * (-ρ + ρ ^ 2 / 2))
      = ρ ^ 2 * (p * X.card) / 2 - ρ ^ 2 * n := by ring
  rw [h12]
  linarith

/-- A subset `D` of `I` of nearly the expected size, meeting each member of a small family `F` in
nearly the expected number of points. -/
theorem exists_deletion (I : Finset ℤ) (F : Finset (Finset ℤ)) (n : ℕ) {p ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ) (hI : I.Nonempty)
    (hF : ∀ X ∈ F, X ⊆ I ∧ X.card ≤ n)
    (hsmall : 7 * (F.card : ℝ) * Real.exp (-(ρ ^ 2 * n / 2)) < 1) :
    ∃ D ⊆ I, (D.card : ℝ) ≤ 7 / 6 * p * I.card ∧
      ∀ X ∈ F, p * X.card - ρ * n ≤ ((X ∩ D).card : ℝ) := by
  have hIc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hM : 0 < 7 / 6 * p * (I.card : ℝ) := by positivity
  -- the failure indicator is bounded by a sum whose mean is less than one
  let bad : Finset ℤ → ℝ := fun D => (D.card : ℝ) / (7 / 6 * p * I.card) +
    ∑ X ∈ F, Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ))
  have hmean : ∑ D ∈ I.powerset, delW I p D * bad D < ∑ D ∈ I.powerset, delW I p D := by
    have h1 : ∑ D ∈ I.powerset, delW I p D * bad D
        = (∑ D ∈ I.powerset, delW I p D * (D.card : ℝ)) / (7 / 6 * p * I.card) +
          ∑ X ∈ F, ∑ D ∈ I.powerset, delW I p D *
            Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ)) := by
      rw [sum_comm, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun D _ => ?_
      rw [← mul_sum, mul_div_assoc, ← mul_add]
    have h2 : ∑ X ∈ F, ∑ D ∈ I.powerset, delW I p D *
          Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ))
        ≤ F.card * Real.exp (-(ρ ^ 2 * n / 2)) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun X hX => del_moment hp0 hp1 hρ (hF X hX).1 (hF X hX).2
    have h3 : p * (I.card : ℝ) / (7 / 6 * p * I.card) = 6 / 7 := by
      field_simp
    rw [h1, delW_card, delW_sum, h3]
    linarith
  obtain ⟨D, hD, hlt⟩ := exists_lt_of_sum_lt hmean
  have hbad : bad D < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) (delW_nonneg (I := I) (D := D) hp0 hp1)
    linarith
  have hsum0 : ∀ X ∈ F, 0 ≤ Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ)) :=
    fun X _ => (Real.exp_pos _).le
  refine ⟨D, mem_powerset.mp hD, ?_, fun X hX => ?_⟩
  · have h1 : (D.card : ℝ) / (7 / 6 * p * I.card) < 1 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg hsum0)) hbad
    exact ((div_lt_one hM).mp h1).le
  · have h1 : Real.exp (ρ * (p * X.card - ρ * n) - ρ * ((X ∩ D).card : ℝ)) < 1 := by
      refine lt_of_le_of_lt (single_le_sum hsum0 hX) (lt_of_le_of_lt ?_ hbad)
      exact le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) hM.le)
    have h2 := Real.exp_lt_one_iff.mp h1
    have h3 : ρ * (p * X.card - ρ * n) < ρ * ((X ∩ D).card : ℝ) := by linarith
    exact (lt_of_mul_lt_mul_left h3 hρ.le).le

end Erdos530
