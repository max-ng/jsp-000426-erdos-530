import Erdos530.Windows
import Erdos530.Overlap
import Erdos530.Labels
import Erdos530.Deletion

/-!
# Large integer sets without a large Sidon subset

`exists_bad_set`: for one fixed `δ > 0` there are arbitrarily large finite sets `A` of integers all
of whose Sidon subsets have at most `(1 - δ) √|A|` elements.

The mathematics is due to gus (Conjectures.io, 27 November 2026), in the written reconstruction
published by the Plasma wiki, sections "Deletion" and "No large Sidon subset survives". The window
counting goes back to Erdős and Turán (1941).
-/

namespace Erdos530
open Finset

/-! ### Energy of a pair of Sidon sets -/

/-- Differences are injective on ordered pairs of distinct points of a Sidon set. -/
theorem badSet_sub_injOn {S : Finset ℤ} (hs : IsSidon (S : Set ℤ)) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (S.offDiag : Set (ℤ × ℤ)) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  rw [mem_coe, mem_offDiag] at hab hcd
  obtain ⟨ha, hb, hne⟩ := hab
  obtain ⟨hc, hd, hne'⟩ := hcd
  have h' : a + d = c + b := by
    have : a - b = c - d := h
    linarith
  rcases hs ha hd hc hb h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2.symm
  · exact absurd h1 hne

theorem badSet_neg_mem_diffs {S : Finset ℤ} {d : ℤ} (h : d ∈ diffs S) : -d ∈ diffs S := by
  unfold diffs at *
  rw [mem_image] at *
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := h
  rw [mem_offDiag] at hp
  exact ⟨(b, a), mem_offDiag.2 ⟨hp.2.1, hp.1, hp.2.2.symm⟩, by simp⟩

theorem badSet_zero_notMem_diffs (S : Finset ℤ) : (0 : ℤ) ∉ diffs S := by
  unfold diffs
  rw [mem_image]
  rintro ⟨⟨a, b⟩, hp, h⟩
  rw [mem_offDiag] at hp
  exact hp.2.2 (sub_eq_zero.1 h)

/-- The tent weight. -/
noncomputable def badSetW (H : ℕ) (d : ℤ) : ℝ := max ((H : ℝ) - |(d : ℝ)|) 0

theorem badSetW_neg (H : ℕ) (d : ℤ) : badSetW H (-d) = badSetW H d := by
  simp [badSetW]

theorem badSetW_zero (H : ℕ) : badSetW H 0 = H := by
  simp [badSetW]

theorem badSetW_nonneg (H : ℕ) (d : ℤ) : 0 ≤ badSetW H d := le_max_right _ _

theorem badSetW_le (H : ℕ) (d : ℤ) : badSetW H d ≤ H := by
  refine max_le ?_ (Nat.cast_nonneg _)
  linarith [abs_nonneg (d : ℝ)]

theorem badSet_sum_sq_win {L H : ℕ} {T : Finset ℤ} (hT : T ⊆ Ico (0 : ℤ) L)
    (hs : IsSidon (T : Set ℤ)) :
    ∑ z ∈ Ico (-(H : ℤ)) L, (win T H z : ℝ) ^ 2
      = H * T.card + ∑ d ∈ diffs T, badSetW H d := by
  have h := sum_win_mul (H := H) hT hT
  have h1 : ∑ x ∈ T, ∑ y ∈ T, max ((H : ℝ) - |((x - y : ℤ) : ℝ)|) 0
      = ∑ p ∈ T ×ˢ T, badSetW H (p.1 - p.2) := by
    rw [sum_product]; rfl
  have h2 : ∑ p ∈ T ×ˢ T, badSetW H (p.1 - p.2)
      = ∑ p ∈ T.diag, badSetW H (p.1 - p.2) + ∑ p ∈ T.offDiag, badSetW H (p.1 - p.2) := by
    rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _)]
  have h3 : ∑ p ∈ T.diag, badSetW H (p.1 - p.2) = H * T.card := by
    have : ∀ p ∈ T.diag, badSetW H (p.1 - p.2) = (H : ℝ) := by
      intro p hp
      rw [(mem_diag.1 hp).2, sub_self, badSetW_zero]
    rw [sum_congr rfl this, sum_const, diag_card, nsmul_eq_mul, mul_comm]
  have h4 : ∑ d ∈ diffs T, badSetW H d = ∑ p ∈ T.offDiag, badSetW H (p.1 - p.2) := by
    unfold diffs
    rw [sum_image (badSet_sub_injOn hs)]
  rw [h4, ← h3, ← h2, ← h1, ← h]
  exact sum_congr rfl fun z _ => sq _

theorem badSet_cross {S R B T : Finset ℤ} (hs : IsSidon (S : Set ℤ)) (hR : R ⊆ S) (hB : B ⊆ S)
    (hRB : Disjoint R B) (hBT : B ⊆ T) (H : ℕ) :
    2 * ∑ x ∈ R, ∑ y ∈ B, badSetW H (x - y) + ∑ d ∈ diffs T, badSetW H d
      ≤ (H : ℝ) ^ 2 + 2 * H * overlap T R := by
  set P : Finset (ℤ × ℤ) := R ×ˢ B ∪ B ×ˢ R with hP
  have hne : ∀ r ∈ R, ∀ b ∈ B, r ≠ b := fun r hr b hb h =>
    disjoint_left.1 hRB hr (h ▸ hb)
  have hPS : P ⊆ S.offDiag := by
    intro p hp
    rw [hP, mem_union, mem_product, mem_product] at hp
    rw [mem_offDiag]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hR h1, hB h2, hne _ h1 _ h2⟩
    · exact ⟨hB h1, hR h2, (hne _ h2 _ h1).symm⟩
  have hdis : Disjoint (R ×ˢ B) (B ×ˢ R) := by
    rw [disjoint_left]
    intro p h1 h2
    rw [mem_product] at h1 h2
    exact hne _ h1.1 _ h2.1 rfl
  have hsumP : ∑ p ∈ P, badSetW H (p.1 - p.2) = 2 * ∑ x ∈ R, ∑ y ∈ B, badSetW H (x - y) := by
    rw [hP, sum_union hdis, sum_product, sum_product, two_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← badSetW_neg, neg_sub]
  set C : Finset ℤ := P.image fun p => p.1 - p.2 with hC
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (P : Set (ℤ × ℤ)) :=
    (badSet_sub_injOn hs).mono (by exact_mod_cast hPS)
  have hsumC : ∑ d ∈ C, badSetW H d = ∑ p ∈ P, badSetW H (p.1 - p.2) := by
    rw [hC, sum_image hinj]
  have h0 : (0 : ℤ) ∉ C ∪ diffs T := by
    rw [mem_union, not_or]
    refine ⟨?_, badSet_zero_notMem_diffs T⟩
    rw [hC, mem_image]
    rintro ⟨p, hp, h⟩
    exact (mem_offDiag.1 (hPS hp)).2.2 (sub_eq_zero.1 h)
  have hU : ∑ d ∈ C ∪ diffs T, badSetW H d ≤ (H : ℝ) ^ 2 := sum_weight_le _ h0
  have hov1 : ((R ×ˢ B).filter fun p => p.1 - p.2 ∈ diffs T).card ≤ overlap T R := by
    unfold overlap
    exact card_le_card (filter_subset_filter _ (product_subset_product_right hBT))
  have hov2 : ((B ×ˢ R).filter fun p => p.1 - p.2 ∈ diffs T).card ≤ overlap T R := by
    unfold overlap
    refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    intro p hp
    rw [mem_coe, mem_filter, mem_product] at hp
    rw [mem_coe, mem_filter, mem_product]
    refine ⟨⟨hp.1.2, hBT hp.1.1⟩, ?_⟩
    have := badSet_neg_mem_diffs hp.2
    rwa [neg_sub] at this
  have hcard : (C ∩ diffs T).card ≤ 2 * overlap T R := by
    have hsub : C ∩ diffs T ⊆ (P.filter fun p => p.1 - p.2 ∈ diffs T).image
        fun p => p.1 - p.2 := by
      intro d hd
      rw [mem_inter, hC, mem_image] at hd
      obtain ⟨⟨p, hp, rfl⟩, hd⟩ := hd
      exact mem_image.2 ⟨p, mem_filter.2 ⟨hp, hd⟩, rfl⟩
    calc (C ∩ diffs T).card ≤ _ := card_le_card hsub
      _ ≤ (P.filter fun p => p.1 - p.2 ∈ diffs T).card := card_image_le
      _ ≤ ((R ×ˢ B).filter fun p => p.1 - p.2 ∈ diffs T).card
          + ((B ×ˢ R).filter fun p => p.1 - p.2 ∈ diffs T).card := by
          rw [hP, filter_union]; exact card_union_le _ _
      _ ≤ 2 * overlap T R := by omega
  have hI : ∑ d ∈ C ∩ diffs T, badSetW H d ≤ 2 * H * overlap T R := by
    calc ∑ d ∈ C ∩ diffs T, badSetW H d ≤ (C ∩ diffs T).card • (H : ℝ) :=
          sum_le_card_nsmul _ _ _ fun d _ => badSetW_le H d
      _ = (C ∩ diffs T).card * (H : ℝ) := nsmul_eq_mul _ _
      _ ≤ (2 * overlap T R : ℕ) * (H : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ = 2 * H * overlap T R := by push_cast; ring
  have hsplit := sum_union_inter (s₁ := C) (s₂ := diffs T) (f := badSetW H)
  linarith

theorem badSet_energy {L H : ℕ} {S R B T : Finset ℤ} (hs : IsSidon (S : Set ℤ))
    (ht : IsSidon (T : Set ℤ)) (hSL : S ⊆ Ico (0 : ℤ) L) (hTL : T ⊆ Ico (0 : ℤ) L)
    (hR : R ⊆ S) (hB : B ⊆ S) (hRB : Disjoint R B) (hBT : B ⊆ T) :
    ∑ z ∈ Ico (-(H : ℤ)) L, (win T H z : ℝ) ^ 2
      + 2 * ∑ z ∈ Ico (-(H : ℤ)) L, (win R H z : ℝ) * win B H z
      ≤ (H : ℝ) ^ 2 + H * T.card + 2 * H * overlap T R := by
  have h1 := badSet_sum_sq_win (H := H) hTL ht
  have h2 : ∑ z ∈ Ico (-(H : ℤ)) L, (win R H z : ℝ) * win B H z
      = ∑ x ∈ R, ∑ y ∈ B, badSetW H (x - y) :=
    sum_win_mul (H := H) (hR.trans hSL) (hB.trans hSL)
  have h3 := badSet_cross hs hR hB hRB hBT H
  rw [h1, h2]
  linarith

theorem badSet_cauchy {L H : ℕ} {X : Finset ℤ} (hX : X ⊆ Ico (0 : ℤ) L) :
    ((H : ℝ) * X.card) ^ 2
      ≤ ((L : ℝ) + H) * ∑ z ∈ Ico (-(H : ℤ)) L, (win X H z : ℝ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Ico (-(H : ℤ)) L) (f := fun z => (win X H z : ℝ))
  rw [sum_win hX, Int.card_Ico] at h
  have e : (((L : ℤ) - -(H : ℤ)).toNat : ℝ) = (L : ℝ) + H := by
    have : ((L : ℤ) - -(H : ℤ)).toNat = L + H := by omega
    rw [this]; push_cast; ring
  rwa [e] at h

/-- The deletion estimate, read off in one window. -/
theorem badSet_window {L H : ℕ} {S T D : Finset ℤ} {p q : ℝ} (hp : 0 ≤ p)
    (hS : S ⊆ Ico (0 : ℤ) L) (hTD : Disjoint T D)
    (h : ∀ a ∈ Icc (0 : ℤ) L, ∀ b ∈ Icc (0 : ℤ) L,
      p * ((S.filter fun x => a ≤ x ∧ x < b).card : ℝ) - q
        ≤ (((S.filter fun x => a ≤ x ∧ x < b) ∩ D).card : ℝ))
    {z : ℤ} (hz : z ∈ Ico (-(H : ℤ)) L) :
    p * win (S ∩ T) H z - q ≤ win (S \ T) H z := by
  rw [mem_Ico] at hz
  have h1 := h (max z 0) (by rw [mem_Icc]; omega) (min (z + H) L) (by rw [mem_Icc]; omega)
  have hle : win (S ∩ T) H z
      ≤ (S.filter fun x => max z 0 ≤ x ∧ x < min (z + H) L).card := by
    unfold win
    refine card_le_card fun x hx => ?_
    rw [mem_filter, mem_inter] at hx
    have := mem_Ico.1 (hS hx.1.1)
    rw [mem_filter]
    exact ⟨hx.1.1, by omega, by omega⟩
  have hle' : ((S.filter fun x => max z 0 ≤ x ∧ x < min (z + H) L) ∩ D).card
      ≤ win (S \ T) H z := by
    unfold win
    refine card_le_card fun x hx => ?_
    rw [mem_inter, mem_filter] at hx
    rw [mem_filter, mem_sdiff]
    refine ⟨⟨hx.1.1, fun hxT => disjoint_left.1 hTD hxT hx.2⟩, by omega, by omega⟩
  have a1 : (win (S ∩ T) H z : ℝ)
      ≤ ((S.filter fun x => max z 0 ≤ x ∧ x < min (z + H) L).card : ℝ) := by exact_mod_cast hle
  have a2 : (((S.filter fun x => max z 0 ≤ x ∧ x < min (z + H) L) ∩ D).card : ℝ)
      ≤ (win (S \ T) H z : ℝ) := by exact_mod_cast hle'
  have a3 := mul_le_mul_of_nonneg_left a1 hp
  linarith

/-! ### Real inequalities -/

theorem badSet_main_ineq {ε N H k b s : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hN : 0 < N)
    (hH : 0 < H) (hHu : H ≤ ε * N ^ 2 / 50) (hk : (1 - ε) * N ≤ k) (hb : 0.94 * N ≤ b)
    (hs : (H * k) ^ 2 + 3 * ε * (H * b) ^ 2 ≤ (N ^ 2 + H) * s) :
    H ^ 2 * (1 + 0.61 * ε) ≤ s := by
  by_contra hcon
  rw [not_le] at hcon
  have hk2 : ((1 - ε) * N) ^ 2 ≤ k ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hN.le) hk 2
  have hb2 : (0.94 * N) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
  have hN2 : 0 < N ^ 2 := by positivity
  have hH2 : 0 < H ^ 2 := by positivity
  have h1 : (1 + 0.65 * ε) * N ^ 2 ≤ k ^ 2 + 3 * ε * b ^ 2 := by
    have : 3 * ε * (0.94 * N) ^ 2 ≤ 3 * ε * b ^ 2 := mul_le_mul_of_nonneg_left hb2 (by positivity)
    have h0 : 0 ≤ ε ^ 2 * N ^ 2 := by positivity
    have h00 : 0 ≤ ε * N ^ 2 := by positivity
    nlinarith
  have h2 : H ^ 2 * ((1 + 0.65 * ε) * N ^ 2) ≤ (N ^ 2 + H) * s := by
    refine le_trans (mul_le_mul_of_nonneg_left h1 hH2.le) (le_trans (le_of_eq ?_) hs)
    ring
  have h3 : (N ^ 2 + H) * s < (N ^ 2 + H) * (H ^ 2 * (1 + 0.61 * ε)) :=
    mul_lt_mul_of_pos_left hcon (by positivity)
  have h4 : (N ^ 2 + H) * (H ^ 2 * (1 + 0.61 * ε))
      ≤ (N ^ 2 * (1 + 0.02 * ε)) * (H ^ 2 * (1 + 0.61 * ε)) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have h5 : (1 + 0.02 * ε) * (1 + 0.61 * ε) ≤ 1 + 0.65 * ε := by nlinarith
  have h6 : (N ^ 2 * (1 + 0.02 * ε)) * (H ^ 2 * (1 + 0.61 * ε))
      ≤ H ^ 2 * ((1 + 0.65 * ε) * N ^ 2) := by
    have := mul_le_mul_of_nonneg_left h5 (mul_pos hN2 hH2).le
    linarith
  linarith

theorem badSet_numeric {ε N H k b s1 s2 s3 O M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hN : 0 < N) (hHl : ε * N ^ 2 / 100 ≤ H) (hHu : H ≤ ε * N ^ 2 / 50)
    (hk : (1 - ε) * N ≤ k) (hkn : k ≤ N) (hb : 0.94 * N ≤ b) (hbn : b ≤ N)
    (c1 : (H * k) ^ 2 ≤ (N ^ 2 + H) * s1) (c3 : (H * b) ^ 2 ≤ (N ^ 2 + H) * s3)
    (h2 : 3 * ε / 2 * s3 - ε ^ 2 / 20000 * N * (H * b) ≤ s2)
    (hu : s1 + 2 * s2 ≤ H ^ 2 + H * k + 2 * H * O) (hO : O ≤ M * N) :
    0.006 * ε ^ 2 * N ^ 2 ≤ N + 2 * M * N := by
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hHl
  have hs : (H * k) ^ 2 + 3 * ε * (H * b) ^ 2 ≤ (N ^ 2 + H) * (s1 + 3 * ε * s3) := by
    have := mul_le_mul_of_nonneg_left c3 (by positivity : (0 : ℝ) ≤ 3 * ε)
    linarith
  have hm := badSet_main_ineq hε hε' hN hH hHu hk hb hs
  have hb' : ε ^ 2 / 20000 * N * (H * b) ≤ ε ^ 2 / 20000 * N * (H * N) := by gcongr
  have hk' : H * k ≤ H * N := by gcongr
  have hO' : 2 * H * O ≤ 2 * H * (M * N) := by gcongr
  have h1 : H * (0.61 * ε * H) ≤ H * (ε ^ 2 / 10000 * N ^ 2 + N + 2 * M * N) := by
    linarith
  have h2 := le_of_mul_le_mul_left h1 hH
  have h3 : 0.61 * ε * (ε * N ^ 2 / 100) ≤ 0.61 * ε * H := by gcongr
  linarith

/-! ### Eventual facts -/

theorem badSet_small {c : ℝ} (hc : 0 < c) : ∀ᶠ m : ℕ in Filter.atTop,
    7 * ((((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2)) * Real.exp (-(c * (m : ℝ) ^ 8)) < 1 := by
  have h1 : ∀ᶠ m : ℕ in Filter.atTop, ‖Real.log (m : ℝ)‖ ≤ c / 140 * ‖(m : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      (Real.isLittleO_log_id_atTop.def (by positivity : (0 : ℝ) < c / 140))
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, 4 / c < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 2] with m h1 h2 h3
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h3
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hm0.le] at h1
  have hbase : ((m : ℝ) ^ 8) ^ 2 + 1 ≤ Real.exp (17 * Real.log m) := by
    have e1 : Real.exp (17 * Real.log m) = (m : ℝ) ^ 17 := by
      have : (17 : ℝ) * Real.log m = ((17 : ℕ) : ℝ) * Real.log m := by norm_num
      rw [this, Real.exp_nat_mul, Real.exp_log hm0]
    have e2 : (1 : ℝ) ≤ (m : ℝ) ^ 16 := one_le_pow₀ (by linarith)
    have e3 : 2 * (m : ℝ) ^ 16 ≤ m * (m : ℝ) ^ 16 := by gcongr
    rw [e1]
    calc ((m : ℝ) ^ 8) ^ 2 + 1 = (m : ℝ) ^ 16 + 1 := by ring
      _ ≤ m * (m : ℝ) ^ 16 := by linarith
      _ = (m : ℝ) ^ 17 := by ring
  have hpow : (((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2)
      ≤ Real.exp ((2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m)) := by
    calc (((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2)
        ≤ (Real.exp (17 * Real.log m)) ^ (2 * m ^ 7 + 2) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h7 : (7 : ℝ) < Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  have hm7 : (1 : ℝ) ≤ (m : ℝ) ^ 7 := one_le_pow₀ (by linarith)
  have hexp : 2 + (2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m) + -(c * (m : ℝ) ^ 8) ≤ 0 := by
    have a1 : (2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m)
        ≤ (4 * (m : ℝ) ^ 7) * (17 * (c / 140 * m)) := by gcongr; linarith
    have a2 : (4 * (m : ℝ) ^ 7) * (17 * (c / 140 * m)) = 68 / 140 * (c * (m : ℝ) ^ 8) := by ring
    have a3 : 4 ≤ c * (m : ℝ) ^ 8 := by
      have b1 : 4 < m * c := (div_lt_iff₀ hc).1 h2
      have b2 : (m : ℝ) * 1 ≤ m * (m : ℝ) ^ 7 := by gcongr
      have b3 : c * (m * 1) ≤ c * (m * (m : ℝ) ^ 7) := by gcongr
      have b4 : c * (m * (m : ℝ) ^ 7) = c * (m : ℝ) ^ 8 := by ring
      linarith
    linarith
  calc 7 * ((((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2)) * Real.exp (-(c * (m : ℝ) ^ 8))
      ≤ 7 * Real.exp ((2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m))
          * Real.exp (-(c * (m : ℝ) ^ 8)) := by gcongr
    _ < Real.exp 2 * Real.exp ((2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m))
          * Real.exp (-(c * (m : ℝ) ^ 8)) := by gcongr
    _ = Real.exp (2 + (2 * (m : ℝ) ^ 7 + 2) * (17 * Real.log m) + -(c * (m : ℝ) ^ 8)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ 1 := Real.exp_le_one_iff.2 hexp

/-! ### Counting labels -/

theorem badSet_card_small_subsets (I : Finset ℤ) (K : ℕ) :
    (I.powerset.filter fun W => W.card ≤ K).card ≤ (I.card + 1) ^ K := by
  have h1 : (I.powerset.filter fun W => W.card ≤ K)
      ⊆ (range (K + 1)).biUnion fun i => I.powersetCard i := by
    intro W hW
    rw [mem_filter, mem_powerset] at hW
    rw [mem_biUnion]
    exact ⟨W.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨hW.1, rfl⟩⟩
  calc _ ≤ _ := card_le_card h1
    _ ≤ ∑ i ∈ range (K + 1), (I.powersetCard i).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (K + 1), I.card ^ i * 1 ^ (K - i) * K.choose i := by
        refine sum_le_sum fun i hi => ?_
        rw [card_powersetCard, one_pow, mul_one]
        have a : 1 ≤ K.choose i := Nat.choose_pos (by rw [mem_range] at hi; omega)
        calc I.card.choose i ≤ I.card ^ i := Nat.choose_le_pow _ _
          _ = I.card ^ i * 1 := (mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ a
    _ = (I.card + 1) ^ K := (add_pow _ _ _).symm

/-! ### No large Sidon subset survives -/

theorem badSet_box_eq (n : ℕ) : box n = Ico (0 : ℤ) ((n ^ 2 : ℕ) : ℤ) := by
  unfold box
  rw [Nat.cast_pow]

theorem badSet_no_survivor {ε : ℝ} {m : ℕ} {S T W D : Finset ℤ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hm : 500 / ε ^ 2 < m)
    (hov : ∀ S ⊆ box (m ^ 8), ∀ U ⊆ box (m ^ 8), IsSidon (S : Set ℤ) →
      (1 - ε) * ((m ^ 8 : ℕ) : ℝ) ≤ S.card → S.card ≤ m ^ 8 → U.card ≤ m ^ 8 →
      (overlap S U : ℝ) ≤ ε * ((m ^ 8 : ℕ) : ℝ) ^ 2 → (U.card : ℝ) ≤ ((m ^ 8 : ℕ) : ℝ) / 20)
    (hS : S ⊆ box (m ^ 8)) (hT : T ⊆ box (m ^ 8))
    (hs : IsSidon (S : Set ℤ)) (ht : IsSidon (T : Set ℤ))
    (hSk : (1 - ε) * ((m ^ 8 : ℕ) : ℝ) ≤ S.card) (hST : T.card = S.card) (hSn : S.card ≤ m ^ 8)
    (hWS : IsLabel m S W) (hWT : IsLabel m T W) (hTD : Disjoint T D)
    (hD : ∀ a ∈ Icc (0 : ℤ) (((m ^ 8) ^ 2 : ℕ) : ℤ), ∀ b ∈ Icc (0 : ℤ) (((m ^ 8) ^ 2 : ℕ) : ℤ),
      3 * ε / 2 * ((S.filter fun x => a ≤ x ∧ x < b).card : ℝ)
          - ε ^ 2 / 20000 * ((m ^ 8 : ℕ) : ℝ)
        ≤ (((S.filter fun x => a ≤ x ∧ x < b) ∩ D).card : ℝ)) : False := by
  have hεm : 500 < m * ε ^ 2 := (div_lt_iff₀ (by positivity)).1 hm
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    have : (m : ℝ) * ε ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.cast_pos.1 hm0 : 0 < m)
  have hm7 : (1 : ℝ) ≤ (m : ℝ) ^ 7 := one_le_pow₀ hm1
  set N : ℝ := ((m ^ 8 : ℕ) : ℝ) with hN
  have hNm : N = m * (m : ℝ) ^ 7 := by rw [hN]; push_cast; ring
  have hN0 : 0 < N := by rw [hNm]; positivity
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  -- sizes of the exceptional sets
  have hUn : (T \ S).card ≤ m ^ 8 := (card_le_card sdiff_subset).trans (hST ▸ hSn)
  have hRn : (S \ T).card ≤ m ^ 8 := (card_le_card sdiff_subset).trans hSn
  have ho1 : overlap S (T \ S) ≤ m ^ 7 * m ^ 8 :=
    (overlap_le_of_label hT ht hWS hWT.1).trans (Nat.mul_le_mul_left _ hUn)
  have ho2 : overlap T (S \ T) ≤ m ^ 7 * m ^ 8 :=
    (overlap_le_of_label hS hs hWT hWS.1).trans (Nat.mul_le_mul_left _ hRn)
  have ho1' : (overlap S (T \ S) : ℝ) ≤ (m : ℝ) ^ 7 * N := by
    rw [hN]; exact_mod_cast ho1
  have ho2' : (overlap T (S \ T) : ℝ) ≤ (m : ℝ) ^ 7 * N := by
    rw [hN]; exact_mod_cast ho2
  have hU : ((T \ S).card : ℝ) ≤ N / 20 := by
    refine hov S hS _ (sdiff_subset.trans hT) hs hSk hSn hUn (ho1'.trans ?_)
    have h1 : 1 ≤ ε * m := by nlinarith
    calc (m : ℝ) ^ 7 * N = 1 * ((m : ℝ) ^ 7 * N) := (one_mul _).symm
      _ ≤ (ε * m) * ((m : ℝ) ^ 7 * N) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε * N ^ 2 := by rw [hNm]; ring
  have hB : 0.94 * N ≤ ((S ∩ T).card : ℝ) := by
    have h1 : (T \ S).card + (S ∩ T).card = T.card := by
      rw [inter_comm]; exact card_sdiff_add_card_inter T S
    have h2 : ((T \ S).card : ℝ) + (S ∩ T).card = S.card := by exact_mod_cast h1.trans hST
    nlinarith
  have hBn : ((S ∩ T).card : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast (card_le_card inter_subset_left).trans hSn
  have hSN : (S.card : ℝ) ≤ N := by rw [hN]; exact_mod_cast hSn
  -- the window length
  obtain ⟨H, hHl, hHu⟩ : ∃ H : ℕ, ε * N ^ 2 / 100 ≤ H ∧ (H : ℝ) ≤ ε * N ^ 2 / 50 := by
    refine ⟨⌈ε * N ^ 2 / 100⌉₊, Nat.le_ceil _, ?_⟩
    have h1 : (m : ℝ) ≤ N := by rw [hNm]; exact le_mul_of_one_le_right hm0.le hm7
    have h2 : (m : ℝ) ≤ N ^ 2 := by nlinarith
    have h3 : 100 ≤ ε * N ^ 2 := by
      have : ε * m ≤ ε * N ^ 2 := by gcongr
      nlinarith
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * N ^ 2 / 100)).le
    linarith
  set L : ℕ := (m ^ 8) ^ 2 with hL
  have hLN : (L : ℝ) = N ^ 2 := by rw [hL, hN]; push_cast; rfl
  have hSL : S ⊆ Ico (0 : ℤ) L := by rw [hL, ← badSet_box_eq]; exact hS
  have hTL : T ⊆ Ico (0 : ℤ) L := by rw [hL, ← badSet_box_eq]; exact hT
  have hBL : S ∩ T ⊆ Ico (0 : ℤ) L := inter_subset_left.trans hSL
  have c1 := badSet_cauchy (H := H) hTL
  have c3 := badSet_cauchy (H := H) hBL
  rw [hLN] at c1 c3
  rw [hST] at c1
  have hu := badSet_energy (H := H) hs ht hSL hTL (sdiff_subset : S \ T ⊆ S)
    (inter_subset_left : S ∩ T ⊆ S)
    (disjoint_left.2 fun x h1 h2 => (mem_sdiff.1 h1).2 (mem_inter.1 h2).2)
    (inter_subset_right : S ∩ T ⊆ T)
  rw [hST] at hu
  have h2 : 3 * ε / 2 * ∑ z ∈ Ico (-(H : ℤ)) L, (win (S ∩ T) H z : ℝ) ^ 2
      - ε ^ 2 / 20000 * N * (H * (S ∩ T).card)
      ≤ ∑ z ∈ Ico (-(H : ℤ)) L, (win (S \ T) H z : ℝ) * win (S ∩ T) H z := by
    rw [← sum_win hBL, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun z hz => ?_
    have h := badSet_window (by positivity : 0 ≤ 3 * ε / 2) hSL hTD hD hz
    have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (win (S ∩ T) H z))
    refine le_trans (le_of_eq ?_) this
    ring
  have key := badSet_numeric hε hε' hN0 hHl hHu hSk hSN hB hBn c1 c3 h2 hu ho2'
  have k1 : N * (0.006 * ε ^ 2 * N) ≤ N * (3 * (m : ℝ) ^ 7) := by nlinarith
  have k2 := le_of_mul_le_mul_left k1 hN0
  rw [hNm] at k2
  have k3 : (m : ℝ) ^ 7 * (0.006 * (m * ε ^ 2)) ≤ (m : ℝ) ^ 7 * 3 := by linarith
  have k4 := le_of_mul_le_mul_left k3 (by positivity)
  linarith

/-- The construction at one fixed large `m`. -/
theorem badSet_step {ε : ℝ} {m : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hm : 500 / ε ^ 2 < m)
    (hov : ∀ S ⊆ box (m ^ 8), ∀ U ⊆ box (m ^ 8), IsSidon (S : Set ℤ) →
      (1 - ε) * ((m ^ 8 : ℕ) : ℝ) ≤ S.card → S.card ≤ m ^ 8 → U.card ≤ m ^ 8 →
      (overlap S U : ℝ) ≤ ε * ((m ^ 8 : ℕ) : ℝ) ^ 2 → (U.card : ℝ) ≤ ((m ^ 8 : ℕ) : ℝ) / 20)
    (hlab : ∀ S ⊆ box (m ^ 8), IsSidon (S : Set ℤ) → S.card ≤ m ^ 8 → ∃ W, IsLabel m S W)
    (hsmall : 7 * ((((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2))
      * Real.exp (-((ε ^ 2 / 20000) ^ 2 / 2 * (m : ℝ) ^ 8)) < 1) :
    ∃ A : Finset ℤ, (1 - 7 * ε / 4) * ((m : ℝ) ^ 8) ^ 2 ≤ A.card ∧
      ∀ S ⊆ A, IsSidon (S : Set ℤ) → (S.card : ℝ) < (1 - ε) * (m : ℝ) ^ 8 := by
  classical
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  set L : ℕ := (m ^ 8) ^ 2 with hL
  have hcN : ((m ^ 8 : ℕ) : ℝ) = (m : ℝ) ^ 8 := by push_cast; rfl
  have hbox : (box (m ^ 8)).card = L := by
    rw [badSet_box_eq, Int.card_Ico, sub_zero, Int.toNat_natCast]
  set k : ℕ := ⌈(1 - ε) * ((m ^ 8 : ℕ) : ℝ)⌉₊ with hk
  have hkl : (1 - ε) * ((m ^ 8 : ℕ) : ℝ) ≤ k := Nat.le_ceil _
  have hkn : k ≤ m ^ 8 := by
    rw [hk, Nat.ceil_le]
    have : (0 : ℝ) ≤ ((m ^ 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- one representative for every label
  have hrep : ∀ W : Finset ℤ, ∃ S : Finset ℤ, S ⊆ box (m ^ 8) ∧ S.card ≤ m ^ 8 ∧
      ((∃ S' : Finset ℤ, S' ⊆ box (m ^ 8) ∧ IsSidon (S' : Set ℤ) ∧ S'.card = k ∧
        IsLabel m S' W) → IsSidon (S : Set ℤ) ∧ S.card = k ∧ IsLabel m S W) := by
    intro W
    by_cases h : ∃ S' : Finset ℤ, S' ⊆ box (m ^ 8) ∧ IsSidon (S' : Set ℤ) ∧ S'.card = k ∧
        IsLabel m S' W
    · obtain ⟨S', h1, h2, h3, h4⟩ := h
      exact ⟨S', h1, h3 ▸ hkn, fun _ => ⟨h2, h3, h4⟩⟩
    · exact ⟨∅, empty_subset _, by simp, fun h' => absurd h' h⟩
  choose rep hr1 hr2 hr3 using hrep
  set F : Finset (Finset ℤ) :=
    (((box (m ^ 8)).powerset.filter fun W => W.card ≤ 2 * m ^ 7)
      ×ˢ (Icc (0 : ℤ) L ×ˢ Icc (0 : ℤ) L)).image
      fun q => (rep q.1).filter fun x => q.2.1 ≤ x ∧ x < q.2.2 with hF
  have hFc : F.card ≤ (L + 1) ^ (2 * m ^ 7 + 2) := by
    have h1 : (Icc (0 : ℤ) L).card = L + 1 := by
      rw [Int.card_Icc]; omega
    have h2 := badSet_card_small_subsets (box (m ^ 8)) (2 * m ^ 7)
    rw [hbox] at h2
    calc F.card ≤ _ := card_image_le
      _ = _ := card_product _ _
      _ ≤ (L + 1) ^ (2 * m ^ 7) * ((L + 1) * (L + 1)) := by
          rw [card_product, h1]; exact Nat.mul_le_mul_right _ h2
      _ = (L + 1) ^ (2 * m ^ 7 + 2) := by ring
  have hFc' : (F.card : ℝ) ≤ (((m : ℝ) ^ 8) ^ 2 + 1) ^ (2 * m ^ 7 + 2) := by
    have : (F.card : ℝ) ≤ (((L + 1) ^ (2 * m ^ 7 + 2) : ℕ) : ℝ) := by exact_mod_cast hFc
    refine this.trans (le_of_eq ?_)
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, hL, Nat.cast_pow, hcN]
  have hne : (box (m ^ 8)).Nonempty := by
    rw [← card_pos, hbox, hL]; positivity
  obtain ⟨D, hDI, hDc, hDF⟩ := exists_deletion (box (m ^ 8)) F (m ^ 8)
    (p := 3 * ε / 2) (ρ := ε ^ 2 / 20000) (by positivity) (by linarith) (by positivity) hne
    (by
      intro X hX
      rw [hF, mem_image] at hX
      obtain ⟨q, _, rfl⟩ := hX
      exact ⟨(filter_subset _ _).trans (hr1 _), (card_le_card (filter_subset _ _)).trans (hr2 _)⟩)
    (by
      refine lt_of_le_of_lt ?_ hsmall
      have e : (ε ^ 2 / 20000) ^ 2 * ((m ^ 8 : ℕ) : ℝ) / 2
          = (ε ^ 2 / 20000) ^ 2 / 2 * (m : ℝ) ^ 8 := by rw [hcN]; ring
      rw [e]
      gcongr)
  refine ⟨box (m ^ 8) \ D, ?_, ?_⟩
  · have h1 : (box (m ^ 8) \ D).card + D.card = L := by
      rw [← hbox]; exact card_sdiff_add_card_eq_card hDI
    have h2 : ((box (m ^ 8) \ D).card : ℝ) + D.card = ((m : ℝ) ^ 8) ^ 2 := by
      rw [← hcN, ← Nat.cast_pow, ← Nat.cast_add, h1]
    rw [hbox, hL, Nat.cast_pow, hcN] at hDc
    linarith
  · intro S₀ hS₀ hs₀
    rw [← hcN]
    by_contra hcon
    have hk0 : k ≤ S₀.card := Nat.ceil_le.2 (not_lt.1 hcon)
    obtain ⟨T, hTS, hTk⟩ := exists_subset_card_eq hk0
    have hTb : T ⊆ box (m ^ 8) := (hTS.trans hS₀).trans sdiff_subset
    have ht : IsSidon (T : Set ℤ) := fun a ha b hb c hc d hd h =>
      hs₀ (hTS ha) (hTS hb) (hTS hc) (hTS hd) h
    have hTD : Disjoint T D := disjoint_left.2 fun x hx =>
      (mem_sdiff.1 (hS₀ (hTS hx))).2
    obtain ⟨W, hW⟩ := hlab T hTb ht (hTk ▸ hkn)
    obtain ⟨g1, g2, g3⟩ := hr3 W ⟨T, hTb, ht, hTk, hW⟩
    refine badSet_no_survivor (S := rep W) hε hε' hm hov (hr1 W) hTb g1 ht (g2 ▸ hkl)
      (hTk.trans g2.symm) (hr2 W) g3 hW hTD ?_
    intro a ha b hb
    refine hDF _ ?_
    rw [hF]
    exact mem_image.2 ⟨(W, a, b), mem_product.2 ⟨mem_filter.2 ⟨mem_powerset.2
      (hW.1.trans hTb), hW.2.1⟩, mem_product.2 ⟨ha, hb⟩⟩, rfl⟩

/-- There are arbitrarily large finite integer sets all of whose Sidon subsets have at most
`(1 - δ) √|A|` elements, for one fixed `δ > 0`. -/
theorem exists_bad_set : ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ N₀ : ℕ, ∃ A : Finset ℤ, N₀ ≤ A.card ∧
    ∀ S ⊆ A, IsSidon (S : Set ℤ) → (S.card : ℝ) ≤ (1 - δ) * √(A.card : ℝ) := by
  obtain ⟨e, he, n₀, hov⟩ := overlap_small
  obtain ⟨m₀, hlab⟩ := exists_label
  obtain ⟨ε, hε, hεe, hε'⟩ : ∃ ε > (0 : ℝ), ε ≤ e ∧ ε ≤ 1 / 200 :=
    ⟨min e (1 / 200), lt_min he (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hq : 0 < 1 - 7 * ε / 4 := by linarith
  have hsq : 0 < √(1 - 7 * ε / 4) := Real.sqrt_pos.2 hq
  have hlt : (1 - ε) / √(1 - 7 * ε / 4) < 1 := by
    rw [div_lt_one hsq]
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  have hpos : 0 < (1 - ε) / √(1 - 7 * ε / 4) := div_pos (by linarith) hsq
  refine ⟨1 - (1 - ε) / √(1 - 7 * ε / 4), by linarith, by linarith, fun N₀ => ?_⟩
  have hsm := badSet_small (c := (ε ^ 2 / 20000) ^ 2 / 2) (by positivity)
  have hbig : ∀ᶠ m : ℕ in Filter.atTop, 500 / ε ^ 2 < (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨m, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ((((hsm.and hbig).and
    (Filter.eventually_ge_atTop m₀)).and (Filter.eventually_ge_atTop (n₀ + 1))).and
    (Filter.eventually_ge_atTop (2 * N₀))).exists
  have hm1 : 1 ≤ m := by omega
  have hmn : m ≤ m ^ 8 := Nat.le_self_pow (by norm_num) m
  obtain ⟨A, hA, hAS⟩ := badSet_step hε hε' h2
    (fun S hS U hU hs a1 a2 a3 a4 => by
      have hn : (0 : ℝ) ≤ ((m ^ 8 : ℕ) : ℝ) := Nat.cast_nonneg _
      refine hov (m ^ 8) (by omega) S hS U hU hs (le_trans ?_ a1) a2 a3 (a4.trans ?_)
      · exact mul_le_mul_of_nonneg_right (by linarith) hn
      · exact mul_le_mul_of_nonneg_right hεe (by positivity))
    (hlab m h3) h1
  refine ⟨A, ?_, fun S hS hs => ?_⟩
  · have a1 : (m : ℝ) ≤ ((m : ℝ) ^ 8) ^ 2 := by
      rw [← pow_mul]; exact le_self_pow₀ (by exact_mod_cast hm1) (by norm_num)
    have a2 : (2 * N₀ : ℝ) ≤ m := by exact_mod_cast h5
    have a3 : (1 / 2 : ℝ) * ((m : ℝ) ^ 8) ^ 2 ≤ (1 - 7 * ε / 4) * ((m : ℝ) ^ 8) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a4 : (N₀ : ℝ) ≤ A.card := by linarith
    exact_mod_cast a4
  · have b1 : √(1 - 7 * ε / 4) * (m : ℝ) ^ 8 ≤ √(A.card : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hq.le]
      exact hA
    have b2 := mul_le_mul_of_nonneg_left b1 hpos.le
    have b3 : (1 - ε) / √(1 - 7 * ε / 4) * (√(1 - 7 * ε / 4) * (m : ℝ) ^ 8)
        = (1 - ε) * (m : ℝ) ^ 8 := by
      rw [← mul_assoc, div_mul_cancel₀ _ hsq.ne']
    have b4 := (hAS S hS hs).le
    rw [sub_sub_cancel]
    linarith

end Erdos530
