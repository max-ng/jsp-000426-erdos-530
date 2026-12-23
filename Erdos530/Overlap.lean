import Erdos530.Windows

/-!
# Overlap estimate

If a near-extremal Sidon set `S` in `[0, n²)` has few pairs `(u, s) ∈ U × S` whose difference is
already a difference of `S`, then `U` has at most `n / 20` elements.

The proof looks at the bands `H ≤ |d| < 2H` for boundedly many `H`. In each band almost every slot
is a difference of `S`, so the pairs from `U × S` must crowd into few slots, which makes their
additive energy large. Disjoint bands add up, while the total energy is at most `2 n²`.
-/

namespace Erdos530
open Finset

/-- Number of pairs `(u, s) ∈ U × S` with `u - s = d`. -/
private def overlapRep (S U : Finset ℤ) (d : ℤ) : ℕ :=
  ((U ×ˢ S).filter fun p => p.1 - p.2 = d).card

/-- The band `H ≤ |d| < 2H`. -/
private def overlapBand (H : ℕ) : Finset ℤ :=
  Ico (H : ℤ) (2 * H) ∪ Ioc (-(2 * H : ℤ)) (-(H : ℤ))

private lemma overlap_mem_band {H : ℕ} {d : ℤ} :
    d ∈ overlapBand H ↔ ((H : ℤ) ≤ d ∧ d < 2 * H) ∨ (-(2 * H : ℤ) < d ∧ d ≤ -(H : ℤ)) := by
  simp [overlapBand]

private lemma overlap_band_card (H : ℕ) : (overlapBand H).card ≤ 2 * H := by
  refine (card_union_le _ _).trans ?_
  rw [Int.card_Ico, Int.card_Ioc]
  omega

private lemma overlap_band_disjoint {H K : ℕ} (h : 2 * K ≤ H) :
    Disjoint (overlapBand H) (overlapBand K) := by
  rw [Finset.disjoint_left]
  intro d hd hk
  rw [overlap_mem_band] at hd hk
  omega

/-- Sum of representation counts over a set of differences. -/
private lemma overlap_sum_rep (S U D : Finset ℤ) :
    ∑ d ∈ D, overlapRep S U d = ((U ×ˢ S).filter fun p => p.1 - p.2 ∈ D).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 - p.2) (t := D)]
  · refine sum_congr rfl fun d hd => ?_
    unfold overlapRep
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hd⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  · intro p hp
    simpa using (mem_filter.1 hp).2

private lemma overlap_pairs_eq (S X D : Finset ℤ) :
    ((X ×ˢ S).filter fun p => p.1 - p.2 ∈ D).card
      = ∑ x ∈ X, (S.filter fun s => x - s ∈ D).card := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

/-- The energy of a Sidon set against any set. -/
private lemma overlap_energy {S U : Finset ℤ} (hs : IsSidon (S : Set ℤ)) (D : Finset ℤ) :
    ∑ d ∈ D, overlapRep S U d ^ 2 ≤ U.card * S.card + U.card * U.card := by
  set Q : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((U ×ˢ S) ×ˢ (U ×ˢ S)).filter fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2 with hQ
  have h1 : ∑ d ∈ D, overlapRep S U d ^ 2 ≤ Q.card := by
    calc ∑ d ∈ D, overlapRep S U d ^ 2
        = ∑ d ∈ D, ((Q.filter fun q => q.1.1 - q.1.2 ∈ D).filter
            fun q => q.1.1 - q.1.2 = d).card := by
          refine sum_congr rfl fun d hd => ?_
          unfold overlapRep
          rw [sq, ← card_product]
          congr 1
          ext q
          simp only [hQ, mem_filter, mem_product]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact ⟨⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2 ▸ hd⟩, h2⟩
          · rintro ⟨⟨⟨⟨h1, h3⟩, h4⟩, _⟩, h2⟩
            exact ⟨⟨h1, h2⟩, h3, h4 ▸ h2⟩
      _ = (Q.filter fun q => q.1.1 - q.1.2 ∈ D).card := by
          symm
          apply card_eq_sum_card_fiberwise
          intro p hp
          simpa using (mem_filter.1 hp).2
      _ ≤ Q.card := card_filter_le _ _
  refine h1.trans ?_
  rw [← card_filter_add_card_filter_not (s := Q) (p := fun q => q.1.1 = q.2.1),
    ← card_product, ← card_product]
  refine Nat.add_le_add ?_ ?_
  · refine card_le_card_of_injOn (fun q => q.1) ?_ ?_
    · intro q hq
      have := (mem_filter.1 (mem_filter.1 hq).1).1
      exact (mem_product.1 this).1
    · intro q hq q' hq' h
      have a1 := (mem_filter.1 hq).2
      have a2 := (mem_filter.1 (mem_filter.1 hq).1).2
      have b1 := (mem_filter.1 hq').2
      have b2 := (mem_filter.1 (mem_filter.1 hq').1).2
      obtain ⟨⟨u, s⟩, ⟨u', s'⟩⟩ := q
      obtain ⟨⟨v, t⟩, ⟨v', t'⟩⟩ := q'
      simp only [Prod.mk.injEq] at *
      omega
  · refine card_le_card_of_injOn (fun q => (q.1.1, q.2.1)) ?_ ?_
    · intro q hq
      have := (mem_filter.1 (mem_filter.1 hq).1).1
      simp only [mem_product] at this
      simp only [coe_product, Set.mem_prod, mem_coe]
      exact ⟨this.1.1, this.2.1⟩
    · intro q hq q' hq' h
      have a1 := (mem_filter.1 hq).2
      have a2 := (mem_filter.1 (mem_filter.1 hq).1).2
      have a3 := (mem_filter.1 (mem_filter.1 hq).1).1
      have b1 := (mem_filter.1 hq').2
      have b2 := (mem_filter.1 (mem_filter.1 hq').1).2
      have b3 := (mem_filter.1 (mem_filter.1 hq').1).1
      obtain ⟨⟨u, s⟩, ⟨u', s'⟩⟩ := q
      obtain ⟨⟨v, t⟩, ⟨v', t'⟩⟩ := q'
      simp only [Prod.mk.injEq, mem_product] at *
      have key := hs (mem_coe.2 a3.1.2) (mem_coe.2 b3.2.2) (mem_coe.2 b3.1.2) (mem_coe.2 a3.2.2)
        (by omega)
      omega

/-- Distinct pairs of a Sidon set give distinct differences. -/
private lemma overlap_diffs_card {S : Finset ℤ} (hs : IsSidon (S : Set ℤ)) (H : ℕ) :
    ((S ×ˢ S).filter fun p => p.1 - p.2 ∈ overlapBand H).card
      ≤ (overlapBand H ∩ diffs S).card := by
  refine card_le_card_of_injOn (fun p => p.1 - p.2) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    refine mem_coe.2 (mem_inter.2 ⟨h2, mem_image.2 ⟨p, mem_offDiag.2 ⟨h3, h4, ?_⟩, rfl⟩⟩)
    intro h
    rw [overlap_mem_band] at h2
    omega
  · intro p hp q hq h
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_product.1 h1
    obtain ⟨g1, g2⟩ := mem_filter.1 hq
    obtain ⟨g3, g4⟩ := mem_product.1 g1
    rw [overlap_mem_band] at h2 g2
    simp only at h
    have key := hs (mem_coe.2 h3) (mem_coe.2 g4) (mem_coe.2 g3) (mem_coe.2 h4) (by omega)
    ext <;> omega

private lemma overlap_cnt_right (S : Finset ℤ) (x : ℤ) (H : ℕ) :
    cnt S (x + H) (x + 2 * H) ≤ (S.filter fun s => x - s ∈ overlapBand H).card := by
  refine card_le_card fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  refine mem_filter.2 ⟨h1, ?_⟩
  rw [overlap_mem_band]
  omega

private lemma overlap_cnt_left (S : Finset ℤ) (x : ℤ) (H : ℕ) :
    cnt S (x - 2 * H + 1) (x - H + 1) ≤ (S.filter fun s => x - s ∈ overlapBand H).card := by
  refine card_le_card fun s hs => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  refine mem_filter.2 ⟨h1, ?_⟩
  rw [overlap_mem_band]
  omega

private lemma overlap_cnt_both (S : Finset ℤ) (x : ℤ) (H : ℕ) :
    cnt S (x + H) (x + 2 * H) + cnt S (x - 2 * H + 1) (x - H + 1)
      ≤ (S.filter fun s => x - s ∈ overlapBand H).card := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · refine card_le_card fun s hs => ?_
    rw [mem_union, mem_filter, mem_filter] at hs
    rw [mem_filter, overlap_mem_band]
    rcases hs with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
    · exact ⟨h, by omega⟩
    · exact ⟨h, by omega⟩
  · rw [Finset.disjoint_left]
    intro s h1 h2
    rw [mem_filter] at h1 h2
    omega

/-- One band: the energy of `U × S` inside the band `H ≤ |d| < 2H` is at least `n² / 76800`. -/
private lemma overlap_one_band {n H : ℕ} {S U : Finset ℤ} {t δ e : ℝ} (hn : 0 < n)
    (ht : 0 < t) (hδ : δ = t ^ 2) (he : e ≤ t / 80)
    (hU : U ⊆ box n) (hs : IsSidon (S : Set ℤ))
    (hH1 : t * (n : ℝ) ^ 2 ≤ H) (hH2 : 8 * H ≤ n ^ 2)
    (heq : ∀ a b : ℤ, 0 ≤ a → a ≤ b → b ≤ (n : ℤ) ^ 2 →
      |(cnt S a b : ℝ) - ((b - a : ℤ) : ℝ) / n| ≤ δ * n)
    (hov : (overlap S U : ℝ) ≤ e * n ^ 2) (hUc : (n : ℝ) / 20 < U.card) :
    (n : ℝ) ^ 2 / 76800 ≤ ∑ d ∈ overlapBand H, (overlapRep S U d : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH1
  have hH0 : 0 < H := by exact_mod_cast hHpos
  have hH2z : 8 * (H : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hH2
  have hH2r : 8 * (H : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hH2
  -- `q = H / n`, the expected count of a window of length `H`, and `w`, the error.
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = H / n := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = δ * n := ⟨_, rfl⟩
  have hqn : q * n = H := by rw [hq]; field_simp
  have htq : t * n ≤ q := by
    rw [hq, le_div_iff₀ hn']; nlinarith
  have hq8 : 8 * q ≤ n := by
    have : 8 * q * n ≤ n * n := by nlinarith
    exact le_of_mul_le_mul_right this hn'
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) htq
  have htn : 0 < t * n := by positivity
  have hw0 : 0 ≤ w := by rw [hw, hδ]; positivity
  have hwn : w * n ≤ q ^ 2 := by
    have : w * n = (t * n) ^ 2 := by rw [hw, hδ]; ring
    rw [this]; exact pow_le_pow_left₀ htn.le htq 2
  have hwq : 8 * w ≤ q := by
    have h1 : 8 * w * n ≤ q * n := by nlinarith
    exact le_of_mul_le_mul_right h1 hn'
  -- Lower bounds for windows of length `H`.
  have hwin : ∀ a b : ℤ, 0 ≤ a → b ≤ (n : ℤ) ^ 2 → b - a = H → q - w ≤ cnt S a b := by
    intro a b ha hb hab
    have := heq a b ha (by omega) hb
    rw [hab, ← hw] at this
    have h2 := (abs_le.1 this).1
    rw [Int.cast_natCast, ← hq] at h2
    linarith
  -- The missing slots.
  set M := overlapBand H \ diffs S with hM
  have hmid : (n : ℝ) - 4 * q - w ≤ cnt S (2 * H) ((n : ℤ) ^ 2 - 2 * H) := by
    have := heq (2 * H) ((n : ℤ) ^ 2 - 2 * H) (by positivity) (by omega) (by omega)
    rw [← hw] at this
    have h2 := (abs_le.1 this).1
    have h3 : (((n : ℤ) ^ 2 - 2 * H - 2 * H : ℤ) : ℝ) / n = n - 4 * q := by
      push_cast
      rw [hq]; field_simp; ring
    rw [h3] at h2
    linarith
  have hdiff : ((n : ℝ) - 4 * q - w) * (2 * (q - w)) ≤ (overlapBand H ∩ diffs S).card := by
    have h1 := overlap_diffs_card hs H
    rw [overlap_pairs_eq] at h1
    have h2 : ∑ x ∈ S.filter (fun x => (2 * H : ℤ) ≤ x ∧ x < (n : ℤ) ^ 2 - 2 * H), (2 * (q - w))
        ≤ ∑ x ∈ S, ((S.filter fun s => x - s ∈ overlapBand H).card : ℝ) := by
      refine (sum_le_sum fun x hx => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
      obtain ⟨_, hx1, hx2⟩ := mem_filter.1 hx
      have a1 := hwin (x + H) (x + 2 * H) (by omega) (by omega) (by ring)
      have a2 := hwin (x - 2 * H + 1) (x - H + 1) (by omega) (by omega) (by ring)
      have a3 : ((cnt S (x + H) (x + 2 * H) + cnt S (x - 2 * H + 1) (x - H + 1) : ℕ) : ℝ)
        ≤ (S.filter fun s => x - s ∈ overlapBand H).card := by
        exact_mod_cast overlap_cnt_both S x H
      push_cast at a3
      linarith
    rw [sum_const, nsmul_eq_mul] at h2
    have h3 : (∑ x ∈ S, ((S.filter fun s => x - s ∈ overlapBand H).card : ℝ))
        ≤ (overlapBand H ∩ diffs S).card := by exact_mod_cast h1
    refine le_trans ?_ (h2.trans h3)
    exact mul_le_mul_of_nonneg_right hmid (by linarith)
  have hMcard : (M.card : ℝ) ≤ 12 * q ^ 2 := by
    have h1 : (M.card : ℝ) + (overlapBand H ∩ diffs S).card = (overlapBand H).card := by
      exact_mod_cast card_sdiff_add_card_inter (overlapBand H) (diffs S)
    have h2 : ((overlapBand H).card : ℝ) ≤ 2 * H := by exact_mod_cast overlap_band_card H
    nlinarith [mul_nonneg hw0 hq0.le, mul_nonneg hw0 hw0]
  -- Many pairs fall in the band.
  have hpairs : (n : ℝ) / 20 * (q - w) ≤ ∑ d ∈ overlapBand H, (overlapRep S U d : ℝ) := by
    have h1 := overlap_sum_rep S U (overlapBand H)
    rw [overlap_pairs_eq] at h1
    have h1' : ∑ d ∈ overlapBand H, (overlapRep S U d : ℝ)
        = ∑ x ∈ U, ((S.filter fun s => x - s ∈ overlapBand H).card : ℝ) := by exact_mod_cast h1
    rw [h1']
    have h2 : ∑ x ∈ U, (q - w)
        ≤ ∑ x ∈ U, ((S.filter fun s => x - s ∈ overlapBand H).card : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hxb := mem_Ico.1 (hU hx)
      by_cases hc : x + 2 * H ≤ (n : ℤ) ^ 2
      · exact (hwin (x + H) (x + 2 * H) (by omega) hc (by ring)).trans
          (by exact_mod_cast overlap_cnt_right S x H)
      · exact (hwin (x - 2 * H + 1) (x - H + 1) (by omega) (by omega) (by ring)).trans
          (by exact_mod_cast overlap_cnt_left S x H)
    rw [sum_const, nsmul_eq_mul] at h2
    exact (mul_le_mul_of_nonneg_right hUc.le (by linarith)).trans h2
  -- Few of them use a slot that is a difference of `S`.
  have hsplit : ∑ d ∈ overlapBand H, (overlapRep S U d : ℝ)
      ≤ ∑ d ∈ M, (overlapRep S U d : ℝ) + overlap S U := by
    rw [← sum_inter_add_sum_sdiff (overlapBand H) (diffs S), add_comm]
    refine add_le_add le_rfl ?_
    have h1 : ∑ d ∈ overlapBand H ∩ diffs S, overlapRep S U d ≤ overlap S U := by
      rw [overlap_sum_rep]
      refine card_le_card fun p hp => ?_
      rw [mem_filter] at hp ⊢
      exact ⟨hp.1, (mem_inter.1 hp.2).2⟩
    exact_mod_cast h1
  have hMsum : (n : ℝ) * q / 80 ≤ ∑ d ∈ M, (overlapRep S U d : ℝ) := by
    have h1 : e * (n : ℝ) ^ 2 ≤ n * q / 80 := by
      have : e * (n : ℝ) ^ 2 ≤ t / 80 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right he (by positivity)
      nlinarith
    have h2 : (n : ℝ) * q / 40 ≤ n / 20 * (q - w) := by nlinarith
    linarith
  -- Cauchy-Schwarz on the missing slots.
  have hcs : (∑ d ∈ M, (overlapRep S U d : ℝ)) ^ 2
      ≤ M.card * ∑ d ∈ M, (overlapRep S U d : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub : ∑ d ∈ M, (overlapRep S U d : ℝ) ^ 2
      ≤ ∑ d ∈ overlapBand H, (overlapRep S U d : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  refine le_trans ?_ hsub
  have hE0 : 0 ≤ ∑ d ∈ M, (overlapRep S U d : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ((n : ℝ) * q / 80) ^ 2 ≤ 12 * q ^ 2 * ∑ d ∈ M, (overlapRep S U d : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hMsum 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_right hMcard hE0))
  have hq2 : 0 < 12 * q ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hq2
  refine le_trans (le_of_eq ?_) h1
  ring

/-- The band widths `n² / 2^(3+i)` halve at each step. -/
private lemma overlap_width_halve (N : ℕ) {i j : ℕ} (h : i < j) :
    2 * (N / 2 ^ (3 + j)) ≤ N / 2 ^ (3 + i) := by
  have h1 : N / 2 ^ (3 + j) ≤ N / 2 ^ (3 + i + 1) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
  have h2 : N / 2 ^ (3 + i + 1) = N / 2 ^ (3 + i) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  omega

private lemma overlap_width_lower {N J i : ℕ} (hi : i < J) (hN : 2 ^ (3 + J) ≤ N) :
    1 / 2 ^ (3 + J) * (N : ℝ) ≤ ((N / 2 ^ (3 + i) : ℕ) : ℝ) := by
  have h1 : N / 2 ^ (3 + J) * 2 ≤ N / 2 ^ (3 + i) := by
    have := overlap_width_halve N hi
    omega
  have h0 : 1 ≤ N / 2 ^ (3 + J) := (Nat.one_le_div_iff (by positivity)).2 hN
  have h2 : (N : ℝ) / ((2 ^ (3 + J) : ℕ) : ℝ) < ((N / 2 ^ (3 + J) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have := Nat.lt_div_mul_add (a := N) (b := 2 ^ (3 + J)) (by positivity)
    have h3 : N < (N / 2 ^ (3 + J) + 1) * 2 ^ (3 + J) := by linarith
    exact_mod_cast h3
  have h3 : ((N / 2 ^ (3 + J) : ℕ) : ℝ) + 1 ≤ ((N / 2 ^ (3 + i) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N / 2 ^ (3 + J) + 1 ≤ N / 2 ^ (3 + i))
  have h4 : 1 / 2 ^ (3 + J) * (N : ℝ) = (N : ℝ) / ((2 ^ (3 + J) : ℕ) : ℝ) := by
    push_cast; ring
  rw [h4]
  linarith

/-- Few overlapping pairs with a near-extremal Sidon set force a small set. -/
theorem overlap_small : ∃ e > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S ⊆ box n, ∀ U ⊆ box n,
    IsSidon (S : Set ℤ) → (1 - e) * n ≤ S.card → S.card ≤ n → U.card ≤ n →
    (overlap S U : ℝ) ≤ e * n ^ 2 → (U.card : ℝ) ≤ n / 20 := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, (153600 : ℝ) < J := exists_nat_gt _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / 2 ^ (3 + J) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  obtain ⟨ε, hε, n₁, hn₁⟩ := equidist (η := t ^ 2) (by positivity)
  refine ⟨min ε (t / 80), lt_min hε (by positivity), max n₁ (2 ^ (3 + J)), ?_⟩
  intro n hn S hS U hU hs hSl hSu hUu hov
  by_contra hcon
  rw [not_le] at hcon
  have hnJ : 2 ^ (3 + J) ≤ n := (le_max_right _ _).trans hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hnJ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNJ : 2 ^ (3 + J) ≤ n ^ 2 := hnJ.trans (Nat.le_self_pow (by norm_num) n)
  have hSl' : (1 - ε) * n ≤ S.card := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hn'.le) hSl
    linarith [min_le_left ε (t / 80)]
  have heq := hn₁ n ((le_max_left _ _).trans hn) S hS hs hSl' hSu
  have hband : ∀ i ∈ range J, (n : ℝ) ^ 2 / 76800
      ≤ ∑ d ∈ overlapBand (n ^ 2 / 2 ^ (3 + i)), (overlapRep S U d : ℝ) ^ 2 := by
    intro i hi
    refine overlap_one_band (t := t) (δ := t ^ 2) hn0 ht0 rfl (min_le_right ε (t / 80)) hU hs
      ?_ ?_ heq hov hcon
    · have := overlap_width_lower (mem_range.1 hi) hNJ
      rw [ht]
      push_cast at this ⊢
      exact this
    · have h1 : n ^ 2 / 2 ^ (3 + i) ≤ n ^ 2 / 8 :=
        Nat.div_le_div_left (by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (3 + i) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
      omega
  have hdisj : (↑(range J) : Set ℕ).PairwiseDisjoint
      fun i => overlapBand (n ^ 2 / 2 ^ (3 + i)) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact overlap_band_disjoint (overlap_width_halve (n ^ 2) h)
    · exact (overlap_band_disjoint (overlap_width_halve (n ^ 2) h)).symm
  have hlow := sum_le_sum hband
  rw [sum_const, card_range, nsmul_eq_mul, ← sum_biUnion hdisj] at hlow
  have hup : (∑ d ∈ (range J).biUnion fun i => overlapBand (n ^ 2 / 2 ^ (3 + i)),
      (overlapRep S U d : ℝ) ^ 2) ≤ U.card * S.card + U.card * U.card := by
    exact_mod_cast overlap_energy (U := U) hs _
  have hSu' : (S.card : ℝ) ≤ n := by exact_mod_cast hSu
  have hUu' : (U.card : ℝ) ≤ n := by exact_mod_cast hUu
  have h1 : (U.card : ℝ) * S.card ≤ n * n :=
    mul_le_mul hUu' hSu' (Nat.cast_nonneg _) hn'.le
  have h2 : (U.card : ℝ) * U.card ≤ n * n :=
    mul_le_mul hUu' hUu' (Nat.cast_nonneg _) hn'.le
  have h3 : (153600 : ℝ) * ((n : ℝ) ^ 2 / 76800) < J * ((n : ℝ) ^ 2 / 76800) :=
    mul_lt_mul_of_pos_right hJ (by positivity)
  nlinarith

end Erdos530
