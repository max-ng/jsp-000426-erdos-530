import Erdos530.Defs

/-!
# Window counts

Window counting in the style of Erdős and Turán (1941): the moments of the number of points of a
set in a moving window, the resulting energy bound for Sidon sets, and the equidistribution of
near-extremal Sidon sets in intervals.
-/

namespace Erdos530
open Finset

private lemma windows_win_eq (X : Finset ℤ) (H : ℕ) (z : ℤ) :
    (win X H z : ℝ) = ∑ x ∈ X, if z ≤ x ∧ x < z + H then (1 : ℝ) else 0 := by
  unfold win
  rw [Finset.sum_boole]

/-- Swapping the order of summation in a sum of window counts. -/
private lemma windows_swap (X J : Finset ℤ) (H : ℕ) :
    ∑ z ∈ J, (win X H z : ℝ)
      = ∑ x ∈ X, ((J.filter fun z => z ≤ x ∧ x < z + H).card : ℝ) := by
  simp_rw [windows_win_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_boole]

private lemma windows_card {H : ℕ} {J : Finset ℤ} {x : ℤ} (h : Ico (x - H + 1) (x + 1) ⊆ J) :
    ((J.filter fun z => z ≤ x ∧ x < z + H).card : ℝ) = H := by
  have h1 : (J.filter fun z => z ≤ x ∧ x < z + H) = Ico (x - H + 1) (x + 1) := by
    ext z
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨_, h2, h3⟩
      omega
    · intro h2
      exact ⟨h (mem_Ico.2 h2), by omega, by omega⟩
  rw [h1, Int.card_Ico]
  congr 1
  omega

private lemma windows_card_le (H : ℕ) (J : Finset ℤ) (x : ℤ) :
    ((J.filter fun z => z ≤ x ∧ x < z + H).card : ℝ) ≤ H := by
  have h1 : (J.filter fun z => z ≤ x ∧ x < z + H) ⊆ Ico (x - H + 1) (x + 1) := by
    intro z hz
    simp only [mem_filter] at hz
    rw [mem_Ico]
    omega
  have h2 := card_le_card h1
  rw [Int.card_Ico] at h2
  exact_mod_cast h2.trans (by omega)

theorem sum_win {L H : ℕ} {X : Finset ℤ} (hX : X ⊆ Ico (0 : ℤ) L) :
    ∑ z ∈ Ico (-(H : ℤ)) L, (win X H z : ℝ) = H * X.card := by
  rw [windows_swap]
  have h : ∀ x ∈ X, (((Ico (-(H : ℤ)) L).filter fun z => z ≤ x ∧ x < z + H).card : ℝ) = H := by
    intro x hx
    have hx' := mem_Ico.1 (hX hx)
    apply windows_card
    intro z hz
    rw [mem_Ico] at hz ⊢
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma windows_ite_mul (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then (1 : ℝ) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma windows_pair {L H : ℕ} {x y : ℤ} (hx : x ∈ Ico (0 : ℤ) L) (hy : y ∈ Ico (0 : ℤ) L) :
    ∑ z ∈ Ico (-(H : ℤ)) L, ((if z ≤ x ∧ x < z + H then (1 : ℝ) else 0)
        * (if z ≤ y ∧ y < z + H then (1 : ℝ) else 0))
      = max ((H : ℝ) - |((x - y : ℤ) : ℝ)|) 0 := by
  rw [mem_Ico] at hx hy
  have h1 : ∀ z : ℤ, ((if z ≤ x ∧ x < z + H then (1 : ℝ) else 0)
        * (if z ≤ y ∧ y < z + H then (1 : ℝ) else 0))
      = if ((z ≤ x ∧ x < z + H) ∧ (z ≤ y ∧ y < z + H)) then (1 : ℝ) else 0 := by
    intro z
    exact windows_ite_mul _ _
  have h2 : ((Ico (-(H : ℤ)) L).filter fun z => (z ≤ x ∧ x < z + H) ∧ (z ≤ y ∧ y < z + H))
      = Ico (max x y - H + 1) (min x y + 1) := by
    ext z
    simp only [mem_filter, mem_Ico]
    omega
  have h3 : ((min x y + 1 - (max x y - H + 1)).toNat : ℤ) = max ((H : ℤ) - |x - y|) 0 := by
    rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  simp_rw [h1]
  rw [Finset.sum_boole, h2, Int.card_Ico]
  exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h3

theorem sum_win_mul {L H : ℕ} {X Y : Finset ℤ} (hX : X ⊆ Ico (0 : ℤ) L) (hY : Y ⊆ Ico (0 : ℤ) L) :
    ∑ z ∈ Ico (-(H : ℤ)) L, (win X H z : ℝ) * win Y H z
      = ∑ x ∈ X, ∑ y ∈ Y, max ((H : ℝ) - |((x - y : ℤ) : ℝ)|) 0 := by
  simp_rw [windows_win_eq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y hy => windows_pair (hX hx) (hY hy)

theorem sum_weight_le {H : ℕ} (E : Finset ℤ) (h0 : (0 : ℤ) ∉ E) :
    ∑ d ∈ E, max ((H : ℝ) - |(d : ℝ)|) 0 ≤ (H : ℝ) ^ 2 := by
  induction H with
  | zero =>
    have : ∀ d ∈ E, max (((0 : ℕ) : ℝ) - |(d : ℝ)|) 0 = 0 := by
      intro d _
      apply max_eq_right
      have := abs_nonneg (d : ℝ)
      push_cast
      linarith
    rw [Finset.sum_congr rfl this]
    simp
  | succ H ih =>
    have h1 : ∀ d ∈ E, max (((H + 1 : ℕ) : ℝ) - |(d : ℝ)|) 0
        ≤ max ((H : ℝ) - |(d : ℝ)|) 0 + if |d| ≤ (H : ℤ) then (1 : ℝ) else 0 := by
      intro d _
      push_cast
      split_ifs with h
      · apply max_le
        · linarith [le_max_left ((H : ℝ) - |(d : ℝ)|) 0]
        · linarith [le_max_right ((H : ℝ) - |(d : ℝ)|) 0]
      · have h2 : ((H : ℤ) + 1 : ℤ) ≤ |d| := by omega
        have h3 : (H : ℝ) + 1 ≤ |(d : ℝ)| := by exact_mod_cast h2
        apply max_le
        · linarith [le_max_right ((H : ℝ) - |(d : ℝ)|) 0]
        · linarith [le_max_right ((H : ℝ) - |(d : ℝ)|) 0]
    have h2 : (E.filter fun d => |d| ≤ (H : ℤ)) ⊆ (Icc (-(H : ℤ)) H).erase 0 := by
      intro d hd
      rw [mem_filter, abs_le] at hd
      rw [mem_erase, mem_Icc]
      exact ⟨fun h => h0 (h ▸ hd.1), hd.2⟩
    have h3 : (E.filter fun d => |d| ≤ (H : ℤ)).card ≤ 2 * H := by
      refine (card_le_card h2).trans ?_
      rw [card_erase_of_mem (by simp), Int.card_Icc]
      omega
    have h4 : ((E.filter fun d => |d| ≤ (H : ℤ)).card : ℝ) ≤ 2 * H := by exact_mod_cast h3
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    push_cast
    nlinarith

theorem sidon_energy {L H : ℕ} {S : Finset ℤ} (hS : S ⊆ Ico (0 : ℤ) L)
    (hs : IsSidon (S : Set ℤ)) :
    ∑ z ∈ Ico (-(H : ℤ)) L, (win S H z : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 + H * S.card := by
  simp_rw [pow_two (win S H _ : ℝ)]
  rw [sum_win_mul hS hS, ← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.sum_diag, add_comm]
  apply add_le_add
  · have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (S.offDiag : Set (ℤ × ℤ)) := by
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq h
      simp only [Finset.mem_coe, Finset.mem_offDiag] at hp hq
      dsimp only at h
      rcases hs (a := x) (Finset.mem_coe.2 hp.1) (b := y') (Finset.mem_coe.2 hq.2.1)
        (c := x') (Finset.mem_coe.2 hq.1) (d := y) (Finset.mem_coe.2 hp.2.1) (by omega) with h | h
      · rw [h.1, h.2]
      · exact absurd h.1 hp.2.2
    have h := Finset.sum_image (f := fun d : ℤ => max ((H : ℝ) - |(d : ℝ)|) 0) hinj
    rw [← h]
    apply sum_weight_le
    simp only [Finset.mem_image, Finset.mem_offDiag, not_exists, not_and]
    rintro ⟨x, y⟩ hp h
    exact hp.2.2 (by dsimp only at h ⊢; omega)
  · apply le_of_eq
    simp [mul_comm]

/-- Windows starting in `[a - H, b)` cover every point of `[a, b)` exactly `H` times. -/
private lemma windows_cnt_le (S : Finset ℤ) (H : ℕ) (a b : ℤ) :
    (H : ℝ) * cnt S a b ≤ ∑ z ∈ Ico (a - H) b, (win S H z : ℝ) := by
  rw [windows_swap]
  have h1 : (H : ℝ) * cnt S a b = ∑ x ∈ S.filter (fun x => a ≤ x ∧ x < b),
      (((Ico (a - H) b).filter fun z => z ≤ x ∧ x < z + H).card : ℝ) := by
    have h : ∀ x ∈ S.filter (fun x => a ≤ x ∧ x < b),
        (((Ico (a - H) b).filter fun z => z ≤ x ∧ x < z + H).card : ℝ) = H := by
      intro x hx
      have hx' := (mem_filter.1 hx).2
      apply windows_card
      intro z hz
      rw [mem_Ico] at hz ⊢
      omega
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => Nat.cast_nonneg _

/-- Windows starting in `[a, b - H)` lie in `[a, b)` and cover each point at most `H` times. -/
private lemma windows_le_cnt (S : Finset ℤ) (H : ℕ) (a b : ℤ) :
    ∑ z ∈ Ico a (b - H), (win S H z : ℝ) ≤ (H : ℝ) * cnt S a b := by
  rw [windows_swap]
  have h1 : ∀ x ∈ S, (((Ico a (b - H)).filter fun z => z ≤ x ∧ x < z + H).card : ℝ)
      ≤ if a ≤ x ∧ x < b then (H : ℝ) else 0 := by
    intro x _
    split_ifs with h
    · exact windows_card_le H _ x
    · have h2 : ((Ico a (b - H)).filter fun z => z ≤ x ∧ x < z + H) = ∅ := by
        ext z
        simp only [mem_filter, mem_Ico, notMem_empty, iff_false]
        omega
      rw [h2]
      simp
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- The variance of the window counts of a near-extremal Sidon set. -/
private lemma windows_variance {n H : ℕ} (hn : 0 < n) {S : Finset ℤ} {ε : ℝ}
    (hS : S ⊆ Ico (0 : ℤ) ((n ^ 2 : ℕ) : ℤ)) (hs : IsSidon (S : Set ℤ))
    (h1 : (1 - ε) * n ≤ S.card) (h2 : S.card ≤ n) :
    ∑ z ∈ Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ), ((win S H z : ℝ) - H / n) ^ 2
      ≤ H * n + 2 * ε * H ^ 2 + H ^ 3 / n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h2' : (S.card : ℝ) ≤ n := by exact_mod_cast h2
  have hE := sidon_energy (H := H) hS hs
  have hW := sum_win (H := H) hS
  have hc : ((Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ)).card : ℝ) = (n : ℝ) ^ 2 + H := by
    rw [Int.card_Ico]
    have : (((n ^ 2 : ℕ) : ℤ) - -(H : ℤ)).toNat = n ^ 2 + H := by omega
    rw [this]
    push_cast
    ring
  have hexp : ∑ z ∈ Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ), ((win S H z : ℝ) - H / n) ^ 2
      = ∑ z ∈ Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ), (win S H z : ℝ) ^ 2
        - 2 * (H / n) * ∑ z ∈ Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ), (win S H z : ℝ)
        + ((n : ℝ) ^ 2 + H) * (H / n) ^ 2 := by
    rw [← hc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hexp, hW]
  have h3 : (H : ℝ) * S.card ≤ H * n := mul_le_mul_of_nonneg_left h2' hH
  have h4 : 2 * ((H : ℝ) / n) * (H * S.card) ≥ 2 * (H / n) * (H * ((1 - ε) * n)) := by
    have : (0 : ℝ) ≤ H / n := by positivity
    gcongr
  have h5 : 2 * ((H : ℝ) / n) * (H * ((1 - ε) * n)) = 2 * H ^ 2 - 2 * ε * H ^ 2 := by
    field_simp
  have h6 : ((n : ℝ) ^ 2 + H) * (H / n) ^ 2 = H ^ 2 + H ^ 3 / n ^ 2 := by
    field_simp
  linarith

/-- Cauchy-Schwarz: the total deviation over any set of window positions is small. -/
private lemma windows_dev {n H : ℕ} (hn : 0 < n) (hH : 0 < H) {S J : Finset ℤ} {ε η : ℝ}
    (hη : 0 < η) (hHn : (H : ℝ) ≤ n ^ 2)
    (hS : S ⊆ Ico (0 : ℤ) ((n ^ 2 : ℕ) : ℤ)) (hs : IsSidon (S : Set ℤ))
    (h1 : (1 - ε) * n ≤ S.card) (h2 : S.card ≤ n)
    (hp1 : 2 * ε ≤ η ^ 2 / 32) (hp2 : (H : ℝ) / n ^ 2 ≤ η ^ 2 / 32)
    (hp3 : (n : ℝ) ≤ η ^ 2 / 32 * H)
    (hJ : J ⊆ Ico (-(H : ℤ)) ((n ^ 2 : ℕ) : ℤ)) :
    |∑ z ∈ J, (win S H z : ℝ) - J.card * (H / n)| ≤ η / 2 * (H * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hV := windows_variance (H := H) hn hS hs h1 h2
  have hV2 : (H : ℝ) * n + 2 * ε * H ^ 2 + H ^ 3 / n ^ 2 ≤ η ^ 2 / 8 * H ^ 2 := by
    have e1 : (H : ℝ) * n ≤ η ^ 2 / 32 * H ^ 2 := by
      calc (H : ℝ) * n ≤ H * (η ^ 2 / 32 * H) := mul_le_mul_of_nonneg_left hp3 hH'.le
        _ = _ := by ring
    have e2 : 2 * ε * (H : ℝ) ^ 2 ≤ η ^ 2 / 32 * H ^ 2 :=
      mul_le_mul_of_nonneg_right hp1 (by positivity)
    have e3 : (H : ℝ) ^ 3 / n ^ 2 ≤ η ^ 2 / 32 * H ^ 2 := by
      calc (H : ℝ) ^ 3 / n ^ 2 = H / n ^ 2 * H ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp2 (by positivity)
    have e4 : 0 ≤ η ^ 2 * (H : ℝ) ^ 2 := by positivity
    linarith
  have hsub : ∑ z ∈ J, ((win S H z : ℝ) - H / n) ^ 2 ≤ η ^ 2 / 8 * H ^ 2 :=
    ((Finset.sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _).trans hV).trans hV2
  have hc : (J.card : ℝ) ≤ 2 * n ^ 2 := by
    have h := card_le_card hJ
    rw [Int.card_Ico] at h
    have h' : J.card ≤ n ^ 2 + H := h.trans (by omega)
    have h'' : (J.card : ℝ) ≤ (n : ℝ) ^ 2 + H := by exact_mod_cast h'
    linarith
  have hsum : ∑ z ∈ J, (win S H z : ℝ) - J.card * (H / n)
      = ∑ z ∈ J, ((win S H z : ℝ) - H / n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc (∑ z ∈ J, ((win S H z : ℝ) - H / n)) ^ 2
      ≤ J.card * ∑ z ∈ J, ((win S H z : ℝ) - H / n) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (2 * n ^ 2) * (η ^ 2 / 8 * H ^ 2) := by
        apply mul_le_mul hc hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (η / 2 * (H * n)) ^ 2 := by ring

/-- Equidistribution once a window length `H` with the right properties is given. -/
private lemma windows_equidist_of {n H : ℕ} (hn : 0 < n) (hH : 0 < H) {S : Finset ℤ} {ε η : ℝ}
    (hη : 0 < η) (hHn : (H : ℝ) ≤ n ^ 2)
    (hS : S ⊆ Ico (0 : ℤ) ((n ^ 2 : ℕ) : ℤ)) (hs : IsSidon (S : Set ℤ))
    (h1 : (1 - ε) * n ≤ S.card) (h2 : S.card ≤ n)
    (hp1 : 2 * ε ≤ η ^ 2 / 32) (hp2 : (H : ℝ) / n ^ 2 ≤ η ^ 2 / 32)
    (hp3 : (n : ℝ) ≤ η ^ 2 / 32 * H) (hp4 : (H : ℝ) / n ≤ η / 2 * n)
    {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (n : ℤ) ^ 2) :
    |(cnt S a b : ℝ) - ((b - a : ℤ) : ℝ) / n| ≤ η * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hb' : b ≤ ((n ^ 2 : ℕ) : ℤ) := by push_cast; exact hb
  have hr : (0 : ℝ) ≤ H / n := by positivity
  rw [abs_le]
  constructor
  · have hd := windows_dev (J := Ico a (b - H)) hn hH hη hHn hS hs h1 h2 hp1 hp2 hp3
      (by intro z hz; rw [mem_Ico] at hz ⊢; omega)
    have hl := windows_le_cnt S H a b
    have hc : (b : ℝ) - a - H ≤ ((Ico a (b - H)).card : ℝ) := by
      rw [Int.card_Ico]
      have : b - a - H ≤ ((b - H - a).toNat : ℤ) := by omega
      exact_mod_cast this
    have hc' := mul_le_mul_of_nonneg_right hc hr
    have hd' := (abs_le.1 hd).1
    have key : (H : ℝ) * (((b : ℝ) - a) / n - H / n - η / 2 * n) ≤ H * cnt S a b := by
      calc (H : ℝ) * (((b : ℝ) - a) / n - H / n - η / 2 * n)
          = ((b : ℝ) - a - H) * (H / n) - η / 2 * (H * n) := by ring
        _ ≤ _ := by linarith
    have key' := le_of_mul_le_mul_left key hH'
    push_cast
    linarith
  · have hd := windows_dev (J := Ico (a - H) b) hn hH hη hHn hS hs h1 h2 hp1 hp2 hp3
      (by intro z hz; rw [mem_Ico] at hz ⊢; omega)
    have hl := windows_cnt_le S H a b
    have hc : ((Ico (a - H) b).card : ℝ) = (b : ℝ) - a + H := by
      rw [Int.card_Ico]
      have : ((b - (a - H)).toNat : ℤ) = b - a + H := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    rw [hc] at hd
    have hd' := (abs_le.1 hd).2
    have key : (H : ℝ) * cnt S a b ≤ H * (((b : ℝ) - a) / n + H / n + η / 2 * n) := by
      calc (H : ℝ) * cnt S a b ≤ ((b : ℝ) - a + H) * (H / n) + η / 2 * (H * n) := by linarith
        _ = _ := by ring
    have key' := le_of_mul_le_mul_left key hH'
    push_cast
    linarith

theorem equidist {η : ℝ} (hη : 0 < η) : ∃ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S ⊆ box n,
    IsSidon (S : Set ℤ) → (1 - ε) * n ≤ S.card → S.card ≤ n →
    ∀ a b : ℤ, 0 ≤ a → a ≤ b → b ≤ (n : ℤ) ^ 2 →
      |(cnt S a b : ℝ) - ((b - a : ℤ) : ℝ) / n| ≤ η * n := by
  obtain ⟨γ, hγ, hγ1, hγ2, hγ3⟩ : ∃ γ > (0 : ℝ), γ ≤ 1 ∧ γ ≤ η / 2 ∧ γ ≤ η ^ 2 / 32 :=
    ⟨min 1 (min (η / 2) (η ^ 2 / 32)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η ^ 2 / 64, by positivity, ⌈2 / γ + 64 / (γ * η ^ 2)⌉₊ + 1, ?_⟩
  intro n hn S hS hs h1 h2 a b ha hab hb
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hbig : 2 / γ + 64 / (γ * η ^ 2) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hA : 2 / γ ≤ (n : ℝ) := by
    have : 0 ≤ 64 / (γ * η ^ 2) := by positivity
    linarith
  have hB : 64 / (γ * η ^ 2) ≤ (n : ℝ) := by
    have : 0 ≤ 2 / γ := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at hA hB
  have hA' : 2 ≤ γ * (n : ℝ) ^ 2 := by
    have : (n : ℝ) * γ ≤ n * (n * γ) := le_mul_of_one_le_left (by positivity) hn1
    calc (2 : ℝ) ≤ n * (n * γ) := hA.trans this
      _ = _ := by ring
  have hfl : ((⌊γ * (n : ℝ) ^ 2⌋₊ : ℕ) : ℝ) ≤ γ * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hfl2 : γ * (n : ℝ) ^ 2 < ((⌊γ * (n : ℝ) ^ 2⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  generalize ⌊γ * (n : ℝ) ^ 2⌋₊ = H at hfl hfl2
  have hHhalf : γ * (n : ℝ) ^ 2 / 2 ≤ H := by linarith
  have hH : 0 < H := by
    have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  have hS' : S ⊆ Ico (0 : ℤ) ((n ^ 2 : ℕ) : ℤ) := by
    intro x hx
    have := hS hx
    rw [box] at this
    exact_mod_cast this
  refine windows_equidist_of (ε := η ^ 2 / 64) hn0 hH hη ?_ hS' hs h1 h2 (by linarith) ?_ ?_ ?_
    ha hab hb
  · calc (H : ℝ) ≤ γ * (n : ℝ) ^ 2 := hfl
      _ ≤ 1 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ1 (by positivity)
      _ = _ := one_mul _
  · rw [div_le_iff₀ (by positivity)]
    exact hfl.trans (mul_le_mul_of_nonneg_right hγ3 (by positivity))
  · calc (n : ℝ) = 64 * n / 64 := by ring
      _ ≤ (n * (γ * η ^ 2)) * n / 64 := by gcongr
      _ = η ^ 2 / 32 * (γ * (n : ℝ) ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHhalf (by positivity)
  · rw [div_le_iff₀ hn']
    calc (H : ℝ) ≤ γ * (n : ℝ) ^ 2 := hfl
      _ ≤ η / 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ2 (by positivity)
      _ = _ := by ring

end Erdos530
