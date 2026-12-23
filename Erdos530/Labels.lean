import Erdos530.Defs

/-!
# Labels: small subsets that determine overlap

For a Sidon set `S` in the box of side `m ^ 16` with at most `m ^ 8` points there is a subset `W` with
at most `2 m ^ 7` points which already sees a conflict for every outside point having at least
`m ^ 7` conflicts with `S`. The set `W` is found by choosing every point of `S` with probability
`1 / m`; the probabilities are finite weighted sums over the subsets of `S`.
-/

namespace Erdos530
open Finset

/-! ### A label bounds the overlap -/

private theorem labels_overlap_eq_sum (S U : Finset ℤ) :
    overlap S U = ∑ x ∈ U, (S.filter fun a => x - a ∈ diffs S).card := by
  unfold overlap
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

theorem overlap_le_of_label {m : ℕ} {S T W : Finset ℤ} (hT : T ⊆ box (m ^ 8))
    (hTs : IsSidon (T : Set ℤ)) (hW : IsLabel m S W) (hWT : W ⊆ T) :
    overlap S (T \ S) ≤ m ^ 7 * (T \ S).card := by
  rw [labels_overlap_eq_sum, mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  obtain ⟨hxT, hxS⟩ := Finset.mem_sdiff.1 hx
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hbc, h⟩ := hW.2.2 x (hT hxT) hxS (not_le.1 hcon).le
  have h' : x + c = a + b := by linarith
  rcases hTs (Finset.mem_coe.2 hxT) (Finset.mem_coe.2 (hWT hc)) (Finset.mem_coe.2 (hWT ha))
    (Finset.mem_coe.2 (hWT hb)) h' with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hbc h2.symm
  · exact hxS (h1 ▸ hW.1 hb)

/-! ### Weights on subsets -/

section Weights
variable {α : Type*} [DecidableEq α]

/-- The probability that a random subset of `S`, taking each point with probability `p`,
equals `W`. -/
private noncomputable def labelsWt (p : ℝ) (S W : Finset α) : ℝ :=
  p ^ W.card * (1 - p) ^ (S.card - W.card)

omit [DecidableEq α] in
private theorem labelsWt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S W : Finset α) :
    0 ≤ labelsWt p S W :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

omit [DecidableEq α] in
private theorem labels_sum_wt (p : ℝ) (S : Finset α) :
    ∑ W ∈ S.powerset, labelsWt p S W = 1 := by
  unfold labelsWt
  rw [Finset.sum_pow_mul_eq_add_pow]
  simp

private theorem labels_sum_wt_card (p : ℝ) (S : Finset α) :
    ∑ W ∈ S.powerset, labelsWt p S W * (W.card : ℝ) = p * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [labelsWt]
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have e1 : ∑ W ∈ S.powerset, labelsWt p (insert a S) W * (W.card : ℝ)
        = (1 - p) * (p * S.card) := by
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      have hc := Finset.card_le_card (Finset.mem_powerset.1 hW)
      unfold labelsWt
      rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hc, pow_succ]
      ring
    have e2 : ∑ W ∈ S.powerset, labelsWt p (insert a S) (insert a W) * ((insert a W).card : ℝ)
        = p * (p * S.card + 1) := by
      rw [← ih, ← labels_sum_wt p S, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun W hW => ?_
      have haW : a ∉ W := fun h => ha (Finset.mem_powerset.1 hW h)
      unfold labelsWt
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haW,
        Nat.add_sub_add_right, pow_succ]
      push_cast
      ring
    rw [e1, e2, Finset.card_insert_of_notMem ha]
    push_cast
    ring

private theorem labels_split (p : ℝ) {S A : Finset α} (hA : A ⊆ S) (f g : Finset α → ℝ) :
    ∑ W ∈ S.powerset, labelsWt p S W * (f (W ∩ A) * g (W \ A))
      = (∑ U ∈ A.powerset, labelsWt p A U * f U)
        * ∑ V ∈ (S \ A).powerset, labelsWt p (S \ A) V * g V := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun W => (W ∩ A, W \ A)) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    have hW := Finset.mem_powerset.1 hW
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
      Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hW le_rfl)⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    exact Finset.mem_powerset.2 (Finset.union_subset ((Finset.mem_powerset.1 h1).trans hA)
      ((Finset.mem_powerset.1 h2).trans Finset.sdiff_subset))
  · intro W _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨U, V⟩ hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    have h1 := Finset.mem_powerset.1 h1
    have h2 := Finset.mem_powerset.1 h2
    have h3 : ∀ x ∈ V, x ∉ A := fun x hx => (Finset.mem_sdiff.1 (h2 hx)).2
    refine Prod.ext ?_ ?_
    · ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h' (h3 x h)
      · exact fun h => ⟨Or.inl h, h1 h⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (h1 h) h'
        · exact h
      · exact fun h => ⟨Or.inr h, h3 x h⟩
  · intro W hW
    have hW := Finset.mem_powerset.1 hW
    have c1 : (W ∩ A).card + (W \ A).card = W.card := Finset.card_inter_add_card_sdiff W A
    have c2 : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA
    have c3 : (W ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
    have c4 : (W \ A).card ≤ (S \ A).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff hW le_rfl)
    have c5 : S.card - W.card
        = (A.card - (W ∩ A).card) + ((S \ A).card - (W \ A).card) := by omega
    unfold labelsWt
    rw [c5, ← c1, pow_add, pow_add]
    ring

private theorem labels_sum_miss_one (p : ℝ) (A : Finset α) :
    ∑ U ∈ A.powerset, labelsWt p A U * (if A ⊆ U then (0 : ℝ) else 1) = 1 - p ^ A.card := by
  have h : ∀ U ∈ A.powerset, labelsWt p A U * (if A ⊆ U then (0 : ℝ) else 1)
      = labelsWt p A U - (if U = A then p ^ A.card else 0) := by
    intro U hU
    have hU := Finset.mem_powerset.1 hU
    by_cases hAU : A ⊆ U
    · have : U = A := Finset.Subset.antisymm hU hAU
      subst this
      simp [labelsWt]
    · have : U ≠ A := fun h => hAU h.ge
      simp [hAU, this]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, labels_sum_wt, Finset.sum_ite_eq']
  simp

/-- The general probability bound: pairwise disjoint supports of size at most three are all missed
with probability at most `(1 - p ^ 3) ^ K`. -/
private theorem labels_miss_le {ι : Type*} [DecidableEq ι] {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (Q : ι → Finset α) (J : Finset ι) : ∀ S : Finset α, (∀ j ∈ J, Q j ⊆ S) →
    (∀ j ∈ J, (Q j).card ≤ 3) → (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j)) →
    ∑ W ∈ S.powerset, labelsWt p S W * (if ∃ j ∈ J, Q j ⊆ W then (0 : ℝ) else 1)
      ≤ (1 - p ^ 3) ^ J.card := by
  induction J using Finset.induction_on with
  | empty =>
    intro S _ _ _
    simp [labels_sum_wt]
  | insert i J hi ih =>
    intro S hS h3 hd
    have hQi : Q i ⊆ S := hS i (Finset.mem_insert_self _ _)
    have hdi : ∀ j ∈ J, Disjoint (Q j) (Q i) := fun j hj =>
      hd j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)
        (fun h => hi (h ▸ hj))
    have key : ∀ W ∈ S.powerset,
        labelsWt p S W * (if ∃ j ∈ insert i J, Q j ⊆ W then (0 : ℝ) else 1)
        = labelsWt p S W * ((if Q i ⊆ W ∩ Q i then (0 : ℝ) else 1)
            * (if ∃ j ∈ J, Q j ⊆ W \ Q i then (0 : ℝ) else 1)) := by
      intro W _
      have e1 : Q i ⊆ W ∩ Q i ↔ Q i ⊆ W :=
        ⟨fun h => h.trans Finset.inter_subset_left, fun h => Finset.subset_inter h le_rfl⟩
      have e2 : (∃ j ∈ J, Q j ⊆ W \ Q i) ↔ ∃ j ∈ J, Q j ⊆ W :=
        ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.trans Finset.sdiff_subset⟩,
          fun ⟨j, hj, h⟩ => ⟨j, hj, Finset.subset_sdiff.2 ⟨h, hdi j hj⟩⟩⟩
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr (Finset.exists_mem_insert _ _ _) rfl rfl]
      by_cases a1 : Q i ⊆ W <;> by_cases a2 : ∃ j ∈ J, Q j ⊆ W <;> simp [a1, a2]
    rw [Finset.sum_congr rfl key,
      labels_split p hQi (fun U => if Q i ⊆ U then (0 : ℝ) else 1)
        (fun V => if ∃ j ∈ J, Q j ⊆ V then (0 : ℝ) else 1),
      labels_sum_miss_one, Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    have hp3 : p ^ 3 ≤ 1 := pow_le_one₀ h0 h1
    refine mul_le_mul (ih (S \ Q i) ?_ ?_ ?_) ?_ ?_ (pow_nonneg (by linarith) _)
    · exact fun j hj => Finset.subset_sdiff.2 ⟨hS j (Finset.mem_insert_of_mem hj), hdi j hj⟩
    · exact fun j hj => h3 j (Finset.mem_insert_of_mem hj)
    · exact fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    · have := pow_le_pow_of_le_one h0 h1 (h3 i (Finset.mem_insert_self _ _))
      linarith
    · have : p ^ (Q i).card ≤ 1 := pow_le_one₀ h0 h1
      linarith

end Weights

/-! ### Greedy choice of disjoint supports -/

private theorem labels_greedy {ι α : Type*} [DecidableEq ι] [DecidableEq α] (I : Finset ι)
    (Q : ι → Finset α) (hne : ∀ a ∈ I, (Q a).Nonempty) (h3 : ∀ a ∈ I, (Q a).card ≤ 3)
    (h4 : ∀ s, (I.filter fun a => s ∈ Q a).card ≤ 4) :
    ∃ J ⊆ I, (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j)) ∧ I.card ≤ J.card * 12 := by
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image
    (I.powerset.filter fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j))
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hJI, hJd⟩ := Finset.mem_filter.1 hJ
  have hJI := Finset.mem_powerset.1 hJI
  refine ⟨J, hJI, hJd, ?_⟩
  have hcov : I ⊆ J.biUnion fun a => (Q a).biUnion fun s => I.filter fun b => s ∈ Q b := by
    intro b hb
    have : ∃ a ∈ J, ¬ Disjoint (Q a) (Q b) := by
      by_contra hcon
      push Not at hcon
      have hbJ : b ∉ J := fun h => by
        have := hcon b h
        rw [disjoint_self] at this
        exact (hne b hb).ne_empty this
      have hmem : insert b J ∈ I.powerset.filter
          fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Q i) (Q j) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hb hJI), ?_⟩
        intro i hi j hj hij
        rcases Finset.mem_insert.1 hi with hi' | hi' <;>
          rcases Finset.mem_insert.1 hj with hj' | hj'
        · exact absurd (hi'.trans hj'.symm) hij
        · exact hi' ▸ (hcon j hj').symm
        · exact hj' ▸ hcon i hi'
        · exact hJd i hi' j hj' hij
      have := hmax _ hmem
      rw [Finset.card_insert_of_notMem hbJ] at this
      omega
    obtain ⟨a, ha, hab⟩ := this
    obtain ⟨s, hs1, hs2⟩ := Finset.not_disjoint_iff.1 hab
    exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_biUnion.2 ⟨s, hs1, Finset.mem_filter.2 ⟨hb, hs2⟩⟩⟩
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ _ fun a ha => ?_)
  refine (Finset.card_biUnion_le_card_mul _ _ 4 fun s _ => h4 s).trans ?_
  have := h3 a (hJI ha)
  omega

/-! ### Supports of the conflicts of an outside point -/

private theorem labels_supports {S : Finset ℤ} (hs : IsSidon (S : Set ℤ)) {x : ℤ} (hx : x ∉ S) :
    ∃ Q : ℤ → Finset ℤ, ∀ I : Finset ℤ, I = (S.filter fun a => x - a ∈ diffs S) →
      (∀ a ∈ I, (Q a).Nonempty) ∧ (∀ a ∈ I, (Q a).card ≤ 3) ∧ (∀ a ∈ I, Q a ⊆ S) ∧
      (∀ a ∈ I, ∀ W, Q a ⊆ W → ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, b ≠ c ∧ x - a = b - c) ∧
      ∀ s, (I.filter fun a => s ∈ Q a).card ≤ 4 := by
  classical
  have hex : ∀ a : ℤ, ∃ q : ℤ × ℤ, x - a ∈ diffs S →
      q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2 ∧ x - a = q.1 - q.2 := by
    intro a
    by_cases h : x - a ∈ diffs S
    · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
      exact ⟨q, fun _ => ⟨h1, h2, h3, hq'.symm⟩⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose q hq using hex
  refine ⟨fun a => {a, (q a).1, (q a).2}, ?_⟩
  rintro I rfl
  have hI : ∀ a ∈ S.filter (fun a => x - a ∈ diffs S),
      a ∈ S ∧ (q a).1 ∈ S ∧ (q a).2 ∈ S ∧ (q a).1 ≠ (q a).2 ∧ x - a = (q a).1 - (q a).2 :=
    fun a ha => ⟨(Finset.mem_filter.1 ha).1, hq a (Finset.mem_filter.1 ha).2⟩
  generalize S.filter (fun a => x - a ∈ diffs S) = I at hI
  refine ⟨fun a _ => ⟨a, by simp⟩, fun a _ => Finset.card_le_three, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, h3, _, _⟩ := hI a ha
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h1, h2, h3⟩
  · intro a ha W hW
    obtain ⟨_, _, _, h4, h5⟩ := hI a ha
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hW
    exact ⟨a, hW.1, _, hW.2.1, _, hW.2.2, h4, h5⟩
  · intro s
    have c2 : (I.filter fun a => (q a).1 = s).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha a' ha' => ?_
      obtain ⟨haI, has⟩ := Finset.mem_filter.1 ha
      obtain ⟨haI', has'⟩ := Finset.mem_filter.1 ha'
      obtain ⟨h1, h2, h3, _, h5⟩ := hI a haI
      obtain ⟨h1', _, h3', _, h5'⟩ := hI a' haI'
      have hE : a + (q a').2 = a' + (q a).2 := by linarith
      rcases hs (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h3') (Finset.mem_coe.2 h1')
        (Finset.mem_coe.2 h3) hE with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (show x = (q a).1 by linarith) fun h' => hx (h' ▸ h2)
    have c3 : (I.filter fun a => (q a).2 = s).card ≤ 2 := by
      rcases (I.filter fun a => (q a).2 = s).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · rw [h0]; simp
      · refine (Finset.card_le_card (t := {a, (q a).1}) fun a' ha' => ?_).trans Finset.card_le_two
        obtain ⟨haI, has⟩ := Finset.mem_filter.1 ha
        obtain ⟨haI', has'⟩ := Finset.mem_filter.1 ha'
        obtain ⟨h1, h2, h3, _, h5⟩ := hI a haI
        obtain ⟨h1', h2', _, _, h5'⟩ := hI a' haI'
        have hE : a' + (q a').1 = a + (q a).1 := by linarith
        rcases hs (Finset.mem_coe.2 h1') (Finset.mem_coe.2 h2') (Finset.mem_coe.2 h1)
          (Finset.mem_coe.2 h2) hE with ⟨h, _⟩ | ⟨h, _⟩
        · simp [h]
        · simp [h]
    have hsub : (I.filter fun a => s ∈ ({a, (q a).1, (q a).2} : Finset ℤ))
        ⊆ ({s} : Finset ℤ) ∪ ((I.filter fun a => (q a).1 = s) ∪ I.filter fun a => (q a).2 = s) := by
      intro a ha
      obtain ⟨haI, has⟩ := Finset.mem_filter.1 ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at has
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      rcases has with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨haI, h.symm⟩)
      · exact Or.inr (Or.inr ⟨haI, h.symm⟩)
    have u1 := Finset.card_le_card hsub
    have u2 := Finset.card_union_le ({s} : Finset ℤ)
      ((I.filter fun a => (q a).1 = s) ∪ I.filter fun a => (q a).2 = s)
    have u3 := Finset.card_union_le (I.filter fun a => (q a).1 = s) (I.filter fun a => (q a).2 = s)
    rw [Finset.card_singleton] at u2
    change (I.filter fun a => s ∈ ({a, (q a).1, (q a).2} : Finset ℤ)).card ≤ 4
    omega

/-! ### Failure probability for one outside point -/

/-- `W` contains a conflict of `x`. -/
private def LabelsHit (x : ℤ) (W : Finset ℤ) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, b ≠ c ∧ x - a = b - c

open Classical in
private theorem labels_point {m : ℕ} (hm : 1 ≤ m) {S : Finset ℤ} (hs : IsSidon (S : Set ℤ))
    {x : ℤ} (hx : x ∉ S) (hc : m ^ 7 ≤ (S.filter fun a => x - a ∈ diffs S).card) :
    ∑ W ∈ S.powerset, labelsWt (1 / (m : ℝ)) S W * (if LabelsHit x W then (0 : ℝ) else 1)
      ≤ Real.exp (-((m : ℝ) ^ 4 / 12)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have p0 : 0 ≤ 1 / (m : ℝ) := by positivity
  have p1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm'
  obtain ⟨Q, hQ⟩ := labels_supports hs hx
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ _ rfl
  obtain ⟨J, hJI, hJd, hJc⟩ := labels_greedy _ Q q1 q2 q5
  have hK : (m : ℝ) ^ 7 ≤ J.card * 12 := by exact_mod_cast hc.trans hJc
  have hp3 : (1 / (m : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ p0 p1
  calc ∑ W ∈ S.powerset, labelsWt (1 / (m : ℝ)) S W * (if LabelsHit x W then (0 : ℝ) else 1)
      ≤ ∑ W ∈ S.powerset, labelsWt (1 / (m : ℝ)) S W *
          (if ∃ j ∈ J, Q j ⊆ W then (0 : ℝ) else 1) := by
        refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left ?_ (labelsWt_nonneg p0 p1 _ _)
        by_cases h : ∃ j ∈ J, Q j ⊆ W
        · obtain ⟨j, hj, hjW⟩ := h
          have : LabelsHit x W := q4 j (hJI hj) W hjW
          rw [ite_eq_left this]
          split_ifs <;> norm_num
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
    _ ≤ (1 - (1 / (m : ℝ)) ^ 3) ^ J.card :=
        labels_miss_le p0 p1 Q J S (fun j hj => q3 j (hJI hj)) (fun j hj => q2 j (hJI hj)) hJd
    _ ≤ (Real.exp (-(1 / (m : ℝ)) ^ 3)) ^ J.card :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp (J.card * (-(1 / (m : ℝ)) ^ 3)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((m : ℝ) ^ 4 / 12)) := by
        apply Real.exp_le_exp.2
        have e : (m : ℝ) ^ 7 * (1 / (m : ℝ)) ^ 3 = (m : ℝ) ^ 4 := by
          field_simp
        have := mul_le_mul_of_nonneg_right hK (pow_nonneg p0 3)
        rw [e] at this
        linarith

/-! ### The union bound -/

private theorem labels_numeric : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    (m : ℝ) ^ 16 * Real.exp (-((m : ℝ) ^ 4 / 12)) ≤ 1 / 2 := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 4 / 12) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h3 := (h1.comp h2).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 / 12 ^ 4 by positivity))
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 h3
  refine ⟨m₀, fun m hm => ?_⟩
  have := h m hm
  simp only [Function.comp] at this
  have e : (m : ℝ) ^ 16 = 12 ^ 4 * ((m : ℝ) ^ 4 / 12) ^ 4 := by ring
  rw [e, mul_assoc]
  rw [le_div_iff₀ (by positivity)] at this
  linarith

private theorem labels_box_card (m : ℕ) : ((box (m ^ 8)).card : ℝ) = (m : ℝ) ^ 16 := by
  have h : (box (m ^ 8)).card = m ^ 16 := by
    unfold box
    rw [Int.card_Ico, sub_zero, ← Nat.cast_pow, Int.toNat_natCast]
    ring
  rw [h]
  push_cast
  ring

open Classical in
theorem exists_label : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S ⊆ box (m ^ 8), IsSidon (S : Set ℤ) →
    S.card ≤ m ^ 8 → ∃ W, IsLabel m S W := by
  obtain ⟨m₀, hm₀⟩ := labels_numeric
  refine ⟨m₀ + 1, fun m hm S _ hs hcard => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hnum := hm₀ m (by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have p0 : 0 ≤ 1 / (m : ℝ) := by positivity
  have p1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm0]; exact hm'
  by_contra hno
  push Not at hno
  set X := (box (m ^ 8)).filter
    fun x => x ∉ S ∧ m ^ 7 ≤ (S.filter fun a => x - a ∈ diffs S).card with hX
  set w := labelsWt (1 / (m : ℝ)) S with hw
  have hw0 : ∀ W, 0 ≤ w W := labelsWt_nonneg p0 p1 S
  have hM : (0 : ℝ) < 2 * (m : ℝ) ^ 7 + 1 := by positivity
  -- every subset is too large or misses a point
  have hbad : ∀ W ∈ S.powerset, w W ≤ w W * (W.card : ℝ) / (2 * (m : ℝ) ^ 7 + 1)
      + ∑ x ∈ X, w W * (if LabelsHit x W then (0 : ℝ) else 1) := by
    intro W hW
    have hWS := Finset.mem_powerset.1 hW
    have t1 : 0 ≤ w W * (W.card : ℝ) / (2 * (m : ℝ) ^ 7 + 1) :=
      div_nonneg (mul_nonneg (hw0 W) (Nat.cast_nonneg _)) hM.le
    have t2 : ∀ x ∈ X, 0 ≤ w W * (if LabelsHit x W then (0 : ℝ) else 1) := by
      intro x _
      refine mul_nonneg (hw0 W) ?_
      split_ifs <;> norm_num
    by_cases hbig : W.card ≤ 2 * m ^ 7
    · have : ∃ x ∈ X, ¬ LabelsHit x W := by
        by_contra hcon
        push Not at hcon
        exact hno W ⟨hWS, hbig, fun x hx hxS hxc =>
          hcon x (Finset.mem_filter.2 ⟨hx, hxS, hxc⟩)⟩
      obtain ⟨x, hx, hxW⟩ := this
      have := Finset.single_le_sum t2 hx
      rw [ite_eq_right hxW, mul_one] at this
      linarith
    · have hbig' : 2 * (m : ℝ) ^ 7 + 1 ≤ W.card := by
        have : 2 * m ^ 7 + 1 ≤ W.card := by omega
        exact_mod_cast this
      have t3 : w W ≤ w W * (W.card : ℝ) / (2 * (m : ℝ) ^ 7 + 1) := by
        rw [le_div_iff₀ hM]
        exact mul_le_mul_of_nonneg_left hbig' (hw0 W)
      have := Finset.sum_nonneg t2
      linarith
  have hsum := Finset.sum_le_sum hbad
  rw [labels_sum_wt, Finset.sum_add_distrib, ← Finset.sum_div, labels_sum_wt_card,
    Finset.sum_comm] at hsum
  have b1 : 1 / (m : ℝ) * (S.card : ℝ) / (2 * (m : ℝ) ^ 7 + 1) < 1 / 2 := by
    have hc : (S.card : ℝ) ≤ (m : ℝ) ^ 8 := by exact_mod_cast hcard
    have : 1 / (m : ℝ) * (S.card : ℝ) ≤ (m : ℝ) ^ 7 := by
      rw [one_div, inv_mul_le_iff₀ hm0]
      calc (S.card : ℝ) ≤ (m : ℝ) ^ 8 := hc
        _ = m * (m : ℝ) ^ 7 := by ring
    rw [div_lt_iff₀ hM]
    linarith
  have b2 : ∑ x ∈ X, ∑ W ∈ S.powerset, w W * (if LabelsHit x W then (0 : ℝ) else 1) ≤ 1 / 2 := by
    refine (Finset.sum_le_card_nsmul X _ (Real.exp (-((m : ℝ) ^ 4 / 12))) fun x hx => ?_).trans ?_
    · obtain ⟨_, hxS, hxc⟩ := Finset.mem_filter.1 hx
      exact labels_point hm1 hs hxS hxc
    · rw [nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)) hnum
      rw [← labels_box_card]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  linarith

end Erdos530
