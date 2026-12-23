import Erdos530.Defs

/-!
# Erdős Problem 530: the lower bound of order `√N`

Every finite set of `N` real numbers contains a Sidon subset with at least `√N / 100` elements.
The order `√N` is due to Komlós, Sulyok and Szemerédi (1975). The argument here is a random
affine map modulo a prime, followed by a deletion step, applied to the Erdős–Turán Sidon set.
-/

namespace Erdos530
open Finset

/-! ### From reals to integers -/

/-- An additive map from the reals to the rationals, injective on `A`, with integer values there. -/
private lemma lower_exists_hom (A : Finset ℝ) :
    ∃ g : ℝ →+ ℚ, Set.InjOn g A ∧ ∀ a ∈ A, ∃ z : ℤ, g a = z := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (M := ℝ)
    (fun p : A.offDiag => p.1.1 - p.1.2) (by
      rintro ⟨p, hp⟩
      exact sub_ne_zero.2 (mem_offDiag.1 hp).2.2)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (A.image f)
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero b.2
  refine ⟨(AddMonoidHom.mulLeft ((b : ℤ) : ℚ)).comp f.toAddMonoidHom, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    have h1 := hf ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hne⟩⟩
    have h2 : ((b : ℤ) : ℚ) * f x = ((b : ℤ) : ℚ) * f y := hxy
    have h3 := mul_left_cancel₀ hb0 h2
    exact h1 (by simp [map_sub, h3])
  · intro a ha
    obtain ⟨z, hz⟩ := hb (f a) (mem_image_of_mem _ ha)
    refine ⟨z, ?_⟩
    have h2 : ((z : ℤ) : ℚ) = (b : ℤ) • f a := by simpa using hz
    rw [h2]
    simp

/-! ### The Erdős–Turán set -/

/-- The Erdős–Turán sequence `2pi + (i² mod p)`. -/
private def lowerET (p i : ℕ) : ℕ := 2 * p * i + i ^ 2 % p

private lemma lowerET_lt {p i : ℕ} (hi : i < p) : lowerET p i < 2 * p ^ 2 := by
  have h1 : i ^ 2 % p < p := Nat.mod_lt _ (by omega)
  have h2 : p * (i + 1) ≤ p * p := Nat.mul_le_mul_left p hi
  unfold lowerET
  nlinarith

private lemma lowerET_sidon {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {i j k l : ℕ}
    (hi : i < p) (hk : k < p) (hl : l < p)
    (h : lowerET p i + lowerET p j = lowerET p k + lowerET p l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hp0 : 0 < p := hp.pos
  have ri := Nat.mod_lt (i ^ 2) hp0
  have rj := Nat.mod_lt (j ^ 2) hp0
  have rk := Nat.mod_lt (k ^ 2) hp0
  have rl := Nat.mod_lt (l ^ 2) hp0
  unfold lowerET at h
  have h' : (i ^ 2 % p + j ^ 2 % p) + 2 * p * (i + j)
      = (k ^ 2 % p + l ^ 2 % p) + 2 * p * (k + l) := by linarith
  have hq := congrArg (· / (2 * p)) h'
  simp only [Nat.add_mul_div_left _ _ (show 0 < 2 * p by omega)] at hq
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add, zero_add] at hq
  have hr : i ^ 2 % p + j ^ 2 % p = k ^ 2 % p + l ^ 2 % p := by
    rw [hq] at h'; omega
  have := Fact.mk hp
  have hr' : ((i : ZMod p) ^ 2 + (j : ZMod p) ^ 2) = (k : ZMod p) ^ 2 + (l : ZMod p) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hr
    simpa [ZMod.natCast_mod] using this
  have hq' : (i : ZMod p) + j = k + l := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hq
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have key : (2 : ZMod p) * (((i : ZMod p) - k) * ((i : ZMod p) - l)) = 0 := by
    have hj' : (j : ZMod p) = k + l - i := by rw [← hq']; ring
    rw [hj'] at hr'
    linear_combination hr'
  have cast_inj : ∀ {x y : ℕ}, x < p → y < p → (x : ZMod p) = y → x = y := by
    intro x y hx hy hxy
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left h2) with h0 | h0
  · left
    have := cast_inj hi hk (sub_eq_zero.1 h0)
    exact ⟨this, by omega⟩
  · right
    have := cast_inj hi hl (sub_eq_zero.1 h0)
    exact ⟨this, by omega⟩

/-! ### A random affine map and deletion -/

section Affine
variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma lower_count_one (U : Finset F) (a : F) :
    ((univ : Finset (F × F)).filter fun ts => ts.1 * a + ts.2 ∈ U).card
      = Fintype.card F * U.card := by
  rw [← card_univ, ← card_product]
  refine card_nbij' (fun ts => (ts.1, ts.1 * a + ts.2)) (fun tu => (tu.1, tu.2 - tu.1 * a))
    ?_ ?_ ?_ ?_
  · intro ts h; simpa using h
  · intro tu h; simpa using h
  · intro ts _; simp
  · intro tu _; simp

private lemma lower_count_two (U : Finset F) {a b : F} (hab : a ≠ b) :
    ((univ : Finset (F × F)).filter fun ts => ts.1 * a + ts.2 ∈ U ∧ ts.1 * b + ts.2 ∈ U).card
      ≤ U.card ^ 2 := by
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun ts => (ts.1 * a + ts.2, ts.1 * b + ts.2)) ?_ ?_
  · intro ts h; simpa using h
  · rintro ⟨t, s⟩ _ ⟨t', s'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : (t - t') * (a - b) = 0 := by linear_combination h1 - h2
    have ht : t = t' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hab))
    subst ht
    simpa using h1

/-- Some affine map sends many elements of `A` into the cells `C i`, at most one to each cell. -/
private lemma lower_affine (A : Finset F) (I : Finset ι) (C : ι → Finset F) (h : ℕ)
    (hC : ∀ i ∈ I, (C i).card = h) (hd : (I : Set ι).PairwiseDisjoint C) :
    ∃ t s : F, ∃ S ⊆ A, (∀ a ∈ S, ∃ i ∈ I, t * a + s ∈ C i) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ i ∈ I, t * a + s ∈ C i → t * b + s ∈ C i → a = b) ∧
      A.card * (Fintype.card F * (I.card * h))
        ≤ Fintype.card F ^ 2 * S.card + A.card ^ 2 * (I.card * h ^ 2) := by
  classical
  let G : F × F → Finset F := fun ts => A.filter fun a => ts.1 * a + ts.2 ∈ I.biUnion C
  let B : F × F → Finset (F × F) := fun ts =>
    A.offDiag.filter fun p => ∃ i ∈ I, ts.1 * p.1 + ts.2 ∈ C i ∧ ts.1 * p.2 + ts.2 ∈ C i
  let S : F × F → Finset F := fun ts => G ts \ (B ts).image Prod.fst
  have hGS : ∀ ts, (G ts).card ≤ (S ts).card + (B ts).card := by
    intro ts
    have h1 : (G ts).card ≤ (S ts).card + ((B ts).image Prod.fst).card :=
      card_le_card_sdiff_add_card
    exact h1.trans (Nat.add_le_add_left card_image_le _)
  have hU : (I.biUnion C).card = I.card * h := by
    rw [card_biUnion hd, sum_congr rfl hC, sum_const, smul_eq_mul]
  have hG : ∑ ts, (G ts).card = A.card * (Fintype.card F * (I.card * h)) := by
    simp only [G, card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl fun a _ => lower_count_one (I.biUnion C) a, sum_const, smul_eq_mul, hU]
  have hB : ∑ ts, (B ts).card ≤ A.card ^ 2 * (I.card * h ^ 2) := by
    simp only [B, card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    have h1 : ∀ p ∈ A.offDiag, ((univ : Finset (F × F)).filter fun ts =>
        ∃ i ∈ I, ts.1 * p.1 + ts.2 ∈ C i ∧ ts.1 * p.2 + ts.2 ∈ C i).card ≤ I.card * h ^ 2 := by
      intro p hp
      have hsub : ((univ : Finset (F × F)).filter fun ts =>
          ∃ i ∈ I, ts.1 * p.1 + ts.2 ∈ C i ∧ ts.1 * p.2 + ts.2 ∈ C i)
          ⊆ I.biUnion fun i => (univ : Finset (F × F)).filter fun ts =>
            ts.1 * p.1 + ts.2 ∈ C i ∧ ts.1 * p.2 + ts.2 ∈ C i := by
        intro ts hts
        simpa using hts
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ (h ^ 2) ?_).trans (by simp)
      intro i hi
      rw [← hC i hi]
      exact lower_count_two (C i) (mem_offDiag.1 hp).2.2
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [offDiag_card, sq]
    exact Nat.sub_le _ _
  obtain ⟨ts, -, hmax⟩ := exists_max_image (univ : Finset (F × F)) (fun ts => (S ts).card)
    univ_nonempty
  refine ⟨ts.1, ts.2, S ts, sdiff_subset.trans (filter_subset _ _), ?_, ?_, ?_⟩
  · intro a ha
    have := (mem_filter.1 (mem_sdiff.1 ha).1).2
    simpa using this
  · intro a ha b hb i hi hai hbi
    by_contra hne
    apply (mem_sdiff.1 ha).2
    have haA := (mem_filter.1 (mem_sdiff.1 ha).1).1
    have hbA := (mem_filter.1 (mem_sdiff.1 hb).1).1
    exact mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_offDiag.2 ⟨haA, hbA, hne⟩, i, hi, hai, hbi⟩, rfl⟩
  · have hS : ∑ ts, (S ts).card ≤ Fintype.card F ^ 2 * (S ts).card := by
      refine (sum_le_card_nsmul _ _ _ hmax).trans ?_
      rw [card_univ, Fintype.card_prod, smul_eq_mul, sq]
    calc A.card * (Fintype.card F * (I.card * h)) = ∑ ts, (G ts).card := hG.symm
      _ ≤ ∑ ts, ((S ts).card + (B ts).card) := sum_le_sum fun ts _ => hGS ts
      _ = ∑ ts, (S ts).card + ∑ ts, (B ts).card := sum_add_distrib
      _ ≤ _ := Nat.add_le_add hS hB

end Affine

/-! ### Integer sets -/

/-- The counting estimate, with cells of length `h`, a prime `q` and the prime `p`. -/
private lemma lower_int_prime (A : Finset ℤ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hA : A.card ≤ p ^ 2) :
    ∃ S ⊆ A, IsSidon (S : Set ℤ) ∧ 7 * A.card ≤ 128 * p * S.card := by
  classical
  have hp0 : 0 < p := hp.pos
  -- the cell length, larger than every difference
  obtain ⟨h, hh0, hh⟩ : ∃ h : ℕ, 0 < h ∧ ∀ a ∈ A, ∀ b ∈ A, |a - b| < h := by
    refine ⟨∑ a ∈ A, ∑ b ∈ A, (a - b).natAbs + 1, Nat.succ_pos _, ?_⟩
    intro a ha b hb
    have h1 : (a - b).natAbs ≤ ∑ b ∈ A, (a - b).natAbs :=
      single_le_sum (f := fun b => (a - b).natAbs) (fun _ _ => Nat.zero_le _) hb
    have h2 : ∑ b ∈ A, (a - b).natAbs ≤ ∑ a ∈ A, ∑ b ∈ A, (a - b).natAbs :=
      single_le_sum (f := fun a => ∑ b ∈ A, (a - b).natAbs) (fun _ _ => Nat.zero_le _) ha
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_succ_of_le (h1.trans h2)
  have hhp : 0 < h * p ^ 2 := by positivity
  obtain ⟨q, hq, hql, hqu⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * (h * p ^ 2)) (by omega)
  have := Fact.mk hq
  have hhq : h ≤ q := by
    have : h * 1 ≤ h * p ^ 2 := Nat.mul_le_mul_left h (Nat.one_le_pow _ _ hp0)
    omega
  have castN : ∀ {x y : ℕ}, x < q → y < q → (x : ZMod q) = y → x = y := by
    intro x y hx hy hxy
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hxy
  have castA : Set.InjOn (Int.cast : ℤ → ZMod q) A := by
    intro a ha b hb hab
    have h1 : (q : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).1 hab
    have h2 : |b - a| < q := (hh b hb a ha).trans_le (by exact_mod_cast hhq)
    have := Int.eq_zero_of_abs_lt_dvd h1 h2
    omega
  -- the cells
  have hval : ∀ {i r : ℕ}, i < p → r < h → 2 * h * lowerET p i + r < 4 * (h * p ^ 2) := by
    intro i r hi hr
    have h1 : 2 * h * (lowerET p i + 1) ≤ 2 * h * (2 * p ^ 2) :=
      Nat.mul_le_mul_left _ (lowerET_lt hi)
    nlinarith
  let C : ℕ → Finset (ZMod q) := fun i =>
    (range h).image fun r => ((2 * h * lowerET p i + r : ℕ) : ZMod q)
  have hCmem : ∀ {i u}, u ∈ C i → ∃ r < h, u = ((2 * h * lowerET p i + r : ℕ) : ZMod q) := by
    intro i u hu
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hu
    exact ⟨r, mem_range.1 hr, rfl⟩
  have hCcard : ∀ i ∈ range p, (C i).card = h := by
    intro i hi
    have hi := mem_range.1 hi
    rw [card_image_of_injOn, card_range]
    intro r hr r' hr' hrr
    have hr := mem_range.1 (mem_coe.1 hr)
    have hr' := mem_range.1 (mem_coe.1 hr')
    have h1 := hval hi hr
    have h2 := hval hi hr'
    have := castN (by omega) (by omega) hrr
    omega
  -- sums of two cell points determine the sum of the two Erdős–Turán numbers
  have hdiv : ∀ {x y r s : ℕ}, r < 2 * h → s < 2 * h → 2 * h * x + r = 2 * h * y + s → x = y := by
    intro x y r s hr hs hxy
    have := congrArg (· / (2 * h)) hxy
    simpa [Nat.mul_add_div (show 0 < 2 * h by omega), Nat.div_eq_of_lt hr,
      Nat.div_eq_of_lt hs] using this
  have hCdisj : ((range p : Finset ℕ) : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hij
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    refine disjoint_left.2 fun u hu hu' => hij ?_
    obtain ⟨r, hr, h1⟩ := hCmem hu
    obtain ⟨r', hr', h2⟩ := hCmem hu'
    have h3 := hval hi hr
    have h4 := hval hj hr'
    have h5 := castN (by omega) (by omega) (h1.symm.trans h2)
    have h6 := hdiv (by omega) (by omega) h5
    rcases lowerET_sidon hp hp2 hi hj hj (by rw [h6]) with h | h <;> exact h.1
  obtain ⟨t, s, S, hSA, hS1, hS2, hS3⟩ :=
    lower_affine (A.image (Int.cast : ℤ → ZMod q)) (range p) C h hCcard hCdisj
  rw [card_image_of_injOn castA, ZMod.card, card_range] at hS3
  let T : Finset ℤ := A.filter fun a => (a : ZMod q) ∈ S
  have hTS : T.image (Int.cast : ℤ → ZMod q) = S := by
    ext u
    constructor
    · intro hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      exact (mem_filter.1 ha).2
    · intro hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hSA hu)
      exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, hu⟩, rfl⟩
  have hTA : T ⊆ A := filter_subset _ _
  have hTcard : T.card = S.card := by
    rw [← hTS, card_image_of_injOn (castA.mono (by exact_mod_cast hTA))]
  refine ⟨T, hTA, ?_, ?_⟩
  · intro a ha b hb c hc d hd habcd
    have ha := mem_filter.1 (mem_coe.1 ha)
    have hb := mem_filter.1 (mem_coe.1 hb)
    have hc := mem_filter.1 (mem_coe.1 hc)
    have hd := mem_filter.1 (mem_coe.1 hd)
    obtain ⟨i, hi, hai⟩ := hS1 _ ha.2
    obtain ⟨j, hj, hbj⟩ := hS1 _ hb.2
    obtain ⟨k, hk, hck⟩ := hS1 _ hc.2
    obtain ⟨l, hl, hdl⟩ := hS1 _ hd.2
    obtain ⟨r1, hr1, e1⟩ := hCmem hai
    obtain ⟨r2, hr2, e2⟩ := hCmem hbj
    obtain ⟨r3, hr3, e3⟩ := hCmem hck
    obtain ⟨r4, hr4, e4⟩ := hCmem hdl
    have hi' := mem_range.1 hi
    have hj' := mem_range.1 hj
    have hk' := mem_range.1 hk
    have hl' := mem_range.1 hl
    have v1 := hval hi' hr1
    have v2 := hval hj' hr2
    have v3 := hval hk' hr3
    have v4 := hval hl' hr4
    have hz : (a : ZMod q) + b = c + d := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) habcd
    have hsum : (((2 * h * lowerET p i + r1) + (2 * h * lowerET p j + r2) : ℕ) : ZMod q)
        = (((2 * h * lowerET p k + r3) + (2 * h * lowerET p l + r4) : ℕ) : ZMod q) := by
      rw [Nat.cast_add, Nat.cast_add (2 * h * lowerET p k + r3), ← e1, ← e2, ← e3, ← e4]
      linear_combination t * hz
    have hN := castN (by omega) (by omega) hsum
    have hET : lowerET p i + lowerET p j = lowerET p k + lowerET p l := by
      refine hdiv (r := r1 + r2) (s := r3 + r4) (by omega) (by omega) ?_
      linarith
    rcases lowerET_sidon hp hp2 hi' hk' hl' hET with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨castA ha.1 hc.1 (hS2 _ ha.2 _ hc.2 _ hi hai hck),
        castA hb.1 hd.1 (hS2 _ hb.2 _ hd.2 _ hj hbj hdl)⟩
    · exact Or.inr ⟨castA ha.1 hd.1 (hS2 _ ha.2 _ hd.2 _ hi hai hdl),
        castA hb.1 hc.1 (hS2 _ hb.2 _ hc.2 _ hj hbj hck)⟩
  · rw [hTcard]
    have hq0 : 0 < q := hq.pos
    -- `8 A² p h² ≤ A p h q`
    have h1 : 8 * (A.card ^ 2 * (p * h ^ 2)) ≤ A.card * (q * (p * h)) := by
      calc 8 * (A.card ^ 2 * (p * h ^ 2)) = A.card * (p * h) * (8 * (h * A.card)) := by ring
        _ ≤ A.card * (p * h) * (8 * (h * p ^ 2)) := by gcongr
        _ ≤ A.card * (p * h) * q := by gcongr
        _ = _ := by ring
    have h2 : 7 * (A.card * (q * (p * h))) ≤ 8 * (q ^ 2 * S.card) := by omega
    have h3 : (q * (p * h)) * (7 * A.card) ≤ (q * (p * h)) * (128 * p * S.card) := by
      calc (q * (p * h)) * (7 * A.card) = 7 * (A.card * (q * (p * h))) := by ring
        _ ≤ 8 * (q ^ 2 * S.card) := h2
        _ = 8 * (q * S.card) * q := by ring
        _ ≤ 8 * (q * S.card) * (2 * (8 * (h * p ^ 2))) := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Every nonempty finite set of `N` integers has a Sidon subset with at least `√N / 100`
elements. -/
private lemma lower_int (A : Finset ℤ) (hA : A.Nonempty) :
    ∃ S ⊆ A, IsSidon (S : Set ℤ) ∧ 1 / 100 * √(A.card : ℝ) ≤ S.card := by
  have hN : 1 ≤ A.card := hA.card_pos
  obtain ⟨p, hp, hpl, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt A.card + 1) (by omega)
  have hs1 : 1 ≤ Nat.sqrt A.card := Nat.sqrt_pos.2 hN
  have hAp : A.card ≤ p ^ 2 := by
    have h1 : A.card < (Nat.sqrt A.card + 1) ^ 2 := Nat.lt_succ_sqrt' _
    exact h1.le.trans (Nat.pow_le_pow_left hpl.le 2)
  obtain ⟨S, hSA, hS, hcard⟩ := lower_int_prime A hp (by omega) hAp
  refine ⟨S, hSA, hS, ?_⟩
  have hx1 : (1 : ℝ) ≤ √(A.card : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have hxs : √(A.card : ℝ) * √(A.card : ℝ) = A.card := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hp4 : (p : ℝ) ≤ 4 * √(A.card : ℝ) := by
    have h1 : ((Nat.sqrt A.card : ℕ) : ℝ) ≤ √(A.card : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h2 : (p : ℝ) ≤ 2 * ((Nat.sqrt A.card : ℕ) + 1) := by exact_mod_cast hpu
    linarith
  have hcard' : (7 : ℝ) * A.card ≤ 128 * p * S.card := by exact_mod_cast hcard
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  generalize √(A.card : ℝ) = x at *
  have h3 : x * (7 * x) ≤ x * (512 * S.card) := by
    have : (p : ℝ) * S.card ≤ 4 * x * S.card := mul_le_mul_of_nonneg_right hp4 hS0
    nlinarith
  have h4 : 7 * x ≤ 512 * S.card := le_of_mul_le_mul_left h3 (by linarith)
  linarith

/-! ### The theorem -/

/-- **Lower bound for Erdős Problem 530.** Every finite set `A` of reals contains a Sidon subset
with at least `c √|A|` elements, for an absolute constant `c > 0`. -/
theorem exists_large_sidon : ∃ c > (0 : ℝ), ∀ A : Finset ℝ, ∃ S ⊆ A,
    IsSidon (S : Set ℝ) ∧ c * √(A.card : ℝ) ≤ S.card := by
  classical
  refine ⟨1 / 100, by norm_num, fun A => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, Subset.rfl, by simp [IsSidon], by simp⟩
  obtain ⟨g, hg, hz⟩ := lower_exists_hom A
  choose! z hz using hz
  have hzinj : Set.InjOn z A := by
    intro a ha b hb hab
    exact hg ha hb (by rw [hz a ha, hz b hb, hab])
  obtain ⟨S, hSA, hS, hcard⟩ := lower_int (A.image z) (hA.image z)
  rw [card_image_of_injOn hzinj] at hcard
  have hTS : (A.filter fun a => z a ∈ S).image z = S := by
    ext u
    constructor
    · intro hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      exact (mem_filter.1 ha).2
    · intro hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hSA hu)
      exact mem_image.2 ⟨a, mem_filter.2 ⟨ha, hu⟩, rfl⟩
  have hTA : (A.filter fun a => z a ∈ S) ⊆ A := filter_subset _ _
  refine ⟨A.filter fun a => z a ∈ S, hTA, ?_, ?_⟩
  · intro a ha b hb c hc d hd h
    have ha := mem_filter.1 (mem_coe.1 ha)
    have hb := mem_filter.1 (mem_coe.1 hb)
    have hc := mem_filter.1 (mem_coe.1 hc)
    have hd := mem_filter.1 (mem_coe.1 hd)
    have h1 : z a + z b = z c + z d := by
      have := congrArg g h
      rw [map_add, map_add, hz a ha.1, hz b hb.1, hz c hc.1, hz d hd.1] at this
      exact_mod_cast this
    rcases hS ha.2 hb.2 hc.2 hd.2 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨hzinj ha.1 hc.1 h2, hzinj hb.1 hd.1 h3⟩
    · exact Or.inr ⟨hzinj ha.1 hd.1 h2, hzinj hb.1 hc.1 h3⟩
  · have hTcard : (A.filter fun a => z a ∈ S).card = S.card := by
      conv_rhs => rw [← hTS]
      exact (card_image_of_injOn (hzinj.mono (coe_subset.2 hTA))).symm
    rw [hTcard]
    exact hcard

end Erdos530
