import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1

open Finset

private lemma star_bound (m k : ℕ) (B : ℕ → Finset ℕ)
    (hb : ∀ i, B i ⊆ range m)
    (h : ∀ V ∈ (range m).powersetCard k,
      ((range m).filter fun i => V ⊆ B i).card ≤ k) :
    ∑ i ∈ range m, (B i).card.choose k ≤ (m.choose k) * k := by
  classical
  let T := (range m).powersetCard k
  let r := fun i (V : Finset ℕ) => V ⊆ B i
  have he (i : ℕ) : T.bipartiteAbove r i = (B i).powersetCard k := by
    ext V
    simp only [T, bipartiteAbove, mem_filter, mem_powersetCard, r]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨a.1.trans (hb i), a.2⟩, a.1⟩⟩
  calc
    _ = ∑ i ∈ range m, (T.bipartiteAbove r i).card := by simp [he]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _V ∈ T, k := sum_le_sum fun V hV => h V hV
    _ = _ := by simp [T]

private lemma degree_bound (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (d : ℕ → ℕ)
    (h : ∑ i ∈ range m, (d i).choose k ≤ m.choose k * k) :
    (↑(∑ i ∈ range m, d i) : ℝ) ≤
      (2 * k) * (m : ℝ) ^ (2 - 1 / (k : ℝ)) := by
  let x := fun i => d i + 1 - k
  have hsum : ∑ i ∈ range m, x i ^ k ≤ m ^ k * k := calc
    _ ≤ ∑ i ∈ range m, k.factorial * (d i).choose k := by
      apply sum_le_sum
      intro i _
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.pow_sub_le_descFactorial _ _
    _ = _ := (mul_sum ..).symm
    _ ≤ k.factorial * (m.choose k * k) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]; gcongr; exact Nat.descFactorial_le_pow _ _
  have hp : (∑ i ∈ range m, x i) ^ k ≤ m ^ (k-1) * (m ^ k * k) := by
    have hh := pow_sum_le_card_mul_sum_pow (s := range m) (f := x) (fun _ _ => Nat.zero_le _) (k-1)
    rw [Nat.sub_add_cancel hk, card_range] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hsum)
  let t := (m : ℝ) ^ (2 - 1 / (k : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have htk : t ^ k = (m : ℝ) ^ (k-1) * (m : ℝ) ^ k := by
    simp only [t, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ m),
      ← Real.rpow_add (by positivity : (0 : ℝ) < m), Nat.cast_sub hk, Nat.cast_one]
    congr 1
    field_simp
    <;> ring
  have hx : (↑(∑ i ∈ range m, x i) : ℝ) ≤ k * t := by
    apply le_of_pow_le_pow_left₀ (n := k) hk.ne' (by dsimp [t]; positivity)
    rw [mul_pow, htk]
    have hpr : (↑(∑ i ∈ range m, x i) : ℝ)^k ≤ (m : ℝ)^(k-1)*((m : ℝ)^k*k) := by exact_mod_cast hp
    rw [← mul_assoc, mul_comm] at hpr
    exact hpr.trans (by gcongr; exact le_self_pow₀ hk' hk.ne')
  have hmt : (m : ℝ) ≤ t := by
    calc
      _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm' (by have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk'; linarith)
  have hd : ∑ i ∈ range m, d i ≤ (∑ i ∈ range m, x i) + m*k := by
    calc
      _ ≤ ∑ i ∈ range m, (x i + k) := sum_le_sum fun i _ => by dsimp [x]; omega
      _ = _ := by simp [sum_add_distrib]
  have hd' : (↑(∑ i ∈ range m, d i) : ℝ) ≤ ↑(∑ i ∈ range m, x i) + (m : ℝ)*k := by exact_mod_cast hd
  change _ ≤ 2 * (k : ℝ) * t
  nlinarith [mul_le_mul_of_nonneg_left hmt (by positivity : (0:ℝ) ≤ k)]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1.H1 := by
  classical
  intro k hk
  refine ⟨2 * k, by positivity, ?_⟩
  intro m hm A hA hd
  let B := fun i => (range m).filter fun v => m*i+v ∈ A
  by_contra hn
  have hc : ∀ V ∈ (range m).powersetCard k,
      ((range m).filter fun i => V ⊆ B i).card ≤ k := by
    intro V hV
    by_contra! large
    obtain ⟨U, hU, hu⟩ := exists_subset_card_eq large.le
    exact hn ⟨U,V,hu,(mem_powersetCard.mp hV).2,(mem_powersetCard.mp hV).1,
      fun u hu v hv => (mem_filter.mp ((mem_filter.mp (hU hu)).2 hv)).2⟩
  have hb := degree_bound m k hm (by omega) (fun i => (B i).card)
    (star_bound m k B (fun _ => filter_subset ..) hc)
  have hf := sum_card_fiberwise_eq_card_filter A (range m) (fun a => a / m)
  rw [filter_eq_self.mpr (fun a ha => mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
    (mem_range.mp (hA ha))))] at hf
  have he : A.card ≤ ∑ i ∈ range m, (B i).card := by
    rw [← hf]
    apply sum_le_sum
    intro i _
    apply card_le_card_of_injOn (fun a => a % m)
    · intro a ha
      obtain ⟨ha, hi⟩ := mem_filter.mp ha
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
      rwa [← hi, Nat.div_add_mod]
    · intro a ha b hb hab
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      change a % m = b % m at hab
      have hab' := Nat.div_add_mod a m
      have hbb' := Nat.div_add_mod b m
      rw [ha'] at hab'
      rw [hb'] at hbb'
      omega
  exact hd.not_ge (le_trans (by exact_mod_cast he) hb)
