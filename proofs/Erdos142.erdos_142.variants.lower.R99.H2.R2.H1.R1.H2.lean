import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1

open Real Finset

private lemma shell_increment (δ : ℝ) (hδ : 0 < δ) (j n : ℕ)
    (hl : 2 ^ j ≤ n) (hu : n < 2 ^ (j+1)) :
    log ((n : ℝ)+2) ^ (1+δ) - log ((n : ℝ)+1) ^ (1+δ) ≤
      ((1+δ) * (2:ℝ)^δ) * ((j:ℝ)+1)^δ / (2:ℝ)^j := by
  let f := fun x : ℝ => log x ^ (1+δ)
  let g := fun x : ℝ => x⁻¹ * (1+δ) * log x ^ δ
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    simpa [f, g] using (hasDerivAt_log hx.ne').rpow_const (p := 1+δ) (Or.inr (by linarith))
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g
    (a := (n:ℝ)+1) (b := (n:ℝ)+2) (by linarith)
    (fun x hx => (hd x (lt_of_lt_of_le (by positivity) hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (lt_trans (by positivity) hx.1))
  have hlow : (2:ℝ)^j ≤ n := by exact_mod_cast hl
  have hupper : (n:ℝ)+1 ≤ (2:ℝ)^(j+1) := by exact_mod_cast hu
  have hp : 1 ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
  have hcp : 0 < c := lt_trans (by positivity : 0 < (n:ℝ)+1) hc.1
  have hcj : c ≤ (2:ℝ)^(j+2) := by
    rw [pow_succ]
    linarith [hc.2]
  have hlog : log c ≤ 2*((j:ℝ)+1) := by
    have h := log_le_log hcp hcj
    rw [log_pow] at h
    push_cast at h
    have htwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (sub_nonneg.mpr htwo)]
  have hr := rpow_le_rpow (log_nonneg (by linarith [hc.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)])) hlog hδ.le
  rw [mul_rpow (by norm_num) (by positivity)] at hr
  have hi : c⁻¹ ≤ ((2:ℝ)^j)⁻¹ := inv_anti₀ (by positivity) (by linarith [hc.1])
  have hc1 : 1 ≤ c := by linarith [hc.1, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hm := mul_le_mul hi hr (rpow_nonneg (log_nonneg hc1) δ) (by positivity)
  have hdif : (n:ℝ)+2-((n:ℝ)+1) = 1 := by ring
  simp only [hdif, div_one, f, g] at he
  rw [← he, div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+δ by linarith)]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1.H2 := by
  intro δ hδ D
  let K := (1+δ)*(2:ℝ)^δ
  let w := fun n : ℕ => log ((n:ℝ)+2)^(1+δ) - log ((n:ℝ)+1)^(1+δ)
  let b := fun j : ℕ => D*K * (1 / ((j:ℝ)+1)^(1+δ))
  refine ⟨|w 0| + ∑' j, b j, ?_⟩
  intro A hA
  have hD : 0 ≤ D := by
    have h := hA 0
    simp at h
    exact le_trans (by positivity) h
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : Summable b := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^(1+δ)) 1).2
      (Real.summable_one_div_nat_rpow.mpr (by linarith))
    simpa [b] using h.mul_left (D*K)
  let S := A.erase 0
  have hf (j : ℕ) : ∑ n ∈ S.filter (fun n => Nat.log 2 n = j), w n ≤ b j := by
    let T := S.filter (fun n => Nat.log 2 n = j)
    have hsub : T ⊆ A ∩ Ico (2^j) (2^(j+1)) := by
      intro n hn
      obtain ⟨hs, rfl⟩ := mem_filter.mp hn
      have hn0 := (mem_erase.mp hs).1
      exact mem_inter.mpr ⟨(mem_erase.mp hs).2, mem_Ico.mpr ⟨Nat.pow_log_le_self _ hn0,
        (Nat.log_lt_iff_lt_pow (by decide) hn0).mp (Nat.lt_succ_self _)⟩⟩
    let M := K*((j:ℝ)+1)^δ/(2:ℝ)^j
    have hM : 0 ≤ M := by dsimp [M]; positivity
    calc
      _ ≤ ∑ n ∈ T, M := sum_le_sum fun n hn => by
        obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_inter.mp (hsub hn)).2
        exact shell_increment δ hδ j n hl hu
      _ = (T.card:ℝ)*M := by simp
      _ ≤ (D*(2:ℝ)^j/((j:ℝ)+1)^(1+2*δ))*M := by
        apply mul_le_mul_of_nonneg_right _ hM
        exact (show (T.card:ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans (hA j)
      _ = b j := by
        have hx : 0 < (j:ℝ)+1 := by positivity
        dsimp [b,M]
        rw [show 1+2*δ = (1+δ)+δ by ring, rpow_add hx]
        field_simp
  have hs : ∑ n ∈ S, w n ≤ ∑' j, b j := by
    rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem (Nat.log 2) hn) w]
    exact (sum_le_sum (fun j _ => hf j)).trans (hb.sum_le_tsum _ (fun j _ => by dsimp [b]; positivity))
  change ∑ n ∈ A, w n ≤ _
  by_cases hz : 0 ∈ A
  · have he := sum_erase_add A w hz
    dsimp [S] at hs
    linarith [le_abs_self (w 0)]
  · simpa [S, erase_eq_of_notMem hz] using hs.trans (le_add_of_nonneg_left (abs_nonneg (w 0)))
