import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2

private lemma fixedLength (C D k : ℕ) (hc : 0 < C) (hd : 0 < D) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ t, 0 < v t) ∧
      (2^a+1)*C*(∏ t, (v t+1)) = 2^(a+1)*D*(∏ t, v t)}.Finite := by
  classical
  by_contra hinf
  let P := fun a : ℕ => ∃ v : Fin k → ℕ, (∀ t, 0 < v t) ∧
      (2^a+1)*C*(∏ t, (v t+1)) = 2^(a+1)*D*(∏ t, v t)
  have hi : (Set.ofPred P).Infinite := hinf
  let a := Nat.nth P
  choose v hv he using (fun n => Nat.nth_mem_of_infinite hi n)
  obtain ⟨i,j,hij,hvij⟩ := (WellQuasiOrdered.pi (fun _ : Fin k => wellQuasiOrdered_le (α := ℕ))) v
  let x := fun n => (2 : ℚ) ^ a n
  let r := fun n => ∏ t, (((v n t : ℚ)+1)/(v n t))
  have eqn (n : ℕ) : (x n+1)*C*r n = x n*2*D := by
    have hh := he n
    rw [pow_succ] at hh
    have hh' : (x n+1)*C*(∏ t, ((v n t : ℚ)+1)) =
        x n*2*D*(∏ t, (v n t : ℚ)) := by unfold x a; exact_mod_cast hh
    have hn : (∏ t, (v n t : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun t _ => by exact_mod_cast (hv n t).ne')
    dsimp only [r]
    rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff hn]
    exact hh'
  have hr : r j ≤ r i := by
    apply Finset.prod_le_prod
    · intro t _
      positivity
    · intro t _
      have ht : (v i t : ℚ) ≤ v j t := by exact_mod_cast hvij t
      have hp (n : ℕ) : (0 : ℚ) < v n t := by exact_mod_cast hv n t
      apply (div_le_div_iff₀ (hp j) (hp i)).2
      linarith
  have hx : x i < x j := pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2)
    (Nat.nth_strictMono hi hij)
  have hxi : 0 < x i := by dsimp [x]; positivity
  have hxj : 0 < x j := by dsimp [x]; positivity
  have hcross := mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ ((x i+1)*(x j+1)*(C : ℚ)))
  have hD : (0 : ℚ) < D := by exact_mod_cast hd
  nlinarith only [hcross, congrArg (fun z : ℚ => (x i+1)*z) (eqn j),
    congrArg (fun z : ℚ => (x j+1)*z) (eqn i), mul_pos (sub_pos.mpr hx) hD]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2.H1 := by
  classical
  intro C D K hc hd
  apply (Set.finite_iUnion (fun k : Fin (K+1) => fixedLength C D k hc hd)).subset
  rintro a ⟨S, hk, hp, he⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  apply Set.mem_iUnion.mpr
  refine ⟨⟨S.card, by omega⟩, fun t => (e t).val, fun t => hp _ (e t).property, ?_⟩
  have prodEq (f : ℕ → ℕ) : (∏ t, f (e t).val) = ∏ p ∈ S, f p := by
    exact (e.prod_comp (fun t => f t.val)).trans (Finset.prod_coe_sort S f)
  simpa only [prodEq (fun n => n+1), prodEq (fun n => n)] using he
