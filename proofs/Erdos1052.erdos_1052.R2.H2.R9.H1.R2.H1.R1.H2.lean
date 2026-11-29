import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1

/-! Finiteness of exponents for successor-ratio products of bounded length. -/
private lemma fixed_length (C D n : ℕ) (hC : 0 < C) (hD : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a+1)*D*(∏ p ∈ S, (1+p)) = (2^a*C)*∏ p ∈ S, p}.Finite := by
  classical
  by_contra hinf
  let A := {a : ℕ | ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a+1)*D*(∏ p ∈ S, (1+p)) = (2^a*C)*∏ p ∈ S, p}
  have : Infinite A := Set.Infinite.to_subtype hinf
  let a := Nat.Subtype.orderIsoOfNat A
  have hw (i : ℕ) := (a i).property
  change ∀ i, ∃ S : Finset ℕ, S.card = n ∧ _ at hw
  choose S card pos eqn using hw
  let e (i : ℕ) : Fin n ≃ ↥(S i) := (Fintype.equivFinOfCardEq (by simpa using card i)).symm
  let v (i : ℕ) (k : Fin n) : ℕ := (e i k).val
  have vp (i k) : 0 < v i k := pos i _ (e i k).property
  let x (i : ℕ) : ℚ := 2 ^ (a i).val
  have xp (i) : 0 < x i := by dsimp [x]; positivity
  let r (p : ℕ) : ℚ := (1 + p) / p
  have ratio (i : ℕ) : (∏ k, r (v i k)) = x i * C / ((x i + 1) * D) := by
    calc
      _ = ∏ p : ↥(S i), r p.val := (e i).prod_comp _
      _ = _ := by
        rw [Finset.prod_coe_sort]
        simp only [r, Finset.prod_div_distrib]
        have h : (x i + 1) * D * (∏ p ∈ S i, (1 + (p : ℚ))) =
            (x i * C) * ∏ p ∈ S i, (p : ℚ) := by
          dsimp [x]
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
            Nat.cast_prod] using congrArg (fun m : ℕ => (m : ℚ)) (eqn i)
        have hp : 0 < ∏ p ∈ S i, (p : ℚ) :=
          Finset.prod_pos fun p hp => by exact_mod_cast pos i p hp
        apply (div_eq_div_iff (ne_of_gt hp) (by have := xp i; positivity)).2
        linarith only [h]
  obtain ⟨i, j, hij, hv⟩ := wellQuasiOrdered_le v
  have hprod : (∏ k, r (v j k)) ≤ ∏ k, r (v i k) := by
    apply Finset.prod_le_prod
    · intro k _
      dsimp [r]
      positivity
    · intro k _
      apply (div_le_div_iff₀ (by exact_mod_cast vp j k) (by exact_mod_cast vp i k)).2
      have h : (v i k : ℚ) ≤ v j k := by exact_mod_cast hv k
      linarith
  have ha : (a i).val < (a j).val := a.strictMono hij
  have hx : x i < x j := pow_lt_pow_right₀ (by norm_num) ha
  rw [ratio, ratio] at hprod
  have hi := xp i
  have hj := xp j
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  have hc : (0 : ℚ) < C := by exact_mod_cast hC
  have h := (div_le_div_iff₀ (by positivity) (by positivity)).1 hprod
  nlinarith only [h, mul_pos (mul_pos hc hd) (sub_pos.mpr hx)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1.H2 := by
  intro C D B hC hD
  apply (Set.Finite.biUnion (Set.finite_le_nat B) (fun n _ => fixed_length C D n hC hD)).subset
  rintro a ⟨S, size, pos, eqn⟩
  exact Set.mem_iUnion₂.mpr ⟨S.card, size, S, rfl, pos, eqn⟩
