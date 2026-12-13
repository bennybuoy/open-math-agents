import OMAReductions.R_Erdos976_erdos_976_parts_i_R2_H2_R1

open Polynomial Finset Real

theorem OMA.solution : OMA.R_Erdos976_erdos_976_parts_i_R2_H2_R1.H1 := by
  intro f hf _
  refine ⟨4 * f.natDegree, f.leadingCoeff.natAbs, ?_⟩
  intro n hn
  let P := (Nat.primesLE (2 ^ (n+1))).filter (fun p => 2 ^ n < p)
  let R := fun p : ℕ => (range p).filter (fun m : ℕ => (p : ℤ) ∣ f.eval (m : ℤ))
  have roots_bound (p : ℕ) (hp : p ∈ P) : (R p).card ≤ f.natDegree := by
    obtain ⟨hp', hlt⟩ := mem_filter.mp hp
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE hp'⟩
    let φ := Int.castRingHom (ZMod p)
    have hne : f.map φ ≠ 0 := by
      intro he
      have hz := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) he
      simp only [coeff_map, coeff_zero] at hz
      change (f.leadingCoeff : ZMod p) = 0 at hz
      have hd := Int.natAbs_le_of_dvd_ne_zero
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) (leadingCoeff_ne_zero.mpr hf.ne_zero)
      simp at hd
      exact (hn.trans (Nat.lt_two_pow_self (n := n)).le).not_gt (hlt.trans_le hd)
    let g : ℕ → ZMod p := fun m => φ (m : ℤ)
    have hv (m : ℕ) (hm : m ∈ R p) : (g m).val = m := by
      simpa [g, φ] using ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hm).1)
    have hi : Set.InjOn g ↑(R p) := fun a ha b hb e =>
      (hv a ha).symm.trans ((congrArg ZMod.val e).trans (hv b hb))
    rw [← card_image_of_injOn hi]
    refine le_trans (card_le_degree_of_subset_roots (p := f.map φ) ?_) natDegree_map_le
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp (show x ∈ (R p).image g from hx)
    rw [mem_roots hne, IsRoot.def, show g m = φ (m : ℤ) from rfl, eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (mem_filter.mp hm).2
  have hc : (P.sigma R).card ≤ P.card * f.natDegree := by
    rw [card_sigma]
    simpa using sum_le_sum roots_bound
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hP : (n : ℝ) * P.card ≤ 4 * 2 ^ n := by
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ = ∑ _p ∈ P, log ((2 : ℝ)^n) := by simp [log_pow, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ P, log p := by
        refine sum_le_sum fun p hp => log_le_log (by positivity) ?_
        exact_mod_cast (mem_filter.mp hp).2.le
      _ ≤ Chebyshev.theta (↑(2^(n+1) : ℕ)) := by
        rw [Chebyshev.theta, Nat.floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have h := (mem_filter.mp hp).1
          have hpr := Nat.prime_of_mem_primesLE h
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, Nat.le_of_mem_primesLE h⟩, hpr⟩
        · intro p hp _
          exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
      _ ≤ _ := by
        apply (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
        push_cast
        rw [pow_succ (2 : ℝ) n]
        exact le_of_eq (by ring)
  change (n : ℝ) * (P.sigma R).card ≤ _
  calc
    _ ≤ (n : ℝ) * (P.card * (f.natDegree : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      push_cast
      exact (mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg f.natDegree)).trans_eq (by ring)
