import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R3.H1 := by
  intro t ht full
  let x := Nat.findGreatest (fun n => n ^ 3 ∣ t) t
  have hx : 0 < x := Nat.findGreatest_pos.mpr ⟨1, by decide, ht, by simp⟩
  have dx : x ^ 3 ∣ t :=
    Nat.findGreatest_spec (P := fun n => n ^ 3 ∣ t) (m := 1) ht (by simp)
  obtain ⟨a, ha⟩ := dx
  have eq : a * x ^ 3 = t := (mul_comm _ _).trans ha.symm
  have apos : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h, ht.ne'] at ha
  refine ⟨a, x, apos, hx, eq, ?_⟩
  intro p hp
  obtain ⟨pr, da, _⟩ := Nat.mem_primeFactors.mp hp
  have free : ¬ p ^ 3 ∣ a := by
    intro d
    have big : (p * x) ^ 3 ∣ t := by
      rw [mul_pow, ← eq]
      exact mul_dvd_mul d (dvd_refl _)
    have bound : p * x ≤ t :=
      (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_of_dvd ht big)
    have lt : x < p * x := lt_mul_of_one_lt_left hx pr.one_lt
    exact Nat.findGreatest_is_greatest (P := fun n => n ^ 3 ∣ t) lt bound big
  refine ⟨?_, free⟩
  by_contra h
  have dt : p ∣ t := eq ▸ dvd_mul_of_dvd_left da (x ^ 3)
  have cube := full p (Nat.mem_primeFactors.mpr ⟨pr, dt, ht.ne'⟩)
  rw [← eq] at cube
  exact free ((((pr.coprime_iff_not_dvd.mpr h).pow_left 3).pow_right 3).dvd_of_dvd_mul_right cube)
