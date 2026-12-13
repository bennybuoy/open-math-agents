import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R2.H1 := by
  intro k a d B C hd hmap hfree s hs hap
  obtain ⟨b, r, hcard, heq⟩ := hap
  let f : ℕ → ℕ := fun x => a + d * x
  have hinj : Function.Injective f := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  apply hfree (f '' s)
  · rintro _ ⟨x, hx, rfl⟩
    exact hmap x (hs hx)
  refine ⟨f b, d * r, ?_, ?_⟩
  · rwa [ENat.card_image_of_injOn hinj.injOn]
  · rw [heq]
    ext y
    constructor
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨n, hn, ?_⟩
      simp only [f, smul_eq_mul]
      ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨b + n • r, ⟨n, hn, rfl⟩, ?_⟩
      simp only [f, smul_eq_mul]
      ring
