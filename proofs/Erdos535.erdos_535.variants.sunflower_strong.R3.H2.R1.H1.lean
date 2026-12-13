import OMAReductions.R_Erdos535_erdos_535_variants_sunflower_strong_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3_H2_R1.H1 := by
  intro r d A B hd link avoid S sub size
  rintro ⟨e, he, pairs, factors⟩
  have pos : 0 < d := by omega
  have inj : Function.Injective (d * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h
  refine avoid (S.image (d * ·)) ?_ ((Finset.card_image_of_injective S inj).trans size)
    ⟨d * e, Nat.mul_pos pos he, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (link x (sub hx)).1
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have ne : x ≠ y := fun h => hab (congrArg (d * ·) h)
    rw [Nat.gcd_mul_left, pairs hx hy ne]
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hxb, hb⟩ := factors x hx
    have hbd : Nat.Coprime b d :=
      Nat.Coprime.of_dvd_left (hxb.symm ▸ Nat.dvd_mul_left b e) (link x (sub hx)).2
    exact ⟨b, by rw [hxb, Nat.mul_assoc], hbd.mul_right hb⟩
