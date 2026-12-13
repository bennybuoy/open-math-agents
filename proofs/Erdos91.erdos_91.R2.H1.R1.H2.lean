import OMAReductions.R_Erdos91_erdos_91_R2_H1_R1

open EuclideanGeometry Erdos91 Finset
open scoped Classical

private theorem inSpectrum {T : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) : dist a b ∈ distanceSet T :=
  mem_image.mpr ⟨(a,b), mem_offDiag.mpr ⟨ha,hb,hne⟩, rfl⟩

private noncomputable def energy (T : Finset ℝ²) : ℝ :=
  ∑ a ∈ T, ∑ b ∈ T, dist a b ^ 2

private theorem energy_le {A B : Finset ℝ²} (hc : 1 < A.card)
    (hs : distanceSet A = distanceSet B) (hf : DilationEquivSimilar A B) :
    energy B ≤ energy A := by
  obtain ⟨f, hf⟩ := hf
  have inj : Function.Injective f := f.toEquiv.injective
  have im : A.image f = B := by
    apply coe_injective
    rw [coe_image, hf]
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hc
  obtain ⟨r, hr, high⟩ := exists_max_image (distanceSet A) id
    ⟨_, inSpectrum ha hb ne⟩
  obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hr
  obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp huv
  have bound : dist (f u) (f v) ≤ dist u v := by
    apply high
    rw [hs, ← im]
    exact inSpectrum (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) (inj.ne hne)
  rw [Dilation.dist_eq] at bound
  have ratio : (Dilation.ratio f : ℝ) ≤ 1 :=
    le_of_mul_le_mul_right (by simpa using bound) (dist_pos.mpr hne)
  unfold energy
  rw [← im, sum_image inj.injOn]
  apply sum_le_sum
  intro x _
  rw [sum_image inj.injOn]
  apply sum_le_sum
  intro y _
  apply pow_le_pow_left₀ dist_nonneg
  rw [Dilation.dist_eq]
  exact mul_le_of_le_one_left dist_nonneg ratio

private theorem splitEnergy (S : Finset ℝ²) (x : ℝ²) (hx : x ∈ S) :
    energy S = energy (S.erase x) + 2 * ∑ y ∈ S, dist x y ^ 2 := by
  unfold energy
  rw [← add_sum_erase S (fun a => ∑ b ∈ S, dist a b ^ 2) hx]
  have h (a : ℝ²) : (∑ b ∈ S, dist a b ^ 2) =
      dist x a ^ 2 + ∑ b ∈ S.erase x, dist a b ^ 2 := by
    rw [dist_comm x a, add_sum_erase _ (fun b => dist a b ^ 2) hx]
  rw [sum_congr (s₁ := S.erase x) rfl (fun a _ => h a), sum_add_distrib]
  have e := add_sum_erase S (fun b => dist x b ^ 2) hx
  simp only [dist_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add] at e
  rw [e]
  ring

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R2_H1_R1.H2 := by
  intro S hc spec sim
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
  let c := (S.card : ℝ)⁻¹ • ∑ y ∈ S, y
  have formula (x : ℝ²) : (∑ y ∈ S, dist x y ^ 2) =
      S.card * dist x c ^ 2 + (∑ y ∈ S, ‖y‖ ^ 2) - S.card * ‖c‖ ^ 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]
    unfold c
    rw [real_inner_smul_right, inner_sum]
    field_simp
    <;> ring
  have comp (x : ℝ²) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ S) :
      energy (S.erase y) ≤ energy (S.erase x) :=
    energy_le (by rw [card_erase_of_mem hx]; omega)
      ((spec x hx).trans (spec y hy).symm) (sim x hx y hy)
  have circle (x : ℝ²) (hx : x ∈ S) (y : ℝ²) (hy : y ∈ S) :
      dist x c = dist y c := by
    have eq : (S.card : ℝ) * dist x c ^ 2 = S.card * dist y c ^ 2 := by
      linarith [splitEnergy S x hx, splitEnergy S y hy, comp x hx y hy,
        comp y hy x hx, formula x, formula y]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : 2 ≠ 0)).mp
      (mul_left_cancel₀ hn eq)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, x ≠ c := by
    by_cases h : a = c
    · exact ⟨b, hb, h ▸ hab.symm⟩
    · exact ⟨a, ha, h⟩
  have maps : ∀ y ∈ S.erase x, dist y x ∈ distanceSet S := by
    intro y hy
    exact inSpectrum (mem_of_mem_erase hy) hx (mem_erase.mp hy).1
  have bound : (S.erase x).card ≤ 2 * (distanceSet S).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun y => dist y x) maps
    intro d _
    let T := (S.erase x).filter fun y => dist y x = d
    change T.card ≤ 2
    by_contra! ht
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < T.card by omega)
    have info (p : ℝ²) (hp : p ∈ T) : dist p x = d ∧ dist p c = dist x c :=
      ⟨(mem_filter.mp hp).2, circle p (mem_of_mem_erase (mem_filter.mp hp).1) x hx⟩
    have sub : T ⊆ {u,v} := by
      intro p hp
      rw [mem_insert, mem_singleton]
      exact eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hxc huv
        (info u hu).1 (info v hv).1 (info p hp).1
        (info u hu).2 (info v hv).2 (info p hp).2
    have := card_le_card sub
    simp [huv] at this
    omega
  rw [card_erase_of_mem hx] at bound
  unfold distinctDistances
  omega
