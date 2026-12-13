import OMAReductions.R_Erdos963_erdos_963_variants_positive_R2

namespace OMA.R_Erdos963_erdos_963_variants_positive_R2_H2_R1

open Finset Module

def H1 : Prop :=
  ∀ S : Finset ℝ, ∃ f : ℝ →ₗ[ℚ] ℚ, StrictMonoOn f (S : Set ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ A : Finset ℚ, (∀ a ∈ A, 0 < a) → A.card = 2 ^ k →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℚ)

lemma rational_projection : H1 := by
  classical
  intro S
  let ι := Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Basis ι ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  have hc (x : ℝ) : Continuous (fun g : ι → ℝ => b.constr ℚ g x) := by
    simp only [Basis.constr_apply, Finsupp.sum]
    fun_prop
  let U := {g : ι → ℝ | StrictMonoOn (b.constr ℚ g) (S : Set ℝ)}
  have ho : IsOpen U := by
    simp only [U, StrictMonoOn, Set.setOf_forall]
    exact isOpen_biInter_finset fun x _ => isOpen_biInter_finset fun y _ =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (hc x) (hc y)
  have hb : b.constr ℚ (fun i => b i) = LinearMap.id := by
    apply b.ext
    intro i
    simp
  have hn : U.Nonempty := by
    refine ⟨fun i => b i, ?_⟩
    simp only [U, Set.mem_setOf_eq, hb]
    exact fun _ _ _ _ h => h
  have hd : DenseRange (Pi.map fun _ : ι => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_, hg, g, rfl⟩ := Dense.inter_open_nonempty hd _ ho hn
  refine ⟨b.constr ℚ g, ?_⟩
  have he (x : ℝ) : b.constr ℚ (Pi.map (fun _ : ι => ((↑) : ℚ → ℝ)) g) x =
      ((b.constr ℚ g x : ℚ) : ℝ) := by
    simp [Basis.constr_apply, Finsupp.sum, Pi.map, Rat.smul_def]
  intro x hx y hy h
  have hlt := hg hx hy h
  rw [he, he] at hlt
  exact_mod_cast hlt

theorem main : H1 → H2 → OMA.R_Erdos963_erdos_963_variants_positive_R2.H2 := by
  classical
  intro h1 h2 A hp hn
  let k := Nat.log 2 A.card
  have hk : 6 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq (Nat.pow_log_le_self 2 (by omega : A.card ≠ 0))
  obtain ⟨f, hf⟩ := h1 (insert 0 S)
  have hi : Set.InjOn f (S : Set ℝ) :=
    hf.injOn.mono (coe_subset.2 (subset_insert _ _))
  have pos : ∀ a ∈ S.image f, 0 < a := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    simpa using hf (mem_insert_self 0 S) (mem_insert_of_mem hx) (hp x (hs hx))
  obtain ⟨C, hc, hsize, hd⟩ := h2 k hk _ pos ((card_image_iff.mpr hi).trans hcard)
  let B := S.filter fun x => f x ∈ C
  have hb : B ⊆ S := filter_subset _ _
  have he : B.image f = C := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hc hy)
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, hy⟩, rfl⟩
  refine ⟨B, hb.trans hs, hsize.trans (by rw [← he]; exact card_image_le), ?_⟩
  intro t ht u hu h
  rw [Set.mem_setOf_eq, coe_subset] at ht hu
  have eq : t.image f = u.image f := by
    apply hd
    · rw [Set.mem_setOf_eq, coe_subset, ← he]
      exact image_mono f ht
    · rw [Set.mem_setOf_eq, coe_subset, ← he]
      exact image_mono f hu
    · change ∑ x ∈ t.image f, x = ∑ x ∈ u.image f, x
      rw [sum_image (hi.mono (coe_subset.2 (ht.trans hb))),
          sum_image (hi.mono (coe_subset.2 (hu.trans hb)))]
      simpa only [map_sum] using congrArg f h
  exact image_injOn_powerset_of_injOn hi (mem_powerset.2 (ht.trans hb)) (mem_powerset.2 (hu.trans hb)) eq

end OMA.R_Erdos963_erdos_963_variants_positive_R2_H2_R1
