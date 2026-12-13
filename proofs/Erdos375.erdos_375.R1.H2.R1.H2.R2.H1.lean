import OMAReductions.R_Erdos375_erdos_375_R1_H2_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H2_R1_H2_R2.H1 := by
  intro F J bad small x hx
  let D := J.erase x
  have hall (S : Finset ↥D) : S.card ≤ (S.biUnion fun i => F i.val).card := by
    have sub : S.image Subtype.val ⊆ D := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.property
    have h := small _ (show S.image Subtype.val ⊂ J from
      ⟨sub.trans (erase_subset _ _), fun h => notMem_erase x J (sub (h hx))⟩)
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at h
    exact h
  obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun i : ↥D => F i.val)).mp hall
  let f (i : ℕ) := if hi : i ∈ D then g ⟨i, hi⟩ else 0
  have hf (i : ℕ) (hi : i ∈ D) : f i = g ⟨i, hi⟩ := dif_pos hi
  have hinj : Set.InjOn f ↑D := by
    intro i hi j hj e
    rw [hf i hi, hf j hj] at e
    exact congrArg Subtype.val (inj e)
  have mem (i : ℕ) (hi : i ∈ D) : f i ∈ F i := by
    rw [hf i hi]
    exact hg ⟨i, hi⟩
  refine ⟨f, hinj, mem, eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨i, (mem_erase.mp hi).2, mem i hi⟩
  · rw [card_image_of_injOn hinj, card_erase_of_mem hx]
    omega
