import OMAReductions.R_Erdos949_erdos_949_R2_H1_R1

open Cardinal

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R2_H1_R1.H1 := by
  intro S B X hB hX cover κ hκ
  by_contra! bound
  let F (p : B × B) := {x : ℝ | p.1.val + x ∈ S ∧ p.2.val - x ∈ S}
  have small (p : B × B) : #(F p) ≤ κ := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    have sub : (fun x : ℝ => a + x) '' F (⟨a, ha⟩, ⟨b, hb⟩) ⊆
        {y : ℝ | y ∈ S ∧ a + b - y ∈ S} := by
      rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
      refine ⟨hx, ?_⟩
      rw [show a + b - (a + x) = b - x by ring]
      exact hy
    have h := (mk_le_mk_of_subset sub).trans (bound a ha b hb)
    rwa [mk_image_eq (add_right_injective a)] at h
  have sub : X ⊆ ⋃ p, F p := by
    intro x hx
    obtain ⟨a, ha, b, hb, hax, hbx⟩ := cover x hx
    exact Set.mem_iUnion.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), hax, hbx⟩
  have pairs : #(B × B) < 𝔠 := by
    simpa only [mk_prod, lift_id] using mul_lt_of_lt aleph0_le_continuum hB hB
  have h := ((mk_le_mk_of_subset sub).trans (mk_iUnion_le F)).trans_lt
    (mul_lt_of_lt aleph0_le_continuum pairs ((ciSup_le' small).trans_lt hκ))
  exact h.ne hX
