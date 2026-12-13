import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R3

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R3.H1 := by
  intro S p hp cap
  let T := S.erase p
  refine ⟨NonCollinearFor.subset (fun _ h => Finset.mem_of_mem_erase h) cap, ?_⟩
  let D := fun (U : Finset ℝ²) (b : ℝ²) => U.filter fun a =>
    a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (U : Set ℝ²)
  let d := fun (U : Finset ℝ²) (b : ℝ²) => ((D U b).card : ℝ)
  have step (b : ℝ²) (hb : b ∈ T) :
      d S b ≤ d T b + (if b ∈ D S p then (3 : ℝ) else 0) := by
    obtain ⟨hbp, hbs⟩ := Finset.mem_erase.mp hb
    let A := D S b \ D T b
    have lost (a : ℝ²) (ha : a ∈ A) :
        b ∈ D S p ∧ a ∈ line[ℝ, b, p] ∧ a ∈ S ∧ a ≠ b := by
      obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨has, hab, hl⟩ := Finset.mem_filter.mp hs
      have hpl : p ∈ line[ℝ, a, b] := by
        by_contra hn
        have hap : a ≠ p := fun e => hn (e ▸ left_mem_affineSpan_pair ℝ a b)
        apply ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hap, has⟩, hab,
          ⟨a, Finset.mem_erase.mpr ⟨hap, has⟩, b, hb, hab, rfl⟩, ?_⟩
        have he : (↑line[ℝ, a, b] : Set ℝ²) ∩ ↑T = (↑line[ℝ, a, b] : Set ℝ²) ∩ ↑S := by
          ext x
          exact ⟨fun h => ⟨h.1, Finset.mem_of_mem_erase h.2⟩,
            fun h => ⟨h.1, Finset.mem_erase.mpr ⟨fun e => hn (e ▸ h.1), h.2⟩⟩⟩
        rw [he]
        exact hl.2
      have he := affineSpan_pair_eq_of_mem_of_mem_of_ne
        (right_mem_affineSpan_pair ℝ a b) hpl hbp
      refine ⟨Finset.mem_filter.mpr ⟨hbs, hbp, he.symm ▸ hl⟩, ?_, has, hab⟩
      rw [he]
      exact left_mem_affineSpan_pair ℝ a b
    have bound : (A.card : ℝ) ≤ if b ∈ D S p then 3 else 0 := by
      split
      next h =>
        let L := (↑line[ℝ, b, p] : Set ℝ²) ∩ ↑S
        have hc : L.ncard = 4 := (Finset.mem_filter.mp h).2.2.2
        have hm : b ∈ L := ⟨left_mem_affineSpan_pair ℝ b p, hbs⟩
        have sub : (A : Set ℝ²) ⊆ L \ {b} := by
          intro a ha
          obtain ⟨_, haL, has, hab⟩ := lost a ha
          exact ⟨⟨haL, has⟩, hab⟩
        have hle := Set.ncard_le_ncard sub ((S.finite_toSet.inter_of_right _).diff)
        rw [Set.ncard_coe_finset, Set.ncard_sdiff_singleton_of_mem hm, hc] at hle
        exact_mod_cast (show A.card ≤ 3 from hle)
      next h =>
        have he : A = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => h (lost a ha).1
        simp [he]
    have hle : (D S b).card ≤ (D T b).card + A.card := by
      rw [Nat.add_comm]
      exact Finset.card_le_card_sdiff_add_card
    have hr : d S b ≤ d T b + (A.card : ℝ) := by unfold d; exact_mod_cast hle
    exact hr.trans (add_le_add_right bound _)
  have sub : D S p ⊆ T := by
    intro b hb
    obtain ⟨hs, hn, _⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_erase.mpr ⟨hn, hs⟩
  have he : T.filter (fun b => b ∈ D S p) = D S p := by
    ext b
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨sub h, h⟩⟩
  have h := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul] at h
  change (∑ b ∈ S, d S b) ≤ (∑ b ∈ T, d T b) + 4 * d S p
  rw [← Finset.sum_erase_add _ _ hp]
  change (∑ b ∈ T, d S b) + d S p ≤ _
  change (∑ b ∈ T, d S b) ≤ (∑ b ∈ T, d T b) + d S p * 3 at h
  linarith
