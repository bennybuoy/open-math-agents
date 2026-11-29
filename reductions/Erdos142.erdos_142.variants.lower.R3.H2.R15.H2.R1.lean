import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15

/-!
A maximal packing of disjoint three-term progressions in a colour class
leaves a three-term-progression-free remainder. Bound the remainder by
quantitative Roth and count the packed triples separately.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1

open Finset Filter

/-- Quantitative Roth at inverse-logarithmic density. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ N : ℕ in atTop,
    ∀ R : Finset ℕ, R ⊆ Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ R) →
      8 * ⌈C * Real.log (N : ℝ)⌉₊ * R.card < N

/-- A packing of disjoint three-term progressions whose union avoids a
longer progression has inverse-logarithmically small packing number. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ C : ℝ, 0 < C → ∀ᶠ N : ℕ in atTop,
    ∀ F : Finset (Finset ℕ), F.biUnion id ⊆ Icc 1 N →
      (↑F : Set (Finset ℕ)).Pairwise Disjoint →
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F.biUnion id) →
      8 * ⌈C * Real.log (N : ℝ)⌉₊ * F.card < N

lemma pack_triples (S : Finset ℕ) :
    ∃ F : Finset (Finset ℕ), F.biUnion id ⊆ S ∧
      (↑F : Set (Finset ℕ)).Pairwise Disjoint ∧
      (∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ({a, a + d, a + 2 * d} : Finset ℕ) ⊆ S \ F.biUnion id := by
  classical
  let families : Finset (Finset (Finset ℕ)) := S.powerset.powerset.filter fun (F : Finset (Finset ℕ)) =>
    (↑F : Set (Finset ℕ)).Pairwise Disjoint ∧
    ∀ T ∈ F, ∃ a d : ℕ, 0 < d ∧ T = {a, a + d, a + 2 * d}
  have hempty : ∅ ∈ families := by simp [families]
  obtain ⟨F, hF, hmax⟩ := families.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hsub, hp, ht⟩ := mem_filter.mp hF
  have hU : F.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨T, hT, hx⟩ := mem_biUnion.mp hx
    exact mem_powerset.mp (mem_powerset.mp hsub hT) hx
  refine ⟨F, hU, hp, ht, ?_⟩
  rintro ⟨a, d, hd, hT⟩
  let T : Finset ℕ := {a, a + d, a + 2 * d}
  have hTS : T ⊆ S := hT.trans sdiff_subset
  have hdis (V) (hV : V ∈ F) : Disjoint T V := by
    refine Finset.disjoint_left.mpr fun x hx hxV => ?_
    exact (mem_sdiff.mp (hT hx)).2 (mem_biUnion.mpr ⟨V, hV, hxV⟩)
  have hnew : T ∉ F := by
    intro h
    have ha : a ∈ T := by simp [T]
    exact Finset.disjoint_left.mp (hdis T h) ha ha
  have hins : insert T F ∈ families := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr hTS)
      (mem_powerset.mp hsub)), ?_, ?_⟩
    · rw [coe_insert]
      exact hp.insert fun V hV _ => ⟨hdis V hV, (hdis V hV).symm⟩
    · intro V hV
      rcases mem_insert.mp hV with rfl | hV
      · exact ⟨a, d, hd, rfl⟩
      · exact ht V hV
  have hbad := hmax _ hins
  simpa [card_insert_of_notMem hnew] using hbad

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15.H2 := by
  classical
  intro hroth hpack k hk C hC
  filter_upwards [hroth C hC, hpack k hk C hC] with N hR hP
  intro c A hA hhalf
  let q := ⌈C * Real.log (N : ℝ)⌉₊
  let fiber (j : Fin q) := A.filter fun x => c x = j
  obtain ⟨j, _, hmax⟩ := (univ : Finset (Fin q)).exists_max_image
    (fun j => (fiber j).card) ⟨c 0, mem_univ _⟩
  have havg : A.card ≤ q * (fiber j).card := by
    calc A.card = ∑ t : Fin q, (fiber t).card :=
          card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ ≤ ∑ _t : Fin q, (fiber j).card := sum_le_sum hmax
      _ = _ := by simp
  have hS : fiber j ⊆ Icc 1 N := (filter_subset _ _).trans hA
  obtain ⟨F, hU, hp, ht, hfree⟩ := pack_triples (fiber j)
  let U := F.biUnion id
  have hleft : 8 * q * ((fiber j) \ U).card < N :=
    hR _ (sdiff_subset.trans hS) hfree
  by_contra hno
  have hsmall : 8 * q * F.card < N := by
    apply hP F (hU.trans hS) hp ht
    rintro ⟨a, d, hd, h⟩
    have hmem (i) (hi : i < k) := mem_filter.mp (hU (h i hi))
    apply hno
    refine ⟨a, d, hd, fun i hi => ⟨(hmem i hi).1, (hmem i hi).2.trans ?_⟩⟩
    simpa using (hmem 0 (by omega)).2.symm
  have hcovered : U.card ≤ 3 * F.card := by
    calc U.card ≤ ∑ T ∈ F, T.card := card_biUnion_le
         _ ≤ ∑ _T ∈ F, 3 := by
           apply sum_le_sum
           intro T hT
           obtain ⟨a, d, _, rfl⟩ := ht T hT
           exact card_le_three
         _ = _ := by simp [Nat.mul_comm]
  have hsize : (fiber j).card ≤ ((fiber j) \ U).card + 3 * F.card := by
    rw [← card_sdiff_add_card_eq_card hU]
    exact Nat.add_le_add_left hcovered _
  have hscaled := Nat.mul_le_mul_left q hsize
  nlinarith only [hleft, hsmall, hscaled, havg, hhalf]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15_H2_R1
