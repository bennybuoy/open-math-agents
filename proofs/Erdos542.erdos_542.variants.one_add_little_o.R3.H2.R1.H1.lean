import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1.H1 := by
  intro n A hA
  let M := fun a : ℕ => (Finset.Icc 1 n).filter fun m => a ∣ m
  have count (a : ℕ) : (M a).card = n / a := by
    rw [← Nat.card_multiples']
    apply congrArg Finset.card
    ext m
    simp only [M, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  have disj : (A : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro m hm hm'
    obtain ⟨hi, da⟩ := Finset.mem_filter.mp hm
    have db := (Finset.mem_filter.mp hm').2
    obtain ⟨hp, hn⟩ := Finset.mem_Icc.mp hi
    exact (hA.2 ha hb hab).not_ge ((Nat.le_of_dvd hp (Nat.lcm_dvd da db)).trans hn)
  have rest : Erdos542.uncovered n A = Finset.Icc 1 n \ A.biUnion M := by
    ext m
    simp [Erdos542.uncovered, M]
    <;> grind
  have sub : A.biUnion M ⊆ Finset.Icc 1 n := by
    intro m hm
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hm
    exact (Finset.mem_filter.mp ha).1
  simp_rw [← count]
  rw [← Finset.card_biUnion disj, rest, add_comm, Finset.card_sdiff_add_card_eq_card sub]
  simp
