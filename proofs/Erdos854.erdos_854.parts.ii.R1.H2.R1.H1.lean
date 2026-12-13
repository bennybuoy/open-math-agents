import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1_H2_R1

private theorem gap_endpoints (g : ℕ) (L : List ℕ) (hs : L.Pairwise (· ≤ ·))
    (hg : g ∈ L.zipWith (fun a b => b - a) L.tail) :
    ∃ a ∈ L, ∃ b ∈ L, g = b - a ∧ ∀ y ∈ L, y ≤ a ∨ b ≤ y := by
  induction L with
  | nil => simp at hg
  | cons a l ih =>
    cases l with
    | nil => simp at hg
    | cons b l =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hs
      rw [List.tail_cons, List.zipWith_cons_cons, List.mem_cons] at hg
      rcases hg with h | h
      · refine ⟨a, by simp, b, by simp, h, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl le_rfl
        right
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        exact (List.pairwise_cons.mp ht).1 y hy
      · obtain ⟨u, hu, v, hv, he, hn⟩ := ih ht h
        refine ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, he, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inl (ha u hu)
        exact hn y hy

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R1_H2_R1.H1 := by
  intro m hm g hg
  have hs : (Erdos235.coprimeList m).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  obtain ⟨a, ha, b, hb, he, hn⟩ :=
    gap_endpoints g _ hs (List.mem_toFinset.mp hg)
  simp only [Erdos235.coprimeList, Finset.mem_sort, Finset.mem_filter,
    Finset.mem_range] at ha hb hn
  refine ⟨fun _ => m - a, ?_⟩
  intro x hx hxg
  have hnc : ¬ m.Coprime (a + x) := by
    intro hc
    have h := hn (a + x) ⟨by omega, hc⟩
    omega
  obtain ⟨p, hp, hpm, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩, ?_⟩
  apply Nat.ModEq.add_left_cancel' a
  rw [Nat.add_sub_of_le ha.1.le]
  exact (Nat.modEq_zero_iff_dvd.mpr hpx).trans (Nat.modEq_zero_iff_dvd.mpr hpm).symm
