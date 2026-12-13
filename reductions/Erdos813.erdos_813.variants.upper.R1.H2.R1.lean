import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1

namespace OMA.R_Erdos813_erdos_813_variants_upper_R1_H2_R1

/-- First moment bound for a finite random graph model on twice the desired
number of vertices. The lists B may overcount the forbidden configurations. -/
def H1 : Prop :=
  ∃ q : ℕ, 3 ≤ q ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 7 ≤ n →
    ∃ k : ℕ, k ^ (2 * q) ≤ C * n ^ (q - 2) ∧
    ∃ m : ℕ, ∃ G : Fin m → SimpleGraph (Fin (2 * n)),
    ∃ B : Fin m → Finset (Finset (Fin (2 * n))),
      (∀ i : Fin m, ∀ S : Finset (Fin (2 * n)),
        ((S.card = 7 ∧ ¬ ∃ t ⊆ S, (G i).IsNClique 3 t) ∨
          (G i).IsNClique (k + 1) S) → S ∈ B i) ∧
      (∑ i : Fin m, (B i).card) < m * (n + 1)

/-- Elementary transversal bound. Deleting one point from each nonempty
hyperedge leaves room for an independent set of size n. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ B : Finset (Finset (Fin (2 * n))), B.card ≤ n →
    ∃ f : Fin n ↪ Fin (2 * n), ∀ S : Finset (Fin n), S.Nonempty → S.map f ∉ B

theorem main : H1 → H2 → OMA.R_Erdos813_erdos_813_variants_upper_R1.H2 := by
  rintro ⟨q, hq, C, hC, model⟩ avoid
  refine ⟨q, hq, C, hC, ?_⟩
  intro n hn
  obtain ⟨k, hk, m, G, B, cover, bound⟩ := model n hn
  have small : ∃ i : Fin m, (B i).card ≤ n := by
    by_contra! h
    apply (not_le.mpr bound)
    calc
      m * (n + 1) = ∑ _i : Fin m, (n + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h i
  obtain ⟨i, hi⟩ := small
  obtain ⟨f, hf⟩ := avoid n (B i) hi
  refine ⟨(G i).comap f, ?_, k, hk, ?_⟩
  · intro S hS
    have tri : ∃ t ⊆ S.map f, (G i).IsNClique 3 t := by
      by_contra h
      exact hf S (Finset.card_pos.mp (by omega)) (cover i _ (.inl ⟨by simp [hS], h⟩))
    obtain ⟨t, ht, hc⟩ := tri
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp ht
    refine ⟨u, hu, ?_, by simpa using hc.card_eq⟩
    intro a ha b hb hab
    exact hc.isClique (Finset.mem_map_of_mem f ha) (Finset.mem_map_of_mem f hb)
      (f.injective.ne hab)
  · intro S hc
    apply hf S (Finset.card_pos.mp (by rw [hc.card_eq]; omega))
    apply cover i
    right
    refine ⟨?_, by simp [hc.card_eq]⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact hc.isClique hx hy (fun e => hab (congrArg f e))

end OMA.R_Erdos813_erdos_813_variants_upper_R1_H2_R1
