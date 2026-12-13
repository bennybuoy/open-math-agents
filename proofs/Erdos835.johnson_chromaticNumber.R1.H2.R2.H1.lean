import OMAReductions.R_Erdos835_johnson_chromaticNumber_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R1_H2_R2.H1 := by
  classical
  intro k hk _ B sys A hA
  let U := powersetCard k (univ : Finset (Fin (2*k)))
  let f := fun C : Finset (Fin (2*k)) => (if B C then (k : ℤ) + 1 else 0) - 1
  let g := fun S : Finset (Fin (2*k)) => ∑ C ∈ U, if S ⊆ C then f C else 0
  have top (S : Finset (Fin (2*k))) (hs : S.card = k) : g S = f S := by
    unfold g
    rw [sum_eq_single_of_mem S (mem_powersetCard.mpr ⟨subset_univ _, hs⟩), if_pos (Subset.refl _)]
    intro C hc ne
    exact if_neg fun h => ne (eq_of_subset_of_card_le h
      ((mem_powersetCard.mp hc).2.trans hs.symm).le).symm
  -- Count each containing k-set once for each of its points outside S.
  have step (S : Finset (Fin (2*k))) :
      (∑ x ∈ Sᶜ, g (insert x S)) = ((k - S.card : ℕ) : ℤ) * g S := by
    unfold g
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun C hc => ?_
    by_cases h : S ⊆ C
    · have e : Sᶜ.filter (fun x => x ∈ C) = C \ S := by ext; simp [and_comm]
      simp only [insert_subset_iff, h, and_true, if_true, ← sum_filter, e, sum_const,
        nsmul_eq_mul, card_sdiff_of_subset h, (mem_powersetCard.mp hc).2]
    · simp [insert_subset_iff, h]
  have vanish (n : ℕ) (S : Finset (Fin (2*k))) (hs : S.card + 1 + n = k) :
      g S = 0 := by
    induction n generalizing S with
    | zero =>
      obtain ⟨y, ⟨hy, hb⟩, hu⟩ := sys.2 S (by omega)
      have e := step S
      rw [show k - S.card = 1 by omega, Nat.cast_one, one_mul] at e
      rw [← e]
      have eq : (∑ x ∈ Sᶜ, g (insert x S)) =
          ∑ x ∈ Sᶜ, ((if x = y then (k : ℤ) + 1 else 0) - 1) := by
        refine sum_congr rfl fun x hx => ?_
        have ho := mem_compl.mp hx
        rw [top _ (by rw [card_insert_of_notMem ho]; omega)]
        have iffB : B (insert x S) ↔ x = y := ⟨fun b => hu x ⟨ho, b⟩, by rintro rfl; exact hb⟩
        simp [f, iffB]
      rw [eq, sum_sub_distrib, sum_ite_eq', if_pos (mem_compl.mpr hy), sum_const,
        nsmul_eq_mul, card_compl, Fintype.card_fin]
      omega
    | succ n ih =>
      have e := step S
      rw [sum_eq_zero (fun x hx => ih (insert x S) (by
        rw [card_insert_of_notMem (mem_compl.mp hx)]; omega))] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (by omega)
  have ha := sys.1 A hA
  have hac : Aᶜ.card = k := by rw [card_compl, Fintype.card_fin]; omega
  -- Inclusion-exclusion isolates the unique disjoint k-set.
  have identity : (-1 : ℤ)^k * f A = f Aᶜ := by
    calc
      _ = ∑ S ∈ A.powerset, (-1 : ℤ)^S.card * g S := by
        rw [sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl _)), top A ha, ha]
        intro S hs ne
        have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs, ne⟩)
        rw [vanish (k - (S.card + 1)) S (by omega), mul_zero]
      _ = ∑ C ∈ U, (if A ∩ C = ∅ then (1 : ℤ) else 0) * f C := by
        unfold g
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun C _ => ?_
        have e : A.powerset.filter (fun S => S ⊆ C) = (A ∩ C).powerset := by
          ext S
          simp only [mem_filter, mem_powerset]
          exact ⟨fun h => subset_inter h.1 h.2, fun h => ⟨Subset.trans h inter_subset_left, Subset.trans h inter_subset_right⟩⟩
        simp only [mul_ite, mul_zero, ← sum_filter, e, ← sum_mul, sum_powerset_neg_one_pow_card]
      _ = f Aᶜ := by
        rw [sum_eq_single_of_mem Aᶜ (mem_powersetCard.mpr ⟨subset_univ _, hac⟩)]
        · simp
        intro C hc ne
        have hn : A ∩ C ≠ ∅ := by
          intro he
          apply ne
          apply eq_of_subset_of_card_le _ (hac.trans (mem_powersetCard.mp hc).2.symm).le
          exact fun x hx => mem_compl.mpr fun hx' =>
            (notMem_empty x) (he ▸ mem_inter.mpr ⟨hx', hx⟩)
        simp [hn]
  by_contra hn
  have e := congrArg Int.natAbs identity
  simp [f, hA, hn, Int.natAbs_mul, Int.natAbs_pow] at e
  omega
