import OMAReductions.R_Erdos463_erdos_463_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos463_erdos_463_R1_H2_R2.H1 := by
  classical
  let good (k n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → k < p
  let S (k x : ℕ) := (Finset.Ioc 0 x).filter (good k)
  have mem (k x n : ℕ) : n ∈ S k x ↔ (0 < n ∧ n ≤ x) ∧ good k n := by
    simp [S]
  refine ⟨fun k x => (S k x).card, ⟨?_, ?_⟩, ?_⟩
  all_goals dsimp only
  · intro x
    have h : S 0 x = Finset.Ioc 0 x := by
      ext n
      rw [mem, Finset.mem_Ioc]
      exact and_iff_left (fun p hp _ => hp.pos)
    simp [h]
  · intro k x
    have sub : S (k + 1) x ⊆ S k x := by
      intro n hn
      obtain ⟨hi, hg⟩ := (mem _ _ _).mp hn
      exact (mem _ _ _).mpr ⟨hi, fun p hp hd => Nat.lt_trans (Nat.lt_succ_self k) (hg p hp hd)⟩
    have step (n : ℕ) (hg : good k n) (h : ¬good (k + 1) n) :
        (k + 1).Prime ∧ k + 1 ∣ n := by
      unfold good at h
      push Not at h
      obtain ⟨p, hp, hd, hle⟩ := h
      have := hg p hp hd
      have he : p = k + 1 := by omega
      exact he ▸ And.intro hp hd
    split
    next hk =>
      have count : (S k (x / (k + 1))).card = (S k x \ S (k + 1) x).card := by
        apply Finset.card_bij (fun n _ => n * (k + 1))
        · intro n hn
          obtain ⟨⟨hn, hle⟩, hg⟩ := (mem _ _ _).mp hn
          rw [Finset.mem_sdiff, mem, mem]
          refine ⟨⟨⟨Nat.mul_pos hn hk.pos, (Nat.le_div_iff_mul_le hk.pos).mp hle⟩, ?_⟩, ?_⟩
          · intro p hp hd
            rcases hp.dvd_mul.mp hd with d | d
            · exact hg p hp d
            · rw [(Nat.prime_dvd_prime_iff_eq hp hk).mp d]
              exact Nat.lt_succ_self _
          · exact fun h => (Nat.lt_irrefl _) (h.2 _ hk (dvd_mul_left _ _))
        · intro a _ b _ he
          exact Nat.eq_of_mul_eq_mul_right hk.pos he
        · intro m hm
          rw [Finset.mem_sdiff, mem, mem] at hm
          obtain ⟨⟨hi, hg⟩, h⟩ := hm
          obtain ⟨n, rfl⟩ := (step m hg (fun g => h ⟨hi, g⟩)).2
          rw [Nat.mul_comm] at hi hg ⊢
          refine ⟨n, (mem _ _ _).mpr ⟨⟨?_, (Nat.le_div_iff_mul_le hk.pos).mpr hi.2⟩,
            fun p hp hd => hg p hp (hd.mul_right _)⟩, rfl⟩
          exact Nat.pos_of_ne_zero (by intro he; simp [he] at hi)
      rw [count, Finset.card_sdiff_of_subset sub]
      have := Finset.card_le_card sub
      omega
    next hk =>
      apply congrArg Finset.card
      apply Finset.Subset.antisymm sub
      intro n hn
      rw [mem] at hn ⊢
      exact ⟨hn.1, Classical.byContradiction fun h => hk (step n hn.2 h).1⟩
  · intro a b L ha hab
    have sub : S L a ⊆ S L b := by
      intro n hn
      rw [mem] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans hab⟩, hn.2⟩
    rw [← Finset.card_sdiff_of_subset sub]
    apply congrArg Finset.card
    ext n
    rw [Finset.mem_sdiff, mem, mem, Finset.mem_filter, Finset.mem_Ioc]
    have iffGood : good L n ↔ n = 1 ∨ L + 1 ≤ n.minFac := Nat.le_minFac.symm
    rw [iffGood]
    omega
