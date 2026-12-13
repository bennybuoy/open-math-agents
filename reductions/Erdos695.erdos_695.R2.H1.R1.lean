import OMAReductions.R_Erdos695_erdos_695_R2

namespace OMA.R_Erdos695_erdos_695_R2_H1_R1

open Finset

-- Sparsity of a single prescribed affine transition, allowing arbitrary intervening steps.
def H1 : Prop := ∀ k A : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ (g : ℕ → ℕ) (j : ℕ), (g j).Prime →
    (∀ t < j, IsGreatest {r : ℕ | r.Prime ∧ r ∣ g (t + 1) - 1} (g t)) →
    A ^ ((range j).filter fun t => g (t+1) = k * g t + 1).card ≤ C * g j

-- Elementary telescoping over just the large jumps.
def H2 : Prop := ∀ (g : ℕ → ℕ) (j D : ℕ), 1 ≤ g 0 →
    (∀ t < j, g t ≤ g (t+1)) → D ^ ((range j).filter fun t => D * g t ≤ g (t+1)).card ≤ g j

lemma cover (g : ℕ → ℕ) (j D : ℕ)
    (h : ∀ t < j, ∃ k : ℕ, g (t+1) = k * g t + 1) :
    j ≤ ((range j).filter fun t => D * g t ≤ g (t+1)).card + ∑ k ∈ range D, ((range j).filter fun t => g (t+1) = k * g t + 1).card := by
  have sub : range j ⊆ ((range j).filter fun t => D * g t ≤ g (t+1)) ∪
      (range D).biUnion (fun k => (range j).filter fun t => g (t+1) = k * g t + 1) := by
    intro t ht
    obtain ⟨k, hk⟩ := h t (mem_range.mp ht)
    rcases lt_or_ge k D with he | he
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_range.mpr he, mem_filter.mpr ⟨ht, hk⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, by
        rw [hk]
        exact (Nat.mul_le_mul_right _ he).trans (Nat.le_succ _)⟩)
  simpa only [card_range] using
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem main : H1 → H2 → OMA.R_Erdos695_erdos_695_R2.H1 := by
  intro sparse telescope B
  let D := B ^ 2
  choose c hc hs using fun k => sparse k (D ^ D)
  let C := 1 + ∑ k ∈ range D, c k
  have hC : 1 ≤ C := Nat.le_add_right _ _
  refine ⟨C, hC, ?_⟩
  intro g j hp hg
  have prime : ∀ t ≤ j, (g t).Prime := by
    intro t ht
    rcases ht.eq_or_lt with rfl | h
    · exact hp
    · exact (hg t h).1.1
  have step : ∀ t < j, ∃ k : ℕ, g (t+1) = k * g t + 1 ∧ g t ≤ g (t+1) := by
    intro t ht
    have hd := (hg t ht).1.2
    have hl := (prime (t+1) ht).one_lt
    have hm := Nat.le_of_dvd (by omega : 0 < g (t+1) - 1) hd
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, ?_, by omega⟩
    rw [mul_comm]
    omega
  have big := telescope g j D (prime 0 (Nat.zero_le _)).one_lt.le
    (fun t ht => (step t ht).choose_spec.2)
  have cov := cover g j D (fun t ht => ⟨_, (step t ht).choose_spec.1⟩)
  by_cases hb : B = 0
  · subst B
    exact (Nat.pow_le_pow_left (Nat.zero_le 1) j).trans (by
      rw [one_pow]
      exact Nat.mul_pos hC hp.pos)
  have hd : 0 < D := pow_pos (Nat.pos_of_ne_zero hb) _
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range D) (fun k => ((range j).filter fun t => g (t+1) = k * g t + 1).card) ⟨0, mem_range.mpr hd⟩
  have bound : j ≤ ((range j).filter fun t => D * g t ≤ g (t+1)).card + D * ((range j).filter fun t => g (t+1) = k * g t + 1).card := by
    refine cov.trans (Nat.add_le_add_left ?_ _)
    simpa using (sum_le_sum hmax : ∑ i ∈ range D, ((range j).filter fun t => g (t+1) = i * g t + 1).card ≤ ∑ _i ∈ range D, ((range j).filter fun t => g (t+1) = k * g t + 1).card)
  have hc' : c k ≤ C := by
    exact (single_le_sum (f := c) (fun i _ => Nat.zero_le _) hk).trans (Nat.le_add_left _ _)
  rcases le_total j (2 * ((range j).filter fun t => D * g t ≤ g (t+1)).card) with h | h
  · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) h).trans (by
      rw [pow_mul]
      exact big.trans (Nat.le_mul_of_pos_left _ hC))
  · have hj : j ≤ 2 * (D * ((range j).filter fun t => g (t+1) = k * g t + 1).card) := by omega
    refine (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) hj).trans ?_
    rw [pow_mul, pow_mul]
    exact (hs k g j hp hg).trans (Nat.mul_le_mul_right _ hc')

end OMA.R_Erdos695_erdos_695_R2_H1_R1
