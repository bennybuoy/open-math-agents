import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1
  intro peel n b k v hv
  induction k generalizing n b with
  | zero =>
    intro h
    change n = v at h
    exact ⟨∅, by simp, by simpa using h⟩
  | succ k ih =>
    intro h
    rw [Function.iterate_succ_apply] at h
    let S := n.primeFactors \ {2,3,139}
    let p := S.sup id
    by_cases hz : p = 0
    · have fixed : peel (n,b) = (n,b) := by
        change (if p = 0 then _ else _) = _
        rw [if_pos hz]
      exact ih n b (fixed ▸ h)
    by_cases good : p < b ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    · have step : peel (n,b) = (n / p * (p+1), p) := by
        change (if p = 0 then _ else if _ then _ else _) = _
        rw [if_neg hz, if_pos good]
      rw [step] at h
      obtain ⟨P, hP, balance⟩ := ih _ _ h
      have ne : S.Nonempty := by
        by_contra! empty
        apply hz
        simp [p, empty]
      obtain ⟨q, hq, eq⟩ := Finset.exists_mem_eq_sup S ne id
      have hp : p ∈ S := by simpa [p, eq] using hq
      obtain ⟨factor, excluded⟩ := Finset.mem_sdiff.mp hp
      have prime := Nat.prime_of_mem_primeFactors factor
      have divides := Nat.dvd_of_mem_primeFactors factor
      have fresh : p ∉ P := fun mem => (lt_irrefl p) (hP p mem).2.1
      refine ⟨insert p P, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | mem
        · refine ⟨prime, good.1, ?_⟩
          have banned := good.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at excluded banned ⊢
          tauto
        · obtain ⟨pr, lt, ok⟩ := hP r mem
          exact ⟨pr, lt_trans lt good.1, ok⟩
      · simp only [Finset.prod_insert fresh]
        calc
          _ = (n / p * p) * ((p+1) * ∏ r ∈ P, (r+1)) := by rw [Nat.div_mul_cancel divides]
          _ = (n / p * (p+1) * ∏ r ∈ P, (r+1)) * p := by ring
          _ = _ := by rw [balance]; ring
    · have step : peel (n,b) = (0,0) := by
        change (if p = 0 then _ else if _ then _ else _) = _
        rw [if_neg hz, if_neg good]
      have fixed : peel (0,0) = (0,0) := by simp [peel]
      rw [step, Function.iterate_fixed fixed] at h
      exact False.elim (hv.ne' h.symm)
