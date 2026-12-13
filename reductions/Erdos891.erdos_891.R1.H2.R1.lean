import OMAReductions.R_Erdos891_erdos_891_R1

namespace OMA.R_Erdos891_erdos_891_R1_H2_R1

open Finset Filter

-- Division with remainder locates the multiple in a block of length M.
def H1 : Prop :=
  ∀ M n : ℕ, 0 < M → ∃ a t : ℕ, a < M ∧ n + a = M * t

-- For each fixed position a of the primorial multiple, only smooth
-- multipliers need to be studied. The witness lies strictly off the multiple.
def H2 : Prop :=
  ∀ P : ℕ, P.Prime →
    let S := (Icc 1 P).filter Nat.Prime
    let M := ∏ p ∈ S, p
    2 ≤ S.card → ∀ a : ℕ, a < M → ∀ᶠ t : ℕ in atTop,
      t.primeFactors ⊆ S →
        (∃ d : ℕ, 0 < d ∧ d ≤ a ∧ S.card < (M * t - d).primeFactors.card) ∨
        (∃ d : ℕ, 0 < d ∧ a + d < M ∧ S.card < (M * t + d).primeFactors.card)

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_R1.H2 := by
  intro locate smooth k P hk hp hc
  let S := (Icc 1 P).filter Nat.Prime
  let M := ∏ p ∈ S, p
  change S.card = k at hc
  subst k
  have hm : 0 < M := Finset.prod_pos fun p h => (mem_filter.mp h).2.pos
  have uniform := (Filter.eventually_all_finset (range M)).2
    (fun a ha => smooth P hp hk a (mem_range.mp ha))
  obtain ⟨T, hT⟩ := eventually_atTop.1 uniform
  refine ⟨M * T + 1, ?_⟩
  intro n hn
  obtain ⟨a, t, ha, he⟩ := locate M n hm
  have ht : T ≤ t := by
    by_contra! h
    have := Nat.mul_le_mul_left M h.le
    omega
  by_cases rich : S.card < (n + a).primeFactors.card
  · exact ⟨a, ha, rich⟩
  have sub : S ⊆ (n + a).primeFactors := by
    intro p h
    apply Nat.mem_primeFactors.mpr
    refine ⟨(mem_filter.mp h).2, ?_, by omega⟩
    rw [he]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q : ℕ => q) h) t
  have eq := Finset.eq_of_subset_of_card_le sub (le_of_not_gt rich)
  have small : t.primeFactors ⊆ S := by
    intro p h
    rw [eq]
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primeFactors.mpr ⟨pr, he.symm ▸ dvd_mul_of_dvd_right dv M, by omega⟩
  rcases hT t ht a (mem_range.mpr ha) small with ⟨d, hd, da, big⟩ | ⟨d, hd, da, big⟩
  · refine ⟨a - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha, ?_⟩
    rwa [show n + (a - d) = M * t - d by omega]
  · refine ⟨a + d, da, ?_⟩
    rwa [← Nat.add_assoc, he]

end OMA.R_Erdos891_erdos_891_R1_H2_R1
