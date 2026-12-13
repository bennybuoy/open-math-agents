import OMAReductions.R_Erdos422_erdos_422_R2

namespace OMA.R_Erdos422_erdos_422_R2_H2_R1

/-- Eventual linear lower bound. Beyond the threshold, a hit of a value at most
k must occur by time 3k. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ t : ℕ+, ∀ x : ℕ+, t < x → x ≤ 3 * f x

/-- The finite sample through time 3k has arbitrarily large deficits in its
number of distinct outputs at most k. This only tests finite prefixes. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ d : ℕ+, ∃ k : ℕ+,
      (((Finset.Icc 1 (3 * k)).image f).filter (fun y : ℕ+ => y ≤ k)).card +
        (d : ℕ) < (k : ℕ)

/-- A finite set too small to cover (a,b] misses a point of that interval. -/
def H3 : Prop :=
  ∀ (s : Finset ℕ+) (a b : ℕ+), s.card + (a : ℕ) < (b : ℕ) →
    ∃ y : ℕ+, a < y ∧ y ≤ b ∧ y ∉ s

theorem counting : H3 := by
  intro s a b h
  by_contra! hc
  have sub : Finset.Ioc a b ⊆ s := by
    intro y hy
    obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hy
    exact hc y ha hb
  have bound := Finset.card_le_card sub
  rw [PNat.card_Ioc] at bound
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos422_erdos_422_R2.H2 := by
  intro growth deficit count f hf n _
  obtain ⟨t, ht⟩ := growth f hf
  obtain ⟨k, hk⟩ := deficit f hf (max n t)
  obtain ⟨y, hy, hyk, hout⟩ := count _ _ _ hk
  refine ⟨y, ?_, lt_of_le_of_lt (le_max_left n t) hy⟩
  change ∀ x : ℕ+, f x ≠ y
  intro x hx
  have htime : x ≤ 3 * k := by
    by_cases h : t < x
    · exact (ht x h).trans (mul_le_mul_right (hx ▸ hyk : f x ≤ k) 3)
    · have htk := (le_max_right n t).trans (hy.le.trans hyk)
      exact ((le_of_not_gt h).trans htk).trans (le_mul_of_one_le_left' (by decide))
  apply hout
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨x, Finset.mem_Icc.mpr ⟨x.pos, htime⟩, hx⟩, hyk⟩

end OMA.R_Erdos422_erdos_422_R2_H2_R1
