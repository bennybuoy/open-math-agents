import OMAReductions.R_Erdos470_erdos_470_parts_i_R3_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R3_H2_R2.H1 := by
  rintro m p hp fresh ⟨_, s, hs, hsum⟩
  let t := s.filter fun d => p ∣ d
  have restore (d : ℕ) (hd : d ∈ t) : d / p * p = d :=
    Nat.div_mul_cancel (mem_filter.mp hd).2
  refine ⟨s.filter (fun d => ¬ p ∣ d), ?_, t.image (fun d => d / p), ?_, ?_⟩
  · intro d hd
    obtain ⟨hds, hpd⟩ := mem_filter.mp hd
    have cop := (hp.coprime_iff_not_dvd.mpr hpd).symm
    exact Nat.mem_divisors.mpr
      ⟨cop.dvd_of_dvd_mul_right (Nat.mem_properDivisors.mp (hs hds)).1,
       fun h => fresh (h ▸ dvd_zero p)⟩
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hs (mem_filter.mp hd).1)
    rw [← restore d hd] at hdvd hlt
    exact Nat.mem_properDivisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd, Nat.lt_of_mul_lt_mul_right hlt⟩
  · have inj : Set.InjOn (fun d : ℕ => d / p) (↑t : Set ℕ) := by
      intro x hx y hy h
      exact (restore x hx).symm.trans ((congrArg (fun z => z * p) h).trans (restore y hy))
    rw [sum_image inj, mul_comm p, sum_mul, sum_congr rfl restore, add_comm]
    exact (sum_filter_add_sum_filter_not s (fun d => p ∣ d) (fun d => d)).trans hsum
