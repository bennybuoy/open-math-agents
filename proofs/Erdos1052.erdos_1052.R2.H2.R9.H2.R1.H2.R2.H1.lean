import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2

/-! Large least odd factors occur in at most one shift. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H1 := by
  intro a c S hc primes balance f x hx y hy equal
  obtain ⟨hxS, hlarge⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, _⟩ := Finset.mem_filter.mp hy
  by_contra hne
  let q := f x
  have htwo : 2 < q := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hcore : c < q := lt_of_le_of_lt (le_max_right _ _) hlarge
  have prime : q.Prime := by
    apply Nat.minFac_prime
    intro e
    change 2 < (ordCompl[2] (1+x)).minFac at htwo
    simp [e] at htwo
  have shift (t : ℕ) : f t ∣ 1+t :=
    (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd _ _)
  have dx : q ∣ 1+x := shift x
  have dy : q ∣ 1+y := by
    change f x ∣ 1+y
    rw [equal]
    exact shift y
  have pair : q*q ∣ ∏ t ∈ S, (1+t) := by
    have hy' := Finset.mem_erase.mpr ⟨Ne.symm hne, hyS⟩
    rw [← Finset.mul_prod_erase S (fun t => 1+t) hxS]
    exact Nat.mul_dvd_mul dx (dy.trans (Finset.dvd_prod_of_mem _ hy'))
  have copTwo : q.Coprime 2 :=
    (Nat.coprime_primes prime Nat.prime_two).mpr (by omega)
  have copCore : q.Coprime c := prime.coprime_iff_not_dvd.mpr fun d =>
    hcore.not_ge (Nat.le_of_dvd hc d)
  have cop := (copTwo.pow_right (a+1)).mul_right copCore
  have repeatD : q*q ∣ ∏ t ∈ S, t :=
    (cop.mul_left cop).dvd_of_dvd_mul_left (pair.trans balance)
  have sq : Squarefree (∏ t ∈ S, t) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp r hr ne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (primes p hp) (primes r hr)).mpr ne))
      (fun p hp => (primes p hp).squarefree)
  exact Nat.squarefree_iff_prime_squarefree.mp sq q prime repeatD
