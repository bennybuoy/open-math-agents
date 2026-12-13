import OMAReductions.R_Erdos853_erdos_853_parts_i_R1

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R2

-- Finite supply of distinct large primes, obtainable by iterating Euclid's theorem.
def H1 : Prop :=
  ∀ d : ℕ, ∃ q : ℕ → ℕ, (∀ i ∈ Finset.Ioo 0 d, (q i).Prime ∧ d < q i) ∧
    Set.Pairwise (↑(Finset.Ioo 0 d) : Set ℕ) (fun i j => Nat.Coprime (q i) (q j))

-- A single simultaneous prime value in a reduced progression for both endpoints.
def H2 : Prop :=
  ∀ k M a : ℕ, 1 ≤ k → 0 < M → Nat.Coprime M a → Nat.Coprime M (a + 2 * k) →
    ∃ p : ℕ, M < p ∧ Nat.ModEq M p a ∧ p.Prime ∧ (p + 2 * k).Prime

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1.H2 := by
  intro supply pairs k hk
  let s := Finset.Ioo 0 (2 * k)
  obtain ⟨q, hq, hcop⟩ := supply (2 * k)
  let M := ∏ i ∈ s, q i
  have hM : 0 < M := Finset.prod_pos fun i hi => (hq i hi).1.pos
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun i => q i - i) q s
    (fun i hi => (hq i hi).1.ne_zero) hcop
  have cover : ∀ i ∈ s, q i ∣ a + i := by
    intro i hi
    have hiq := (Finset.mem_Ioo.mp hi).2.trans (hq i hi).2
    have h := (ha i hi).add_right i
    rw [Nat.sub_add_cancel hiq.le] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (dvd_refl (q i)).modEq_zero_nat)
  have left : Nat.Coprime M a := by
    refine Nat.coprime_prod_left_iff.mpr fun i hi =>
      (hq i hi).1.coprime_iff_not_dvd.mpr fun h => ?_
    obtain ⟨hi0, hid⟩ := Finset.mem_Ioo.mp hi
    exact (hid.trans (hq i hi).2).not_ge (Nat.le_of_dvd hi0 ((Nat.dvd_add_right h).mp (cover i hi)))
  have right : Nat.Coprime M (a + 2 * k) := by
    refine Nat.coprime_prod_left_iff.mpr fun i hi =>
      (hq i hi).1.coprime_iff_not_dvd.mpr fun h => ?_
    have hd := Nat.dvd_sub h (cover i hi)
    rw [Nat.add_sub_add_left] at hd
    have hid := (Finset.mem_Ioo.mp hi).2
    exact ((Nat.sub_le (2 * k) i).trans_lt (hq i hi).2).not_ge
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hid) hd)
  obtain ⟨p, hp, hpa, hprime, hend⟩ := pairs k M a hk hM left right
  refine ⟨p, hprime, hend, ?_⟩
  intro m hm hlt hmp
  let i := m - p
  have hi : i ∈ s := Finset.mem_Ioo.mpr (by dsimp [i]; omega)
  have hdiv : q i ∣ M := Finset.dvd_prod_of_mem q hi
  have hmi : q i ∣ m := by
    have h := (hpa.of_dvd hdiv).add_right i
    rw [show p + i = m by dsimp [i]; omega] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (cover i hi).modEq_zero_nat)
  exact ((Nat.le_of_dvd hM hdiv).trans_lt (hp.trans hm)).ne
    ((Nat.prime_dvd_prime_iff_eq (hq i hi).1 hmp).mp hmi)

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R2
