import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1_H2_R1

open Erdos235 Erdos854

private theorem adjacent_gap (a b : ℕ) (hab : a < b) (l : List ℕ)
    (hl : l.Pairwise (· < ·)) (ha : a ∈ l) (hb : b ∈ l)
    (hn : ∀ y ∈ l, a < y → y < b → False) :
    b - a ∈ l.zipWith (fun x y => y - x) l.tail := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp ha with rfl | ha
    · have hbt := (List.mem_cons.mp hb).resolve_left hab.ne'
      cases xs with
      | nil => simp at hbt
      | cons y ys =>
        rcases List.mem_cons.mp hbt with rfl | hby
        · exact List.mem_cons_self
        · exact (hn y (by simp) (hx y (by simp)) (List.pairwise_cons.mp hs |>.1 b hby)).elim
    · have hbt := (List.mem_cons.mp hb).resolve_left (hx a ha |>.trans hab).ne'
      have h := ih hs ha hbt (fun y hy => hn y (List.mem_cons_of_mem _ hy))
      cases xs with
      | nil => simp at ha
      | cons y ys => exact List.mem_cons_of_mem _ h

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R1_H2_R1.H2 := by
  intro m t hm ht s ends cover
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset s (fun i => i) m.primeFactors
    (fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)
    (fun _ hi _ hj hij => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr hij)
  let a := m - k % m
  have hr := Nat.mod_lt k (show 0 < m by omega)
  have key (p : ℕ) (hp : p ∈ m.primeFactors) : a + s p ≡ 0 [MOD p] := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have he : k % m ≡ s p [MOD p] := ((Nat.mod_modEq k m).of_dvd hd).trans (hk p hp)
    apply (he.symm.add_left a).trans
    rw [show a + k % m = m from Nat.sub_add_cancel hr.le]
    exact hd.modEq_zero_nat
  have unit (x : ℕ) (hx : x = 0 ∨ x = t) : m.Coprime (a + x) := by
    by_contra h
    obtain ⟨p, hp, hd, hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
    have he := Nat.ModEq.add_left_cancel' a (hd'.modEq_zero_nat.trans (key p hmem).symm)
    rcases hx with rfl | rfl
    · exact (ends p hmem).1 he
    · exact (ends p hmem).2 he
  have inner (y : ℕ) (hy : m.Coprime y) (lo : a < y) (hi : y < a + t) : False := by
    obtain ⟨p, hp, he⟩ := cover (y - a) (by omega) (by omega)
    have hz := (he.add_left a).trans (key p hp)
    rw [Nat.add_sub_of_le lo.le] at hz
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp, Nat.modEq_zero_iff_dvd.mp hz⟩ hy
  have ha : m.Coprime a := by simpa using unit 0 (.inl rfl)
  have hb := unit t (.inr rfl)
  have ne (x : ℕ) (h : m.Coprime x) : x ≠ m := by
    rintro rfl
    simp at h
    omega
  have h1 := ne a ha
  have h2 := ne (a + t) hb
  have bound : a + t < m := by
    by_contra h
    have left : m.Coprime (m - 1) := (Nat.coprime_self_sub_right hm.le).mpr (by simp)
    have right : m.Coprime (m + 1) := Nat.coprime_self_add_right.mpr (by simp)
    have ale : a ≤ m := Nat.sub_le _ _
    by_cases hh : a < m - 1
    · exact inner _ left hh (by omega)
    · exact inner _ right (by omega) (by omega)
  have mem (x : ℕ) : x ∈ coprimeList m ↔ x < m ∧ m.Coprime x := by
    simp [coprimeList]
  apply List.mem_toFinset.mpr
  have h := adjacent_gap a (a + t) (by omega) (coprimeList m)
    (Finset.sortedLT_sort _).pairwise ((mem a).mpr ⟨by omega, ha⟩)
    ((mem _).mpr ⟨bound, hb⟩) (fun y hy => inner y ((mem y).mp hy).2)
  rw [Nat.add_sub_cancel_left] at h
  exact h
