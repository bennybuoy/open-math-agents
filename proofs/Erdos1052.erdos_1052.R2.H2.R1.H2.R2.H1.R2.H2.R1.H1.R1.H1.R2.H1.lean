import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R2

open scoped BigOperators
open Relation

private lemma path_le {E : ℕ → ℕ → Prop} (inc : ∀ {x y}, E x y → x < y)
    {x y} (h : ReflTransGen E x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ edge ih => exact ih.trans (inc edge).le

private lemma same_branch {E : ℕ → ℕ → Prop} (inc : ∀ {x y}, E x y → x < y)
    (uniq : ∀ {x y z}, E x y → E x z → y = z)
    {r x p q} (hp : ReflTransGen E x p) (ep : E p r)
    (hq : ReflTransGen E x q) (eqr : E q r) : p = q := by
  induction hp using ReflTransGen.head_induction_on with
  | refl =>
    rcases hq.cases_head with h | ⟨c, hc, hpath⟩
    · exact h
    · have := uniq ep hc
      have := path_le inc hpath
      have := inc eqr
      omega
  | head edge rest ih =>
    rcases hq.cases_head with h | ⟨c, hc, hpath⟩
    · subst q
      have := uniq edge eqr
      have := path_le inc rest
      have := inc ep
      omega
    · cases uniq hc edge
      exact ih hpath

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R2.H1 := by
  classical
  intro a e u S ha he hs bal r hr
  let E := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1
  have oddS (p) (hp : p ∈ S) : p ≠ 2 := by
    rintro rfl
    exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have uniq : ∀ {p y z}, E p y → E p z → y = z := by
    intro p y z hy hz
    obtain ⟨hp, hyS, _, hpy⟩ := hy
    obtain ⟨_, hzS, _, hpz⟩ := hz
    by_contra hne
    have hd : p * p ∣ ∏ t ∈ S, (1 + t) := by
      rw [← Finset.mul_prod_erase S _ hyS]
      apply Nat.mul_dvd_mul (by simpa [add_comm] using hpy)
      exact (show p ∣ 1 + z by simpa [add_comm] using hpz).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hzS⟩))
    have hfull := dvd_mul_of_dvd_right hd u
    rw [bal, ← Finset.mul_prod_erase S (fun t => t) hp] at hfull
    have hp' := (hs p hp).1
    have hc : p ∣ (2 * (2 ^ a * 3 ^ e)) * ∏ t ∈ S.erase p, t := by
      apply Nat.dvd_of_mul_dvd_mul_left hp'.pos
      simpa only [id_eq, mul_left_comm, mul_assoc, mul_comm] using hfull
    rcases hp'.dvd_mul.mp hc with hb | ht
    · rcases hp'.dvd_mul.mp hb with h2 | hbase
      · exact oddS p hp ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp'.ne_one)
      · exact (hs p hp).2 hbase
    · obtain ⟨t, ht, hpt⟩ := (hp'.prime.dvd_finsetProd_iff _).mp ht
      obtain ⟨hne', htS⟩ := Finset.mem_erase.mp ht
      exact hne' (((Nat.dvd_prime (hs t htS).1).mp hpt).resolve_left hp'.ne_one).symm
  have reach (p : ℕ) : p ∈ S → ∃ t ∈ S,
      (3 ∣ t + 1 ∨ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ ReflTransGen E t p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases terminal : 3 ∣ p + 1 ∨ ∃ k : ℕ, p + 1 = 2 ^ k
      · exact ⟨p, hp, terminal, .refl⟩
      have ex : ∃ d, d.Prime ∧ d ∣ p + 1 ∧ d ≠ 2 := by
        by_contra! h
        exact terminal (.inr ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
          (fun hd hv => h _ hd hv)⟩)
      obtain ⟨d, hd, hv, hn⟩ := ex
      have hdiv := hv.trans (show p + 1 ∣ ∏ t ∈ S, (1 + t) by
        rw [add_comm p 1]
        exact Finset.dvd_prod_of_mem _ hp)
      have hfull := dvd_mul_of_dvd_right hdiv u
      rw [bal] at hfull
      have d2 : ¬ d ∣ 2 := fun h => hn (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hd.ne_one)
      have d3 : ¬ d ∣ 3 := by
        intro h
        have := ((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hd.ne_one
        subst d
        exact terminal (.inl hv)
      have hdS : d ∈ S := by
        rcases hd.dvd_mul.mp hfull with hb | ht
        · rcases hd.dvd_mul.mp hb with h | h
          · exact (d2 h).elim
          · rcases hd.dvd_mul.mp h with h | h
            · exact (d2 (hd.dvd_of_dvd_pow h)).elim
            · exact (d3 (hd.dvd_of_dvd_pow h)).elim
        · obtain ⟨t, ht, hdt⟩ := (hd.prime.dvd_finsetProd_iff _).mp ht
          rwa [((Nat.dvd_prime (hs t ht).1).mp hdt).resolve_left hd.ne_one]
      have hlt : d < p := by
        have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hv
        have hodd := (hs p hp).1.odd_of_ne_two (oddS p hp)
        have hdodd := hd.odd_of_ne_two hn
        have hne : d ≠ p := by
          rintro rfl
          have : d ∣ 1 := (Nat.dvd_add_right (dvd_refl d)).mp hv
          exact hd.ne_one (Nat.dvd_one.mp this)
        obtain ⟨i, hi⟩ := hodd
        obtain ⟨j, hj⟩ := hdodd
        omega
      obtain ⟨t, ht, term, path⟩ := ih d hlt hdS
      exact ⟨t, ht, term, path.tail ⟨hdS, hp, hlt, hv⟩⟩
  let f (p : ℕ) := if hp : p ∈ S then (reach p hp).choose else p
  have spec p (hp : p ∈ S) : f p ∈ S ∧
      (3 ∣ f p + 1 ∨ ∃ k : ℕ, f p + 1 = 2 ^ k) ∧ ReflTransGen E (f p) p := by
    simpa [f, hp] using (reach p hp).choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro p hp q hq heq
    obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, hqr⟩ := Finset.mem_filter.mp hq
    apply same_branch (E := E) (fun h => h.2.2.1) uniq (spec p hpS).2.2
      (show E p r from ⟨hpS, hr, hpr⟩) _ (show E q r from ⟨hqS, hr, hqr⟩)
    rw [heq]
    exact (spec q hqS).2.2
  · intro p hp
    exact spec p (Finset.mem_filter.mp hp).1
