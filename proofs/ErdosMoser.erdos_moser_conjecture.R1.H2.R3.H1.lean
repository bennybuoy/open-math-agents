import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3

/-! Complete even power sums, computed locally at each prime power. -/

open Finset ErdosMoser

private def S (k n : ℕ) := ∑ i ∈ range n, i ^ k

private lemma linear_shift {R : Type} [CommRing R] (x m : R) (hm : m ^ 2 = 0)
    (k : ℕ) (he : Even k) :
    ∃ b : R, ∀ j : R, (j * m + x) ^ k = x ^ k + j * 2 * m * b := by
  obtain ⟨r, rfl⟩ := he
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨x ^ (r+r) * x + b * x ^ 2, fun j => ?_⟩
    rw [show r.succ + r.succ = r+r+2 by omega, pow_add, hb, pow_add]
    ring_nf
    simp [hm, show m ^ 3 = 0 by rw [pow_succ, hm, zero_mul]]

private lemma blocks (k m t d : ℕ) (he : Even k) (hs : d ∣ m ^ 2) (ht : d ∣ m*t) :
    S k (m*t) ≡ t * S k m [MOD d] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have hm : (m : ZMod d) ^ 2 = 0 := by
    exact_mod_cast (show ((m ^ 2 : ℕ) : ZMod d) = 0 from (ZMod.natCast_eq_zero_iff ..).mpr hs)
  have hz : (m : ZMod d) * t = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact ht
  have splitSum (u : ℕ) : (S k (m*u) : ZMod d) =
      ∑ j ∈ range u, ∑ i ∈ range m, ((j : ZMod d)*m+i)^k := by
    induction u with
    | zero => simp [S]
    | succ u ih =>
      rw [Nat.mul_succ, S, sum_range_add, Nat.cast_add, ← S, ih, sum_range_succ]
      simp [mul_comm]
  rw [splitSum, sum_comm, S, Nat.cast_mul, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨b, hb⟩ := linear_shift (i : ZMod d) m hm k he
  simp only [hb, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
    ← sum_mul]
  have hsum : (∑ j ∈ range t, (j : ZMod d)) * 2 = (t : ZMod d) * ↑(t-1 : ℕ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ZMod d) (sum_range_id_mul_two t)
  rw [hsum, mul_right_comm (t : ZMod d) _ (m : ZMod d), mul_comm (t : ZMod d) (m : ZMod d), hz]
  simp

private lemma field_sum (p k : ℕ) [Fact p.Prime] (hk : 0 < k) :
    (S k p : ZMod p) = if p - 1 ∣ k then -1 else 0 := by
  classical
  have h : (S k p : ZMod p) = ∑ x : ZMod p, x ^ k := by
    rw [S, Nat.cast_sum]
    refine sum_bij (fun i _ => (i : ZMod p)) (by simp) ?_ ?_ (by simp)
    · intro i hi j hj hij
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
        ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val hij
    · intro x _
      exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hu : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  rw [h, ← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton,
    zero_pow hk.ne', add_zero, ← hu, sum_map]
  simpa [φ, ZMod.card] using FiniteField.sum_pow_units (ZMod p) k

private lemma lift_sum (p k e : ℕ) (he : Even k) :
    S k (p^(e+1)) ≡ p^e * S k p [MOD p^(e+1)] := by
  induction e with
  | zero => simp [Nat.ModEq]
  | succ e ih =>
    rw [pow_succ p (e+1)]
    have h := blocks k (p^(e+1)) p (p^(e+1)*p) he (by
      rw [← pow_succ, ← pow_mul]
      exact pow_dvd_pow p (by omega)) dvd_rfl
    refine h.trans ?_
    rw [mul_comm p (S _ _), pow_succ p e, mul_right_comm (p^e) p (S _ _)]
    exact ih.mul_right' p

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3.H1 := by
  intro k n a c hk he hn ha hc h
  have hs : powerSum k n = S k n := by
    have hr : range n = insert 0 (Ico 1 n) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [S, hr, sum_insert (by simp), zero_pow hk.ne', zero_add, powerSum]
  rw [hs] at h
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p r hp hd
  cases r with
  | zero => simp
  | succ e =>
    have : Fact p.Prime := ⟨hp⟩
    have hpd : p ∣ p^(e+1) := dvd_pow_self _ (by omega)
    have hpn := hpd.trans hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
    have hsum : ((∑ q ∈ n.primeFactors, n / q : ℕ) : ZMod (p^(e+1))) =
        ↑(n / p) := by
      rw [Nat.cast_sum, sum_eq_single_of_mem p hmem]
      intro q hq hne
      obtain ⟨hq', hqn, _⟩ := Nat.mem_primeFactors.mp hq
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd hqn]
      exact ((Nat.coprime_primes hq' hp |>.mpr hne).pow_right _).mul_dvd_of_dvd_of_dvd hqn hd
    obtain ⟨t, ht⟩ := hd
    have hloc : c ≡ n / p * (a^k * S k p) [MOD p^(e+1)] := by
      refine (h.symm.of_dvd (show p^(e+1) ∣ n from ⟨t, ht⟩)).trans ?_
      rw [ht]
      have hb := blocks k (p^(e+1)) t (p^(e+1)) he
        (dvd_pow_self _ (by decide)) (dvd_mul_right _ _)
      have hu := (hb.trans ((lift_sum p k e he).mul_left t)).mul_left (a^k)
      have div : p^(e+1)*t / p = p^e*t := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      rw [div]
      convert hu using 1
      ring
    have hpk : p-1 ∣ k := by
      by_contra hnpk
      have hz : p ∣ S k p := by
        rw [← ZMod.natCast_eq_zero_iff, field_sum p k hk, if_neg hnpk]
      have hpc := (hloc.dvd_iff hpd).mpr (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right hz _) _)
      have hc4 : c ∣ 2^2 := by rcases hc with rfl | rfl | rfl <;> decide
      have := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (hpc.trans hc4)
      subst p
      exact hnpk (by simp)
    have hunit : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp (ha.symm.of_dvd_left hpn)
    have hbase : p ∣ a^k * S k p + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        field_sum p k hk, if_pos hpk]
      obtain ⟨u, hu⟩ := hpk
      rw [hu, pow_mul, ZMod.pow_card_sub_one_eq_one hunit]
      simp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hsum, ← Nat.cast_add,
      ZMod.natCast_eq_zero_iff]
    apply ((hloc.add (Nat.ModEq.refl (n/p))).dvd_iff dvd_rfl).mpr
    rw [← Nat.mul_add_one]
    apply dvd_trans (show p^(e+1) ∣ n from ⟨t, ht⟩)
    conv_lhs => rw [← Nat.div_mul_cancel hpn]
    exact Nat.mul_dvd_mul_left _ hbase
