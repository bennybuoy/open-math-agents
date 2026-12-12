import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1

/-! A character counting proof of the product-one bound. -/

open Finset DirichletCharacter

private theorem countChars {L e : ℕ} (he : 0 < e)
    (S : Finset ℕ) (exp : ∀ a ∈ S, (a : ZMod L)^e = 1)
    (T : Finset (DirichletCharacter ℂ L)) (w : DirichletCharacter ℂ L → ℂ)
    (nz : ∑ χ ∈ T, w χ ≠ 0)
    (orth : ∀ I ⊆ S, I.Nonempty →
      ∑ χ ∈ T, w χ * χ ((∏ i ∈ I, i : ℕ) : ZMod L) = 0) :
    e^S.card ≤ T.card * (e-1)^S.card := by
  classical
  induction S using Finset.induction_on generalizing T w with
  | empty =>
    have ht : T.Nonempty := by
      by_contra! h
      simp [h] at nz
    simpa using ht.card_pos
  | @insert a S ha ih =>
    have ht : 0 < T.card := by
      by_contra! h
      simp [card_eq_zero.mp (by omega : T.card = 0)] at nz
    let f := fun χ : DirichletCharacter ℂ L => χ (a : ZMod L)
    let R := (Polynomial.nthRoots e (1 : ℂ)).toFinset
    have maps : ∀ χ ∈ T, f χ ∈ R := by
      intro χ _
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots he).mpr
      unfold f
      rw [← map_pow, exp a (mem_insert_self _ _), map_one]
    have small : R.card * ((T.card-1)/e) < T.card := by
      have hr : R.card ≤ e := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e 1)
      exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ hr).trans (Nat.mul_div_le _ _)) (by omega)
    obtain ⟨c,hc,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps small
    have cn : c ≠ 0 := by
      have eq := (Polynomial.mem_nthRoots he).mp (Multiset.mem_toFinset.mp hc)
      rintro rfl
      simp [zero_pow he.ne'] at eq
    let U := T.filter (fun χ => ¬ f χ = c)
    have shrink : U.card * e ≤ T.card * (e-1) := by
      have h := (Nat.div_lt_iff_lt_mul he).mp hbig
      have eq : (T.filter fun χ => f χ = c).card + U.card = T.card :=
        card_filter_add_card_filter_not _
      rw [Nat.mul_sub, mul_one]
      apply Nat.le_sub_of_add_le
      conv_rhs => rw [← eq, add_mul]
      omega
    let v := fun χ => w χ * f χ - c * w χ
    have restrictSum (g : DirichletCharacter ℂ L → ℂ) :
        ∑ χ ∈ U, v χ * g χ = ∑ χ ∈ T, v χ * g χ := by
      apply sum_subset (filter_subset _ _)
      intro χ hχ hu
      have eq : f χ = c := by simpa [U,hχ] using hu
      simp [v,eq,mul_comm]
    have calcSum (I : Finset ℕ) (hi : I ⊆ S) :
        ∑ χ ∈ U, v χ * χ ((∏ i ∈ I, i : ℕ) : ZMod L) =
        0 - c * ∑ χ ∈ T, w χ * χ ((∏ i ∈ I, i : ℕ) : ZMod L) := by
      have h := orth (insert a I) (insert_subset_insert a hi) (insert_nonempty _ _)
      rw [prod_insert (show a ∉ I from fun h => ha (hi h)), Nat.cast_mul] at h
      simp only [map_mul] at h
      rw [restrictSum]
      simp only [v, f, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      rw [h]
    have vn : ∑ χ ∈ U, v χ ≠ 0 := by
      have h := calcSum ∅ (empty_subset _)
      simp only [prod_empty, Nat.cast_one, map_one, mul_one] at h
      rw [h, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero cn nz)
    have bound := ih (fun i hi => exp i (mem_insert_of_mem hi)) U v vn
      (fun I hi hn => by
        rw [calcSum I hi, orth I (hi.trans (subset_insert _ _)) hn, mul_zero, sub_zero])
    rw [card_insert_of_notMem ha, pow_succ, pow_succ]
    calc
      _ ≤ U.card * (e-1)^S.card * e := Nat.mul_le_mul_right _ bound
      _ = U.card * e * (e-1)^S.card := by ring
      _ ≤ T.card * (e-1) * (e-1)^S.card := Nat.mul_le_mul_right _ shrink
      _ = _ := by ring

private theorem doubleBound (d : ℕ) : 2 * d^(d+1) ≤ (d+1)^(d+1) := by
  have aux (n : ℕ) : (d+n)*d^n ≤ (d+1)^(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ d, pow_succ (d+1) (n+1)]
      apply le_trans _ (Nat.mul_le_mul_right (d+1) ih)
      nlinarith [Nat.zero_le (n*d^n)]
  rw [pow_succ d]
  nlinarith [aux d]

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R2_H1_R1.H2 := by
  classical
  intro L e hL he exp S cop large
  letI : NeZero L := ⟨hL.ne'⟩
  let k := Nat.log 2 L + 1
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq
    (show e*k ≤ S.card by simpa [k, Nat.add_comm 1] using large.le)
  by_contra bad
  have bound := countChars (L := L) he A (by
      intro a ha
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (exp a (cop a (sub ha))))
    univ (fun _ => 1) (by simp) (by
      intro I hi hn
      simp only [one_mul]
      apply sum_characters_eq_zero
      intro eq
      apply bad
      exact ⟨I, hi.trans sub, hn, (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)⟩)
  rw [sz, card_univ, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity] at bound
  have hp : 0 < (e-1)^(e*k) := by
    by_contra! h
    rw [show (e-1)^(e*k) = 0 by omega, mul_zero] at bound
    exact (not_lt_of_ge bound) (pow_pos he _)
  have db : 2 * (e-1)^e ≤ e^e := by
    simpa [Nat.sub_add_cancel he] using doubleBound (e-1)
  have ub := Nat.pow_le_pow_left db k
  rw [mul_pow, ← pow_mul, ← pow_mul] at ub
  have lt : L < 2^k := Nat.lt_pow_succ_log_self (by decide) L
  exact (not_lt_of_ge (ub.trans bound))
    (Nat.mul_lt_mul_of_pos_right ((Nat.totient_le L).trans_lt lt) hp)
