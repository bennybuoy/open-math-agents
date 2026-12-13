import OMAReductions.R_Erdos942_erdos_942_R2_H2_R1

/-! Simultaneous approximation of multiples of square roots of prime cubes. -/

open Erdos942

private theorem distinctCubes {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (e : p^3 * a^2 = q^3 * b^2) : p = q := by
  by_contra h
  have t := congrArg (fun n : ℕ => n.factorization p) e
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ ha),
      Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hb)] at t
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul, hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
      (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp h)] at t
  omega

private theorem cubeFull (p a : ℕ) : Nat.Powerful (p^3 * a^2) := by
  intro r hr
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow p (by decide : 2 ≤ 3))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

private theorem approxRoots (k B : ℕ) (hk : 2 ≤ k) (s : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hu : ∀ i, s i ≤ B) :
    ∃ n : ℕ, k ≤ n ∧ n ≤ B^k * k ∧ ∀ i, ∃ a : ℕ, a ≠ 0 ∧
      (n : ℝ) - 1 < s i * a ∧ s i * a < n + 1 := by
  let x (j : Fin (B^k + 1)) : ℝ := (j.val : ℝ) * k
  let a (j : Fin (B^k + 1)) (i : Fin k) := ⌊x j / s i⌋₊
  let r (j : Fin (B^k + 1)) (i : Fin k) := x j - s i * a j i
  have hr (j i) : 0 ≤ r j i ∧ r j i < B := by
    have hx : 0 ≤ x j := by unfold x; positivity
    have h := (le_div_iff₀ (hs i)).mp (Nat.floor_le (div_nonneg hx (hs i).le))
    have g := (div_lt_iff₀ (hs i)).mp (Nat.lt_floor_add_one (x j / s i))
    unfold r a
    constructor <;> linarith [hu i]
  let f (j : Fin (B^k + 1)) (i : Fin k) : Fin B :=
    ⟨⌊r j i⌋₊, (Nat.floor_lt (hr j i).1).mpr (hr j i).2⟩
  obtain ⟨u,v,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp)
  obtain ⟨u,v,h,he⟩ : ∃ u v, u < v ∧ f u = f v := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨u,v,h,he⟩
    · exact ⟨v,u,h,he.symm⟩
  have hv : u.val < v.val := h
  let n := (v.val - u.val) * k
  have hn : k ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨n, hn, Nat.mul_le_mul_right _ (by omega), fun i => ?_⟩
  have e : ⌊r u i⌋₊ = ⌊r v i⌋₊ := congrArg Fin.val (congrFun he i)
  have l := Nat.floor_le (hr u i).1
  have g := Nat.lt_floor_add_one (r u i)
  rw [e] at l g
  have t := Nat.floor_le (hr v i).1
  have w := Nat.lt_floor_add_one (r v i)
  have en : (n : ℝ) = x v - x u := by
    unfold n x
    rw [Nat.cast_mul, Nat.cast_sub hv.le, sub_mul]
  have z : (n : ℝ) - 1 < s i * ((a v i : ℝ) - a u i) ∧
      s i * ((a v i : ℝ) - a u i) < n + 1 := by
    have d : s i * ((a v i : ℝ) - a u i) = n - r v i + r u i := by
      rw [en]; unfold r; ring
    rw [d]
    constructor <;> linarith
  have pos : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have ha : a u i < a v i := by
    by_contra! bad
    have b : (a v i : ℝ) ≤ a u i := by exact_mod_cast bad
    linarith [mul_nonpos_of_nonneg_of_nonpos (hs i).le (sub_nonpos.mpr b), z.1]
  refine ⟨a v i - a u i, by omega, ?_⟩
  rw [Nat.cast_sub ha.le]
  exact z

private theorem many (k : ℕ) (hk : 2 ≤ k) :
    ∃ n : ℕ, k ≤ n ∧ n ≤ ((2^k)^2)^k * k ∧
      k ≤ erdos_942.h (n-1) + erdos_942.h n := by
  choose p hp hl hu using fun i : Fin k =>
    Nat.exists_prime_lt_and_le_two_mul (2^i.val) (by positivity)
  have mono : StrictMono p := by
    intro i j hij
    apply lt_of_le_of_lt ((hu i).trans _) (hl j)
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ j.val from hij)
  let s (i : Fin k) := Real.sqrt ((p i : ℝ)^3)
  have hs (i) : 0 < s i := by
    have := (hp i).pos
    unfold s
    positivity
  have bound (i) : s i ≤ (↑((2^k)^2 : ℕ) : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h : p i ≤ 2^k := by
      apply (hu i).trans
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) i.isLt
    exact_mod_cast (calc
      p i ^ 3 ≤ (2^k)^3 := Nat.pow_le_pow_left h _
      _ ≤ ((2^k)^2)^2 := by
        rw [← pow_mul (2^k : ℕ) 2 2]
        exact Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 2 * 2))
  obtain ⟨n,hn,hb,ha⟩ := approxRoots k _ hk s hs bound
  choose a ha lo hi using ha
  let y (i : Fin k) := p i ^ 3 * a i ^ 2
  let A (m : ℕ) := (Finset.Ico (m^2) ((m+1)^2)).filter Nat.Powerful
  refine ⟨n, hn, hb, ?_⟩
  change k ≤ (A (n-1)).card + (A n).card
  apply le_trans _ (Finset.card_union_le _ _)
  rw [← Fintype.card_fin k, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn y
  · intro i _
    have ey : (y i : ℝ) = (s i * a i)^2 := by
      unfold y s
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    have l : (n-1)^2 ≤ y i := by
      have h : (↑(n-1 : ℕ) : ℝ) ≤ s i * a i := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        exact (lo i).le
      have h' := pow_le_pow_left₀ (by positivity) h 2
      rw [← ey] at h'
      exact_mod_cast h'
    have u : y i < (n+1)^2 := by
      have h := hs i
      have h' := pow_lt_pow_left₀ (hi i) (by positivity) (by decide : 2 ≠ 0)
      rw [← ey] at h'
      exact_mod_cast h'
    simp only [Finset.mem_coe, Finset.mem_union, A, Finset.mem_filter, Finset.mem_Ico,
      Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rcases lt_or_ge (y i) (n^2) with h | h
    · exact Or.inl ⟨⟨l,h⟩, cubeFull _ _⟩
    · exact Or.inr ⟨⟨h,u⟩, cubeFull _ _⟩
  · intro i _ j _ e
    exact mono.injective (distinctCubes (hp i) (hp j) (ha i) (ha j) e)

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R2_H2_R1.H2 := by
  intro fin
  obtain ⟨N,hN⟩ := fin.bddAbove
  obtain ⟨k, hkn⟩ : ∃ k : ℕ, k = N + 16 := ⟨_, rfl⟩
  have hk : 16 ≤ k := by omega
  obtain ⟨n,hn,hb,hc⟩ := many k (by omega)
  obtain ⟨m,hm,hmn,hmk⟩ : ∃ m : ℕ, N < m ∧ m ≤ n ∧ k ≤ 2 * erdos_942.h m := by
    by_cases h : k ≤ 2 * erdos_942.h n
    · exact ⟨n, by omega, le_rfl, h⟩
    · exact ⟨n-1, by omega, by omega, by omega⟩
  apply hm.not_ge
  apply hN
  change Real.log m ^ (1 / 4 : ℝ) < (erdos_942.h m : ℝ)
  have hkr : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have logb : Real.log m < ((k : ℝ) / 2)^4 := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have b : (m : ℝ) ≤ (((2:ℝ)^k)^2)^k * k := by exact_mod_cast hmn.trans hb
    refine lt_of_le_of_lt (Real.log_le_log hm0 b) ?_
    rw [Real.log_mul (by positivity) hk0.ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have ht := Real.log_le_sub_one_of_pos hk0
    nlinarith only [hkr, ht,mul_le_mul_of_nonneg_left h2 (sq_nonneg (k:ℝ)),
      mul_nonneg (sq_nonneg (k:ℝ)) (show 0 ≤ (k:ℝ)^2 - 256 by nlinarith only [hkr])]
  have l : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have r : (Real.log m ^ (1 / 4 : ℝ)) ^ 4 = Real.log m := by
    simpa using Real.rpow_inv_natCast_pow l (by decide : (4 : ℕ) ≠ 0)
  have c : (k:ℝ) ≤ 2 * (erdos_942.h m : ℝ) := by exact_mod_cast hmk
  by_contra! bad
  have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k / 2)
    (show (k:ℝ) / 2 ≤ Real.log m ^ (1 / 4 : ℝ) by linarith only [bad, c]) 4
  rw [r] at h
  exact logb.not_ge h
