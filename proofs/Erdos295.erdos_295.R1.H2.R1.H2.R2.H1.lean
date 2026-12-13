import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

/-! A uniform bound on denominators above six times the starting point. -/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2.H1 := by
  intro A
  refine ⟨30*A, ?_⟩
  filter_upwards [eventually_gt_atTop (15*A)] with N hN
  intro m S hb hc hl hs
  have hn : 0 < N := by omega
  have hp : (0 : ℚ) < N := by exact_mod_cast hn
  let f := fun x : ℕ => (N : ℚ) / x
  let g := fun i : ℕ => f (N+i)
  have upper : (∑ i ∈ range (m+2), g i) ≤ (N : ℚ) + A := by
    rw [show (∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) =
      ∑ i ∈ range (m+2), 1 / ((N+i : ℕ) : ℚ) from
      Fin.sum_univ_eq_sum_range (fun i => 1 / ((N+i : ℕ) : ℚ)) _,
      mul_sub, mul_one, mul_sum] at hb
    simp only [mul_one_div] at hb
    unfold g f
    linarith
  have bound (x k : ℕ) (hx : 0 < x) (hk : 0 < k) (h : x ≤ k*N) :
      1 / (k : ℚ) ≤ f x := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul, mul_comm]
    exact_mod_cast h
  have short : m+2 < 2*N + 2*N := by
    by_contra! h
    have low := (sum_le_sum_of_subset_of_nonneg (range_mono h)
      (fun i _ _ => show 0 ≤ g i by unfold g f; positivity)).trans upper
    rw [sum_range_add] at low
    have a : (∑ _i ∈ range (2*N), (1 : ℚ)/3) ≤ ∑ i ∈ range (2*N), g i := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact_mod_cast bound (N+i) 3 (by omega) (by decide) (by omega)
    have b : (∑ _i ∈ range (2*N), (1 : ℚ)/5) ≤ ∑ i ∈ range (2*N), g (2*N+i) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact_mod_cast bound (N+(2*N+i)) 5 (by omega) (by decide) (by omega)
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at a b
    linarith [show (15 : ℚ)*A < N by exact_mod_cast hN]
  let B := (range (m+2)).image (N + ·)
  have inj : Function.Injective (N + ·) := fun _ _ h => Nat.add_left_cancel h
  have cb : B.card = m+2 := by simp [B, card_image_of_injective _ inj]
  have ub : ∑ x ∈ B, f x ≤ (N : ℚ) + A := by
    unfold B
    rw [sum_image inj.injOn]
    exact upper
  have ls : (N : ℚ) ≤ ∑ x ∈ S, f x := by
    have t := mul_le_mul_of_nonneg_left hs hp.le
    rw [mul_one, mul_sum] at t
    simp only [mul_one_div] at t
    exact t
  let c := f (N+(m+2))
  have cp : (1 : ℚ)/5 ≤ c := by
    exact_mod_cast bound (N+(m+2)) 5 (by omega) (by decide) (by omega)
  have mono (x y : ℕ) (hx : 0 < x) (h : x ≤ y) : f y ≤ f x :=
    div_le_div_of_nonneg_left hp.le (by positivity) (by exact_mod_cast h)
  have endB (x : ℕ) (hx : x ∈ B) : N ≤ x ∧ x < N+(m+2) := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    omega
  have left : (∑ _x ∈ B \ S, c) ≤ ∑ x ∈ B \ S, f x := by
    apply sum_le_sum
    intro x hx
    have t := endB x (Finset.mem_sdiff.mp hx).1
    exact mono _ _ (by omega) t.2.le
  have right : (∑ x ∈ S \ B, (f x + if 6*N < x then (1 : ℚ)/30 else 0)) ≤
      ∑ _x ∈ S \ B, c := by
    apply sum_le_sum
    intro x hx
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hx
    have t := hl x h
    split
    · have u : f x ≤ (1 : ℚ)/6 := by
        apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < x by omega)) (by norm_num)).2
        rw [one_mul, mul_comm]
        exact_mod_cast (show 6*N ≤ x by omega)
      linarith
    · rw [add_zero]
      apply mono _ _ (by omega)
      by_contra! lt
      exact h' (mem_image.mpr ⟨x-N, mem_range.mpr (by omega), by omega⟩)
  have eq : (S \ B).filter (6*N < ·) = S.filter (6*N < ·) := by
    ext x
    simp only [mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, fun hx => by
      have := endB x hx
      omega⟩, h.2⟩⟩
  have cards : (S \ B).card = (B \ S).card := by
    have a := card_sdiff_add_card_inter S B
    rw [inter_comm] at a
    have b := card_sdiff_add_card_inter B S
    omega
  rw [sum_add_distrib, ← sum_filter, eq, sum_const, sum_const, cards] at right
  rw [sum_const] at left
  have a := sum_inter_add_sum_sdiff S B f
  rw [inter_comm] at a
  have b := sum_inter_add_sum_sdiff B S f
  simp only [nsmul_eq_mul] at left right
  exact_mod_cast (show ((S.filter (6*N < ·)).card : ℚ) ≤ 30*A by linarith)
