import OMAReductions.R_Erdos91_erdos_91_R2_H1_R1

/-! A finite sieve for the short distances in a square grid. -/

open Finset EuclideanGeometry Erdos91
namespace Grid91

private def Cover (d k : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ x y : ℕ, (x^2+y^2) % d ∈ S

private theorem combine {d k e l : ℕ} (a : Cover d k) (b : Cover e l)
    (pos : 0 < d*e) (h : d.Coprime e) : Cover (d*e) (k*l) := by
  obtain ⟨S, hs, A⟩ := a
  obtain ⟨T, ht, B⟩ := b
  let U := ((range (d*e)).filter fun n => n % d ∈ S ∧ n % e ∈ T)
  refine ⟨U, ?_, ?_⟩
  · have c : U.card ≤ (S ×ˢ T).card := by
      apply card_le_card_of_injOn (fun n => (n%d,n%e))
      · exact fun n hn => mem_product.mpr (mem_filter.mp hn).2
      intro x hx y hy eq
      exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj eq)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
    rw [card_product] at c
    exact c.trans (Nat.mul_le_mul hs ht)
  · intro x y
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d e), Nat.mod_mod_of_dvd _ (dvd_mul_left e d)]
    exact ⟨A x y, B x y⟩

-- A prime congruent to 3 modulo 4 cannot occur with valuation one.
private theorem primeCover (p : ℕ) (hp : p.Prime) (hm : p % 4 = 3) :
    Cover (p^2) (p^2-(p-1)) := by
  let B := (Ico 1 p).image (fun i => p*i)
  have pos := hp.pos
  have sub : B ⊆ range (p^2) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hi).2 pos)
  refine ⟨range (p^2) \ B, ?_, ?_⟩
  · rw [card_sdiff_of_subset sub, card_range, show B.card = p-1 from ?_]
    unfold B
    rw [card_image_of_injective _ (mul_right_injective₀ hp.ne_zero), Nat.card_Ico]
  intro x y
  let n := x^2+y^2
  refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
  intro hb
  obtain ⟨i, hi, he⟩ := mem_image.mp hb
  change p*i = n % (p^2) at he
  have hd : p ∣ n := (Nat.dvd_mod_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mp ⟨i, he.symm⟩
  have hd2 : p^2 ∣ n := by
    by_cases hn : n = 0
    · simp [hn]
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨j,hj⟩ := Nat.eq_sq_add_sq_iff.mp (show ∃ a b, n = a^2+b^2 from ⟨x,y,rfl⟩)
      p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩) hm
    have one : 1 ≤ padicValNat p n := (padicValNat_dvd_iff_le hn).mp (by simpa)
    exact (padicValNat_dvd_iff_le hn).mpr (by omega)
  rw [Nat.mod_eq_zero_of_dvd hd2] at he
  exact (Nat.mul_pos pos (mem_Ico.mp hi).1).ne' he

private theorem base : Cover 64 33 := by
  let S : List ℕ := [0, 1, 4, 9, 16, 17, 25, 33, 36, 41, 49, 57]
  let T : List ℕ := [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 21, 25, 26, 29, 32, 33, 34, 36, 37, 40, 41, 42, 45, 49, 50, 52, 53, 57, 58, 61]
  have h : ∀ i : Fin 64, i.val^2 % 64 ∈ S := by decide +kernel
  have g : S.all (fun i => S.all (fun j => decide ((i+j)%64 ∈ T))) = true := by decide +kernel
  have aux (n : ℕ) : n^2 % 64 ∈ S := by
    simpa only [← Nat.pow_mod] using h ⟨n%64, Nat.mod_lt _ (by decide)⟩
  refine ⟨T.toFinset, T.toFinset_card_le, ?_⟩
  intro x y
  rw [List.mem_toFinset, Nat.add_mod]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp g _ (aux x)) _ (aux y))

private def sieve : List ℕ → ℕ × ℕ
  | [] => (64,33)
  | p :: ps =>
    let (d,k) := sieve ps
    if p.Prime ∧ p%4 = 3 ∧ d.Coprime (p^2) then (d*p^2,k*(p^2-(p-1))) else (d,k)

private theorem valid (ps : List ℕ) :
    0 < (sieve ps).1 ∧ Cover (sieve ps).1 (sieve ps).2 := by
  induction ps with
  | nil => exact ⟨by decide, base⟩
  | cons p ps ih =>
    simp only [sieve]
    split
    · rename_i h
      have hp := h.1.pos
      have pos := Nat.mul_pos ih.1 (pow_pos hp 2)
      exact ⟨pos, combine ih.2 (primeCover p h.1 h.2.1) pos h.2.2⟩
    · exact ih

set_option maxHeartbeats 4000000 in
private theorem sparse : ∃ d k : ℕ, 0 < d ∧ Cover d k ∧ 1000*k ≤ 214*d := by
  let ps : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643]
  exact ⟨_, _, (valid ps).1, (valid ps).2, by decide +kernel⟩

-- For sorted differences a ≥ b with a²+b² > 20t², we have a+b > 6t.
-- Write a = 3t+i and j = a-b. Then 0 ≤ j < 2i and i < t.
private def tailSet (t : ℕ) :=
  (range t).biUnion fun i => (range (2*i)).image fun j =>
    (3*t+i)^2 + (3*t+i-j)^2

private theorem tailCard (t : ℕ) : (tailSet t).card ≤ t^2 := by
  unfold tailSet
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i ∈ range t, 2*i := sum_le_sum fun i _ => card_image_le.trans (by simp)
    _ ≤ t^2 := by
      rw [← mul_sum, sum_range_id, sq]
      have := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      omega

private theorem tailMem (t a b : ℕ) (ha : a < 4*t) (hb : b < 4*t)
    (h : 20*t^2 < a^2+b^2) : a^2+b^2 ∈ tailSet t := by
  wlog hab : b ≤ a generalizing a b
  · rw [add_comm]
    exact this b a hb ha (by rwa [add_comm]) (by omega)
  have big : 3*t < a := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2, Nat.pow_le_pow_left (hab.trans hn) 2]
  have s : 6*t < a+b := by
    by_contra! hn
    have e := Nat.sub_add_cancel (show a ≤ 6*t by omega)
    have f := Nat.pow_le_pow_left (show b ≤ 6*t-a by omega) 2
    nlinarith [congrArg (fun z : ℕ => z^2) e, congrArg (fun z : ℕ => z*a) e,
      Nat.mul_le_mul (show 2*t ≤ a by omega) (show a ≤ 4*t by omega),
      Nat.mul_le_mul_left (4*t-a) (show 2*t ≤ a by omega),
      Nat.sub_add_cancel ha.le, congrArg (fun z : ℕ => z*a) (Nat.sub_add_cancel ha.le),
      congrArg (fun z : ℕ => z*t) (Nat.sub_add_cancel ha.le)]
  refine mem_biUnion.mpr ⟨a-3*t, mem_range.mpr (by omega), mem_image.mpr
    ⟨a-b, mem_range.mpr (by omega), ?_⟩⟩
  rw [Nat.add_sub_of_le big.le, Nat.sub_sub_self hab]

private theorem counts (t d k : ℕ) (_hd : 0 < d) (cov : Cover d k)
    (hk : 1000*k ≤ 214*d) :
    ∃ U : Finset ℕ, 1000*U.card ≤ 5280*t^2 + 214*d ∧
      ∀ a b : ℕ, a < 4*t → b < 4*t → a^2+b^2 ∈ U := by
  obtain ⟨S, hS, hs⟩ := cov
  let q := 20*t^2/d
  let V := (S ×ˢ range (q+1)).image fun z => z.1+d*z.2
  refine ⟨V ∪ tailSet t, ?_, ?_⟩
  · have hv : V.card ≤ k*(q+1) := by
      unfold V
      refine card_image_le.trans ?_
      rw [card_product, card_range]
      exact Nat.mul_le_mul_right _ hS
    have hq : d*q ≤ 20*t^2 := Nat.mul_div_le _ _
    have := Nat.mul_le_mul_right (q+1) hk
    have := card_union_le V (tailSet t)
    have := tailCard t
    nlinarith
  intro a b ha hb
  by_cases h : 20*t^2 < a^2+b^2
  · exact mem_union_right _ (tailMem t a b ha hb h)
  exact mem_union_left _ (mem_image.mpr ⟨((a^2+b^2)%d,(a^2+b^2)/d), mem_product.mpr
    ⟨hs a b, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_not_gt h)))⟩,
    Nat.mod_add_div _ _⟩)

private noncomputable def pt (p : ℕ × ℕ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

private theorem diff (x y n : ℕ) (hx : x < n) (hy : y < n) :
    ∃ a : ℕ, a < n ∧ |(x : ℝ) - y| = a := by
  rcases le_total x y with h | h
  · exact ⟨y-x, by omega, by rw [abs_sub_comm, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]⟩
  · exact ⟨x-y, by omega, by rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]⟩

private theorem grid (m t : ℕ) (hm : m ≤ (4*t)^2) (U : Finset ℕ)
    (hu : ∀ a b : ℕ, a < 4*t → b < 4*t → a^2+b^2 ∈ U) :
    ∃ S : Finset ℝ², S.card = m ∧ distinctDistances S ≤ U.card := by
  classical
  let R := range (4*t)
  have inj : Function.Injective pt := by
    intro x y h
    apply Prod.ext
    · simpa [pt] using congrArg (fun z : ℝ² => z 0) h
    · simpa [pt] using congrArg (fun z : ℝ² => z 1) h
  have size : m ≤ ((R ×ˢ R).image pt).card := by
    rw [card_image_of_injective _ inj, card_product, card_range]
    exact hm.trans_eq (sq _)
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq size
  refine ⟨S,c, le_trans (b := (U.image (fun n : ℕ => Real.sqrt n)).card) (card_le_card ?_) card_image_le⟩
  intro r hr
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hr
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
  change x ∈ S at hx
  change y ∈ S at hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (sub hx)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (sub hy)
  simp only [mem_product, R, mem_range] at hp hq
  obtain ⟨a,ha,ea⟩ := diff _ _ _ hp.1 hq.1
  obtain ⟨b,hb,eb⟩ := diff _ _ _ hp.2 hq.2
  refine mem_image.mpr ⟨_, hu a b ha hb, ?_⟩
  change Real.sqrt (↑(a^2+b^2)) = dist (pt p) (pt q)
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg, EuclideanSpace.dist_sq_eq,
    Fin.sum_univ_two]
  simp [pt, Real.dist_eq, ea, eb, -sq_abs]

end Grid91

open Grid91 in
theorem OMA.solution : OMA.R_Erdos91_erdos_91_R2_H1_R1.H1 := by
  obtain ⟨d,k,hd,cov,hk⟩ := sparse
  refine ⟨(4*(d+300))^2, ?_⟩
  intro m hm
  let t := m.sqrt / 4 + 1
  have ht : d+300 ≤ t := by
    have : 4*(d+300) ≤ m.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
    unfold t
    omega
  have upper : m ≤ (4*t)^2 := by
    rw [sq]
    exact le_of_lt (Nat.sqrt_lt.mp (by unfold t; omega))
  have lower : (4*t-4)^2 ≤ m :=
    (Nat.pow_le_pow_left (show 4*t-4 ≤ m.sqrt by unfold t; omega) 2).trans (Nat.sqrt_le' m)
  obtain ⟨U, bound, hu⟩ := counts t d k hd cov hk
  obtain ⟨S,c,hS⟩ := grid m t upper U hu
  have small : 3*U.card < m := by
    have h := Nat.sub_add_cancel (show 4 ≤ 4*t by omega)
    have e := congrArg (fun z : ℕ => z^2) h
    nlinarith [Nat.mul_le_mul_left t (show 300 ≤ t by omega)]
  let A := {r : ℕ | ∃ P : Finset ℝ², P.card = m ∧ distinctDistances P = r}
  have ne : A.Nonempty := ⟨_, S,c,rfl⟩
  obtain ⟨P,hP,e⟩ := Nat.sInf_mem ne
  have lo : sInf A ≤ distinctDistances S := Nat.sInf_le ⟨S,c,rfl⟩
  exact ⟨P, ⟨hP,e⟩, by rw [e]; omega⟩
