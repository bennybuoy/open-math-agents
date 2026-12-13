import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R2

/-! A quantitative Bertrand estimate and a denominator obstruction. -/
open Finset Filter Nat

namespace Bounded295

def primes (n : ℕ) := ((range (2*n+1)).filter Nat.Prime).filter (n < ·)

lemma binomBound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) * ∏ p ∈ primes n, p := by
  let f x := x ^ n.centralBinom.factorization x
  let S := (range (2*n+1)).filter Nat.Prime
  have e : ∏ x ∈ S, f x = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [factorization_eq_zero_of_not_prime _ h, _root_.pow_zero]
  rw [← e, ← prod_filter_mul_prod_filter_not S (n < ·), mul_comm]
  apply mul_le_mul'
  · let T := S.filter fun p => ¬ n < p
    rw [← prod_filter_mul_prod_filter_not T (· ≤ sqrt (2*n))]
    apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact pow_factorization_choose_le (by omega)
      rw [prod_const]
      apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
      have h : (Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by rw [card_Icc, Nat.add_sub_cancel]
      refine (card_le_card fun x hx => mem_Icc.mpr ?_).trans h.le
      exact ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.one_lt.le,
        (mem_filter.mp hx).2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine le_trans (b := ∏ p ∈ (T.filter fun p => ¬ p ≤ sqrt (2*n)), if p ≤ 2*n/3 then p else 1) ?_ ?_
      · apply prod_le_prod'
        intro p hp
        obtain ⟨h,hs⟩ := mem_filter.mp hp
        obtain ⟨h,hl⟩ := mem_filter.mp h
        have pp := (mem_filter.mp h).2
        split
        · exact (pow_right_mono₀ pp.one_lt.le (Nat.factorization_choose_le_one
            (sqrt_lt'.mp (not_le.mp hs)))).trans (pow_one p).le
        · dsimp [f]
          rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega) (by omega),
            _root_.pow_zero]
      rw [← prod_filter]
      refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)
      intro p hp
      obtain ⟨h,hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2⟩
  · apply prod_le_prod'
    intro p hp
    obtain ⟨h,hl⟩ := mem_filter.mp hp
    have pp := (mem_filter.mp h).2
    exact (pow_right_mono₀ pp.one_lt.le (Nat.factorization_choose_le_one
      (by nlinarith : 2*n < p^2))).trans (pow_one p).le

lemma forced {N p : ℕ} (hN : 300 < N) (hp : p.Prime) (hl : N < p)
    (S : Finset ℕ) (lo : ∀ x ∈ S, N ≤ x) (eq : ∑ x ∈ S, (1/(x:ℚ)) = 1)
    (hm : p ∈ S) : p ∣ ∏ x ∈ S.filter (6*N < ·), x := by
  by_contra hn
  let U := S.filter (p ∣ ·)
  let V := S.filter fun x => ¬ p ∣ x
  let Q := ∏ x ∈ V, x
  have nq : ¬ p ∣ Q := by
    intro h
    obtain ⟨x,hx,d⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    exact (mem_filter.mp hx).2 d
  have small (x) (hx : x ∈ U) : x ∈ (Icc 1 5).image (p * ·) := by
    obtain ⟨hs,d⟩ := mem_filter.mp hx
    have ub : x ≤ 6*N := by
      by_contra! hh
      exact hn (d.trans (dvd_prod_of_mem (fun z => z) (mem_filter.mpr ⟨hs,hh⟩)))
    have := lo x hs
    obtain ⟨k,rfl⟩ := d
    refine mem_image.mpr ⟨k,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
    · by_contra! h
      simp [show k = 0 by omega] at this
      omega
    · by_contra! h
      nlinarith
  let a x := 60*p/x
  have spec (x) (hx : x ∈ U) : a x * x = 60*p ∧ 0 < a x ∧ a x ≤ 60 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (small x hx)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    have d : k ∣ 60 := by interval_cases k <;> decide
    have e : a (p*k) * (p*k) = 60*p := Nat.div_mul_cancel (by rw [mul_comm p k]; exact Nat.mul_dvd_mul_right d p)
    refine ⟨e,?_,?_⟩
    · by_contra! h
      simp [show a (p*k) = 0 by omega] at e
      omega
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left p h1]
  let b x := Q/x
  have total : (∑ x ∈ U, a x)*Q + 60*p*(∑ x ∈ V, b x) = 60*p*Q := by
    suffices h : ((∑ x ∈ U, a x : ℕ):ℚ)*Q + 60*(p:ℚ)*(↑(∑ x ∈ V, b x : ℕ):ℚ) = 60*p*Q by
      exact_mod_cast h
    have split : (∑ x ∈ U, (1/(x:ℚ))) + ∑ x ∈ V, (1/(x:ℚ)) = 1 :=
      (sum_filter_add_sum_filter_not S (p ∣ ·) _).trans eq
    have aux (T : Finset ℕ) (c : ℕ → ℕ) (D : ℕ) (sub : T ⊆ S)
        (hc : ∀ x ∈ T, c x*x = D) :
        ((∑ x ∈ T, c x : ℕ):ℚ) = D * ∑ x ∈ T, (1/(x:ℚ)) := by
      rw [Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro x hx
      have := lo x (sub hx)
      rw [← mul_div_assoc, mul_one, eq_div_iff (by exact_mod_cast (show x ≠ 0 by omega))]
      exact_mod_cast hc x hx
    rw [aux U a (60*p) (filter_subset _ _) (fun x hx => (spec x hx).1),
      aux V b Q (filter_subset _ _) (fun x hx => Nat.div_mul_cancel (dvd_prod_of_mem (fun z => z) hx))]
    push_cast
    linear_combination 60*(p:ℚ)*Q*split
  have d : p ∣ (∑ x ∈ U, a x)*Q := (Nat.dvd_add_iff_left
    (dvd_mul_of_dvd_left (dvd_mul_left p 60) (∑ x ∈ V, b x))).mpr
      (total.symm ▸ (dvd_mul_of_dvd_left (dvd_mul_left p 60) Q) : p ∣ _)
  have pos : 0 < ∑ x ∈ U, a x := sum_pos (fun x hx => (spec x hx).2.1)
    ⟨p,mem_filter.mpr ⟨hm,dvd_refl p⟩⟩
  have c : U.card ≤ 5 := (card_le_card small).trans (card_image_le.trans (by decide))
  have le := Nat.le_of_dvd pos ((hp.dvd_mul.mp d).resolve_right nq)
  have ub := sum_le_sum (s := U) (fun x hx => (spec x hx).2.2)
  rw [sum_const, smul_eq_mul] at ub
  omega

def w (N x : ℕ) : ℚ := 60*(N:ℚ)/x

lemma cutoff {N L A : ℕ} (hn : 300 + 10*A < N) (S : Finset ℕ)
    (hc : S.card + N = L) (lo : ∀ x ∈ S, N ≤ x)
    (hs : ∑ x ∈ S, w N x = 60*N)
    (hb : ∑ x ∈ Ico N L, w N x ≤ 60*(N:ℚ)+60*A) :
    11*N ≤ 5*L ∧ L ≤ 5*N := by
  constructor
  · let T := S.filter fun x => 2*x < 3*N
    have ct : T.card ≤ (3*N+1)/2-N := by
      rw [← Nat.card_Ico]
      apply card_le_card
      intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨lo x h,by omega⟩
    have bd : ∑ x ∈ S, w N x ≤ ∑ x ∈ S, ((40:ℚ) + if 2*x < 3*N then 20 else 0) := by
      apply sum_le_sum
      intro x hx
      have h := lo x hx
      unfold w
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < x by omega))]
      split
      · norm_num; exact_mod_cast h
      · norm_num; exact_mod_cast (by omega : 60*N ≤ 40*x)
    rw [hs,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at bd
    change 60*(N:ℚ) ≤ S.card*40 + (T.card:ℚ)*20 at bd
    have : 60*N ≤ S.card*40 + T.card*20 := by exact_mod_cast bd
    omega
  · by_contra! h
    have seg (a b c : ℕ) (ha : N ≤ a) (hab : a ≤ b) (he : c*b ≤ 60*N) :
        ((b:ℚ)-a)*c ≤ ∑ x ∈ Ico a b, w N x := by
      have e : ((b:ℚ)-a)*c = ∑ _x ∈ Ico a b, (c:ℚ) := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hab]
      rw [e]
      apply sum_le_sum
      intro x hx
      obtain ⟨h1,h2⟩ := mem_Ico.mp hx
      exact (le_div_iff₀ (by exact_mod_cast (show 0 < x by omega) : (0:ℚ) < x)).mpr
        (by exact_mod_cast (Nat.mul_le_mul_left c h2.le).trans he)
    have h1 := seg N (2*N) 30 le_rfl (by omega) (by omega)
    have h2 := seg (2*N) (4*N) 15 (by omega) (by omega) (by omega)
    have h3 := seg (4*N) (5*N) 12 (by omega) (by omega) (by omega)
    have h4 := seg (5*N) L 0 (by omega) (by omega) (by simp)
    rw [← sum_Ico_consecutive _ (show N ≤ 5*N by omega) h.le,
        ← sum_Ico_consecutive _ (show N ≤ 4*N by omega) (by omega),
        ← sum_Ico_consecutive _ (show N ≤ 2*N by omega) (by omega)] at hb
    push_cast at *
    have : 300 + 10*(A:ℚ) < N := by exact_mod_cast hn
    linarith

lemma counts {N L A : ℕ} (hn : 300 + 10*A < N) (S : Finset ℕ)
    (hc : S.card + N = L) (lo : ∀ x ∈ S, N ≤ x)
    (hs : ∑ x ∈ S, w N x = 60*N)
    (hb : ∑ x ∈ Ico N L, w N x ≤ 60*(N:ℚ)+60*A) :
    (primes N \ S).card + (S.filter (6*N < ·)).card ≤ 60*A := by
  obtain ⟨ll,lu⟩ := cutoff hn S hc lo hs hb
  let B := Ico N L
  let d := w N L
  have dl : 12 ≤ d := (le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : (0:ℚ) < L)).mpr
    (by exact_mod_cast (by omega : 12*L ≤ 60*N))
  have du : d ≤ 28 := (div_le_iff₀ (by exact_mod_cast (show 0 < L by omega) : (0:ℚ) < L)).mpr
    (by exact_mod_cast (by omega : 60*N ≤ 28*L))
  have h1 : ∑ x ∈ B \ S, (d + if x ≤ 2*N then (1:ℚ) else 0) ≤ ∑ x ∈ B \ S, w N x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨h,k⟩ := mem_Ico.mp (mem_sdiff.mp hx).1
    split
    · unfold w
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < x by omega))]
      have hx2 : (x:ℚ) ≤ 2*N := by exact_mod_cast (show x ≤ 2*N by omega)
      nlinarith [mul_le_mul_of_nonneg_right du (Nat.cast_nonneg (α := ℚ) x)]
    · rw [add_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < x by omega))
        (by exact_mod_cast k.le)
  have h2 : ∑ x ∈ S \ B, (w N x + if 6*N < x then (1:ℚ) else 0) ≤ ∑ _x ∈ S \ B, d := by
    apply sum_le_sum
    intro x hx
    obtain ⟨h,k⟩ := mem_sdiff.mp hx
    have hx := lo x h
    have l : L ≤ x := by exact le_of_not_gt fun e => k (mem_Ico.mpr ⟨hx,e⟩)
    split
    · have : w N x ≤ 10 := (div_le_iff₀ (by exact_mod_cast (show 0 < x by omega) : (0:ℚ) < x)).mpr
        (by exact_mod_cast (by omega : 60*N ≤ 10*x))
      linarith
    · rw [add_zero]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < L by omega))
        (by exact_mod_cast l)
  have c : (B \ S).card = (S \ B).card := card_sdiff_eq_card_sdiff_iff.mpr (by
    unfold B
    rw [Nat.card_Ico]
    omega)
  have sub1 : primes N \ S ⊆ (B \ S).filter (· ≤ 2*N) := by
    intro x hx
    simp only [primes,Finset.mem_sdiff,mem_filter,mem_range] at hx
    simp only [B,mem_filter,Finset.mem_sdiff,mem_Ico]
    exact ⟨⟨⟨by omega,by omega⟩,hx.2⟩,by omega⟩
  have sub2 : S.filter (6*N < ·) ⊆ (S \ B).filter (6*N < ·) := by
    intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,fun e => by have := (mem_Ico.mp e).2; omega⟩,k⟩
  refine (Nat.add_le_add (card_le_card sub1) (card_le_card sub2)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,c] at h1
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h2
  have diff : ∑ x ∈ B \ S, w N x - ∑ x ∈ S \ B, w N x =
      (∑ x ∈ B, w N x) - ∑ x ∈ S, w N x := by
    have e1 : B \ S = B \ (B ∩ S) := by ext; simp
    have e2 : S \ B = S \ (B ∩ S) := by ext; simp
    rw [e1,e2,sum_sdiff_eq_sub inter_subset_left,sum_sdiff_eq_sub inter_subset_right]
    ring
  change ∑ x ∈ B, w N x ≤ _ at hb
  apply Nat.cast_le (α := ℚ) |>.mp
  push_cast
  linarith

lemma growth (N K : ℕ) (hn : 256*(512+(K+1)*(K+1)) ≤ N) :
    (6*N)^(sqrt (2*N)+K+1) ≤ 4^(68*(N/256)) := by
  let t := N/256
  let s := sqrt (2*t)
  have ht : 512 ≤ t := by unfold t; omega
  have hn' : N < 256*(t+1) := by unfold t; omega
  have hk : K+1 ≤ s := Nat.le_sqrt.mpr (by unfold t; omega)
  have hu : sqrt (2*N) ≤ 33*s := by
    have h := Nat.lt_succ_sqrt (2*t)
    change 2*t < (s+1)*(s+1) at h
    have h' := Nat.le_sqrt.mp (le_refl (sqrt (2*N)))
    have hs : 10 ≤ s := Nat.le_sqrt.mpr (by omega)
    by_contra! he
    nlinarith [Nat.mul_self_le_mul_self he.le]
  have base : 6*N ≤ (2*t)^2 := by nlinarith
  have h := bertrand_main_inequality ht
  have sub : (2*t)^s ≤ 4^t :=
    le_trans (by
      change (2*t)^s ≤ t * (2*t)^s * 4^(2*t/3)
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))) h
  calc
    _ ≤ ((2*t)^2)^(sqrt (2*N)+K+1) := Nat.pow_le_pow_left base _
    _ ≤ ((2*t)^s)^68 := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (4^t)^68 := Nat.pow_le_pow_left sub _
    _ = _ := by rw [← pow_mul,mul_comm t]

lemma large (N K : ℕ) (hn : 256*(512+(K+1)*(K+1)) ≤ N) :
    (max (6*N) (2^(N/(32*(K+1)))))^K < ∏ p ∈ primes N, p := by
  let r := N/(32*(K+1))
  have hr : r*K ≤ N/32 := by
    have h : r*(32*(K+1)) ≤ N := Nat.div_mul_le_self _ _
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    nlinarith
  have hm : max (6*N) (2^r) ≤ 6*N*4^r := max_le
    (Nat.le_mul_of_pos_right _ (by positivity))
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  by_contra! he
  have h := Nat.four_pow_lt_mul_centralBinom N (by omega)
  apply h.not_ge
  calc
    _ ≤ 6*N * ((6*N)^sqrt (2*N) * 4^(2*N/3) * (6*N*4^r)^K) := by
      refine Nat.mul_le_mul (by omega) ((binomBound N (by omega)).trans ?_)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
        (he.trans (Nat.pow_le_pow_left hm _))
    _ = (6*N)^(sqrt (2*N)+K+1) * 4^(2*N/3) * (4^r)^K := by
      rw [mul_pow, pow_succ, pow_add]
      ring
    _ ≤ 4^(68*(N/256)) * 4^(2*N/3) * (4^r)^K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (growth N K hn))
    _ ≤ 4^N := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma upper {N K H : ℕ} (hn : 300 < N) (hh : 6*N ≤ H)
    (S : Finset ℕ) (lo : ∀ x ∈ S, N ≤ x) (hi : ∀ x ∈ S, x ≤ H)
    (eq : ∑ x ∈ S, (1/(x:ℚ)) = 1)
    (c : (primes N \ S).card + (S.filter (6*N < ·)).card ≤ K) :
    ∏ p ∈ primes N, p ≤ H^K := by
  let U := S.filter (6*N < ·)
  have pp (p) (h : p ∈ primes N ∩ S) : p.Prime ∧ N < p := by
    obtain ⟨h,_⟩ := mem_inter.mp h
    exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have dvd : (∏ p ∈ primes N ∩ S, p) ∣ ∏ x ∈ U, x :=
    prod_primes_dvd _ (fun p h => (pp p h).1.prime)
      (fun p h => forced hn (pp p h).1 (pp p h).2 S lo eq (mem_inter.mp h).2)
  have pos : 0 < ∏ x ∈ U, x := prod_pos (fun x hx => by
    have := lo x (mem_filter.mp hx).1
    omega)
  have e : primes N \ S = primes N \ (primes N ∩ S) := by ext; simp
  have b (T : Finset ℕ) (h : ∀ x ∈ T, x ≤ H) : ∏ x ∈ T, x ≤ H^T.card := by
    simpa using (prod_le_prod' (s := T) (f := id) (g := fun _ => H) h)
  rw [← prod_sdiff (inter_subset_left (s₁ := primes N) (s₂ := S)),← e]
  refine (Nat.mul_le_mul (b _ ?_) ((Nat.le_of_dvd pos dvd).trans (b U
    (fun x hx => hi x (mem_filter.mp hx).1)))).trans ?_
  · intro x hx
    have := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1
    omega
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) c

end Bounded295

open Bounded295

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R2.H2 := by
  intro A
  let K := 60*A
  refine ⟨32*(K+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (301+10*A),
    eventually_ge_atTop (256*(512+(K+1)*(K+1)))] with N hn hg
  intro m S hb hc lo hi eq
  apply (large N K hg).not_ge
  apply upper (by omega) (le_max_left _ _) S lo hi eq
  apply counts (L := N+(m+2)) (A := A) (by omega) S (by omega) lo
  · have e (x : ℕ) : w N x = 60*(N:ℚ)*(1/x) := by unfold w; ring
    simp_rw [e]
    rw [← mul_sum,eq,mul_one]
  · rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    rw [Fin.sum_univ_eq_sum_range (fun i => 1 / ((N+i : ℕ):ℚ))] at hb
    have e (x : ℕ) : w N x = 60*(N:ℚ)*(1/x) := by unfold w; ring
    simp_rw [e]
    rw [← mul_sum]
    linarith
