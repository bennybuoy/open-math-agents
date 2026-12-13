import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R2
/-! A second moment sieve for primes in a progression. -/
open Finset

namespace ProgressionBound

private lemma blocks (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ range (m*n), f i = ∑ j ∈ range m, ∑ i ∈ range n, f (n*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, Nat.mul_comm m n]

private lemma complete (s : Finset ℕ) (D b : ℕ) (g : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ D) :
    ∑ k ∈ range (∏ p ∈ s, p), ∏ p ∈ s, g p ((D*k+b)%p) =
      ∏ p ∈ s, ∑ i ∈ range p, g p i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨pp, hd⟩ := hs p (mem_insert_self _ _)
    have ht := fun r (hr : r ∈ s) => hs r (mem_insert_of_mem hr)
    let M := ∏ r ∈ s, r
    have hc : p.Coprime (D*M) := (pp.coprime_iff_not_dvd.mpr hd).mul_right (by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact pp.coprime_iff_not_dvd.mpr fun h => hp (((ht r hr).1.dvd_iff_eq pp.ne_one).mp h ▸ hr))
    rw [prod_insert hp, prod_insert hp, blocks, sum_comm, ← ih ht, mul_sum]
    apply sum_congr rfl
    intro i hi
    have aux (j : ℕ) : D*(M*j+i)+b = D*M*j+(D*i+b) := by ring
    have fix (j : ℕ) : (∏ r ∈ s, g r ((D*(M*j+i)+b)%r)) =
        ∏ r ∈ s, g r ((D*i+b)%r) := by
      apply prod_congr rfl
      intro r hr
      have hh : r ∣ D*M*j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_prod_of_mem id hr) _) _
      rw [aux, Nat.add_mod, Nat.mod_eq_zero_of_dvd hh, zero_add, Nat.mod_mod]
    change (∑ j ∈ range p, ∏ r ∈ insert p s, g r ((D*(M*j+i)+b)%r)) = _
    simp_rw [prod_insert hp, fix]
    rw [← sum_mul]
    congr 1
    simp_rw [aux]
    let f := fun j => (D*M*j+(D*i+b))%p
    have inj : Set.InjOn f ↑(range p) := by
      intro x hx y hy h
      exact (Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_right_cancel' (D*i+b) h)).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
    have eq : (range p).image f = range p :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun j _ => mem_range.mpr (Nat.mod_lt _ pp.pos))
        (card_image_of_injOn inj).ge
    exact (sum_image (f := g p) inj).symm.trans (by rw [eq])

private lemma approx (s : Finset ℕ) (D X : ℕ) (g : ℕ → ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ D)
    (hg : ∀ p ∈ s, ∀ i, |g p i| ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (hm : (∏ p ∈ s, ∑ i ∈ range p, g p i) ≤
      (∏ p ∈ s, (p : ℝ)) * u) :
    ∑ k ∈ range X, ∏ p ∈ s, g p ((D*k+1)%p) ≤ X*u + ∏ p ∈ s, (p : ℝ) := by
  let M := ∏ p ∈ s, p
  have hM : 0 < M := prod_pos fun p hp => (hs p hp).1.pos
  have e : (M : ℝ) = ∏ p ∈ s, (p : ℝ) := by simp [M]
  rw [← e] at hm ⊢
  conv_lhs => rw [← Nat.div_add_mod X M, Nat.mul_comm M, sum_range_add, blocks]
  apply add_le_add
  · calc
      _ ≤ ∑ _j ∈ range (X/M), (M : ℝ)*u := by
        apply sum_le_sum
        intro j _
        simp_rw [show ∀ i, D*(M*j+i)+1 = D*i+(D*(M*j)+1) from fun i => by ring]
        exact (complete s D (D*(M*j)+1) g hs).le.trans hm
      _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self _ _)) hu
  · calc
      _ ≤ ∑ _i ∈ range (X%M), (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        refine (le_abs_self _).trans ?_
        rw [abs_prod]
        exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => hg p hp _)
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt X hM).le

private noncomputable def w (p i : ℕ) : ℝ := (p : ℝ)⁻¹ - if i = 0 then 1 else 0

private lemma wfacts {p : ℕ} (hp : p.Prime) :
    (∀ i, |w p i| ≤ 1) ∧ (∑ i ∈ range p, w p i) = 0 ∧
    (∑ i ∈ range p, w p i * w p i) ≤ 1 := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
  have hz : 0 ∈ range p := mem_range.mpr hp.pos
  have hw : ∑ i ∈ range p, w p i = 0 := by
    simp [w, sum_sub_distrib, hz, h.ne']
  refine ⟨fun i => ?_, hw, ?_⟩
  · unfold w
    split <;> rw [abs_le] <;> constructor <;> linarith [inv_pos.mpr h]
  · simp_rw [show ∀ i, w p i * w p i = w p i * (p : ℝ)⁻¹ -
        (if i = 0 then w p i else 0) from fun i => by unfold w; split <;> ring]
    rw [sum_sub_distrib, ← sum_mul, hw, sum_ite_eq' _ _ _]
    simp [hz, w]

private noncomputable def wave (D a k : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, w p ((D*k+1)%p)

private lemma pairBound (D X a b : ℕ) (ha : Squarefree a) (hb : Squarefree b)
    (ca : a.Coprime D) (cb : b.Coprime D) :
    ∑ k ∈ range X, wave D a k * wave D b k ≤
      (if a = b then (X : ℝ) * (a : ℝ)⁻¹ else 0) + (a : ℝ)*b := by
  let A := a.primeFactors
  let B := b.primeFactors
  let g := fun p i => (if p ∈ A then w p i else 1) * (if p ∈ B then w p i else 1)
  have hs : ∀ p ∈ A ∪ B, Nat.Prime p ∧ ¬ p ∣ D := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact ⟨pp, pp.coprime_iff_not_dvd.mp (ca.of_dvd_left hd)⟩
    · obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp h
      exact ⟨pp, pp.coprime_iff_not_dvd.mp (cb.of_dvd_left hd)⟩
  have hg : ∀ p ∈ A ∪ B, ∀ i, |g p i| ≤ 1 := by
    intro p hp i
    have hi := (wfacts (hs p hp).1).1 i
    unfold g
    rw [abs_mul]
    exact mul_le_one₀ (by split <;> simp [hi]) (abs_nonneg _) (by split <;> simp [hi])
  have ea : (∏ p ∈ A, (p : ℝ)) = a := by rw [← Nat.cast_prod]; exact congrArg Nat.cast (Nat.prod_primeFactors_of_squarefree ha)
  have eb : (∏ p ∈ B, (p : ℝ)) = b := by rw [← Nat.cast_prod]; exact congrArg Nat.cast (Nat.prod_primeFactors_of_squarefree hb)
  have he : (∏ p ∈ A ∪ B, (p : ℝ)) ≤ (a : ℝ)*b := by
    rw [← ea, ← eb, ← prod_union_inter]
    apply le_mul_of_one_le_right (by positivity)
    exact one_le_prod (fun p hp => by exact_mod_cast (hs p
      (mem_union_left _ (mem_inter.mp hp).1)).1.one_le)
  have hm : (∏ p ∈ A ∪ B, ∑ i ∈ range p, g p i) ≤
      (∏ p ∈ A ∪ B, (p : ℝ)) * (if a = b then (a : ℝ)⁻¹ else 0) := by
    split
    next h =>
      have e : B = A := by simp [A,B,h]
      rw [e, union_idempotent, ea, mul_inv_cancel₀ (by exact_mod_cast ha.ne_zero)]
      apply prod_le_one
      · intro p hp
        simp only [g, e, hp, if_true]
        exact sum_nonneg fun i _ => mul_self_nonneg _
      · intro p hp
        simpa only [g, e, hp, if_true] using (wfacts (Nat.prime_of_mem_primeFactors hp)).2.2
    next h =>
      rw [mul_zero]
      apply le_of_eq
      by_contra hn
      apply h
      have eq : A = B := by
        ext p
        by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [hA,hB]
        · apply hn
          exact prod_eq_zero (mem_union_left _ hA) (by simpa [g,hA,hB] using
            (wfacts (Nat.prime_of_mem_primeFactors hA)).2.1)
        · apply hn
          exact prod_eq_zero (mem_union_right _ hB) (by simpa [g,hA,hB] using
            (wfacts (Nat.prime_of_mem_primeFactors hB)).2.1)
      exact_mod_cast ea.symm.trans ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, (p : ℝ)) eq).trans eb)
  have hh := approx _ D X g hs hg _ (by split <;> positivity) hm
  simp only [g, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr
    (show A ⊆ A ∪ B from subset_union_left), inter_eq_right.mpr
    (show B ⊆ A ∪ B from subset_union_right)] at hh
  rw [mul_ite, mul_zero] at hh
  exact hh.trans (add_le_add le_rfl he)

private def survivors (z : ℕ) (s : Finset ℕ) :=
  (Icc 1 z).filter fun a => ∀ r ∈ s, ¬ r ∣ a

private noncomputable def mass (t : Finset ℕ) := ∑ a ∈ t, (a : ℝ)⁻¹

private lemma remove (z : ℕ) (s : Finset ℕ) (hs : ∀ r ∈ s, 2 ≤ r) :
    mass (Icc 1 z) ≤ Real.exp (2 * mass s) * mass (survivors z s) := by
  induction s using Finset.induction_on with
  | empty => simp [mass,survivors]
  | @insert r s hr ih =>
    have hr2 := hs r (mem_insert_self _ _)
    have hr0 : 0 < r := by omega
    let T := survivors z s
    let U := survivors z (insert r s)
    have eq : T.filter (fun a => ¬ r ∣ a) = U := by
      ext a
      simp [T,U,survivors,and_assoc,and_left_comm,and_comm]
    have sub : T.filter (fun a => r ∣ a) ⊆ T.image (r * ·) := by
      intro a ha
      obtain ⟨h, b, rfl⟩ := mem_filter.mp ha
      obtain ⟨hi,hb⟩ := mem_filter.mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by by_contra! h0; simp [show b = 0 by omega] at hl,
          (Nat.le_mul_of_pos_left b hr0).trans hu⟩,
        fun i hi h => hb i hi (dvd_mul_of_dvd_right h _)⟩, rfl⟩
    have loss : mass T ≤ (r : ℝ)⁻¹ * mass T + mass U := by
      unfold mass
      conv_lhs => rw [← sum_filter_add_sum_filter_not T (fun a => r ∣ a), eq]
      refine add_le_add ?_ le_rfl
      refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
      rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr0 h), mul_sum]
      simp [mul_inv_rev, mul_comm]
    have h : (r : ℝ)⁻¹ ≤ 1/2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2)
    have ht : 0 ≤ mass T := by unfold mass; positivity
    have hu : 0 ≤ mass U := by unfold mass; positivity
    have step : mass T ≤ Real.exp (2 * (r : ℝ)⁻¹) * mass U := by
      have hh : (r : ℝ)⁻¹ * mass T ≤ mass U := by nlinarith
      have htt : mass T ≤ 2 * mass U := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu)
      nlinarith [mul_le_mul_of_nonneg_left htt (show 0 ≤ (r : ℝ)⁻¹ by positivity)]
    refine (ih fun i hi => hs i (mem_insert_of_mem hi)).trans ?_
    rw [show mass (insert r s) = mass s + (r : ℝ)⁻¹ by simp [mass,hr,add_comm],
      mul_add, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left step (Real.exp_pos _).le

private lemma mass_union (s t : Finset ℕ) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (by positivity)

private lemma moduli (d q z : ℕ) (hq : q.Prime)
    (hd : (∑ p ∈ d.primeFactors, (1 : ℝ) / p) ≤ 1) (hd0 : 0 < d) (hz : 1 ≤ z) :
    ∃ T : Finset ℕ, T ⊆ Icc 1 z ∧ (∀ a ∈ T, Squarefree a ∧ a.Coprime (d*q)) ∧
      1 ≤ mass T ∧ Real.log ((z : ℝ)+1) ≤ Real.exp 8 * mass T := by
  let S := (Ioo 1 (z+1)).image (fun i : ℕ => i^2)
  let R := d.primeFactors ∪ {q} ∪ S
  have hR : ∀ r ∈ R, 2 ≤ r := by
    intro r hr
    rcases mem_union.mp hr with h|h
    · rcases mem_union.mp h with h|h
      · exact (Nat.prime_of_mem_primeFactors h).two_le
      · rw [mem_singleton.mp h]; exact hq.two_le
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := (mem_Ioo.mp hi).1
      nlinarith
  have hS : mass S ≤ 2 := by
    unfold mass S
    rw [sum_image (by intro i _ j _ h; exact Nat.pow_left_injective (by decide : 2 ≠ 0) h)]
    push_cast
    exact (sum_Ioo_inv_sq_le 1 (z+1)).trans (by norm_num)
  have hm : mass R ≤ 4 := by
    have hd' : mass d.primeFactors ≤ 1 := by simpa [mass,one_div] using hd
    have hq' : mass {q} ≤ 1 := by
      simp only [mass,sum_singleton]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hq.one_le)
    exact (mass_union _ S).trans (by linarith [mass_union d.primeFactors {q}])
  refine ⟨survivors z R, filter_subset _ _, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hi,hh⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    constructor
    · apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp h
      have hle := (Nat.le_of_dvd hl (dvd_of_mul_right_dvd h)).trans hu
      exact hh (p*p) (mem_union_right _ (mem_image.mpr
        ⟨p,mem_Ioo.mpr ⟨hp.one_lt,by omega⟩,pow_two _⟩)) h
    · apply Nat.coprime_of_dvd
      intro p hp hpa h
      apply hh p _ hpa
      apply mem_union_left
      rcases hp.dvd_mul.mp h with h|h
      · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,h,hd0.ne'⟩)
      · exact mem_union_right _ (mem_singleton.mpr ((hq.dvd_iff_eq hp.ne_one).mp h).symm)
  · have hone : 1 ∈ survivors z R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hz⟩,
      fun r hr h => by have := hR r hr; have := Nat.eq_one_of_dvd_one h; omega⟩
    simpa [mass] using (single_le_sum (f := fun a : ℕ => (a : ℝ)⁻¹)
      (fun _ _ => by positivity) hone)
  · have hh : Real.log ((z : ℝ)+1) ≤ mass (Icc 1 z) := by
      simpa [mass,harmonic_eq_sum_Icc] using log_add_one_le_harmonic z
    exact hh.trans ((remove z R hR).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (by unfold mass; positivity)))

private lemma moment (D N z : ℕ) (T : Finset ℕ) (ht : T ⊆ Icc 1 z)
    (hT : ∀ a ∈ T, Squarefree a ∧ a.Coprime D) (hz : z^4 ≤ N) :
    ∑ k ∈ range N, (∑ a ∈ T, wave D a k)^2 ≤ N * mass T + (N : ℝ) := by
  have hsum : (∑ a ∈ T, (a : ℝ)) ≤ (z : ℝ)^2 := by
    calc
      _ ≤ ∑ _a ∈ T, (z : ℝ) := sum_le_sum fun a ha => Nat.cast_le.mpr (mem_Icc.mp (ht ha)).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_card ht))
          (by positivity)
  have hsq : (∑ a ∈ T, (a : ℝ))^2 ≤ N := by
    refine (pow_le_pow_left₀ (by positivity) hsum 2).trans ?_
    rw [← pow_mul]
    exact_mod_cast hz
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, ((if a = b then (N : ℝ)*(a : ℝ)⁻¹ else 0) + (a : ℝ)*b) := by
      apply sum_le_sum
      intro a ha
      rw [sum_comm]
      exact sum_le_sum fun b hb => pairBound D N a b (hT a ha).1 (hT b hb).1
        (hT a ha).2 (hT b hb).2
    _ = N * mass T + (∑ a ∈ T, (a : ℝ))^2 := by
      simp_rw [sum_add_distrib]
      congr 1
      · unfold mass
        rw [mul_sum]
        exact sum_congr rfl fun a ha => by simp [ha]
      · rw [sq, sum_mul_sum]
    _ ≤ _ := add_le_add le_rfl hsq

private lemma count (D N z : ℕ) (hD : 0 < D) (T : Finset ℕ) (ht : T ⊆ Icc 1 z)
    (hT : ∀ a ∈ T, Squarefree a ∧ a.Coprime D) (hm : 1 ≤ mass T) (hz : z^4 ≤ N)
    (hz1 : 1 ≤ z) :
    (((range N).filter fun k => (D*k+1).Prime).card : ℝ) * mass T ≤ 3 * N := by
  let S := (range N).filter fun k => (D*k+1).Prime
  let U := S.filter fun k => z ≤ k
  have hU : (U.card : ℝ) * mass T ≤ 2 * N := by
    apply le_of_mul_le_mul_right _ (show 0 < mass T by linarith)
    rw [mul_assoc, ← sq]
    calc
      _ = ∑ k ∈ U, (∑ a ∈ T, wave D a k)^2 := by
        rw [← nsmul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro k hk
        obtain ⟨hs,hkz⟩ := mem_filter.mp hk
        have hp := (mem_filter.mp hs).2
        have hlarge : z < D*k+1 := Nat.lt_succ_of_le (hkz.trans (Nat.le_mul_of_pos_left k hD))
        unfold mass
        congr 1
        apply sum_congr rfl
        intro a ha
        unfold wave
        have e : (a : ℝ) = ∏ p ∈ a.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hT a ha).1]
        rw [e, ← prod_inv_distrib]
        apply prod_congr rfl
        intro p hpa
        have hne : (D*k+1)%p ≠ 0 := by
          intro h
          have he := (hp.dvd_iff_eq (Nat.prime_of_mem_primeFactors hpa).ne_one).mp
            (Nat.dvd_of_mod_eq_zero h)
          have := (Nat.le_of_dvd (mem_Icc.mp (ht ha)).1 (Nat.dvd_of_mem_primeFactors hpa)).trans
            (mem_Icc.mp (ht ha)).2
          omega
        simp [w,hne]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg ((filter_subset _ S).trans (filter_subset _ _))
        (fun _ _ _ => sq_nonneg _)).trans ((moment D N z T ht hT hz).trans
          (by nlinarith [show (0 : ℝ) ≤ N by positivity]))
  have small : (z : ℝ)*mass T ≤ N := by
    have hh : mass T ≤ z := by
      unfold mass
      refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun a ha =>
        inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp (ht ha)).1)).trans ?_
      simpa using (Nat.cast_le (α := ℝ)).mpr (show T.card ≤ z by simpa using card_le_card ht)
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    rw [← sq]
    exact_mod_cast (Nat.pow_le_pow_right hz1 (by decide : 2 ≤ 4)).trans hz
  have sub : S ⊆ range z ∪ U := fun k hk => (lt_or_ge k z).elim
    (fun h => mem_union_left _ (mem_range.mpr h)) (fun h => mem_union_right _ (mem_filter.mpr ⟨hk,h⟩))
  have hc : (S.card : ℝ) ≤ z + (U.card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (by simpa using card_union_le (range z) U)
  change (S.card : ℝ) * mass T ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ mass T by linarith)]

private lemma cutoff (X q n : ℕ) (hx : 2 ≤ X) (hp : q.Prime) (hn : 2 ≤ n)
    (hc : q^n ≤ X^(n-1)) :
    let N := X/q+1
    let z := N.sqrt.sqrt
    N*q ≤ 2*X ∧ z^4 ≤ N ∧ 1 ≤ z ∧
      Real.log ((X+2 : ℕ) : ℝ) ≤ (8*(n : ℝ))*Real.log ((z : ℝ)+1) := by
  intro N z
  have hx0 : 0 < X := by omega
  have hxN : X < N*q := (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self _)
  have hpow : X < N^n := by
    have h : X^(n-1)*X < X^(n-1)*N^n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      calc
        _ < (N*q)^n := Nat.pow_lt_pow_left hxN (by omega)
        _ ≤ _ := by rw [mul_pow, mul_comm]; exact Nat.mul_le_mul_right _ hc
    exact lt_of_mul_lt_mul_left' h
  have hN : 1 < N := by
    by_contra! h
    have := (Nat.pow_le_pow_left h n).trans_eq (one_pow n)
    omega
  have hq : q ≤ X := (Nat.one_le_div_iff hp.pos).mp (by unfold N at hN; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold N
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self X q
    omega
  · rw [show 4 = 2*2 by rfl, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) _).trans (Nat.sqrt_le' _)
  · exact Nat.le_sqrt'.mpr (by norm_num; exact Nat.le_sqrt'.mpr (by norm_num; omega))
  · have hu : N ≤ (z+1)^4 := by
      rw [show 4 = 2*2 by rfl,pow_mul]
      exact (Nat.lt_succ_sqrt' N).le.trans
        (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' N.sqrt) 2)
    have he : X+2 ≤ (z+1)^(8*n) := by
      rw [show 8*n = 4*n*2 by ring,pow_mul,pow_mul]
      exact (show X+2 ≤ X^2 by nlinarith).trans
        (Nat.pow_le_pow_left (hpow.le.trans (Nat.pow_le_pow_left hu n)) 2)
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < ((X+2 : ℕ) : ℝ))
      (Nat.cast_le.mpr he)
    rw [Nat.cast_pow, Real.log_pow] at hh
    push_cast at hh ⊢
    exact hh

end ProgressionBound

open ProgressionBound

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R1_H2_R2.H2 := by
  intro n hn
  have hn0 : 0 < n := by omega
  refine ⟨48*n*Real.exp 8, 2, by positivity, ?_⟩
  intro X d q hx hd _ hw hp hc
  let N := X/q+1
  let z := N.sqrt.sqrt
  obtain ⟨hN,hz,hz1,hlog⟩ := cutoff X q n hx hp hn hc
  obtain ⟨T,ht,hT,hm,hl⟩ := moduli d q z hp hw hd hz1
  let S := (range N).filter fun k => (d*q*k+1).Prime
  have sub : (((Icc 1 X).filter fun k => (d*k+1).Prime).filter fun k => q ∣ k)
      ⊆ S.image (q * ·) := by
    intro k hk
    obtain ⟨h, m, rfl⟩ := mem_filter.mp hk
    obtain ⟨hi,hpr⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact (mem_Icc.mp hi).2))),
      by rwa [mul_assoc]⟩,rfl⟩
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)) ?_
  have hs : (S.card : ℝ)*mass T ≤ 3*N :=
    ProgressionBound.count (d*q) N z (Nat.mul_pos hd hp.pos) T ht hT hm hz hz1
  have hq : (0 : ℝ) < q := by exact_mod_cast hp.pos
  have hL : 0 < Real.log ((X+2 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
  have hN' : (N : ℝ)*q ≤ 2*X := by exact_mod_cast hN
  rw [one_div, ← div_eq_inv_mul, ← mul_div_assoc]
  apply (le_div_iff₀ hq).mpr
  apply (le_div_iff₀ hL).mpr
  calc
    _ ≤ (S.card : ℝ)*q*(8*n*(Real.exp 8*mass T)) :=
      mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left hl (by positivity)))
        (by positivity)
    _ = (S.card * mass T) * (8*n*Real.exp 8*q) := by ring
    _ ≤ (3*(N : ℝ)) * (8*n*Real.exp 8*q) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (N*q : ℝ)*(24*n*Real.exp 8) := by ring
    _ ≤ (2*(X : ℝ))*(24*n*Real.exp 8) := mul_le_mul_of_nonneg_right hN' (by positivity)
    _ = _ := by ring
