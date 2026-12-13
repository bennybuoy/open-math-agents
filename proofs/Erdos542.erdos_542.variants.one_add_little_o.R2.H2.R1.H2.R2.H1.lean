import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R2

/-! Periodic averaging and a uniform smooth-number tail estimate. -/
open Finset Filter
open scoped Classical Topology
namespace RootAverage

lemma smooth (K : ℕ) :
    Summable ((Nat.smoothNumbers (K+1)).indicator (fun b : ℕ => (1 : ℝ)/b)) := by
  let f : ℕ →* ℝ := ⟨⟨fun b => 1 / (b : ℝ), by simp⟩, by intros; simp [mul_comm]⟩
  have h : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(1 : ℝ)/p‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  apply summable_subtype_iff_indicator.mp
  convert (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h (K+1)).1 using 1
  funext b
  exact (Real.norm_of_nonneg (show 0 ≤ (1 : ℝ)/(b.val : ℝ) by positivity)).symm

noncomputable def c (M d : ℕ) : ℝ := if d.Coprime M then 1 else 0

lemma period (M a : ℕ) : ∑ i ∈ range M, c M (a+i) = ∑ i ∈ range M, c M i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have e := sum_range_succ' (fun i => c M (a+i)) M
    rw [sum_range_succ] at e
    have hp : c M (a+M) = c M a := by simp [c, Nat.coprime_add_self_left]
    rw [hp, ih, Nat.add_zero] at e
    simpa only [Nat.succ_add, Nat.add_succ] using (add_right_cancel e).symm

lemma avg (M L U : ℕ) (hm : 0 < M) (hl : 0 < L) (hu : L ≤ U)
    (S : Finset ℕ) (hs : ∀ d ∈ S, L+M < d ∧ d ≤ U ∧ d.Coprime M) :
    ∑ d ∈ S, (1 : ℝ)/d ≤
      (((Icc 1 M).filter fun d => d.Coprime M).card : ℝ) / M * Real.log ((U : ℝ)/L) := by
  let g (i x : ℕ) := c M (x+1+i) * (1/(x+1 : ℝ))
  have hg (i x : ℕ) : 0 ≤ g i x := by unfold g c; split <;> positivity
  have step (i : ℕ) (hi : i ∈ range M) :
      ∑ d ∈ S, (1 : ℝ)/d ≤ ∑ x ∈ Ico L U, g i x := by
    have hi' := mem_range.mp hi
    let p := fun d : ℕ => d-1-i
    have he (d : ℕ) (hd : d ∈ S) : p d + 1 + i = d := by
      have := (hs d hd).1
      unfold p
      omega
    calc
      _ ≤ ∑ d ∈ S, g i (p d) := by
        refine sum_le_sum fun d hd => ?_
        dsimp [g, c]
        rw [he d hd, if_pos (hs d hd).2.2, one_mul]
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (show p d + 1 ≤ d by have := he d hd; omega)
      _ = ∑ x ∈ S.image p, g i x := by
        rw [sum_image]
        intro a ha b hb hab
        exact (he a ha).symm.trans (by rw [hab, he b hb])
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hg i x)
        intro x hx
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
        obtain ⟨h1,h2,_⟩ := hs d hd
        have := he d hd
        exact mem_Ico.mpr (by omega)
  have hc : (∑ i ∈ range M, c M i) = (((Icc 1 M).filter fun d => d.Coprime M).card : ℝ) := by
    rw [← period M 1, ← Nat.Ico_zero_eq_range, sum_Ico_add, zero_add,
      Ico_add_one_right_eq_Icc]
    simp [c]
  have hlog : ∑ x ∈ Ico L U, (1 : ℝ)/(x+1 : ℝ) ≤ Real.log ((U : ℝ)/L) := by
    have up := hl.trans_le hu
    rw [Real.log_div (by positivity) (by positivity), ← sum_Ico_sub (fun k : ℕ => Real.log k) hu]
    refine sum_le_sum fun x hx => ?_
    have hx' : 0 < x := hl.trans_le (mem_Ico.mp hx).1
    push_cast
    rw [← Real.log_div (by positivity) (by positivity)]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  have h := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h
  simp only [g, ← sum_mul, period, hc, ← mul_sum] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (M : ℝ)]
  exact h.trans (mul_le_mul_of_nonneg_left hlog (by positivity))

lemma tail (K n : ℕ) (hn : 0 < n) (D : Finset ℕ) (B : ℕ → Finset ℕ)
    (hd : ∀ d ∈ D, 0 < d)
    (hb : ∀ d ∈ D, ∀ b ∈ B d, 1 ≤ b ∧ b ≤ n/d ∧ n/d < K*b) :
    ∑ d ∈ D, (1 : ℝ)/d * (∑ b ∈ B d, (1 : ℝ)/b) ≤
      K * ∑ b ∈ D.biUnion B, (1 : ℝ)/b := by
  calc
    _ ≤ ∑ d ∈ D, ∑ b ∈ D.biUnion B, if d ≤ n/b then (K : ℝ)/n else 0 := by
      refine sum_le_sum fun d h => ?_
      rw [mul_sum]
      refine le_trans (sum_le_sum (s := B d) (g := fun b => if d ≤ n/b then (K : ℝ)/n else 0) ?_)
        (sum_le_sum_of_subset_of_nonneg (fun b h' => mem_biUnion.mpr ⟨d,h,h'⟩)
          (by intros; split <;> positivity))
      intro b h'
      obtain ⟨bp,bl,bu⟩ := hb d h b h'
      have dp := hd d h
      rw [if_pos ((Nat.le_div_iff_mul_le bp).mpr (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le dp).mp bl)),
        div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        mul_comm (d : ℝ), ← mul_assoc]
      exact_mod_cast ((Nat.div_lt_iff_lt_mul dp).mp bu).le
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun b h => ?_
      obtain ⟨d,hd',h'⟩ := mem_biUnion.mp h
      have bp := (hb d hd' b h').1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : (D.filter fun a => a ≤ n/b).card ≤ n/b := by
        simpa [Nat.card_Icc] using card_le_card (show (D.filter fun a => a ≤ n/b) ⊆ Icc 1 (n/b) from
          fun a ha => mem_Icc.mpr ⟨hd a (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
      rw [← mul_div_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
        mul_comm _ (K : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_div_iff_mul_le bp).mp hc) (by positivity)

noncomputable def err (M t n : ℕ) : ℝ :=
  ((M : ℝ)+1) / ((n/(t+1) - M : ℕ) : ℝ)

lemma err_lim (M t : ℕ) : Tendsto (err M t) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => n/(t+1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*(t+1))] with n hn
    exact (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).mpr hn
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat M).comp hd))

lemma bound (M t : ℕ) (hm : 0 < M) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ d ∈ S, 0 < d ∧ d.Coprime M ∧ n/d = t) →
      ∑ d ∈ S, (1 : ℝ)/d ≤
        (((Icc 1 M).filter fun d => d.Coprime M).card : ℝ) / M *
        (Real.log (((t : ℝ)+1)/t) + err M t n) := by
  filter_upwards [eventually_ge_atTop ((M+1)*(t+1))] with n hn
  intro S hs
  let L := n/(t+1)-M
  let U := n/t
  have hl := (Nat.le_div_iff_mul_le (show 0 < t+1 by omega)).mpr hn
  have lp : 0 < L := by unfold L; omega
  have lu : L ≤ U := (Nat.sub_le _ _).trans (Nat.div_le_div_left (by omega) ht)
  have up := lp.trans_le lu
  have se (d : ℕ) (hd : d ∈ S) : L+M < d ∧ d ≤ U ∧ d.Coprime M := by
    obtain ⟨dp,cp,e⟩ := hs d hd
    have a := (Nat.div_lt_iff_lt_mul dp).mp (show n/d < t+1 by omega)
    have b := (Nat.div_lt_iff_lt_mul (show 0 < t+1 by omega)).mpr (by rwa [mul_comm] : n < d*(t+1))
    exact ⟨by unfold L; omega, (Nat.le_div_iff_mul_le ht).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le dp).mp e.ge), cp⟩
  refine (avg M L U hm lp lu S se).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnat : U*t ≤ (t+1)*(L+M+1) := by
    have e : L+M = n/(t+1) := by unfold L; omega
    rw [e]
    exact (Nat.div_mul_le_self n t).trans (Nat.lt_mul_div_succ n (by omega : 0 < t+1)).le
  have hr : (U : ℝ)/L ≤ ((t : ℝ)+1)/t * (((L : ℝ)+M+1)/L) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
  refine (Real.log_le_log (by positivity) hr).trans ?_
  rw [Real.log_mul (by positivity) (by positivity)]
  apply add_le_add_right
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  change _ ≤ ((M : ℝ)+1)/L
  exact le_of_eq (by field_simp; ring)

end RootAverage
open RootAverage

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R2.H1 := by
  intro K hK B hB ε hε
  have kp : 0 < K := by omega
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (smooth K) (ε/2/K) (by positivity)
  let T := K * s.sup id
  let M := K.factorial
  let A := Icc 1 T
  let r := (((Icc 1 M).filter fun d => d.Coprime M).card : ℝ) / M
  let w (t : ℕ) := ∑ b ∈ B t, (1 : ℝ)/b
  let l (t : ℕ) := Real.log (((t : ℝ)+1)/t)
  have lim : Tendsto (fun n => r * ∑ t ∈ A, (l t + err M t n) * w t) atTop
      (𝓝 (r * ∑ t ∈ A, l t * w t)) := by
    apply tendsto_const_nhds.mul
    apply tendsto_finsetSum
    intro t _
    simpa only [add_zero] using
      ((tendsto_const_nhds (x := l t)).add (err_lim M t)).mul (tendsto_const_nhds (x := w t))
  have ev : ∀ᶠ n : ℕ in atTop, ∀ t ∈ A, ∀ S : Finset ℕ,
      (∀ d ∈ S, 0 < d ∧ d.Coprime M ∧ n/d = t) →
      ∑ d ∈ S, (1 : ℝ)/d ≤ r * (l t + err M t n) :=
    (eventually_all_finset A).mpr (fun t ht => bound M t (Nat.factorial_pos _) (mem_Icc.mp ht).1)
  refine ⟨T, ?_⟩
  filter_upwards [ev, lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))),
    eventually_ge_atTop 1] with n hev hlim hn
  let D := (Icc 1 n).filter fun d => d.Coprime M
  let F := D.filter fun d => n/d ≤ T
  let G := D.filter fun d => ¬ n/d ≤ T
  let f := fun d : ℕ => (1 : ℝ)/d * w (n/d)
  have good : ∑ d ∈ F, f d ≤ r * ∑ t ∈ A, (l t + err M t n) * w t := by
    have maps (d : ℕ) (hd : d ∈ F) : n/d ∈ A := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      obtain ⟨dp,dn⟩ := mem_Icc.mp (mem_filter.mp h1).1
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dp).mpr (by simpa using dn),h2⟩
    rw [← sum_fiberwise_of_maps_to maps f, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hev t ht (F.filter fun d => n/d = t) ?_)
      (show 0 ≤ w t from sum_nonneg (by intros; positivity)))
    · rw [sum_mul]
      exact sum_le_sum fun d hd => by simp only [f, (mem_filter.mp hd).2, le_refl]
    · intro d hd
      obtain ⟨hd',e⟩ := mem_filter.mp hd
      obtain ⟨hi,hc⟩ := mem_filter.mp (mem_filter.mp hd').1
      exact ⟨(mem_Icc.mp hi).1,hc,e⟩
  have bad : ∑ d ∈ G, f d ≤ ε/2 := by
    let S := G.biUnion fun d => B (n/d)
    have info (b : ℕ) (hb : b ∈ S) : b ∈ Nat.smoothNumbers (K+1) ∧ b ∉ s := by
      obtain ⟨d,hd,h⟩ := mem_biUnion.mp hb
      obtain ⟨⟨j,hj⟩,hk⟩ := (hB _).2 b h
      have bp : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp ((hB _).1 h)).1
      constructor
      · refine Nat.mem_smoothNumbers.mpr ⟨bp, fun p hp => ?_⟩
        obtain ⟨pp,pb⟩ := (Nat.mem_primeFactorsList bp).mp hp
        exact Nat.lt_succ_of_le (pp.dvd_factorial.mp (pp.dvd_of_dvd_pow (pb.trans hj)))
      · intro hbs
        exact (mem_filter.mp hd).2 (hk.le.trans (Nat.mul_le_mul_left K (le_sup (f := id) hbs)))
    have small := hs S (Finset.disjoint_left.mpr (fun b hb => (info b hb).2))
    rw [sum_congr (s₂ := S) rfl (fun b hb => Set.indicator_of_mem (info b hb).1
      (fun b : ℕ => (1 : ℝ)/b))] at small
    refine (tail K n hn G (fun d => B (n/d)) ?_ ?_).trans ?_
    · intro d hd
      exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
    · intro d _ b hb
      obtain ⟨bp,bl⟩ := mem_Icc.mp ((hB _).1 hb)
      exact ⟨bp,bl,((hB _).2 b hb).2⟩
    · rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < K)).mp ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using small.le))
  change ∑ d ∈ D, f d ≤ r * (∑ t ∈ A, l t * w t) + ε
  rw [← sum_filter_add_sum_filter_not D (fun d => n/d ≤ T)]
  exact (add_le_add (good.trans hlim.le) bad).trans (by linarith)
