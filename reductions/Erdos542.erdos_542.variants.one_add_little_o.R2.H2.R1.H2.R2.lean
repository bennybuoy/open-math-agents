import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R2

open Finset Filter
open scoped Classical

/-- Pure averaging, without any separation condition. For fixed t the roots
lie in (n/(t+1), n/t] and are periodic modulo K!. The tail is controlled
by the convergent reciprocal series over K-smooth integers, since
t > T forces b > T/K and n/(Kb) < d ≤ n/b. -/
def H1 : Prop :=
  ∀ K : ℕ, 8 ≤ K → ∀ B : ℕ → Finset ℕ, (∀ t : ℕ, ((B t) ⊆ Icc 1 t ∧ ∀ b ∈ (B t), (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ t < K*b)) →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ᶠ n : ℕ in atTop,
      ∑ d ∈ ((Icc 1 n).filter fun d => Nat.Coprime d K.factorial), (1 : ℝ) / d * (∑ x ∈ (B (n/d)), (1 : ℝ)/x) ≤ (((Icc 1 K.factorial).filter fun d => Nat.Coprime d K.factorial).card : ℝ) / K.factorial *
        (∑ t ∈ Icc 1 T, Real.log (((t : ℝ)+1)/t) * (∑ x ∈ (B t), (1 : ℝ)/x)) + ε

/-- Finite independent packing problems on smooth numbers only.
The objective uses the logarithmic lengths of the quotient intervals. -/
def H2 : Prop :=
  ∀ K : ℕ, 8 ≤ K → ∀ T : ℕ, ∀ B : ℕ → Finset ℕ,
    (∀ t ∈ Icc 1 T, ((B t) ⊆ Icc 1 t ∧ ∀ b ∈ (B t), (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ t < K*b) ∧ Erdos542.IsLcmFree t (B t)) →
    (((Icc 1 K.factorial).filter fun d => Nat.Coprime d K.factorial).card : ℝ) / K.factorial *
        (∑ t ∈ Icc 1 T, Real.log (((t : ℝ)+1)/t) * (∑ x ∈ (B t), (1 : ℝ)/x)) ≤ 1

lemma factor (K a : ℕ) (ha : 0 < a) :
    ∃ d b : ℕ, Nat.Coprime d K.factorial ∧ (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ d*b = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hc : Nat.Coprime a K.factorial
    · exact ⟨a, 1, hc, ⟨0, one_dvd _⟩, mul_one _⟩
    let g := Nat.gcd a K.factorial
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
    have hg1 : 1 < g := by
      change g ≠ 1 at hc
      omega
    obtain ⟨c, he⟩ := Nat.gcd_dvd_left a K.factorial
    change a = g*c at he
    have hcp : 0 < c := Nat.pos_of_mul_pos_left (he ▸ ha : 0 < g*c)
    obtain ⟨d,b,hd,⟨j,hb⟩,hf⟩ := ih c (by nlinarith) hcp
    refine ⟨d,b*g,hd,⟨j+1, ?_⟩, ?_⟩
    · rw [pow_succ]
      exact Nat.mul_dvd_mul hb (Nat.gcd_dvd_right _ _)
    · rw [← mul_assoc, hf, mul_comm, ← he]

lemma optimum (K t : ℕ) : ∃ B : Finset ℕ,
    ((B ⊆ Icc 1 t ∧ ∀ b ∈ B, (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ t < K*b) ∧ Erdos542.IsLcmFree t B) ∧
    ∀ C : Finset ℕ, (C ⊆ Icc 1 t ∧ ∀ b ∈ C, (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ t < K*b) → Erdos542.IsLcmFree t C → (∑ x ∈ C, (1 : ℝ)/x) ≤ (∑ x ∈ B, (1 : ℝ)/x) := by
  let S := (Icc 1 t).powerset.filter fun C => (C ⊆ Icc 1 t ∧ ∀ b ∈ C, (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ t < K*b) ∧ Erdos542.IsLcmFree t C
  have hn : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [Erdos542.IsLcmFree]
  obtain ⟨B,hB,hmax⟩ := exists_max_image S (fun C => ∑ x ∈ C, (1 : ℝ)/x) hn
  exact ⟨B, (mem_filter.mp hB).2, fun C hw hl =>
    hmax C (mem_filter.mpr ⟨mem_powerset.mpr hw.1, hw, hl⟩)⟩

lemma union_bound (S : Finset ℕ) (D : ℕ → Finset ℕ) :
    ∑ a ∈ S.biUnion D, (1 : ℝ)/a ≤ ∑ d ∈ S, ∑ a ∈ D d, (1 : ℝ)/a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    rw [biUnion_insert, sum_insert hd]
    have h : (∑ a ∈ D d ∪ S.biUnion D, (1 : ℝ)/a) + (∑ a ∈ D d ∩ S.biUnion D, (1 : ℝ)/a) =
        (∑ a ∈ D d, (1 : ℝ)/a) + (∑ a ∈ S.biUnion D, (1 : ℝ)/a) := sum_union_inter
    have hp : 0 ≤ ∑ a ∈ D d ∩ S.biUnion D, (1 : ℝ)/a :=
      sum_nonneg (by intros; positivity)
    linarith

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1.H2 := by
  intro hav hfin K hK η hη
  choose B hB using optimum K
  obtain ⟨T,hT⟩ := hav K hK B (fun t => (hB t).1.1) η hη
  have hc := hfin K hK T B (fun t _ => (hB t).1)
  filter_upwards [hT] with n hn A hA hcut
  let C (d : ℕ) := (Icc 1 (n/d)).filter fun b => (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ d*b ∈ A
  let D (d : ℕ) := (C d).image (d * ·)
  have cover : A ⊆ (((Icc 1 n).filter fun d => Nat.Coprime d K.factorial)).biUnion D := by
    intro a ha
    obtain ⟨ha1,han⟩ := mem_Icc.mp (hA.1 ha)
    obtain ⟨d,b,hd,hb,e⟩ := factor K a ha1
    have dp : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
    have bp : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
    refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨dp, by nlinarith⟩,hd⟩,
      mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨bp, ?_⟩,hb,e.symm ▸ ha⟩,e⟩⟩
    exact (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm,e]; exact han)
  calc
    _ ≤ ∑ a ∈ (((Icc 1 n).filter fun d => Nat.Coprime d K.factorial)).biUnion D, (1 : ℝ)/a :=
      sum_le_sum_of_subset_of_nonneg cover (by intros; positivity)
    _ ≤ ∑ d ∈ ((Icc 1 n).filter fun d => Nat.Coprime d K.factorial), ∑ a ∈ D d, (1 : ℝ)/a :=
      union_bound _ D
    _ ≤ ∑ d ∈ ((Icc 1 n).filter fun d => Nat.Coprime d K.factorial), (1 : ℝ)/d * (∑ x ∈ (B (n/d)), (1 : ℝ)/x) := by
      refine sum_le_sum fun d hd => ?_
      have dp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have sub : C d ⊆ Icc 1 (n/d) := filter_subset _ _
      have hw : ((C d) ⊆ Icc 1 (n/d) ∧ ∀ b ∈ (C d), (∃ j : ℕ, b ∣ K.factorial ^ j) ∧ (n/d) < K*b) := by
        refine ⟨sub, fun b hb => ⟨(mem_filter.mp hb).2.1, ?_⟩⟩
        apply (Nat.div_lt_iff_lt_mul dp).mpr
        simpa [mul_assoc, mul_comm, mul_left_comm] using hcut _ (mem_filter.mp hb).2.2
      have hl : Erdos542.IsLcmFree (n/d) (C d) := by
        refine ⟨sub, ?_⟩
        intro b hb c hc' hne
        have hh := hA.2 (mem_filter.mp hb).2.2 (mem_filter.mp hc').2.2
          (fun e => hne (Nat.eq_of_mul_eq_mul_left dp e))
        change n < Nat.lcm (d*b) (d*c) at hh
        rw [Nat.lcm_mul_left, mul_comm] at hh
        exact (Nat.div_lt_iff_lt_mul dp).mpr hh
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hB (n/d)).2 _ hw hl) (by positivity))
      unfold D
      rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left dp e), mul_sum]
      exact le_of_eq (sum_congr rfl fun b _ => by push_cast; ring)
    _ ≤ 1 + η := hn.trans (add_le_add_left hc _)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R2
