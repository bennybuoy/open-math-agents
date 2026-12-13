import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R2

open Finset

/-- A fixed consequence of the zero density of primes. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    8 * ((Icc 2 (5*m)).filter Nat.Prime).card ≤ m

/-- Count large primes at which the two endpoint quotients differ. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
      8 * ((Ioc (5*m) (t*m+m)).filter fun p : ℕ =>
        p.Prime ∧ t*m / (p*p) < (t*m+m) / (p*p)).card < m

lemma tail (m n : ℕ) (hn : 3 ≤ n) :
    (∑ p ∈ Ico 3 n, m / (p*p)) + m / (n-1) ≤ m / 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, Nat.add_sub_cancel, add_assoc]
    refine le_trans (Nat.add_le_add_left ?_ _) ih
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n-1)).2
    have a := Nat.div_mul_le_self m (n*n)
    have b := Nat.div_mul_le_self m n
    have c : m / (n*n) * n ≤ m / n := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).2
      rwa [mul_assoc]
    rw [Nat.mul_sub, mul_one]
    apply Nat.sub_le_iff_le_add.mpr
    rw [add_mul]
    have := Nat.zero_le (m / (n*n))
    omega

lemma hits (x m q : ℕ) (hq : 0 < q) :
    ((Ioc x (x+m)).filter fun y => q ∣ y).card ≤ m / q + 1 := by
  have h : ((Ioc x (x+m)).filter fun y => q ∣ y).card ≤
      (Ioc (x/q) ((x+m)/q)).card := by
    apply card_le_card_of_injOn (fun y => y/q)
    · intro y hy
      obtain ⟨hy, hd⟩ := mem_filter.mp hy
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hy
      exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hq).2
        (by rwa [Nat.div_mul_cancel hd]), Nat.div_le_div_right hu⟩
    · intro y hy z hz he
      change y / q = z / q at he
      rw [← Nat.div_mul_cancel (mem_filter.mp hy).2, he,
        Nat.div_mul_cancel (mem_filter.mp hz).2]
  rw [Nat.card_Ioc] at h
  have a := Nat.mod_add_div x q
  have b := Nat.mod_add_div m q
  have c := Nat.mod_lt x hq
  have d := Nat.mod_lt m hq
  have e : (x+m)/q < x/q + m/q + 2 := by
    apply (Nat.div_lt_iff_lt_mul hq).2
    nlinarith
  have := Nat.zero_le (m/q)
  omega

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H2 := by
  rintro ⟨A, hA⟩ hB k hk
  have aux : ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
      ∀ t : ℕ, m ^ (k - 1) ≤ t → t ≤ 4 ^ k * m ^ (k - 1) →
      8 * ((Ioc (5*m) (t*m+m)).filter fun p : ℕ =>
        p.Prime ∧ t*m / (p*p) < (t*m+m) / (p*p)).card < m := by
    by_cases h : 3 ≤ k
    · exact hB k h
    have : k = 2 := by omega
    subst k
    refine ⟨1, fun m hm t _ ht => ?_⟩
    norm_num at ht
    have he : ((Ioc (5*m) (t*m+m)).filter fun p : ℕ =>
        p.Prime ∧ t*m / (p*p) < (t*m+m) / (p*p)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, _, hj⟩ := mem_filter.mp hp
      have hl := (mem_Ioc.mp hp).1
      have hz : (t*m+m)/(p*p) = 0 := Nat.div_eq_of_lt (by
        nlinarith [Nat.mul_le_mul_right m ht])
      rw [hz] at hj
      exact Nat.not_lt_zero _ hj
    rw [he, card_empty, mul_zero]
    exact hm
  obtain ⟨B, hB'⟩ := aux
  refine ⟨max A B, fun m hm t hl hu => ?_⟩
  have ha := hA m (le_trans (le_max_left _ _) hm)
  have hb := hB' m (le_trans (le_max_right _ _) hm) t hl hu
  let x := t*m
  let S := (Icc 2 (5*m)).filter Nat.Prime
  let L := (Ioc (5*m) (x+m)).filter fun p : ℕ =>
    p.Prime ∧ x / (p*p) < (x+m) / (p*p)
  let P := S ∪ L
  have hc : 4 * P.card < m := by
    change 8 * S.card ≤ m at ha
    change 8 * L.card < m at hb
    unfold P
    have := card_union_le S L
    omega
  have sub : P ⊆ insert 2 (Ico 3 (x+6*m+3)) := by
    intro p hp
    rw [mem_insert, mem_Ico]
    rcases mem_union.mp hp with hs | hs
    · have := mem_Icc.mp (mem_filter.mp hs).1
      omega
    · have := mem_Ioc.mp (mem_filter.mp hs).1
      have := (mem_filter.mp hs).2.1.two_le
      omega
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => m / (p*p))
    sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp)] at hs
  have ht := tail m (x+6*m+3) (by omega)
  let F := fun p : ℕ => (Ioc x (x+m)).filter fun y => p*p ∣ y
  have bound : (P.biUnion F).card < m := by
    calc
      _ ≤ ∑ p ∈ P, (F p).card := card_biUnion_le
      _ ≤ ∑ p ∈ P, (m / (p*p) + 1) := by
        refine sum_le_sum fun p hp => hits x m (p*p) ?_
        have h := sub hp
        rw [mem_insert, mem_Ico] at h
        have : 0 < p := by omega
        positivity
      _ < m := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        norm_num at hs
        have := Nat.zero_le (m / (x+6*m+3-1))
        omega
  by_contra! h
  have cover : Ioc x (x+m) ⊆ P.biUnion F := by
    intro y hy
    obtain ⟨hxy, hym⟩ := mem_Ioc.mp hy
    obtain ⟨p, hp, hle, hd⟩ := h (y-x) (by omega) (by omega)
    change p*p ≤ x + (y-x) at hle
    change p*p ∣ x + (y-x) at hd
    rw [Nat.add_sub_of_le hxy.le] at hle hd
    refine mem_biUnion.mpr ⟨p, ?_, mem_filter.mpr ⟨hy, hd⟩⟩
    apply mem_union.mpr
    by_cases hv : p ≤ 5*m
    · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hv⟩, hp⟩)
    have hpp := hp.pos
    refine Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by nlinarith⟩, hp, ?_⟩)
    apply lt_of_lt_of_le _ (Nat.div_le_div_right hym)
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hpp hpp)).2
    rwa [Nat.div_mul_cancel hd]
  have := card_le_card cover
  rw [Nat.card_Ioc] at this
  omega

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1_H2_R2
