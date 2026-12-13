import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R2.H1 := by
  intro X d
  let S := Icc 1 X
  have weight (m : ℕ) : 2 ^ m.primeFactors.card ≤ m.divisors.card + 1 := by
    by_cases hm : m = 0
    · simp [hm]
    rw [Nat.card_divisors hm, ← Finset.prod_const]
    refine Nat.le_succ_of_le (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.succ_le_succ (hprime.factorization_pos_of_dvd hm hdvd)
  -- Positive shifted multiples inject into the positive multiples up to X.
  have multiples (a : ℕ) :
      (∑ n ∈ S, if a ∈ (n - d).divisors then 1 else 0) ≤ X / a := by
    rw [Finset.sum_boole, ← Nat.card_multiples']
    refine card_le_card_of_injOn (fun n => n - d) ?_ ?_
    · intro n hn
      obtain ⟨hn, ha⟩ := mem_filter.mp hn
      obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.sub_le n d).trans (mem_Icc.mp hn).2)), hne, hdvd⟩
    · intro n hn m hm he
      have h := (Nat.mem_divisors.mp (mem_filter.mp hn).2).2
      change n - d = m - d at he
      omega
  -- Each dyadic interval has at most 2^k terms, each at most X / 2^k.
  have block (k : ℕ) :
      (∑ a ∈ S.filter (fun a => Nat.log 2 a = k), X / a) ≤ X := by
    have sub : S.filter (fun a => Nat.log 2 a = k) ⊆ Ico (2 ^ k) (2 ^ (k+1)) := by
      intro a ha
      obtain ⟨haS, rfl⟩ := mem_filter.mp ha
      exact mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have h : 1 ≤ a := (mem_Icc.mp haS).1; omega),
        Nat.lt_pow_succ_log_self (by decide) a⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans ?_
    calc
      _ ≤ ∑ _a ∈ Ico (2 ^ k) (2 ^ (k+1)), X / 2 ^ k :=
        sum_le_sum fun a ha => Nat.div_le_div_left (mem_Ico.mp ha).1 (by positivity)
      _ = 2 ^ k * (X / 2 ^ k) := by
        rw [sum_const, smul_eq_mul, Nat.card_Ico, pow_succ, Nat.mul_two,
          Nat.add_sub_cancel]
      _ ≤ X := Nat.mul_div_le _ _
  have total : (∑ a ∈ S, X / a) ≤ X * (Nat.log 2 X + 1) := by
    have maps : Set.MapsTo (Nat.log 2) S (range (Nat.log 2 X + 1)) :=
      fun _ ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp ha).2))
    rw [← sum_fiberwise_of_maps_to maps]
    exact (sum_le_sum fun k _ => block k).trans (by simp [Nat.mul_comm])
  have expand (n : ℕ) (hn : n ∈ S) :
      (n - d).divisors.card = ∑ a ∈ S, if a ∈ (n - d).divisors then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter]
    congr 1
    symm
    apply inter_eq_right.mpr
    intro a ha
    obtain ⟨hdvd, hne⟩ := Nat.mem_divisors.mp ha
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      hdvd).trans ((Nat.sub_le n d).trans (mem_Icc.mp hn).2)⟩
  calc
    _ ≤ ∑ n ∈ S, ((n - d).divisors.card + 1) := sum_le_sum fun n _ => weight (n - d)
    _ = (∑ a ∈ S, ∑ n ∈ S, if a ∈ (n - d).divisors then 1 else 0) + X := by
      rw [sum_add_distrib, sum_congr rfl expand, sum_comm]
      simp [S]
    _ ≤ X * (Nat.log 2 X + 1) + X :=
      Nat.add_le_add_right ((sum_le_sum fun a _ => multiples a).trans total) _
    _ = X * (Nat.log 2 X + 2) := (Nat.mul_succ _ _).symm
