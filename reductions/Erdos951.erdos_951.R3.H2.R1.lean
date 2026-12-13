import OMAReductions.R_Erdos951_erdos_951_R3

open Filter Finset
open scoped Nat.Prime Finsupp

namespace OMA.R_Erdos951_erdos_951_R3_H2_R1

/- We use zero-based prime indices. A run of generators below their
corresponding primes either persists forever or must restart each time
two successive generators fit into the same indexed prime gap. -/

section Hypotheses

def H1 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    (∀ i : ℕ, ∃ m : ℕ, a i = (m : ℝ)) →
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊

/-- Rule out a tail lying strictly below the corresponding primes. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    (∃ i : ℕ, ∀ m : ℕ, a i ≠ (m : ℝ)) →
    ∀ N : ℕ, ∃ n ≥ N, (Nat.nth Nat.Prime n : ℝ) ≤ a n

/-- Only gaps containing both indexed generators are at issue.
The upper endpoint is excluded and the lower endpoint is included. -/
def H3 : Prop :=
  ∀ a : ℕ → ℝ, 1 < a 0 → StrictMono a → Erdos951.Erdos951Prop a →
    (∃ i : ℕ, ∀ m : ℕ, a i ≠ (m : ℝ)) →
    {n : ℕ | a n ∈ Set.Ico (Nat.nth Nat.Prime n : ℝ) (Nat.nth Nat.Prime (n+1) : ℝ) ∧
      a (n+1) ∈ Set.Ico (Nat.nth Nat.Prime n : ℝ) (Nat.nth Nat.Prime (n+1) : ℝ)}.Finite

end Hypotheses

/- The rank argument below is adapted from R3 and studer's R2.
The parent declarations for this argument are private. -/
private theorem generators_pos (a : ℕ → ℝ) (hfirst : 1 < a 0) (hmono : StrictMono a) :
    ∀ i : ℕ, 0 < a i := fun i =>
  lt_of_lt_of_le (lt_trans zero_lt_one hfirst) (hmono.monotone (Nat.zero_le i))
private theorem log_indicator (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (s : Finset ℕ)
    (f : ℕ → ℕ) :
    Real.log (beurlingInteger a (Finsupp.indicator s (fun i _ => f i))) =
      ∑ i ∈ s, (f i : ℝ) * Real.log (a i) := by
  rw [beurlingInteger, Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset _ _)
    _ (fun _ _ => pow_zero _), Real.log_prod (fun i _ => pow_ne_zero _ (ha i).ne')]
  apply sum_congr rfl
  intro i hi
  rw [Finsupp.indicator_of_mem hi, Real.log_pow]

/-- An integer relation among the logs would identify two Beurling integers with distinct
nonnegative exponent vectors. Clearing denominators gives the same independence over `ℚ`. -/
private theorem logs_independent (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) :
    LinearIndependent ℚ (fun i => Real.log (a i)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply linearIndependent_iff'.mpr
  intro s g rel i hi
  let pos (j : ℕ) := (g j).toNat
  let neg (j : ℕ) := (-g j).toNat
  have split (j : ℕ) : (g j : ℝ) = (pos j : ℝ) - (neg j : ℝ) := by
    exact_mod_cast (show g j = (pos j : ℤ) - (neg j : ℤ) by dsimp [pos,neg]; omega)
  have logs :
      Real.log (beurlingInteger a (Finsupp.indicator s (fun j _ => pos j))) =
      Real.log (beurlingInteger a (Finsupp.indicator s (fun j _ => neg j))) := by
    rw [log_indicator a ha, log_indicator a ha, ← sub_eq_zero, ← sum_sub_distrib]
    simpa only [zsmul_eq_mul,split,sub_mul] using rel
  have bp (v : ℕ →₀ ℕ) : 0 < beurlingInteger a v :=
    Finset.prod_pos (fun j _ => pow_pos (ha j) (v j))
  have equal := Real.log_injOn_pos (bp _) (bp _) logs
  have expEq : Finsupp.indicator s (fun j _ => pos j) =
      Finsupp.indicator s (fun j _ => neg j) := by
    by_contra hne
    have impossible := sep _ _ hne
    rw [equal, sub_self, abs_zero] at impossible
    linarith
  have at_i := DFunLike.congr_fun expEq i
  simp only [Finsupp.indicator_of_mem hi] at at_i
  dsimp [pos,neg] at at_i
  omega

/-! ## The rank bound -/

private theorem supported_finset_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) (S : Finset ℕ) (P : Finset ℕ)
    (supported : ∀ i ∈ S, Real.log (a i) ∈
      Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) :
    S.card ≤ P.card := by
  classical
  let L := Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)
  let v (i : S) : L := ⟨Real.log (a i), supported i i.property⟩
  have hli : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp (f := L.subtype)
    exact (logs_independent a ha sep).comp Subtype.val Subtype.val_injective
  calc
    S.card = Fintype.card S := (Fintype.card_coe _).symm
    _ ≤ Module.finrank ℚ L := hli.fintype_card_le_finrank
    _ ≤ (P.image (fun p : ℕ => Real.log (p:ℝ))).card := finrank_span_finset_le_card ..
    _ ≤ P.card := card_image_le

/-- This applies to any set of indices without an a priori finiteness or height condition. -/
private theorem supported_set_card (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (sep : Erdos951.Erdos951Prop a) (S : Set ℕ) (P : Finset ℕ)
    (supported : ∀ i ∈ S, Real.log (a i) ∈
      Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)) :
    S.Finite ∧ S.ncard ≤ P.card := by
  classical
  have bound (T : Set ℕ) (hT : T.Finite) (hsub : T ⊆ S) : T.ncard ≤ P.card := by
    rw [Set.ncard_eq_toFinset_card _ hT]
    exact supported_finset_card a ha sep hT.toFinset P fun i hi =>
      supported i (hsub (hT.mem_toFinset.mp hi))
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨T,hTS,hT,hcard⟩ := Set.Infinite.exists_subset_ncard_eq hinf (P.card+1)
    have := bound T hT hTS
    omega
  exact ⟨hS,bound S hS (fun _ hi => hi)⟩

/-- Prime factorization puts the log of an ordinary smooth integer in the rational span of the
logs of its allowed prime factors. -/
private theorem log_nat_mem (P : Finset ℕ) (u : ℕ) (hu : u ≠ 0) (hs : u.primeFactors ⊆ P) :
    Real.log (u:ℝ) ∈ Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ) := by
  classical
  have eq : (u:ℝ) = ∏ p ∈ u.primeFactors, (p:ℝ)^u.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hu
  rw [eq, Real.log_prod (fun p hp => pow_ne_zero _ (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  apply Submodule.sum_mem
  intro p hp
  rw [Real.log_pow]
  have hm := (Submodule.span ℚ (↑(P.image (fun p : ℕ => Real.log (p:ℝ))) : Set ℝ)).smul_mem
    (u.factorization p : ℚ) (Submodule.subset_span (Finset.mem_image_of_mem _ (hs hp)))
  simpa [Rat.smul_def] using hm

/-! ## Integer generators give the target -/

private theorem target_of_generators_int (a : ℕ → ℝ) (hfirst : 1 < a 0)
    (hmono : StrictMono a) (hsep : Erdos951.Erdos951Prop a)
    (hint : ∀ i, ∃ m : ℕ, a i = (m : ℝ)) :
    ∀ᶠ x : ℝ in atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊ := by
  classical
  choose b hb using hint
  have hpos := generators_pos a hfirst hmono
  filter_upwards with x
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine (supported_set_card a hpos hsep {i : ℕ | a i ≤ x} (Nat.primesLE ⌊x⌋₊) ?_).2
  intro i hi
  rw [hb i]
  refine log_nat_mem (Nat.primesLE ⌊x⌋₊) (b i) ?_ ?_
  · rintro h0
    have h0' : (0 : ℝ) < a i := hpos i
    rw [hb i, h0] at h0'
    simpa using h0'
  · intro p hp
    refine Nat.mem_primesLE.mpr ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    apply Nat.le_floor
    have hp' : (p : ℝ) ≤ (b i : ℝ) := Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hp)
    calc (p : ℝ) ≤ (b i : ℝ) := hp'
      _ = a i := (hb i).symm
      _ ≤ x := hi

theorem H1_proof : H1 := target_of_generators_int

theorem main : H1 → H2 → H3 → OMA.R_Erdos951_erdos_951_R3.H2 := by
  intro hInt hReturn hGaps a hf hm hs _hd
  by_cases hi : ∀ i : ℕ, ∃ m : ℕ, a i = (m : ℝ)
  · exact hInt a hf hm hs hi
  push Not at hi
  obtain ⟨B, hB⟩ := (hGaps a hf hm hs hi).bddAbove
  obtain ⟨N, hN, hstart⟩ := hReturn a hf hm hs hi (B+1)
  have tail : ∀ n ≥ N, (Nat.nth Nat.Prime n : ℝ) ≤ a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hstart
    | succ n hn ih =>
      by_contra! h
      have lt := hm (Nat.lt_succ_self n)
      have bad : n ≤ B := hB (show a n ∈ Set.Ico (Nat.nth Nat.Prime n : ℝ)
          (Nat.nth Nat.Prime (n+1) : ℝ) ∧ a (n+1) ∈ Set.Ico (Nat.nth Nat.Prime n : ℝ)
          (Nat.nth Nat.Prime (n+1) : ℝ) from
        ⟨⟨ih, lt.trans h⟩, ⟨ih.trans lt.le, h⟩⟩)
      omega
  filter_upwards [((Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop).eventually
    (eventually_ge_atTop N))] with x hx
  let k := π ⌊x⌋₊
  have hk : ⌊x⌋₊ + 1 ≤ Nat.nth Nat.Prime k :=
    Nat.le_nth_count' (p := Nat.Prime) (Nat.exists_infinite_primes (⌊x⌋₊ + 1) |>.imp
      fun _ h => And.symm h)
  have hlt : x < a k := (Nat.lt_floor_add_one x).trans_le
    (le_trans (by exact_mod_cast hk : (⌊x⌋₊ : ℝ) + 1 ≤ (Nat.nth Nat.Prime k : ℝ))
      (tail k hx))
  have sub : {i : ℕ | a i ≤ x} ⊆ Set.Iio k := fun i hi =>
    hm.lt_iff_lt.mp (lt_of_le_of_lt hi hlt)
  simpa [k] using Set.ncard_le_ncard sub (Set.finite_Iio k)

end OMA.R_Erdos951_erdos_951_R3_H2_R1
