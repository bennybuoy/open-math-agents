import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1

namespace OMA.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1

open Erdos769

/-- One finite block of consecutive tiling counts in each dimension. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ b : ℕ, ∀ k : ℕ, b ≤ k → k < b + (2^d - 1) → Admissible d k

/-- A sufficient threshold in one large dimension gives sufficient thresholds
in all sufficiently high dimensions, with arbitrarily small exponent loss.
The onset may depend on both the seed dimension and its threshold. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ b : ℕ,
    (∀ k : ℕ, b ≤ k → Admissible d k) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ a : ℕ,
      (∀ k : ℕ, a ≤ k → k < a + (2^n - 1) → Admissible n k) ∧
      ∀ k : ℕ,
      Real.log (b : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) + ε <
        Real.log ((k + 1 : ℕ) : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) → a ≤ k

/-- Bisecting each edge of a single tile gives this increment. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, Admissible n k → Admissible n (k + (2^n - 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos769_erdos_769_variants_growth_rate_R1.H2 := by
  classical
  intro hblock hprop hsplit
  have extend (n : ℕ) (hn : 1 ≤ n) (a : ℕ)
      (ha : ∀ k : ℕ, a ≤ k → k < a + (2^n - 1) → Admissible n k) :
      ∀ k : ℕ, a ≤ k → Admissible n k := by
    have hpos : 1 < (2 : ℕ)^n := one_lt_pow₀ (by decide) (by omega)
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h : k < a + (2^n - 1)
      · exact ha k hk h
      have ht := hsplit n hn _ (ih (k - (2^n - 1)) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : 2^n - 1 ≤ k)] at ht
  have hco (n : ℕ) (hn : 1 ≤ n) : ∃ a : ℕ, ∀ k : ℕ, a ≤ k → Admissible n k := by
    obtain ⟨a, ha⟩ := hblock n hn
    exact ⟨a, extend n hn a ha⟩
  have hex (n : ℕ) : ∃ b : ℕ, 1 ≤ n → IsCutoff n b := by
    by_cases hn : 1 ≤ n
    · have h := hco n hn
      refine ⟨Nat.find h, fun _ => ⟨Nat.find_spec h, ?_⟩⟩
      by_cases hz : Nat.find h = 0
      · exact Or.inl hz
      right
      intro ha
      have hm : Nat.find h ≤ Nat.find h - 1 := by
        apply Nat.find_min' h
        intro k hk
        by_cases he : k = Nat.find h - 1
        · exact he.symm ▸ ha
        exact Nat.find_spec h k (by omega)
      omega
    · exact ⟨0, fun h => (hn h).elim⟩
  choose c hc using hex
  refine ⟨c, hc, ?_⟩
  intro M hM
  have hp : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let ε : ℝ := 1 / (2 * (M : ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨D, hD⟩ := hprop ε he
  let f : ℕ → ℝ := fun n => Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))
  have hf (n : ℕ) (hn : 1 ≤ n) : 0 ≤ f n := by
    unfold f
    by_cases hz : c n = 0
    · simp [hz]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ c n by omega)))
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn)))
  let S : Set ℝ := {x | ∃ n : ℕ, D ≤ n ∧ 1 ≤ n ∧ f n = x}
  have hs : S.Nonempty := ⟨f (D+1), D+1, by omega, by omega, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, hn, rfl⟩
    exact hf n hn
  obtain ⟨_, ⟨d, hd, hd', rfl⟩, hnear⟩ :=
    exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) he)
  obtain ⟨N, hN⟩ := hD d hd (c d) (hc d hd').1
  have bounds (n : ℕ) (hn : max N (max D 1) ≤ n) :
      sInf S ≤ f n ∧ f n ≤ sInf S + 2 * ε := by
    refine ⟨csInf_le hb (show f n ∈ S from ⟨n, by omega, by omega, rfl⟩), ?_⟩
    have hn' : 1 ≤ n := by omega
    rcases (hc n hn').2 with hz | hbad
    · have hz' : f n = 0 := by simp [f, hz]
      linarith [hf d hd']
    have hz : c n ≠ 0 := by
      intro h
      exact hbad ((hc n hn').1 _ (by omega))
    by_contra! h
    apply hbad
    obtain ⟨a, ha, hbound⟩ := hN n (by omega)
    apply extend n hn' a ha
    apply hbound
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c n)]
    change f d + ε < f n
    linarith
  refine ⟨max N (max D 1), ?_⟩
  intro m hm n hn
  change |f m - f n| * (M : ℝ) ≤ 1
  have ha : |f m - f n| ≤ 2 * ε := by
    obtain ⟨a,b⟩ := bounds m hm
    obtain ⟨u,v⟩ := bounds n hn
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply (mul_le_mul_of_nonneg_right ha hp.le).trans
  unfold ε
  exact le_of_eq (by field_simp)

end OMA.R_Erdos769_erdos_769_variants_growth_rate_R1_H2_R1
