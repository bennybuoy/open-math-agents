import OMAReductions.R_Erdos626_erdos_626_parts_ii_R1

namespace OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1

-- Adding isolated vertices preserves a chromatic obstruction.
def H1 : Prop :=
  ∀ m j n : ℕ, j ≤ n → ∀ x : ℝ, (∃ G : SimpleGraph (Fin j), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < x →
        ¬ ∃ f : Fin j → Fin k, ∀ u v : Fin j, G.Adj u v → f u ≠ f v) →
    (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < x →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)

-- After a loss in exponent, witnesses meet every power window.
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ a : ℝ, (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (n : ℝ) ^ a →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)) →
    ∀ b d : ℝ, 0 < b → b < a → 0 < d → d < 1 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ j : ℕ, j ≤ n ∧ (n : ℝ) ^ d ≤ (j : ℝ) ∧ (∃ G : SimpleGraph (Fin j), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (j : ℝ) ^ b →
        ¬ ∃ f : Fin j → Fin k, ∀ u v : Fin j, G.Adj u v → f u ≠ f v)

lemma trivialBound (m n : ℕ) (hn : 1 ≤ n) : (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < 1 →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) := by
  refine ⟨⊥, by simp, ?_⟩
  rintro k hk ⟨f, _⟩
  have h : k < 1 := by exact_mod_cast hk
  have := (f ⟨0, hn⟩).isLt
  omega

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_parts_ii_R1.H2 := by
  intro pad windows m hm
  let Hard (m n : ℕ) (x : ℝ) : Prop :=
    ∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < x →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v

  let spectrum (m : ℕ) : Set ℝ :=
    {a | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Hard m n ((n : ℝ) ^ a)}

  have nonempty : (spectrum m).Nonempty := by
    refine ⟨0, fun N => ⟨max N 1, le_max_left _ _, ?_⟩⟩
    rw [Real.rpow_zero]
    exact trivialBound _ _ (le_max_right _ _)
  have bounded : BddAbove (spectrum m) := by
    refine ⟨1, ?_⟩
    intro a ha
    by_contra! h
    obtain ⟨n, hn, G, _, bad⟩ := ha 2
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have lt := Real.rpow_lt_rpow_of_exponent_lt hn' h
    rw [Real.rpow_one] at lt
    exact bad n lt ⟨id, fun _ _ e => e.ne⟩
  let L := sSup (spectrum m)
  refine ⟨L, ?_⟩
  intro ε hε
  have upper : L + ε ∉ spectrum m := fun h =>
    (lt_add_of_pos_right L hε).not_ge (le_csSup bounded h)
  unfold spectrum at upper
  simp only [Set.mem_setOf_eq] at upper
  push Not at upper
  obtain ⟨U, hu⟩ := upper
  have lower : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Hard m n ((n : ℝ) ^ (L - ε)) := by
    by_cases hp : 0 < L - ε
    · obtain ⟨a, ha, hla⟩ := exists_lt_of_lt_csSup nonempty
        (show L - ε < sSup (spectrum m) from sub_lt_self L hε)
      obtain ⟨b, hb, hba⟩ := exists_between hla
      have pb := hp.trans hb
      obtain ⟨N, hw⟩ := windows m hm a ha b ((L - ε) / b) pb hba
        (div_pos hp pb) ((div_lt_one pb).mpr hb)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨j, hj, hd, hard⟩ := hw n hn
      obtain ⟨G, hg, bad⟩ := pad m j n hj _ hard
      have le := Real.rpow_le_rpow (by positivity) hd pb.le
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ pb.ne'] at le
      exact ⟨G, hg, fun k hk => bad k (hk.trans_le le)⟩
    · refine ⟨1, fun n hn => ?_⟩
      obtain ⟨G, hg, bad⟩ := trivialBound m n hn
      have le := Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ n by exact_mod_cast hn) (le_of_not_gt hp)
      rw [Real.rpow_zero] at le
      exact ⟨G, hg, fun k hk => bad k (hk.trans_le le)⟩
  obtain ⟨V, hv⟩ := lower
  refine ⟨max U V, fun n hn => ⟨?_, hv n (le_of_max_le_right hn)⟩⟩
  intro G hg
  by_contra bad
  apply hu n (le_of_max_le_left hn)
  refine ⟨G, hg, ?_⟩
  rintro k hk ⟨f, hf⟩
  have le := Nat.le_floor hk.le
  exact bad ⟨fun v => Fin.castLE le (f v), fun u v e eq =>
    hf u v e (by have hval := congrArg Fin.val eq; exact Fin.ext hval)⟩

end OMA.R_Erdos626_erdos_626_parts_ii_R1_H2_R1
