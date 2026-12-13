import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2

/-!
A persistent lower bound on a single Sidon set need only control the
profile at the starting index. To pass from this pointwise assertion to
uniform finite horizons, take a limit of finite counterexamples. Matching
one prefix through K preserves the entire disjunction of excess witnesses.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R2

open Set Filter

/-- Bound the initial density whenever the lower bound persists forever. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℕ, ∀ (A : Set ℕ), IsSidon A → ∀ m : ℕ,
    (∀ j ≥ m, 2 ^ j < d * (A ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j) →
    (A ∩ Icc 1 (2 ^ m)).ncard ^ 2 * m ≤ C * 2 ^ m

/-- Every sequence of Sidon sets has a Sidon limit whose finite prefixes
occur arbitrarily late in the sequence. -/
def H2 : Prop :=
  ∀ S : ℕ → Set ℕ, (∀ n : ℕ, IsSidon (S n)) →
    ∃ A : Set ℕ, IsSidon A ∧ ∀ b N : ℕ, ∃ n ≥ N, S n ∩ Iic b = A ∩ Iic b

theorem compactness : H2 := by
  intro S hs
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let A : Set ℕ := {x | ∀ᶠ n in U, x ∈ S n}
  have agree (x : ℕ) : ∀ᶠ n in U, x ∈ S n ↔ x ∈ A := by
    by_cases h : x ∈ A
    · have hx : ∀ᶠ n in U, x ∈ S n := h
      exact hx.mono fun n hn => iff_of_true hn h
    · have hx : ∀ᶠ n in U, x ∉ S n :=
        Ultrafilter.eventually_not.mpr h
      exact hx.mono fun n hn => iff_of_false hn h
  refine ⟨A, ?_, ?_⟩
  · intro a ha b hb c hc e he eq
    obtain ⟨n, na, nb, nc, ne⟩ :=
      ((agree a).and ((agree b).and ((agree c).and (agree e)))).exists
    exact hs n a (na.mpr ha) b (nb.mpr hb) c (nc.mpr hc) e (ne.mpr he) eq
  · intro b N
    have hall : ∀ᶠ n in U, ∀ x ∈ Iic b, x ∈ S n ↔ x ∈ A :=
      (eventually_all_finite (finite_Iic b)).mpr fun x _ => agree x
    have late : ∀ᶠ n in U, N ≤ n :=
      (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n, hn, he⟩ := (late.and hall).exists
    refine ⟨n, hn, ?_⟩
    ext x
    exact ⟨fun h => ⟨(he x h.2).mp h.1, h.2⟩, fun h => ⟨(he x h.2).mpr h.1, h.2⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2.H1 := by
  intro bound compact d hd
  obtain ⟨C, hC⟩ := bound d hd
  refine ⟨C, ?_⟩
  intro J K hJK
  by_contra! bad
  choose S _hs sid big small using fun n : ℕ => bad (max K n) (le_max_left _ _)
  obtain ⟨A, ha, recur⟩ := compact (fun n => (S n : Set ℕ)) sid
  have matchCounts (k : ℕ) : ∃ n ≥ k, ∀ j ≤ k,
      ((S n : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard = (A ∩ Icc 1 (2 ^ j)).ncard := by
    obtain ⟨n, hn, he⟩ := recur (2 ^ k) k
    refine ⟨n, hn, ?_⟩
    intro j hj
    have sub : Icc 1 (2 ^ j) ⊆ Iic (2 ^ k : ℕ) :=
      fun x hx => hx.2.trans (Nat.pow_le_pow_right (by decide) hj)
    simpa only [inter_assoc, inter_eq_self_of_subset_right sub] using
      congrArg (fun B : Set ℕ => (B ∩ Icc 1 (2 ^ j)).ncard) he
  obtain ⟨n, _, hn⟩ := matchCounts K
  obtain ⟨m, hm, excess⟩ := big n
  obtain ⟨hJm, hmK⟩ := Finset.mem_Icc.mp hm
  rw [hn m hmK] at excess
  apply (not_lt_of_ge (hC A ha m ?_)) excess
  intro j hj
  obtain ⟨r, hr, eq⟩ := matchCounts j
  rw [← eq j le_rfl]
  exact small r j (Finset.mem_Icc.mpr ⟨hJm.trans hj, hr.trans (le_max_right _ _)⟩)

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R2
