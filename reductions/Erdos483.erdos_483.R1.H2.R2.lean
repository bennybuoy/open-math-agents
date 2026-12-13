import OMAReductions.R_Erdos483_erdos_483_R1

namespace OMA.R_Erdos483_erdos_483_R1_H2_R2

/- Colour pairs by their positive difference. We keep the original ambient
interval throughout the recursion, so triple-freeness holds even for differences
between lengths that need not themselves occur as edges of the current set. -/

/-- Local elimination lemma. Two right neighbours of the same colour cannot
have that colour between them, by adding the two successive gaps. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (f : ℕ → Fin k) (S : Finset ℕ) (P : Finset (Fin k)),
    (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ N → f a = f b → f b ≠ f (a + b)) →
      S ⊆ Finset.range (N + 1) →
      (∀ u ∈ S, ∀ v ∈ S, u < v → f (v - u) ∈ P) →
    ∀ x ∈ S, ∀ i ∈ P,
      (∀ u ∈ (S.filter (fun y => x < y ∧ f (y - x) = i)),
       ∀ v ∈ (S.filter (fun y => x < y ∧ f (y - x) = i)), u < v → f (v - u) ∈ (P.erase i))

/-- Sparse case. When every forward colour degree is below a fixed fraction,
find a subset omitting a nonempty batch of colours. The allowed loss is
multiplicative per omitted colour, with no prescribed batch size. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧
    ∀ (k N : ℕ) (f : ℕ → Fin k) (S : Finset ℕ) (P : Finset (Fin k)),
      (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ N → f a = f b → f b ≠ f (a + b)) →
      S ⊆ Finset.range (N + 1) →
      (∀ u ∈ S, ∀ v ∈ S, u < v → f (v - u) ∈ P) → 1 < S.card →
      (∀ x ∈ S, ∀ i ∈ P, C * (S.filter (fun y => x < y ∧ f (y - x) = i)).card < S.card) →
      ∃ (T : Finset ℕ) (Q : Finset (Fin k)), T ⊆ S ∧ Q ⊆ P ∧ Q.card < P.card ∧
        (∀ u ∈ T, ∀ v ∈ T, u < v → f (v - u) ∈ Q) ∧ S.card ≤ C ^ (P.card - Q.card) * T.card

lemma neighbourhood : H1 := by
  intro k N f S P free sub uses x hx i hi u hu v hv huv
  obtain ⟨us, xu, eu⟩ := Finset.mem_filter.mp hu
  obtain ⟨vs, xv, ev⟩ := Finset.mem_filter.mp hv
  refine Finset.mem_erase.mpr ⟨?_, uses u us v vs huv⟩
  intro eq
  have vn := Finset.mem_range.mp (sub vs)
  have gap : u - x + (v - u) = v - x := by omega
  apply free (u - x) (v - u) (by omega) (by omega) (by omega) (eu.trans eq.symm)
  rw [gap, eq, ev]

theorem main : H1 → H2 → OMA.R_Erdos483_erdos_483_R1.H2 := by
  intro localStep sparse
  obtain ⟨C, hC, step⟩ := sparse
  refine ⟨C, hC, ?_⟩
  intro k hk χ
  let N := C ^ k
  let f : ℕ → Fin k := fun d =>
    if h : d - 1 < N then χ ⟨d - 1, h⟩ else ⟨0, hk⟩
  by_contra bad
  have free : (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ N → f a = f b → f b ≠ f (a + b)) := by
    intro a b ha hb hab e₁ e₂
    apply bad
    refine ⟨⟨a - 1, by change a - 1 < N; omega⟩,
      ⟨b - 1, by change b - 1 < N; omega⟩,
      ⟨a + b - 1, by change a + b - 1 < N; omega⟩, ?_, ?_, ?_⟩
    · dsimp
      omega
    · simpa only [f, dif_pos (show a - 1 < N by omega),
        dif_pos (show b - 1 < N by omega)] using e₁
    · simpa only [f, dif_pos (show b - 1 < N by omega),
        dif_pos (show a + b - 1 < N by omega)] using e₂
  have bound (P : Finset (Fin k)) (S : Finset ℕ)
      (sub : S ⊆ Finset.range (N + 1)) (uses : (∀ u ∈ S, ∀ v ∈ S, u < v → f (v - u) ∈ P)) :
      S.card ≤ C ^ P.card := by
    induction P using Finset.strongInductionOn generalizing S with
    | _ P ih =>
      by_cases small : S.card ≤ 1
      · exact small.trans (Nat.one_le_pow _ _ (by omega))
      have shrink : ∃ (T : Finset ℕ) (Q : Finset (Fin k)), T ⊆ S ∧ Q ⊆ P ∧
          Q.card < P.card ∧ (∀ u ∈ T, ∀ v ∈ T, u < v → f (v - u) ∈ Q) ∧ S.card ≤ C ^ (P.card - Q.card) * T.card := by
        by_cases low : ∀ x ∈ S, ∀ i ∈ P, C * (S.filter (fun y => x < y ∧ f (y - x) = i)).card < S.card
        · exact step k N f S P free sub uses (by omega) low
        push Not at low
        obtain ⟨x, hx, i, hi, large⟩ := low
        have dec := Finset.card_lt_card (Finset.erase_ssubset hi)
        refine ⟨S.filter (fun y => x < y ∧ f (y - x) = i), P.erase i, Finset.filter_subset _ _,
          Finset.erase_subset _ _, dec, localStep k N f S P free sub uses x hx i hi, ?_⟩
        rw [show P.card - (P.erase i).card = 1 by
          rw [Finset.card_erase_of_mem hi] at dec ⊢
          omega, pow_one]
        exact large
      obtain ⟨T, Q, ts, qp, lt, u, cost⟩ := shrink
      have strict : Q ⊂ P := ⟨qp, fun rev => (Nat.not_le_of_gt lt) (Finset.card_le_card rev)⟩
      exact cost.trans ((Nat.mul_le_mul_left _ (ih Q strict T (ts.trans sub) u)).trans
        (by rw [← pow_add, Nat.sub_add_cancel lt.le]))
  have impossible := bound Finset.univ (Finset.range (N + 1)) (by exact fun _ h => h)
    (by intro x hx y hy h; exact Finset.mem_univ _)
  rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at impossible
  exact Nat.not_succ_le_self N impossible

end OMA.R_Erdos483_erdos_483_R1_H2_R2
