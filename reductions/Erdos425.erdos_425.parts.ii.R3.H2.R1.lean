import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3

namespace OMA.R_Erdos425_erdos_425_parts_ii_R3_H2_R1

open Filter

private theorem transfer {r : ℕ} {B E : Finset ℕ} {x y : ℕ → ℕ}
    (d : Erdos425.RProductsDistinct r B) (room : r+r ≤ B.card)
    (sub : E ⊆ B) (fac : ∀ i ∈ E, x i * y i = i) :
    ∀ S T : Finset ℕ, S ⊆ E → T ⊆ E → S.card = T.card → S.card ≤ r →
        (∏ i ∈ S, x i * y i) = (∏ i ∈ T, x i * y i) → S = T := by
  intro S T hs ht eq le bal
  apply R_Erdos425_erdos_425_parts_ii_R3.smallerProducts d le (by omega)
    (hs.trans sub) (ht.trans sub) rfl eq.symm
  exact (Finset.prod_congr rfl (fun i hi => (fac i (hs hi)).symm)).trans
    (bal.trans (Finset.prod_congr rfl (fun i hi => fac i (ht hi))))

/-- Greedy divisor lemma. Take a prime above the cube root if available,
otherwise multiply prime factors until crossing the cube root. -/
def H1 : Prop :=
  ∀ n a : ℕ, 1 ≤ a → a ≤ n → (∀ p : ℕ, p.Prime → p ∣ a → p*p ≤ n) →
    ∃ u v : ℕ, u*v = a ∧ u^3 ≤ n^2 ∧ v^3 ≤ n^2

/-- Product-distinct edge families in the central part of the hyperbola. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (E : Finset ℕ) (x y : ℕ → ℕ), (∀ S T : Finset ℕ, S ⊆ E → T ⊆ E → S.card = T.card → S.card ≤ r →
        (∏ i ∈ S, x i * y i) = (∏ i ∈ T, x i * y i) → S = T) →
      (∀ i ∈ E, 1 ≤ x i * y i ∧ x i * y i ≤ n ∧
        x i ^ 3 ≤ n^2 ∧ y i ^ 3 ≤ n^2 ∧
        ∀ p : ℕ, p.Prime → p ∣ x i * y i → p*p ≤ n) →
      (E.card : ℝ) ≤ C * (n : ℝ)^(((r : ℝ)+1)/(2*r))

/-- Beyond the square root, charge one edge per occupied prime row. -/
def H3 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (E : Finset ℕ) (x y : ℕ → ℕ), (∀ S T : Finset ℕ, S ⊆ E → T ⊆ E → S.card = T.card → S.card ≤ r →
        (∏ i ∈ S, x i * y i) = (∏ i ∈ T, x i * y i) → S = T) →
      (∀ i ∈ E, (x i).Prime ∧ n < x i * x i ∧ 1 ≤ x i * y i ∧ x i * y i ≤ n) →
      (E.card : ℝ) ≤ ((E.image x).card : ℝ) + C * (n : ℝ)^(((r : ℝ)+1)/(2*r))

theorem main : H1 → H2 → H3 → OMA.R_Erdos425_erdos_425_parts_ii_R3.H2 := by
  classical
  intro split central outer r hr
  obtain ⟨C,hC,hc⟩ := central r hr
  obtain ⟨D,hD,hd⟩ := outer r hr
  refine ⟨C+D+((r+r : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hc, hd, eventually_ge_atTop 1] with n mid far many
  intro α b t B sub dist smooth
  change (B.card : ℝ) ≤ (t.primeCounting : ℝ) + (C+D+((r+r : ℕ) : ℝ))*(n : ℝ)^α
  by_cases room : r+r ≤ B.card
  · let E := B.filter (fun i => ∀ p : ℕ, p.Prime → p ∣ i → p*p ≤ n)
    have eb : E ⊆ B := Finset.filter_subset _ _
    have bounds (i : ℕ) (hi : i ∈ B) := Finset.mem_Icc.mp (sub hi)
    have ex (i : ℕ) (hi : i ∈ E) := split n i (bounds i (eb hi)).1
      (bounds i (eb hi)).2 (Finset.mem_filter.mp hi).2
    choose! x y h using ex
    have ce := mid E x y (transfer dist room eb (fun i hi => (h i hi).1)) (by
      intro i hi
      exact ⟨by rw [(h i hi).1]; exact (bounds i (eb hi)).1,
        by rw [(h i hi).1]; exact (bounds i (eb hi)).2, (h i hi).2.1, (h i hi).2.2, by
          rw [(h i hi).1]; exact (Finset.mem_filter.mp hi).2⟩)
    let F := B \ E
    have fb : F ⊆ B := Finset.sdiff_subset
    have large (i : ℕ) (hi : i ∈ F) :
        ∃ p q : ℕ, p*q = i ∧ p.Prime ∧ n < p*p ∧ p ≤ t := by
      obtain ⟨bi,ne⟩ := Finset.mem_sdiff.mp hi
      have bad : ¬ (∀ p : ℕ, p.Prime → p ∣ i → p*p ≤ n) :=
        fun ok => ne (Finset.mem_filter.mpr ⟨bi,ok⟩)
      push Not at bad
      obtain ⟨p,pp,dv,lt⟩ := bad
      have pt := smooth i bi p pp dv
      obtain ⟨q,e⟩ := dv
      exact ⟨p,q,e.symm,pp,lt,pt⟩
    choose! p q hp using large
    have cf := far F p q (transfer dist room fb (fun i hi => (hp i hi).1)) (by
      intro i hi
      refine ⟨(hp i hi).2.1, (hp i hi).2.2.1, ?_⟩
      rw [(hp i hi).1]
      exact bounds i (fb hi))
    have rows : F.image p ⊆ t.primesLE := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact Nat.mem_primesLE.mpr ⟨(hp i hi).2.2.2,(hp i hi).2.1⟩
    have rc := Finset.card_le_card rows
    rw [Nat.primesLE_card_eq_primeCounting] at rc
    have sum : F.card + E.card = B.card := Finset.card_sdiff_add_card_eq_card eb
    have rc' : ((F.image p).card : ℝ) ≤ t.primeCounting := by exact_mod_cast rc
    rw [← sum, Nat.cast_add]
    change (E.card : ℝ) ≤ C * (n : ℝ)^α at ce
    change (F.card : ℝ) ≤ ((F.image p).card : ℝ) + D * (n : ℝ)^α at cf
    linarith [show 0 ≤ ((r+r : ℕ) : ℝ) * (n : ℝ)^α by positivity]
  · have small : (B.card : ℝ) ≤ ((r+r : ℕ) : ℝ) := by exact_mod_cast (show B.card ≤ r+r by omega)
    have one : 1 ≤ (n : ℝ)^α := Real.one_le_rpow (by exact_mod_cast many) (by unfold α; positivity)
    exact small.trans ((le_mul_of_one_le_right (by positivity) one).trans
      ((mul_le_mul_of_nonneg_right (by linarith : ((r+r : ℕ) : ℝ) ≤ C+D+((r+r : ℕ) : ℝ))
        (by positivity)).trans (le_add_of_nonneg_left (by positivity))))

end OMA.R_Erdos425_erdos_425_parts_ii_R3_H2_R1
