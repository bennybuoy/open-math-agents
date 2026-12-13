import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1_H2_R1

/-- Group consecutive points in batches of r+1, discard long batches
and retain the more frequent colour. -/
def H1 : Prop :=
  ∀ (r k : ℕ) (L x : ℝ) (U : Finset ℕ) (P : Finset ℕ → Prop),
    8 ≤ r → 0 < x → (r : ℝ) < L * x → 16 * (L * x) ≤ U.card →
    (∀ a ∈ U, k < a ∧ (a : ℝ) ≤ k + L) →
    ∃ B : Finset (Finset ℕ), (
          L * x ≤ (r : ℝ) * B.card ∧
          (∀ S ∈ B, S.card = r + 1 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ r / x) ∧
          ∀ S ∈ B, ∀ D ∈ B, S ≠ D →
            (∀ a ∈ S, ∀ b ∈ D, a < b) ∨ (∀ a ∈ S, ∀ b ∈ D, b < a)) ∧ (∀ S ∈ B, S ⊆ U) ∧
      ((∀ S ∈ B, P S) ∨ (∀ S ∈ B, ¬ P S))

/-- Each block interpolates in degree strictly below r. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (r k n : ℕ) (L W δ x : ℝ), 8 ≤ r → 2 ≤ k → 1 ≤ L → L ≤ (k : ℝ) →
      1 ≤ W → 0 < δ → (1 + L / (k : ℝ)) ^ (r + 1) ≤ 2 →
      let T : ℝ := (r.factorial : ℝ) * (n : ℝ) / (k : ℝ)
      1 ≤ T → 0 < x → (r : ℝ) < L * x →
      ∀ (B : Finset (Finset ℕ)) (y : ℕ → ℝ), (
          L * x ≤ (r : ℝ) * B.card ∧
          (∀ S ∈ B, S.card = r + 1 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ r / x) ∧
          ∀ S ∈ B, ∀ D ∈ B, S ≠ D →
            (∀ a ∈ S, ∀ b ∈ D, a < b) ∨ (∀ a ∈ S, ∀ b ∈ D, b < a)) →
        (∀ S ∈ B, ∀ a ∈ S, k < a ∧ (a : ℝ) ≤ k + L ∧
          (∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ y a = (v : ℝ) / w) ∧
          |(n : ℝ) / a - y a| < δ) →
        (∀ S ∈ B, (∃ p : Polynomial ℝ, p.degree < (S.card - 1 : ℕ) ∧ ∀ a ∈ S, p.eval (a : ℝ) = y a)) →
          (x / C) ^ (2 * (r : ℝ) - 1) ≤ T * W ^ 2 / (k : ℝ) ^ r ∨
          (x / C) ^ (2 * (r : ℝ)) ≤ W ^ 2 / (k : ℝ) ∨
          (x / C) ^ (3 * (r : ℝ) - 2) ≤ δ * W ^ 4 ∨
          (x / C) ^ (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) ≤ δ * W ^ (2 * r + 2) / T ∨
          (L * (x / C)) ^ (2 * (r : ℝ) - 1) ≤
            δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T

/-- Each block has nonzero divided difference of order r. -/
def H3 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (r k n : ℕ) (L W δ x : ℝ), 8 ≤ r → 2 ≤ k → 1 ≤ L → L ≤ (k : ℝ) →
      1 ≤ W → 0 < δ → (1 + L / (k : ℝ)) ^ (r + 1) ≤ 2 →
      let T : ℝ := (r.factorial : ℝ) * (n : ℝ) / (k : ℝ)
      1 ≤ T → 0 < x → (r : ℝ) < L * x →
      ∀ (B : Finset (Finset ℕ)) (y : ℕ → ℝ), (
          L * x ≤ (r : ℝ) * B.card ∧
          (∀ S ∈ B, S.card = r + 1 ∧ ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ r / x) ∧
          ∀ S ∈ B, ∀ D ∈ B, S ≠ D →
            (∀ a ∈ S, ∀ b ∈ D, a < b) ∨ (∀ a ∈ S, ∀ b ∈ D, b < a)) →
        (∀ S ∈ B, ∀ a ∈ S, k < a ∧ (a : ℝ) ≤ k + L ∧
          (∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ y a = (v : ℝ) / w) ∧
          |(n : ℝ) / a - y a| < δ) →
        (∀ S ∈ B, ¬ (∃ p : Polynomial ℝ, p.degree < (S.card - 1 : ℕ) ∧ ∀ a ∈ S, p.eval (a : ℝ) = y a)) →
          (x / C) ^ (2 * (r : ℝ) - 1) ≤ T * W ^ 2 / (k : ℝ) ^ r ∨
          (x / C) ^ (2 * (r : ℝ)) ≤ W ^ 2 / (k : ℝ) ∨
          (x / C) ^ (3 * (r : ℝ) - 2) ≤ δ * W ^ 4 ∨
          (x / C) ^ (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) ≤ δ * W ^ (2 * r + 2) / T ∨
          (L * (x / C)) ^ (2 * (r : ℝ) - 1) ≤
            δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T

lemma root_bound {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (h : a ^ p ≤ b) :
    a ≤ b ^ (1 / p) := by
  have t := Real.rpow_le_rpow (Real.rpow_nonneg ha p) h (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one] at t

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1.H2 := by
  classical
  rintro pack ⟨A, hA, flat⟩ ⟨D, hD, curved⟩
  refine ⟨16 * (A + D), by linarith, ?_⟩
  intro r k n L W δ hr hk hL hLk hW hd hv T hT U hu
  have hl : 0 < L := by linarith
  have ht : 0 < T := by linarith
  have hw : 0 < W := by linarith
  have hr' : (8 : ℝ) ≤ r := by exact_mod_cast hr
  let x := (U.card : ℝ) / (16 * L)
  have eq : (U.card : ℝ) = 16 * (L * x) := by unfold x; field_simp
  let R := L * ((T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
                (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
                (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
                (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1))) +
           (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1)) +
           (r : ℝ)
  change (U.card : ℝ) ≤ 16 * (A + D) * R
  have rr : (r : ℝ) ≤ R := le_add_of_nonneg_left (by positivity)
  have rp : 0 ≤ R := le_trans (by positivity) rr
  rw [eq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases large : (r : ℝ) < L * x
  case neg =>
    exact (le_of_not_gt large).trans (rr.trans (le_mul_of_one_le_left rp (by linarith)))
  have hx : 0 < x := pos_of_mul_pos_right (by linarith : 0 < L * x) hl.le
  have hy : ∀ a ∈ U, ∃ b : ℝ, (∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧ b = (v : ℝ) / w) ∧
      |(n : ℝ) / a - b| < δ := by
    intro a ha
    obtain ⟨v,w,h1,h2,h3⟩ := (hu a ha).2.2
    exact ⟨_, ⟨v,w,h1,h2,rfl⟩, h3⟩
  choose! y hy using hy
  obtain ⟨B,hB,sub,col⟩ := pack r k L x U (fun S => ∃ p : Polynomial ℝ, p.degree < (S.card - 1 : ℕ) ∧ ∀ a ∈ S, p.eval (a : ℝ) = y a) hr hx large eq.ge
    (fun a ha => ⟨(hu a ha).1, (hu a ha).2.1⟩)
  have pts := fun S (hs : S ∈ B) a (ha : a ∈ S) =>
    And.intro (hu a (sub S hs ha)).1 (And.intro (hu a (sub S hs ha)).2.1 (hy a (sub S hs ha)))
  have ex : ∃ C : ℝ, 1 ≤ C ∧ C ≤ A + D ∧ (
          (x / C) ^ (2 * (r : ℝ) - 1) ≤ T * W ^ 2 / (k : ℝ) ^ r ∨
          (x / C) ^ (2 * (r : ℝ)) ≤ W ^ 2 / (k : ℝ) ∨
          (x / C) ^ (3 * (r : ℝ) - 2) ≤ δ * W ^ 4 ∨
          (x / C) ^ (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) ≤ δ * W ^ (2 * r + 2) / T ∨
          (L * (x / C)) ^ (2 * (r : ℝ) - 1) ≤
            δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) := by
    rcases col with h | h
    · exact ⟨A,hA,by linarith,flat r k n L W δ x hr hk hL hLk hW hd hv hT hx large B y hB pts
        (fun S hs => (h S hs))⟩
    · exact ⟨D,hD,by linarith,curved r k n L W δ x hr hk hL hLk hW hd hv hT hx large B y hB pts
        (fun S hs => (h S hs))⟩
  obtain ⟨C,hC,hCD,obs⟩ := ex
  have cp : 0 < C := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hCD rp)
  rw [mul_comm C, ← div_le_iff₀ cp, mul_div_assoc]
  have hsum : L * (x / C) ≤ R := by
    unfold R
    rcases obs with h | h | h | h | h
    · have t := root_bound (div_pos hx cp).le (by linarith only [hr']) h
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (t.trans ?_) hl.le) (by positivity)) (by positivity)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact le_add_of_le_of_nonneg le_rfl (by positivity)
    · have t := root_bound (div_pos hx cp).le (by linarith only [hr']) h
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (t.trans ?_) hl.le) (by positivity)) (by positivity)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact le_add_of_nonneg_of_le (by positivity) le_rfl
    · have t := root_bound (div_pos hx cp).le (by linarith only [hr']) h
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (t.trans ?_) hl.le) (by positivity)) (by positivity)
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      exact le_add_of_nonneg_of_le (by positivity) le_rfl
    · have t := root_bound (div_pos hx cp).le (by nlinarith only [hr', sq_nonneg (r : ℝ)]) h
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (t.trans ?_) hl.le) (by positivity)) (by positivity)
      exact le_add_of_nonneg_of_le (by positivity) le_rfl
    · have t := root_bound (mul_pos hl (div_pos hx cp)).le (by linarith only [hr']) h
      refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) t) (by positivity)
  exact hsum

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1_H2_R1
