import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R3

open Filter Finset

/-- Pruning low-degree vertices preserves a strict surplus of edges. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A B : Finset ℕ), k * (A.card + B.card) < (∑ d ∈ A, (B.filter (d ∣ ·)).card) →
    ∃ S ⊆ A, ∃ T ⊆ B, S.Nonempty ∧ T.Nonempty ∧
      (∀ d ∈ S, k < (T.filter (d ∣ ·)).card) ∧
      (∀ y ∈ T, k < (S.filter (· ∣ y)).card)

/-- Exclude a bipartite subgraph of polynomial minimum degree on fewer than n
window points. The point set may omit multiples of every selected divisor. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n : ℝ) ^ δ⌋₊
    ∀ r : ℕ, n ^ 2 < r → r < (Icc 1 n).lcm id →
    ∀ S T : Finset ℕ, S.Nonempty → T.Nonempty → T.card < n →
      T ⊆ Icc (r+1) (r+n*q) →
      (∀ d ∈ S, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
      (∀ d ∈ S, q / 3 < (T.filter (d ∣ ·)).card) →
      (∀ y ∈ T, q / 3 < (S.filter (· ∣ y)).card) → False

lemma transpose (A B : Finset ℕ) :
    (∑ d ∈ A, (B.filter (d ∣ ·)).card) = ∑ y ∈ B, (A.filter (· ∣ y)).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := A) (t := B) (fun d y : ℕ => d ∣ y)

lemma prune (k : ℕ) (A B : Finset ℕ) (h : k * (A.card + B.card) < (∑ d ∈ A, (B.filter (d ∣ ·)).card)) :
    ∃ S ⊆ A, ∃ T ⊆ B, S.Nonempty ∧ T.Nonempty ∧
      (∀ d ∈ S, k < (T.filter (d ∣ ·)).card) ∧
      (∀ y ∈ T, k < (S.filter (· ∣ y)).card) := by
  have ha : A.Nonempty := by
    by_contra! he
    simp [he] at h
  have hb : B.Nonempty := by
    by_contra! he
    simp [he] at h
  by_cases hl : ∀ d ∈ A, k < (B.filter (d ∣ ·)).card
  · by_cases hr : ∀ y ∈ B, k < (A.filter (· ∣ y)).card
    · exact ⟨A, Subset.rfl, B, Subset.rfl, ha, hb, hl, hr⟩
    push Not at hr
    obtain ⟨y, hy, hlow⟩ := hr
    have hc : A.card + B.card = A.card + (B.erase y).card + 1 := by
      have := card_pos.mpr hb
      rw [card_erase_of_mem hy]
      omega
    rw [hc, Nat.mul_succ, transpose, ← add_sum_erase B _ hy] at h
    have hh : k * (A.card + (B.erase y).card) < (∑ d ∈ A, ((B.erase y).filter (d ∣ ·)).card) := by
      rw [transpose]
      omega
    obtain ⟨S,hs,T,ht,hw⟩ := prune k A (B.erase y) hh
    exact ⟨S,hs,T,ht.trans (erase_subset _ _),hw⟩
  push Not at hl
  obtain ⟨d, hd, hlow⟩ := hl
  have hc : A.card + B.card = (A.erase d).card + B.card + 1 := by
    have := card_pos.mpr ha
    rw [card_erase_of_mem hd]
    omega
  rw [hc, Nat.mul_succ, ← add_sum_erase A _ hd] at h
  have hh : k * ((A.erase d).card + B.card) < (∑ d ∈ (A.erase d), (B.filter (d ∣ ·)).card) := by
    omega
  obtain ⟨S,hs,T,ht,hw⟩ := prune k (A.erase d) B hh
  exact ⟨S,hs.trans (erase_subset _ _),T,ht,hw⟩
termination_by A.card + B.card
decreasing_by
  all_goals
    have := card_pos.mpr ha
    have := card_pos.mpr hb
    simp_all only [card_erase_of_mem]
    omega

lemma pruning : H1 := prune

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1.H2 := by
  classical
  intro hp hx δ hδ hhalf
  have hg : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hx δ hδ hhalf, hg.eventually_ge_atTop 3] with n hn hgrow
  intro q
  have hq : 3 ≤ q := Nat.le_floor (by exact_mod_cast hgrow)
  intro r hr hr' U hU _ _
  let I := Icc (r+1) (r+n*q)
  let Y := I.filter (fun y => ∃ d ∈ U, d ∣ y)
  change U.card ≤ Y.card
  by_contra! hf
  have hdeg : ∀ d ∈ U, q ≤ (Y.filter (d ∣ ·)).card := by
    intro d hd
    obtain ⟨hd0, hdn, _⟩ := hU d hd
    let g (j : ℕ) := (r / d + 1 + j) * d
    have hg : Function.Injective g := by
      intro i j hij
      dsimp [g] at hij
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hij
      omega
    rw [← Finset.card_range q, ← Finset.card_image_of_injective _ hg]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjq := Finset.mem_range.mp hj
    have hdiv : d ∣ g j := dvd_mul_left _ _
    have hlo := Nat.mod_lt r (by omega : 0 < d)
    have heq := Nat.mod_add_div r d
    rw [Nat.mul_comm d (r/d)] at heq
    have hmul : (j+1)*d ≤ q*n := Nat.mul_le_mul (by omega) hdn
    have hin : g j ∈ I := by
      apply Finset.mem_Icc.mpr
      dsimp [g]
      rw [show r/d+1+j = r/d+(j+1) by omega, Nat.add_mul]
      rw [Nat.mul_comm q n] at hmul
      constructor
      · have := Nat.mul_le_mul_right d (show 1 ≤ j+1 by omega)
        simp only [one_mul] at this
        omega
      · omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hin, d, hd, hdiv⟩, hdiv⟩
  have he : U.card * q ≤ (∑ d ∈ U, (Y.filter (d ∣ ·)).card) := by
    simpa using sum_le_sum hdeg
  have hsur : q / 3 * (U.card + Y.card) < (∑ d ∈ U, (Y.filter (d ∣ ·)).card) := by
    apply lt_of_lt_of_le _ he
    calc
      _ < q / 3 * (U.card + U.card) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = U.card * (q / 3 + q / 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨S,hs,T,ht,ha,hb,hl,hh⟩ := hp _ U Y hsur
  have hu : U ⊆ Icc 1 n := fun d hd => mem_Icc.mpr ⟨(hU d hd).1, (hU d hd).2.1⟩
  have hun : U.card ≤ n := by simpa using card_le_card hu
  exact hn r hr hr' S T ha hb ((card_le_card ht).trans_lt (hf.trans_le hun))
    (ht.trans (filter_subset _ _)) (fun d hd => hU d (hs hd)) hl hh

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R3
