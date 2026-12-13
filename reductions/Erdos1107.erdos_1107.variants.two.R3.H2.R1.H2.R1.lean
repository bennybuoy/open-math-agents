import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1

namespace OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1_H2_R1

open Filter

/-- A lower bound at squarefree level, without a coordinate restriction. -/
def H1 : Prop :=
  ∃ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n % 8 = 7 →
    ∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ n → p ^ 8 ≤ n →
      let box := (Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
      let s := box.filter (fun t => p * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
      C⁻¹ * (n : ℝ) ^ (1 / 56 : ℝ) ≤
        (p : ℝ) * (s.card / (n : ℝ) ^ (53 / 112 : ℝ)) + C * (p : ℝ) ^ A

/-- One-sided discrepancy at the ramified prime. Modulo p the equation
leaves x free, so the expected proportion with p dividing x is 1/p. -/
def H2 : Prop :=
  ∃ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, n % 8 = 7 →
    ∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ p ∣ n → p ^ 8 ≤ n →
      let box := (Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
      let s := box.filter (fun t => p * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
      let d := s.filter (fun t => p ∣ t.1)
      (p : ℝ) * (s.card / (n : ℝ) ^ (53 / 112 : ℝ)) ≤
        (p : ℝ) ^ 2 * (d.card / (n : ℝ) ^ (53 / 112 : ℝ)) + C * (p : ℝ) ^ A

/-- Division of the first coordinate identifies the restricted count. -/
def H3 : Prop :=
  ∀ n p : ℕ, 0 < p →
      let box := (Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))
      let s := box.filter (fun t => p * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)
      (s.filter (fun t => p ∣ t.1)).card =
        (box.filter (fun t => p ^ 3 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n)).card

theorem count_identity : H3 := by
  intro n p hp
  dsimp only
  apply Finset.card_bij (fun t _ => (t.1 / p, t.2))
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    obtain ⟨⟨⟨hx,hyz⟩,he⟩,hd⟩ := h
    refine ⟨⟨lt_of_le_of_lt (Nat.div_le_self _ _) hx, hyz⟩, ?_⟩
    rw [show p ^ 3 * (x / p) ^ 2 = p * (p * (x / p)) ^ 2 by ring,
      Nat.mul_div_cancel' hd, he]
  · rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu h
    have hd : p ∣ x := (Finset.mem_filter.mp hx).2
    have hf : p ∣ u := (Finset.mem_filter.mp hu).2
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (show x = u by rw [← Nat.mul_div_cancel' hd, h.1, Nat.mul_div_cancel' hf])
      (Prod.ext h.2.1 h.2.2)
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨⟨_,hyz⟩,he⟩ := h
    have he' : p * (p * x) ^ 2 + y ^ 2 + z ^ 2 = n := by
      rw [← he]; ring
    have hb : p * x ≤ p * (p * x) ^ 2 :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hp)
    refine ⟨(p*x,y,z), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, hyz⟩, he'⟩, dvd_mul_right _ _⟩
    · simp [Nat.mul_div_cancel_left _ hp]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1.H2 := by
  rintro ⟨A,C,hC,hc⟩ ⟨B,D,hD,hd⟩ hid
  refine ⟨max A B, C + D, by positivity, ?_⟩
  filter_upwards [hc, hd] with n h1 h2
  intro hn p hp hr hpn hsize _
  specialize h1 hn p hp hr hpn hsize
  specialize h2 hn p hp hr hpn hsize
  have eq := hid n p hp.pos
  dsimp only at h1 h2 eq ⊢
  rw [eq] at h2
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase (le_max_left A B)) hC.le
  have hb := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase (le_max_right A B)) hD.le
  have hi := mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le hC (show C ≤ C + D by linarith))
    (show 0 ≤ (n : ℝ) ^ (1 / 56 : ℝ) by positivity)
  simp only [one_div] at hi
  linarith only [hi, h1, h2, ha, hb]

end OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1_H2_R1
