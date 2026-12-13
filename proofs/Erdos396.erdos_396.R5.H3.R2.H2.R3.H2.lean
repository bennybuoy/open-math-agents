import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R3

open Finset
open scoped Classical

private lemma coverDigits (p r : ℕ) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card ≤ ((p + 1) / 2) ^ r ∧
      ∀ n : ℕ, p ∣ n → (∀ j ∈ Icc 1 r, 2 * (n % p ^ (j + 1)) < p ^ (j + 1)) →
        n % p ^ (r + 1) ∈ S := by
  induction r with
  | zero =>
    refine ⟨{0}, by simp, fun n hd _ => ?_⟩
    simp [Nat.mod_eq_zero_of_dvd hd]
  | succ r ih =>
    obtain ⟨S, hs, h⟩ := ih
    let q := p ^ (r + 1)
    refine ⟨(S ×ˢ range ((p + 1) / 2)).image (fun z => z.1 + q * z.2),
      card_image_le.trans ?_, ?_⟩
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ hs
    intro n hd hn
    let x := n % p ^ (r + 1 + 1)
    have hx : 2 * x < q * p := by
      rw [show q * p = p ^ (r + 1 + 1) from (pow_succ _ _).symm]
      exact hn (r + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hq : 0 < q := pow_pos hp.pos _
    have hdigit : 2 * (x / q) < p := by
      suffices q * (2 * (x / q)) < q * p from Nat.lt_of_mul_lt_mul_left this
      rw [mul_left_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_div_le x q)) hx
    refine mem_image.mpr ⟨(x % q, x / q), mem_product.mpr ⟨?_, mem_range.mpr (by omega)⟩,
      Nat.mod_add_div x q⟩
    dsimp only [x, q]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ (r + 1)))]
    exact h n hd fun j hj => hn j (mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1, Nat.le_succ_of_le (mem_Icc.mp hj).2⟩)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R3.H2 := by
  intro M a T p r ha hp hm
  obtain ⟨S, hs, cover⟩ := coverDigits p r hp
  let q := p ^ (r + 1)
  let f := fun t : ℕ => M * (t + 1) - a
  have restore (t : ℕ) : f t + a = M * (t + 1) :=
    Nat.sub_add_cancel (ha.trans (by rw [Nat.mul_add, Nat.mul_one]; omega))
  trans (range (T / q + 1) ×ˢ S).card
  · apply card_le_card_of_injOn (fun t => (t / q, f t % q))
    · intro t ht
      simp only [Finset.mem_coe, mem_filter, mem_range] at ht
      obtain ⟨ht', hd, hn⟩ := ht
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right ht'.le)), cover _ hd hn⟩
    intro t _ u _ he
    obtain ⟨hdiv, hmod⟩ := Prod.mk.inj he
    have h : Nat.ModEq q (f t) (f u) := hmod
    have h' := h.add_right a
    rw [restore, restore] at h'
    have hc : q.Coprime M := (hp.coprime_iff_not_dvd.mpr hm).pow_left _
    have heq : t % q = u % q := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      (Nat.ModEq.cancel_left_of_coprime hc h')
    calc
      t = t % q + q * (t / q) := (Nat.mod_add_div _ _).symm
      _ = u % q + q * (u / q) := by rw [heq, hdiv]
      _ = u := Nat.mod_add_div _ _
  · rw [card_product, card_range]
    exact Nat.mul_le_mul_left _ hs
