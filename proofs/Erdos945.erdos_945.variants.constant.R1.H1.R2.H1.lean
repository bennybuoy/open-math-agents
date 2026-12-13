import OMAReductions.R_Erdos945_erdos_945_variants_constant_R1_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R1_H1_R2.H1 := by
  intro n k hk
  let L := 16*k
  let G (t : ℕ) := (Ioc n (n+L)).filter fun q =>
    ∀ p ∈ range t, Nat.Prime p → ¬ p*p ∣ q
  -- Each new exclusion is a multiple indexed by an interval of quotients.
  have step (p : ℕ) (hp : 2 ≤ p) :
      (G p).card ≤ (G (p+1)).card + L/(p*p) + 1 := by
    let d := p*p
    have hd : 0 < d := by unfold d; positivity
    let J := Ioc (n/d) ((n+L)/d)
    have sub : G p ⊆ G (p+1) ∪ J.image (fun a => a*d) := by
      intro q hq
      obtain ⟨hi, clean⟩ := mem_filter.mp hq
      by_cases h : d ∣ q
      · apply mem_union_right
        obtain ⟨a, rfl⟩ := h
        obtain ⟨lo, up⟩ := mem_Ioc.mp hi
        rw [Nat.mul_comm d a] at lo up ⊢
        exact mem_image.mpr ⟨a, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr lo,
          (Nat.le_div_iff_mul_le hd).mpr up⟩, rfl⟩
      · apply mem_union_left
        refine mem_filter.mpr ⟨hi, ?_⟩
        intro r hr prime
        rw [mem_range] at hr
        by_cases e : r = p
        · subst r
          exact h
        exact clean r (mem_range.mpr (by omega)) prime
    have count : J.card ≤ L/d + 1 := by
      unfold J
      rw [Nat.card_Ioc]
      have b : (n+L)/d < n/d + L/d + 2 := by
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        rw [Nat.add_mul, Nat.add_mul]
        have := Nat.div_add_mod' n d
        have := Nat.div_add_mod' L d
        have := Nat.mod_lt n hd
        have := Nat.mod_lt L hd
        omega
      have nonneg := Nat.zero_le (L/d)
      omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (card_image_le.trans count) _))
  have base : (G 2).card = L := by
    have e : G 2 = Ioc n (n+L) := by
      apply filter_true_of_mem
      intro q _ p hp prime
      exact False.elim (Nat.not_lt_of_ge prime.two_le (mem_range.mp hp))
    rw [e, Nat.card_Ioc, Nat.add_sub_cancel_left]
  -- Telescope the integer bounds from p = 3 onwards.
  have bound (t : ℕ) : 4*k + L/(t+2) ≤ (G (t+3)).card + (t+1) := by
    induction t with
    | zero =>
      have s := step 2 le_rfl
      rw [base] at s
      change L ≤ (G (0+3)).card + L/4 + 1 at s
      unfold L at *
      omega
    | succ t ih =>
      let p := t+3
      have hp : 0 < p := by unfold p; omega
      have aux : L/(p*p)*p ≤ L/p := by
        rw [Nat.le_div_iff_mul_le hp, Nat.mul_assoc]
        exact Nat.div_mul_le_self _ _
      have tel : L/p + L/(p*p) ≤ L/(t+2) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < t+2)]
        have h := Nat.div_mul_le_self L p
        rw [Nat.add_mul]
        change L/p * (t+2) + L/(p*p) * (t+2) ≤ L
        have e : p = (t+2)+1 := rfl
        have a := Nat.mul_le_mul_left (L/(p*p)) (show t+2 ≤ p by omega)
        calc
          _ ≤ L/p * (t+2) + L/p := Nat.add_le_add_left (a.trans aux) _
          _ = L/p * p := (Nat.mul_succ _ (t+2)).symm
          _ ≤ L := h
      have s := step p (by omega)
      change 4*k + L/p ≤ (G (p+1)).card + (t+1+1)
      change 4*k + L/(t+2) ≤ (G p).card + (t+1) at ih
      omega
  change 2*k ≤ (G (k+2+3)).card
  have := bound (k+2)
  have nonneg := Nat.zero_le (L/(k+2+2))
  omega
