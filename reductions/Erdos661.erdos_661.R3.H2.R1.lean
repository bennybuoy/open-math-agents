import OMAReductions.R_Erdos661_erdos_661_R3

namespace OMA.R_Erdos661_erdos_661_R3_H2_R1

open Filter Finset
open scoped Classical

/-- Delete the left endpoints of exceptional pairs, then separate the two sides. -/
def H1 : Prop :=
  ∀ (X Y : Finset (ℕ × ℕ)) (E : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ),
    n + E.card ≤ X.card → 2 * n ≤ Y.card →
    ∃ A B : Finset (ℕ × ℕ), A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      A ×ˢ B ⊆ (X ×ˢ Y) \ E

/-- At dyadic scales, allow both overlapping point sets and a linear error
budget in the number of pairs covered by the distance bound. -/
def H2 : Prop :=
  let sq (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
    Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (∃ k : ℕ, N = 2 ^ k) →
    ∃ (X Y : Finset (ℕ × ℕ)) (E : Finset ((ℕ × ℕ) × (ℕ × ℕ))),
      2 * N ≤ X.card ∧ 2 * N ≤ Y.card ∧ E.card ≤ N ∧
      ((((X ×ˢ Y) \ E).image sq).card : ℝ) ≤ δ * ((N : ℝ) / (Real.log N).sqrt)

lemma extraction : H1 := by
  intro X Y E n hx hy
  have ha : n ≤ (X \ E.image Prod.fst).card := by
    have h : X.card ≤ (X \ E.image Prod.fst).card + (E.image Prod.fst).card :=
      card_le_card_sdiff_add_card
    have hi : (E.image Prod.fst).card ≤ E.card := card_image_le
    omega
  obtain ⟨A, hA, ca⟩ := exists_subset_card_eq ha
  have hb : n ≤ (Y \ A).card := by
    have h : Y.card ≤ (Y \ A).card + A.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨B, hB, cb⟩ := exists_subset_card_eq hb
  refine ⟨A, B, ca, cb, disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (hB b)).2 a), ?_⟩
  intro p hp
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨x,e⟩ := mem_sdiff.mp (hA a)
  exact mem_sdiff.mpr ⟨mem_product.mpr ⟨x, (mem_sdiff.mp (hB b)).1⟩,
    fun he => e (mem_image.mpr ⟨p, he, rfl⟩)⟩

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R3.H2 := by
  intro trim build ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 (build (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 2] with n hmn hn
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ n by omega) (show 1 < (2 : ℕ) by decide)
  let N : ℕ := 2 ^ (k+1)
  have hnN : n ≤ N := hk'.le
  have hN : N ≤ 2 * n := by unfold N; rw [pow_succ]; omega
  obtain ⟨X,Y,E,hx,hy,he,hs⟩ := hm N (hmn.trans hnN) ⟨k+1,rfl⟩
  obtain ⟨A,B,ca,cb,hd,hab⟩ := trim X Y E n (by omega) (by omega)
  let sq (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
    Nat.dist p.1.1 p.2.1 ^ 2 + Nat.dist p.1.2 p.2.2 ^ 2
  let C := ((X ×ˢ Y) \ E).image sq
  let R := C.sup id
  refine ⟨A,B,R+1,R,C,ca,cb,hd,Nat.succ_pos _,?_,?_⟩
  · intro p hp
    have hc : sq p ∈ C := mem_image.mpr ⟨p,hab hp,rfl⟩
    have hr : sq p ≤ R := le_sup (f := id) hc
    exact ⟨hr, by change sq p % (R+1) ∈ C; rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)]⟩
  · refine le_trans (b := (C.card : ℝ)) ?_ (hs.trans ?_)
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro t ht
      obtain ⟨hr,hc,_⟩ := mem_filter.mp ht
      rwa [Nat.mod_eq_of_lt (mem_range.mp hr)] at hc
    · have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hl := Real.sqrt_le_sqrt (Real.log_le_log (by linarith : (0 : ℝ) < n)
        (show (n : ℝ) ≤ N by exact_mod_cast hnN))
      have hp := Real.sqrt_pos.2 (Real.log_pos hn')
      calc
        _ ≤ ε / 2 * ((2 * (n : ℝ)) / (Real.log n).sqrt) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div₀ (by positivity) (by exact_mod_cast hN) hp hl
        _ = _ := by ring

end OMA.R_Erdos661_erdos_661_R3_H2_R1
