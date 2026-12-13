import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1

/-! A divisor bound for pairs of multiples and a reduction to short blocks. -/
namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R2

open Filter

/-- Two hits per modulus encode the family by pairs and divisors of their differences. -/
def H1 : Prop :=
  let tauMax := fun n : ℕ => (Finset.range (2*n+1)).sup (fun d => d.divisors.card)
  let hits := fun (n b : ℕ) (S : Finset (Fin n)) =>
    S.biUnion fun i => (Finset.Ioc b (b+2*n)).filter (fun a => i.val+1 ∣ a)
  ∀ n b : ℕ, ∀ S : Finset (Fin n),
    S.card ≤ (hits n b S).card ^ 2 * tauMax n

theorem pair_bound : H1 := by
  intro n b S
  let tauMax := fun n : ℕ => (Finset.range (2*n+1)).sup (fun d => d.divisors.card)
  let hits := fun (n b : ℕ) (S : Finset (Fin n)) =>
    S.biUnion fun i => (Finset.Ioc b (b+2*n)).filter (fun a => i.val+1 ∣ a)
  let A := hits n b S
  let F := fun p : ℕ × ℕ => (p.2 - p.1).divisors
  have sub : S.image (fun i => i.val+1) ⊆ (A ×ˢ A).biUnion F := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    let e := i.val+1
    have he : 0 < e := by unfold e; omega
    have hen : e ≤ n := i.isLt
    let x := (b/e+1)*e
    have hx : b < x := by
      have := Nat.mod_lt b he
      have := Nat.mod_add_div b e
      unfold x
      nlinarith
    have hu : x ≤ b+n := by
      unfold x
      rw [add_mul, one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hen
    have dx : e ∣ x := dvd_mul_left _ _
    have mem (a : ℕ) (h : b < a ∧ a ≤ b+2*n) (ha : e ∣ a) : a ∈ A :=
      Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, ha⟩⟩
    refine Finset.mem_biUnion.mpr ⟨(x,x+e), Finset.mem_product.mpr
      ⟨mem x (by omega) dx, mem (x+e) (by omega) (dvd_add dx dvd_rfl)⟩, ?_⟩
    change e ∈ (x+e-x).divisors
    rw [Nat.add_sub_cancel_left]
    exact Nat.mem_divisors.mpr ⟨dvd_rfl, he.ne'⟩
  have bound : ∀ p ∈ A ×ˢ A, (F p).card ≤ tauMax n := by
    rintro ⟨x,y⟩ hp
    have inside (a : ℕ) (ha : a ∈ A) : b < a ∧ a ≤ b+2*n := by
      obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    have := inside x hx
    have := inside y hy
    exact Finset.le_sup (f := fun d : ℕ => d.divisors.card)
      (show y-x ∈ Finset.range (2*n+1) from Finset.mem_range.mpr (by omega))
  have h := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ bound)
  rw [Finset.card_image_of_injective _ (by
    intro i j hij
    exact Fin.ext (Nat.succ.inj hij)), Finset.card_product] at h
  simpa only [pow_two, A] using h

/-- Above the pair-count threshold, at least half the complete blocks
have enough distinct multiples to cover their share of the family. -/
def H2 : Prop :=
  let tauMax := fun n : ℕ => (Finset.range (2*n+1)).sup (fun d => d.divisors.card)
  let hits := fun (n b : ℕ) (S : Finset (Fin n)) =>
    S.biUnion fun i => (Finset.Ioc b (b+2*n)).filter (fun a => i.val+1 ∣ a)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let L := ⌊(n : ℝ) ^ (1 + ε)⌋₊
    let k := (L-1)/(4*n)
    0 < k ∧
    ∀ m : ℕ, ∀ S : Finset (Fin n),
      (∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ (i.val+1) → p ≤ Nat.sqrt n) →
      k^2 < S.card * tauMax n →
      k ≤ ((Finset.range (2*k)).filter (fun t =>
        S.card ≤ k * (hits n (m+t*(2*n)) S).card)).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H1 := by
  intro h1 h2 ε hε
  let tauMax := fun n : ℕ => (Finset.range (2*n+1)).sup (fun d => d.divisors.card)
  let hits := fun (n b : ℕ) (S : Finset (Fin n)) =>
    S.biUnion fun i => (Finset.Ioc b (b+2*n)).filter (fun a => i.val+1 ∣ a)
  filter_upwards [h2 ε hε, eventually_gt_atTop (0 : ℕ)] with n h hn
  intro L m S hs hsize
  let k := (L-1)/(4*n)
  let B := fun t => hits n (m+t*(2*n)) S
  let G := (Finset.range (2*k)).filter (fun t => S.card ≤ k * (B t).card)
  have kg : k ≤ G.card := by
    by_cases big : k^2 < S.card * tauMax n
    · exact h.2 m S hs big
    have allgood : Finset.range (2*k) ⊆ G := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨ht, ?_⟩
      have hp : S.card ≤ (B t).card ^ 2 * tauMax n := h1 n _ S
      have sq : S.card ^ 2 ≤ (k * (B t).card)^2 := by
        calc
          _ ≤ S.card * ((B t).card ^ 2 * tauMax n) := by rw [pow_two]; gcongr
          _ = S.card * tauMax n * (B t).card ^ 2 := by ring
          _ ≤ k^2 * (B t).card ^ 2 := Nat.mul_le_mul_right _ (le_of_not_gt big)
          _ = _ := (mul_pow _ _ _).symm
      exact le_of_not_gt fun hlt => (not_lt_of_ge sq) (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))
    exact le_trans (by simp; omega) (Finset.card_le_card allgood)
  have kp : 0 < k := h.1
  have loc (t a : ℕ) (ha : a ∈ B t) :
      m+t*(2*n) < a ∧ a ≤ m+(t+1)*(2*n) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    simpa [add_mul, add_assoc] using Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
  have dis : (G : Set ℕ).PairwiseDisjoint B := by
    intro t _ u _ hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have := loc t a ha
    have := loc u a hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have step : (t+1)*(2*n) ≤ u*(2*n) := Nat.mul_le_mul_right (2*n) (Nat.succ_le_of_lt hlt)
      omega
    · have step : (u+1)*(2*n) ≤ t*(2*n) := Nat.mul_le_mul_right (2*n) (Nat.succ_le_of_lt hgt)
      omega
  apply le_trans (b := (G.biUnion B).card)
  · rw [Finset.card_biUnion dis]
    apply Nat.le_of_mul_le_mul_left _ kp
    rw [Finset.mul_sum]
    calc
      _ ≤ G.card * S.card := Nat.mul_le_mul_right _ kg
      _ = ∑ _t ∈ G, S.card := by simp
      _ ≤ _ := Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
  apply Finset.card_le_card
  intro a ha
  obtain ⟨t, ht, hb⟩ := Finset.mem_biUnion.mp ha
  have := loc t a hb
  have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have lim : (t+1)*(2*n) ≤ L-1 := by
    calc
      _ ≤ (2*k)*(2*n) := Nat.mul_le_mul_right _ ht'
      _ = k*(4*n) := by ring
      _ ≤ _ := Nat.div_mul_le_self _ _
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp hb
  refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ?_, (Finset.mem_filter.mp hd).2⟩⟩
  change m < a ∧ a < m+L
  omega

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R2
