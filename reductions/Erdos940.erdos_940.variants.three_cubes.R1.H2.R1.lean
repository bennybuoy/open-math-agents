import OMAReductions.R_Erdos940_erdos_940_variants_three_cubes_R1

/-!
H1 charges each distinct value K units, paid by its preimages except
for a surcharge on points in small fibers. H2 is the arithmetic question:
for each fixed K, almost every triple in a growing box has at least K
representations of its sum in that box. Permutations are counted.
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_cubes_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (S : Finset (ℕ × ℕ × ℕ)) (f : ℕ × ℕ × ℕ → ℕ) (K : ℕ),
    K * (S.image f).card ≤ S.card +
      K * (S.filter fun x => (S.filter fun y => f y = f x).card < K).card

def H2 : Prop :=
  ∀ K D : ℕ, 1 ≤ D → ∃ B : ℕ, ∀ L ≥ B,
    let S := range L ×ˢ range L ×ˢ range L
    let f := fun x : ℕ × ℕ × ℕ => x.1 ^ 3 + x.2.1 ^ 3 + x.2.2 ^ 3
    D * (S.filter fun x => (S.filter fun y => f y = f x).card < K).card ≤ L ^ 3

lemma counting : H1 := by
  intro S f K
  let T := S.filter fun x => (S.filter fun y => f y = f x).card < K
  have hs : S.card = ∑ n ∈ S.image f, (S.filter fun x => f x = n).card :=
    card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_image_of_mem f hx)
  have ht : T.card = ∑ n ∈ S.image f, (T.filter fun x => f x = n).card :=
    card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_image_of_mem f (mem_filter.mp hx).1)
  change K * (S.image f).card ≤ S.card + K * T.card
  rw [hs, ht, mul_sum, ← sum_add_distrib, mul_comm K (S.image f).card,
    ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n hn
  by_cases h : (S.filter fun x => f x = n).card < K
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    have hp : 1 ≤ (T.filter fun y => f y = f x).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, h⟩, rfl⟩⟩
    exact le_add_left (by simpa using Nat.mul_le_mul_left K hp)
  · exact le_add_right (le_of_not_gt h)

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_cubes_R1.H2 := by
  classical
  intro count rare M hM
  obtain ⟨B, hb⟩ := rare (16 * M) (16 * M) (by omega)
  refine ⟨B ^ 3 + 1, fun N hN => ?_⟩
  have hex : ∃ l : ℕ, N < l ^ 3 := ⟨N + 1, Nat.lt_of_succ_le (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  let L := Nat.find hex
  have hl : N < L ^ 3 := Nat.find_spec hex
  have hB : B ≤ L := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le 3
    omega
  have hv : L ^ 3 ≤ 8 * N := by
    have h2 : 2 ≤ L := by
      by_contra! h
      have small : L ^ 3 ≤ 1 := (Nat.pow_le_pow_left (show L ≤ 1 by omega) 3).trans (by decide)
      omega
    have hp : (L - 1) ^ 3 ≤ N := le_of_not_gt (Nat.find_min hex (show L - 1 < L by omega))
    calc
      _ ≤ (2 * (L - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 8 * N := by rw [mul_pow]; exact Nat.mul_le_mul_left 8 hp
  let S := range L ×ˢ range L ×ˢ range L
  let f := fun x : ℕ × ℕ × ℕ => x.1 ^ 3 + x.2.1 ^ 3 + x.2.2 ^ 3
  have hc := count S f (16 * M)
  have hs : S.card = L ^ 3 := by simp [S, pow_succ, mul_assoc]
  rw [hs] at hc
  have hr := hb L hB
  dsimp only at hr
  have hi : M * (S.image f).card ≤ N := by
    rw [mul_assoc] at hc
    change 16 * (M * (S.image f).card) ≤ L ^ 3 + _ at hc
    exact Nat.le_of_mul_le_mul_left
      (hc.trans ((Nat.add_le_add_left hr _).trans (by omega : L ^ 3 + L ^ 3 ≤ 16 * N)))
      (by decide : 0 < 16)
  refine le_trans (Nat.mul_le_mul_left M (card_le_card ?_)) hi
  intro n hn
  obtain ⟨hn', a, b, c, hab, hbc, he⟩ := mem_filter.mp hn
  have hnlt := mem_range.mp hn'
  have hc' : c < L := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  exact mem_image.mpr ⟨(a,b,c), by simp [S, hc', hbc.trans_lt hc', hab.trans_lt (hbc.trans_lt hc')], he⟩

end OMA.R_Erdos940_erdos_940_variants_three_cubes_R1_H2_R1
