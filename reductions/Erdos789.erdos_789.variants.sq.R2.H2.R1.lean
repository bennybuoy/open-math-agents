import OMAReductions.R_Erdos789_erdos_789_variants_sq_R2

/-!
Count sums in the middle layers of a separating subset of [1,n].
For the converse it suffices to extract from square-sized sets of positive integers,
by reflection and discarding zero.
-/

open Finset Erdos789

namespace OMA.R_Erdos789_erdos_789_variants_sq_R2_H2_R1

/-- Restricted sumset bound. Moving the largest entry to its final position,
then the next largest, and so on, gives a chain of k(m-k) strict increases. -/
def H1 : Prop :=
  ∀ (B : Finset ℤ) (k : ℕ), k ≤ B.card →
    k * (B.card - k) ≤ ((B.powersetCard k).image (fun T => ∑ x ∈ T, x)).card

/-- The extraction problem restricted to positive inputs of square cardinality. -/
def H2 : Prop :=
  ∃ D K : ℕ, 1 ≤ D ∧ ∀ k ≥ K, ∀ A : Finset ℤ, A.card = k^2 →
    (∀ x ∈ A, 0 < x) → ∃ B ⊆ A, k ≤ D * B.card ∧
      ∀ T ⊆ B, ∀ S ⊆ B, (∑ x ∈ T, x) = ∑ x ∈ S, x → T.card = S.card

lemma upper (h : H1) (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (hm : IsSubsetSumSeparatingCard n m) : m^2 ≤ 72*n := by
  obtain ⟨B,hB,hmB,hs⟩ := hm (Icc 1 (n : ℤ)) (by simp [Int.card_Icc])
  let r := B.card / 3
  have hr : B.card < 3*(r+1) := by unfold r; omega
  have hr' : 3*r ≤ B.card := by unfold r; omega
  have hsmall : r^2 ≤ 2*n := by
    by_cases hz : r = 0
    · simp [hz]
    let L := Icc r (2*r)
    let F := fun k : ℕ => (B.powersetCard k).image (fun T => ∑ x ∈ T, x)
    have hd : (L : Set ℕ).PairwiseDisjoint F := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro z hzi hzj
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hzi
      obtain ⟨S,hS,he⟩ := mem_image.mp hzj
      obtain ⟨htb,htc⟩ := mem_powersetCard.mp ht
      obtain ⟨hsb,hsc⟩ := mem_powersetCard.mp hS
      have hi' := (mem_Icc.mp (show i ∈ L from hi)).1
      have hj' := (mem_Icc.mp (show j ∈ L from hj)).1
      exact hij (htc.symm.trans ((hs T htb S hsb (card_pos.mp (by omega))
        (card_pos.mp (by omega)) he.symm).trans hsc))
    have incl : L.biUnion F ⊆ Icc (1 : ℤ) (↑(2*r*n : ℕ)) := by
      intro z hz'
      obtain ⟨k,hk,hz''⟩ := mem_biUnion.mp hz'
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hz''
      obtain ⟨htb,htc⟩ := mem_powersetCard.mp ht
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      apply mem_Icc.mpr
      constructor
      · have a := sum_le_sum (s := T) (f := fun _ => (1 : ℤ)) (g := id)
          (fun x hx => (mem_Icc.mp (hB (htb hx))).1)
        simp [htc] at a
        omega
      · have a := sum_le_sum (s := T) (f := id) (g := fun _ => (n : ℤ))
          (fun x hx => (mem_Icc.mp (hB (htb hx))).2)
        simp [htc] at a
        exact a.trans (by exact_mod_cast Nat.mul_le_mul_right n hk₂)
    have bound := card_le_card incl
    rw [card_biUnion hd] at bound
    have low : ∑ _k ∈ L, r*r ≤ ∑ k ∈ L, (F k).card := by
      apply sum_le_sum
      intro k hk
      obtain ⟨ha,hb⟩ := mem_Icc.mp hk
      exact (Nat.mul_le_mul ha (show r ≤ B.card-k by omega)).trans (h B k (by omega))
    have b := low.trans bound
    have size : L.card = r+1 := by simp [L,Nat.card_Icc]; omega
    have top : (Icc (1 : ℤ) (↑(2*r*n : ℕ))).card = 2*r*n := by
      rw [Int.card_Icc, show (↑(2*r*n : ℕ) : ℤ) + 1 - 1 = ↑(2*r*n : ℕ) by ring, Int.toNat_natCast]
    rw [sum_const, size, smul_eq_mul, top] at b
    by_contra! bad
    have bb := Nat.mul_le_mul_left r bad.le
    nlinarith [Nat.mul_pos (show 0 < r by omega) hn]
  by_cases e : r = 0
  · have : m ≤ 2 := by omega
    nlinarith
  · have : m ≤ 6*r := by omega
    nlinarith [Nat.pow_le_pow_left this 2]

theorem main : H1 → H2 → OMA.R_Erdos789_erdos_789_variants_sq_R2.H2 := by
  intro h₁ h₂
  obtain ⟨D,K,hD,h⟩ := h₂
  let C := 9 + 4*D
  refine ⟨C, 4*(K+1)^2, by unfold C; omega, ?_⟩
  intro n hn
  have hn' : 1 ≤ n := by
    have : 0 < (K+1)^2 := by positivity
    omega
  let P := {m | IsSubsetSumSeparatingCard n m}
  have zero : 0 ∈ P := by
    intro A _
    refine ⟨∅, empty_subset _, le_rfl, ?_⟩
    simp
  have bdd : BddAbove P := by
    refine ⟨72*n, ?_⟩
    intro m hm
    nlinarith [upper h₁ n hn' m hm]
  constructor
  · have hm : sSup P ∈ P := Nat.sSup_mem ⟨0,zero⟩ bdd
    exact (upper h₁ n hn' _ hm).trans (Nat.mul_le_mul_right n (by unfold C; nlinarith))
  let k := Nat.sqrt (n/4)
  have hk : K+1 ≤ k := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  have hkn : k^2 ≤ n/4 := by rw [pow_two]; exact Nat.le_sqrt.mp le_rfl
  have hnk : n < 4*(k+1)^2 := by
    have : n/4 < (k+1)^2 := by rw [pow_two]; exact Nat.sqrt_lt.mp (show k < k+1 by omega)
    omega
  have extract : ∀ A : Finset ℤ, k^2 ≤ A.card → (∀ x ∈ A, 0 < x) →
      ∃ B ⊆ A, k ≤ D * B.card ∧
        ∀ T ⊆ B, ∀ S ⊆ B, (∑ x ∈ T, x) = ∑ x ∈ S, x → T.card = S.card := by
    intro A ha hp
    obtain ⟨U,hu,he⟩ := exists_subset_card_eq ha
    obtain ⟨B,hb,hc,hs⟩ := h k (by omega) U he (fun x hx => hp x (hu hx))
    exact ⟨B,hb.trans hu,hc,hs⟩
  have sep : IsSubsetSumSeparatingCard n ((k-1)/D+1) := by
    intro A ha
    let U := A.filter (fun x => 0 < x)
    by_cases hu : k^2 ≤ U.card
    · obtain ⟨B,hb,hc,hs⟩ := extract U hu (fun x hx => (mem_filter.mp hx).2)
      exact ⟨B,hb.trans (filter_subset _ _), Nat.div_lt_iff_lt_mul hD |>.mpr
        (by rw [mul_comm]; omega), fun T ht S hs' _ _ => hs T ht S hs'⟩
    let V := (A.erase 0) \ U
    have hv : k^2 ≤ V.card := by
      have a := card_sdiff_add_card_inter (A.erase 0) U
      have b := card_le_card (inter_subset_right : A.erase 0 ∩ U ⊆ U)
      unfold V
      by_cases e : (0 : ℤ) ∈ A
      · rw [card_erase_of_mem e] at a
        omega
      · rw [erase_eq_of_notMem e] at a b ⊢
        omega
    let f : ℤ ↪ ℤ := ⟨Neg.neg, neg_injective⟩
    obtain ⟨B,hb,hc,hs⟩ := extract (V.map f) (by simpa using hv) (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      obtain ⟨he,hu'⟩ := mem_sdiff.mp hy
      obtain ⟨hne,ha'⟩ := mem_erase.mp he
      change 0 < -y
      by_contra! e
      exact hu' (mem_filter.mpr ⟨ha',by omega⟩))
    have rev : ∀ W : Finset ℤ, (W.map f).map f = W := by
      intro W
      ext x
      simp [mem_map, f]
    refine ⟨B.map f, ?_, ?_, ?_⟩
    · have e : B.map f ⊆ (V.map f).map f := map_subset_map.mpr hb
      rw [rev] at e
      exact e.trans (sdiff_subset.trans (erase_subset _ _))
    · rw [card_map]
      exact (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; omega)
    · intro T ht S hS _ _ he
      have sub : ∀ W ⊆ B.map f, W.map f ⊆ B := by
        intro W hw
        rw [← rev B]
        exact map_subset_map.mpr hw
      have eq := hs _ (sub T ht) _ (sub S hS) (by
        rw [sum_map, sum_map]
        change (∑ x ∈ T, -x) = ∑ x ∈ S, -x
        rw [sum_neg_distrib, sum_neg_distrib, he])
      simpa using eq
  have a : (k-1)/D+1 ≤ subsetSumThreshold n := le_csSup bdd sep
  have b := (Nat.div_lt_iff_lt_mul hD).mp a
  rw [mul_comm] at b
  have bk : k ≤ D * subsetSumThreshold n := by omega
  have c : 2*(k+1) ≤ C * subsetSumThreshold n := by unfold C; nlinarith
  nlinarith [Nat.pow_le_pow_left c 2]

end OMA.R_Erdos789_erdos_789_variants_sq_R2_H2_R1
