import OMAReductions.R_Erdos101_erdos_101_R3_H2_R13

namespace OMA.R_Erdos101_erdos_101_R3_H2_R13_H2_R1

open EuclideanGeometry
open scoped Classical

/-! Dependent random choice on the graph of left chords.
Sampling three vertices with replacement retains an expected fraction at least
d⁻³. Pairs with fewer than k common neighbours contribute at most
n²(k/n)³ expected deletions, sublinear for k² ≤ D n. -/
def H1 : Prop :=
  ∀ d D : ℕ, 0 < d → ∃ N : ℕ, ∀ (X : Finset ℝ²) (G : ℝ² → Finset ℝ²) (k : ℕ),
    N ≤ X.card → k ^ 2 ≤ D * X.card →
    (∀ x ∈ X, G x ⊆ X ∧ X.card ≤ d * (G x).card) →
    ∃ Y ⊆ X, X.card ≤ 2 * d ^ 3 * Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → k ≤ (G x ∩ G y).card

/-- Geometric obstruction. In any positive proportion of the nonanchors,
some two points have at most a constant times the anchor count common
four-line neighbours. The constant may depend on the proportion and budget. -/
def H2 : Prop :=
  ∀ C r : ℕ, 0 < C → 0 < r → ∃ M K : ℕ,
    ∀ (T B U Y : Finset ℝ²), M ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card → U = T \ B →
      (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
      Y ⊆ U → T.card ≤ r * Y.card →
      ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧
        ((U.filter fun z => x ≠ z ∧ line[ℝ,x,z] ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∩ (U.filter fun z => y ≠ z ∧ line[ℝ,y,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))).card ≤ K * B.card

open OMA.R_Erdos101_erdos_101_R3_H2_R13 in
lemma partners (T U X : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (sub : X ⊆ U) (rich : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (four : ∀ L ∈ F, (U.filter fun p => p ∈ L).card = 4)
    (two : ∀ L ∈ F, (X.filter fun p => p ∈ L).card = 2)
    (x : ℝ²) (hx : x ∈ X) :
    (F.filter fun L => x ∈ L).card ≤ (X ∩ (U.filter fun z => x ≠ z ∧ line[ℝ,x,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))).card := by
  let f := fun y : ℝ² => line[ℝ,x,y]
  apply le_trans _ (Finset.card_image_le (s := X ∩ (U.filter fun z => x ≠ z ∧ line[ℝ,x,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))) (f := f))
  apply Finset.card_le_card
  intro L hL
  obtain ⟨hl, hxl⟩ := Finset.mem_filter.mp hL
  have hh := Finset.card_erase_add_one (show x ∈ X.filter fun p => p ∈ L from
    Finset.mem_filter.mpr ⟨hx,hxl⟩)
  rw [two L hl] at hh
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < ((X.filter fun p => p ∈ L).erase x).card by omega)
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨hy,hyl⟩ := Finset.mem_filter.mp hy
  have e := line_through (rich L hl) hxl hyl hne.symm
  refine Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr ⟨hy,
    Finset.mem_filter.mpr ⟨sub hy,hne.symm,?_⟩⟩,e⟩
  rw [e]
  refine ⟨⟨x,sub hx,y,sub hy,hne.symm,e⟩,?_⟩
  have eq : (L : Set ℝ²) ∩ U = ↑(U.filter fun p => p ∈ L) := by
    ext p
    simp [and_comm]
  rw [eq, Set.ncard_coe_finset, four L hl]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R13.H2 := by
  intro drc geom s C hs hc
  let d := 32 * s
  have hd : 0 < d := by unfold d; omega
  obtain ⟨M,K,cut⟩ := geom C (2*d*(2*d^3)) hc (by positivity)
  obtain ⟨N,pick⟩ := drc d ((K+1)^2*C*(2*d)) hd
  refine ⟨max M (2*d*(N+1)), ?_⟩
  intro T B U X R A F large cap bt budget u half gen lines _ xu _ _ fa four dense _ _ _ split deg _
  obtain ⟨tm,tn⟩ := max_le_iff.mp large
  have up : 0 < U.card := by
    have : 0 < 2*d*(N+1) := by positivity
    omega
  have fp : 0 < (F.card : ℝ) := lt_of_lt_of_le (by positivity) dense
  obtain ⟨L,hl⟩ := Finset.card_pos.mp (Nat.cast_pos.mp fp)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (X.filter fun p => p ∈ L).card by
    rw [(split L hl).1]; decide)
  let G := fun p => X ∩ (U.filter fun z => p ≠ z ∧ line[ℝ,p,z] ∈ linesWithPointsFor 4 (U : Set ℝ²))
  have bound : ∀ p ∈ X, U.card ≤ d * (G p).card := by
    intro p hp
    have a := deg p (Finset.mem_union_left R hp)
    rw [div_mul_eq_mul_div] at a
    have b := (div_le_iff₀ (by positivity : (0:ℝ) < 32 * s)).mp a
    have c : U.card ≤ d * (F.filter fun L => p ∈ L).card := by
      unfold d
      exact_mod_cast (show (U.card : ℝ) ≤ 32 * s * ((F.filter fun L => p ∈ L).card : ℝ) by
        nlinarith)
    exact c.trans (Nat.mul_le_mul_left _ (partners T U X F xu
      (fun l h => (lines l).mp (fa h)) four (fun l h => (split l h).1) p hp))
  have small : ∀ p : ℝ², G p ⊆ X := fun _ => Finset.inter_subset_left
  have tx : T.card ≤ 2*d*X.card := by
    rw [mul_assoc]
    exact half.trans (Nat.mul_le_mul_left _ ((bound x (Finset.mem_filter.mp hx).1).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card (small x)))))
  have nx := Nat.le_of_mul_le_mul_left (tn.trans tx) (by positivity : 0 < 2*d)
  let k := K * B.card + 1
  have ks : k ^ 2 ≤ (K+1)^2*C*(2*d)*X.card := by
    calc
      _ ≤ ((K+1)^2 * (C*T.card)) := by
        by_cases h : B.card = 0
        · have tp : 0 < T.card := lt_of_lt_of_le (by positivity) tn
          simp only [k,h,mul_zero,zero_add,one_pow]
          exact Nat.succ_le_of_lt (by positivity)
        · apply le_trans _ (Nat.mul_le_mul_left ((K+1)^2) budget)
          rw [← mul_pow]
          apply Nat.pow_le_pow_left
          unfold k
          rw [add_mul,one_mul]
          omega
      _ ≤ (K+1)^2 * (C*(2*d*X.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ tx)
      _ = _ := by ring
  obtain ⟨Y,yx,size,common⟩ := pick X G k (by omega) ks
    (fun p hp => ⟨small p,(Finset.card_le_card xu).trans (bound p hp)⟩)
  have ty := tx.trans (Nat.mul_le_mul_left (2*d) size)
  rw [← mul_assoc] at ty
  obtain ⟨p,hp,q,hq,ne,low⟩ := cut T B U Y tm cap bt budget u gen (yx.trans xu) ty
  have bad := (common p hp q hq ne).trans ((Finset.card_le_card
    (Finset.inter_subset_inter (show G p ⊆ (U.filter fun z => p ≠ z ∧ line[ℝ,p,z] ∈ linesWithPointsFor 4 (U : Set ℝ²)) from Finset.inter_subset_right)
      (show G q ⊆ (U.filter fun z => q ≠ z ∧ line[ℝ,q,z] ∈ linesWithPointsFor 4 (U : Set ℝ²)) from Finset.inter_subset_right))).trans low)
  exact Nat.not_succ_le_self _ bad

end OMA.R_Erdos101_erdos_101_R3_H2_R13_H2_R1
