import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R1

namespace OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1
open Finset Filter
open scoped Classical

/-- One-sided estimates in the spirit of Lichtman, arXiv:2211.09641,
§3 (3.6)–(3.7). Count representations p-1 = lmn, keeping only
(p,m,n) since l is determined. Only the marginal for m is needed.
The limiting proportion log(0.4687501 / 0.284312) is below 0.4999995. -/
def H1 : Prop := ∀ᶠ x : ℕ in atTop, ∃ S : Finset (ℕ × ℕ × ℕ),
  (∀ t ∈ S, (t.1,t.2.2,t.2.1) ∈ S) ∧
  (∀ t ∈ S, t.1.Prime ∧ t.1 ≤ x ∧ ∃ l : ℕ,
    (l:ℝ) ≤ (x:ℝ)^((284312:ℝ)/1000000) ∧ t.1-1 = l * (t.2.1 * t.2.2)) ∧
  1000000 * (x:ℝ)^((1999999:ℝ)/2000000) ≤ S.card ∧
  2000000 * (S.filter (fun t : (ℕ × ℕ × ℕ) => ∃ q : ℕ, q.Prime ∧ q ∣ t.2.1 ∧ (x:ℝ)^((284312:ℝ)/1000000) < q)).card ≤ 999999 * S.card

/-- Uniform subpower divisor bound, with room for two independent divisors. -/
def H2 : Prop := ∀ᶠ x : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ x →
  ((n.divisors.card : ℝ) ^ 2) ≤ (x:ℝ)^((1:ℝ)/2000000)

theorem main : H1 → H2 → OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1 := by
  intro h d
  unfold H1 at h
  unfold H2 at d
  unfold OMA.R_Erdos821_erdos_821_variants_lichtman_R1.H1
  filter_upwards [h,d,eventually_ge_atTop 1] with x hx hd hx1
  obtain ⟨S,hs,hr,ht,hb⟩ := hx
  let flip := fun t : ℕ × ℕ × ℕ => (t.1,t.2.2,t.2.1)
  let B := S.filter (fun t : (ℕ × ℕ × ℕ) => ∃ q : ℕ, q.Prime ∧ q ∣ t.2.1 ∧ (x:ℝ)^((284312:ℝ)/1000000) < q)
  let U := B ∪ B.image flip
  let G := S \ U
  let P := G.image Prod.fst
  have sub : U ⊆ S := by
    intro t ht'
    rcases mem_union.mp ht' with h' | h'
    · exact (mem_filter.mp h').1
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    exact hs u (mem_filter.mp hu).1
  have lower : (x:ℝ)^((1999999:ℝ)/2000000) ≤ G.card := by
    have bu : U.card ≤ 2 * B.card :=
      (card_union_le _ _).trans (by have hi : (B.image flip).card ≤ B.card := card_image_le; omega)
    change 2000000 * B.card ≤ _ at hb
    have eq : G.card + U.card = S.card := card_sdiff_add_card_eq_card sub
    have hn : S.card ≤ 1000000 * G.card := by omega
    have hh : (S.card:ℝ) ≤ 1000000 * G.card := by exact_mod_cast hn
    linarith
  have hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ x := by
    intro p h'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h'
    exact ⟨(hr t (mem_sdiff.mp ht').1).1,(hr t (mem_sdiff.mp ht').1).2.1⟩
  refine ⟨P, ?_, ?_⟩
  · have upper : (G.card:ℝ) ≤ P.card * (x:ℝ)^((1:ℝ)/2000000) := by
      have he : G.card = ∑ p ∈ P, (G.filter fun t => t.1 = p).card :=
        card_eq_sum_card_fiberwise (fun t ht' => mem_image_of_mem Prod.fst ht')
      rw [he, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p h'
      obtain ⟨pr,px⟩ := hp p h'
      have pos := pr.two_le
      apply le_trans _ (hd (p-1) (by omega) (by omega))
      rw [sq, ← Nat.cast_mul, ← card_product]
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn (fun t : (ℕ × ℕ × ℕ) => t.2)
      · intro t ht'
        obtain ⟨hg,ep⟩ := mem_filter.mp ht'
        obtain ⟨l,_,el⟩ := (hr t (mem_sdiff.mp hg).1).2.2
        rw [ep] at el
        apply mem_product.mpr
        constructor
        · exact Nat.mem_divisors.mpr ⟨by rw [el]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _, by omega⟩
        · exact Nat.mem_divisors.mpr ⟨by rw [el]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _, by omega⟩
      · intro a ha b hb' hab
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm) hab
    have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos xp ((1:ℝ)/2000000))
    rw [← Real.rpow_add xp, show (999999:ℝ)/1000000 + 1/2000000 = 1999999/2000000 by norm_num]
    exact lower.trans upper
  · intro p h'
    refine ⟨(hp p h').1,(hp p h').2,?_⟩
    obtain ⟨t,ht',rfl⟩ := mem_image.mp h'
    obtain ⟨st,nt⟩ := mem_sdiff.mp ht'
    obtain ⟨l,hl,el⟩ := (hr t st).2.2
    intro q hq hdiv
    rw [el] at hdiv
    rcases hq.dvd_mul.mp hdiv with hq' | hq'
    · have pp := (hr t st).1.two_le
      have lp : 0 < l := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at el; omega)
      exact le_trans (by exact_mod_cast Nat.le_of_dvd lp hq') hl
    by_contra! big
    apply nt
    rcases hq.dvd_mul.mp hq' with hm | hn
    · exact mem_union_left _ (mem_filter.mpr ⟨st,q,hq,hm,big⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨flip t,mem_filter.mpr ⟨hs t st,q,hq,hn,big⟩,rfl⟩)

end OMA.R_Erdos821_erdos_821_variants_lichtman_R1_H1_R1
