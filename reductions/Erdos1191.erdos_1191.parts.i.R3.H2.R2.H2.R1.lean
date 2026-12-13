import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2_H2_R1

/-- The small differences have a single budget shared by all bands. -/
def H1 : Prop :=
  ∀ (W : Finset ℕ) (n h : ℕ), IsSidon (W : Set ℕ) →
    (∑ r ∈ Finset.range n, ((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
    2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))).card) ≤ h

theorem small_budget : H1 := by
  intro W n h hs
  let pairs := fun (W : Finset ℕ) (n r h : ℕ) =>
    (W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
      2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))
  change (∑ r ∈ Finset.range n, (pairs W n r h).card) ≤ h
  rw [← Finset.card_sigma]
  conv_rhs => rw [← Finset.card_range h]
  apply Finset.card_le_card_of_injOn (fun x => x.2.2 - x.2.1)
  · intro x hx
    obtain ⟨_, _, hlt, hu, _⟩ := (show x.1 ∈ Finset.range n ∧
        x.2 ∈ W ×ˢ W ∧ x.2.1 < x.2.2 ∧ x.2.2 < x.2.1 + h ∧
        2^(5*n+x.1) ≤ x.2.1 ∧ x.2.1 < 2^(5*n+x.1+1) by
      simpa only [Finset.mem_coe, Finset.mem_sigma, pairs, Finset.mem_filter] using hx)
    exact Finset.mem_range.mpr (by dsimp; omega)
  · rintro ⟨r,a,b⟩ hx ⟨s,c,d⟩ hy he
    simp only [Finset.mem_coe, Finset.mem_sigma, pairs, Finset.mem_filter,
      Finset.mem_product] at hx hy
    obtain ⟨_, ⟨ha,hb⟩, hab, _, hr, hr'⟩ := hx
    obtain ⟨_, ⟨hc,hd⟩, hcd, _, hslo, hshi⟩ := hy
    change b - a = d - c at he
    have eq := hs b hb d hd c hc a ha (by omega)
    have e1 : b = d := by omega
    have e2 : a = c := by omega
    subst d
    subst c
    have hrs : r = s := by
      rcases lt_trichotomy r s with hlt | heq | hgt
      · exact False.elim ((Nat.not_lt_of_ge
          (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
            (show 5*n+r+1 ≤ 5*n+s by omega))) (hslo.trans_lt hr'))
      · exact heq
      · exact False.elim ((Nat.not_lt_of_ge
          (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
            (show 5*n+s+1 ≤ 5*n+r by omega))) (hr.trans_lt hshi))
    subst s
    rfl

/-- At most a 1/q fraction of bands exceed the threshold h/(qn)
when only differences in [⌊h/q⌋,h) are counted. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a →
    (∀ J : ℕ, ∃ K ≥ J, ∀ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2^K) → IsSidon (S : Set ℕ) →
      ∃ j ∈ Finset.Icc J K, a*(S.filter (· ≤ 2^j)).card^2*j ≤ 512*2^j) →
    ∀ q J N : ℕ, 0 < q → ∃ K ≥ J, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2^K) → IsSidon (S : Set ℕ) →
    (∀ r : ℕ, J ≤ 4*r → 4*r ≤ K →
      512*2^(4*r) < (2*a)*(S.filter (· ≤ 2^(4*r))).card^2*(4*r)) →
    ∃ n : ℕ, N ≤ n ∧ J ≤ 5*n ∧ 6*n ≤ K ∧
      let h := 2^(4*n)
      let W := S.filter (fun a => 2^(5*n) < a ∧ a ≤ 2^(6*n))
      q * ((Finset.range n).filter (fun r => h < q*n*(((W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
    2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))).filter (fun p => h/q ≤ p.2 - p.1)).card)).card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2.H2 := by
  intro budget sparse a ha base t J N ht
  let q := 3*t
  obtain ⟨K,hK,find⟩ := sparse a ha base q J N (by unfold q; omega)
  refine ⟨K,hK,?_⟩
  intro S hS hs grid
  obtain ⟨n,hn,hj,hk,low⟩ := find S hS hs grid
  refine ⟨n,hn,hj,hk,?_⟩
  let h := 2^(4*n)
  let W := S.filter (fun a => 2^(5*n) < a ∧ a ≤ 2^(6*n))
  let pairs := fun (W : Finset ℕ) (n r h : ℕ) =>
    (W ×ˢ W).filter (fun p => p.1 < p.2 ∧ p.2 < p.1+h ∧
      2^(5*n+r) ≤ p.1 ∧ p.1 < 2^(5*n+r+1))
  let shell := fun (W : Finset ℕ) (n r h q : ℕ) =>
    ((pairs W n r h).filter (fun p => h/q ≤ p.2 - p.1)).card
  let rich := fun r => h < q*n*shell W n r h q
  let R := (Finset.range n).filter rich
  change q * R.card ≤ n at low
  have hw : IsSidon (W : Set ℕ) := by
    have sub : ∀ x ∈ (W : Set ℕ), x ∈ (S : Set ℕ) := fun _ hx => (Finset.mem_filter.mp hx).1
    intro a ha b hb c hc d hd
    exact hs a (sub a ha) b (sub b hb) c (sub c hc) d (sub d hd)
  let small := fun r => (pairs W n r (h/q)).card
  have cost (r : ℕ) :
      q * min h (n*(pairs W n r h).card) ≤
        q*n*small r + h + (if rich r then q*h else 0) := by
    by_cases hr : rich r
    · rw [if_pos hr]
      exact (Nat.mul_le_mul_left q (min_le_left _ _)).trans (Nat.le_add_left _ _)
    rw [if_neg hr, add_zero]
    have split : (pairs W n r h).card ≤ small r + shell W n r h q := by
      unfold shell small
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro p hp
      apply Finset.mem_union.mpr
      by_cases e : h/q ≤ p.2 - p.1
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp,e⟩)
      obtain ⟨hm,hl,_,hb⟩ := Finset.mem_filter.mp hp
      exact Or.inl (Finset.mem_filter.mpr ⟨hm,hl,by omega,hb⟩)
    refine (Nat.mul_le_mul_left q (min_le_right _ _)).trans ?_
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_left (q*n) split).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_of_not_gt hr) _
  let M := ∑ r ∈ Finset.range n, min h (n*(pairs W n r h).card)
  have total : q*M ≤ n*h + n*h + n*h := by
    unfold M
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun r _ => cost r)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_range,
      smul_eq_mul, smul_eq_mul]
    refine Nat.add_le_add (Nat.add_le_add_right ?_ _) ?_
    · calc
        _ ≤ q*n*(h/q) := Nat.mul_le_mul_left _ (budget W n _ hw)
        _ = n*(q*(h/q)) := by ring
        _ ≤ n*h := Nat.mul_le_mul_left _ (Nat.mul_div_le h q)
    · change R.card * (q*h) ≤ n*h
      rw [← Nat.mul_assoc, Nat.mul_comm R.card]
      exact Nat.mul_le_mul_right h low
  change t*M ≤ n*h
  unfold q at total
  rw [Nat.mul_assoc] at total
  omega

end OMA.R_Erdos1191_erdos_1191_parts_i_R3_H2_R2_H2_R1
