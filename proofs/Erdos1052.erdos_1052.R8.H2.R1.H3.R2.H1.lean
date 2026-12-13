import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H3_R2

open Finset

private lemma product_bound (s : Finset ℕ) (m : ℕ) (h : ∀ x ∈ s, m ≤ x) :
    m * (∏ x ∈ s, (1 + x)) ≤ m * (∏ x ∈ s, x) + s.card * (∏ x ∈ s, (1 + x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hi := ih (fun y hy => h y (mem_insert_of_mem hy))
    have hm := h x (mem_insert_self _ _)
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx]
    nlinarith only [Nat.mul_le_mul_left x hi,
      Nat.mul_le_mul_right (∏ y ∈ s, (1 + y)) (show m ≤ x + 1 + s.card by omega)]

private theorem finite_products (k a b : ℕ) (ha : 0 < a) :
    {s : Finset ℕ | s.card ≤ k ∧ (∀ x ∈ s, 0 < x) ∧
      a * (∏ x ∈ s, (1 + x)) = b * ∏ x ∈ s, x}.Finite := by
  induction k generalizing a b with
  | zero =>
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    intro s hs
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero hs.1)
  | succ k ih =>
    refine ((Set.finite_singleton (∅ : Finset ℕ)).union
      ((Set.finite_Iic ((k+1)*b)).biUnion (fun m _ =>
        (ih (a * (1+m)) (b*m) (by positivity)).image (insert m)))).subset ?_
    rintro s ⟨hc, hp, he⟩
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact Or.inl rfl
    right
    let m := s.min' hn
    have hm : m ∈ s := min'_mem s hn
    have hab : a < b := by
      have hl : (∏ x ∈ s, x) < ∏ x ∈ s, (1 + x) :=
        prod_lt_prod_of_nonempty hp (fun x _ => by omega) hn
      by_contra! h
      exact (Nat.mul_lt_mul_of_pos_left hl ha).not_ge
        (he.le.trans (Nat.mul_le_mul_right _ h))
    have mb : m ≤ (k+1)*b := by
      have hi := product_bound s m (fun x hx => min'_le s x hx)
      have hpos : 0 < ∏ x ∈ s, (1 + x) := prod_pos fun x _ => by omega
      have ht : m*b ≤ m*a + s.card*b := by
        apply le_of_mul_le_mul_right _ hpos
        nlinarith only [Nat.mul_le_mul_left b hi, congrArg (m * ·) he]
      exact le_trans (show m ≤ s.card*b by
        nlinarith only [ht, Nat.mul_le_mul_left m hab]) (Nat.mul_le_mul_right b hc)
    refine Set.mem_iUnion₂.mpr ⟨m, mb, s.erase m, ⟨?_, ?_, ?_⟩, insert_erase hm⟩
    · rw [card_erase_of_mem hm]
      omega
    · exact fun x hx => hp x (mem_of_mem_erase hx)
    · rw [← mul_prod_erase s (fun x => 1 + x) hm, ← mul_prod_erase s (fun x => x) hm] at he
      rw [mul_assoc, mul_assoc b]
      exact he

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H3_R2.H1 := by
  intro k
  simpa only [one_mul] using finite_products k 1 2 (by decide)
