import OMAReductions.R_Erdos642_erdos_642_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2_H2_R2.H1 := by
  classical
  intro n G
  let E := G.edgeSet.toFinset
  let cross (b : Fin n → Bool) (e : Sym2 (Fin n)) : Prop :=
    e.lift ⟨fun x y => x ∈ (Finset.univ : Finset (Fin n)) ∧
      y ∈ (Finset.univ : Finset (Fin n)) ∧ b x ≠ b y, by grind⟩
  let score (e : Sym2 (Fin n)) (b : Fin n → Bool) : ℕ := if cross b e then 1 else 0
  have avg : (∑ _b : Fin n → Bool, ∑ _e ∈ E, (1 : ℕ)) ≤
      ∑ b : Fin n → Bool, 2 * ∑ e ∈ E, score e b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := E)]
    apply Finset.sum_le_sum
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : G.Adj x y := by simpa [E] using he
      have hxy := adj.ne
      let flip (b : Fin n → Bool) (z : Fin n) := if z = x then !(b z) else b z
      have inv : Function.Involutive flip := by
        intro b
        funext z
        by_cases h : z = x <;> simp [flip, h]
      have perm := Equiv.sum_comp (Equiv.ofBijective flip inv.bijective) (score s(x, y))
      change (∑ b, score s(x, y) (flip b)) = _ at perm
      simp_rw [two_mul, Finset.sum_add_distrib]
      nth_rw 1 [← perm]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      simp [score, cross, flip, Ne.symm hxy]
      <;> by_cases h : b x = b y <;> simp [h]
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  refine ⟨b, ?_⟩
  change G.edgeSet.ncard ≤ 2 * {e | e ∈ G.edgeSet ∧ cross b e}.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  have eq : {e | e ∈ G.edgeSet ∧ cross b e}.toFinset = E.filter (cross b) := by
    ext e
    simp [E]
  rw [eq]
  simpa [score, E] using hb
