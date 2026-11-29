import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2

/-! Recover the selected prime fiber by cancelling its partners in the balance. -/

private lemma cancelPartners (u v l r n k q w : ℕ) (hq : 0 < q)
    (h : u * (l * ((k*q) * w)) = v * (r * (n*q))) :
    (u*l) * (k*w) = (v*r)*n := by
  apply Nat.eq_of_mul_eq_mul_right hq
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  classical
  intro c hc _ t S a b u ha hs hsub hp he d
  let P := (S.filter (fun p =>
    (p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
    let q := ordCompl[2] (1 + p)
    q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)).filter
      (fun p => orderOf (2 : ZMod p) = d)
  let f := fun p : ℕ => (1+p)/2
  let Q := P.image f
  let T := S \ (P ∪ Q)
  have pair (p) (h : p ∈ P) :
      p ∈ S ∧ orderOf (2 : ZMod p) = d ∧
      p ∣ 2 ^ (2*t+1) + 1 + 2 ^ (t+1) ∧
      1+p = 2*f p ∧ f p = ordCompl[2] (1+p) ∧ f p ∈ S ∧
      3 < f p ∧ f p % 8 = 7 ∧ f p % 3 = 1 ∧ ordCompl[2] (1+f p) = 1 := by
    obtain ⟨h0, hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hm, ⟨hv, heq⟩, hq⟩ := Finset.mem_filter.mp h0
    have hf : f p = ordCompl[2] (1+p) := by dsimp [f]; omega
    rw [hf]
    exact ⟨hm, hd, hv, heq, rfl, hq⟩
  have inj : Set.InjOn f (P : Set ℕ) := by
    intro x hx y hy eq
    have := (pair x hx).2.2.2.1
    have := (pair y hy).2.2.2.1
    omega
  have sub : P ∪ Q ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (pair x hx).1
    · obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hx
      exact (pair p h).2.2.2.2.2.1
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hq
    have := (pair p h).2.2.2.2.2.2.2.1
    have := (pair (f p) hx).2.2.2.1
    have := (pair (f p) hx).2.2.2.2.2.2.2.1
    omega
  have dt : Disjoint T (P ∪ Q) := Finset.sdiff_disjoint
  have cover : T ∪ (P ∪ Q) = S := Finset.sdiff_union_of_subset sub
  have split (g : ℕ → ℕ) : (∏ x ∈ S, g x) =
      (∏ x ∈ T, g x) * ((∏ x ∈ P, g x) * ∏ x ∈ Q, g x) := by
    conv_lhs => rw [← cover, Finset.prod_union dt, Finset.prod_union dis]
  let A := u * ∏ r ∈ T, (1+r)
  let B := (2*b) * ∏ r ∈ T, r
  let N := ∏ p ∈ P, p
  have fac : (∏ p ∈ P, (1+p)) = (∏ q ∈ Q, 2) * ∏ q ∈ Q, q := by
    rw [← Finset.prod_mul_distrib, Finset.prod_image inj]
    exact Finset.prod_congr rfl fun p h => (pair p h).2.2.2.1
  have posQ : 0 < ∏ q ∈ Q, q := Finset.prod_pos fun q h =>
    (hp q (sub (Finset.mem_union_right _ h))).1.pos
  have bal : A * (∏ q ∈ Q, (2*(1+q))) = B * N := by
    rw [split (fun x => 1+x), split (fun x => x), fac] at he
    rw [Finset.prod_mul_distrib]
    exact cancelPartners _ _ _ _ _ _ _ _ posQ he
  have op (s : Finset ℕ) (g : ℕ → ℕ) :
      ordCompl[2] (∏ x ∈ s, g x) = ∏ x ∈ s, ordCompl[2] (g x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [hx, Nat.ordCompl_mul, ih]
  have oQ : ordCompl[2] (∏ q ∈ Q, (2*(1+q))) = 1 := by
    rw [op]
    apply Finset.prod_eq_one
    intro q h
    obtain ⟨p,hpP,rfl⟩ := Finset.mem_image.mp (show q ∈ P.image f from h)
    rw [Nat.ordCompl_mul, (pair p hpP).2.2.2.2.2.2.2.2.2]
    norm_num [Nat.Prime.factorization_self Nat.prime_two]
  have oN : ordCompl[2] N = N := by
    rw [show N = _ from rfl, op]
    apply Finset.prod_congr rfl
    intro p h
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2
    right
    have := (pair p h).2.2.2.1
    omega
  have bpos : 0 < b := by
    have : 0 < c := by obtain ⟨k,h⟩ := hc; omega
    dsimp [b]
    positivity
  have bp : 0 < B := by
    have ht : 0 < ∏ r ∈ T, r := Finset.prod_pos fun r h =>
      (hp r (Finset.mem_sdiff.mp h).1).1.pos
    dsimp [B]
    positivity
  have ob := congrArg (fun n => ordCompl[2] n) bal
  change ordCompl[2] (A * _) = ordCompl[2] (B * N) at ob
  rw [Nat.ordCompl_mul A _ 2, Nat.ordCompl_mul B N 2, oQ, oN, mul_one] at ob
  have ratio : ordCompl[2] A / ordCompl[2] B = N := by
    rw [ob, Nat.mul_div_cancel_left _ (Nat.ordCompl_pos 2 bp.ne')]
  have pf : N.primeFactors = P := Nat.primeFactors_prod fun p h => (hp p (pair p h).1).1
  refine ⟨T, ?_⟩
  dsimp only
  change P = (ordCompl[2] A / ordCompl[2] B).primeFactors ∧ _
  rw [ratio, pf]
  change P = P ∧ T ∪ P ∪ Q = S ∧ N = N ∧ Disjoint T (P ∪ Q) ∧ Disjoint P Q ∧ _
  have cov : T ∪ P ∪ Q = S := by rwa [Finset.union_assoc]
  refine ⟨rfl, cov, rfl, dt, dis, ha, ?_, ?_, ?_, ?_, bal⟩
  · exact cov.symm ▸ hs
  · exact cov.symm ▸ hsub
  · exact cov.symm ▸ hp
  · intro p h
    obtain ⟨_,hd,hv,heq,hf,_,hq⟩ := pair p h
    exact ⟨hd,hv,heq,hf,hq⟩
