import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R1

private lemma progression {x : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, 2*x (i+1) = 1+x i) (hp : 1 ≤ x n) :
    ∀ i ≤ n, x (n-i) = 1 + 2^i * (x n-1) := by
  intro i
  induction i with
  | zero => simp; omega
  | succ i ih =>
    intro hi
    have step := h (n-(i+1)) (by omega)
    rw [show n-(i+1)+1 = n-i by omega, ih (by omega)] at step
    rw [pow_succ, Nat.mul_right_comm]
    omega

/-- Count the steps on one surviving orbit segment that remove more than one factor of two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ (P : Finset ℕ) (L : ℕ), (∀ r ∈ P, r.Prime) ∧
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let T := S.filter (fun q => ∀ r ∈ P, ¬r ∣ d q)
      ∀ q n : ℕ, (∀ i ≤ n, d^[i] q ∈ T) →
        ((Finset.range n).filter (fun i => 2 * d^[i+1] q ≠ 1 + d^[i] q)).card ≤ L

/-- Bound the length of a second-kind Cunningham chain in the sieved support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ (P : Finset ℕ) (L : ℕ), (∀ r ∈ P, r.Prime) ∧
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let T := S.filter (fun q => ∀ r ∈ P, ¬r ∣ d q)
      ∀ t n : ℕ, 0 < t → (∀ i ≤ n, 1 + 2^i*t ∈ T) → n ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1.H2 := by
  classical
  intro hcount hrun c hc hp he
  obtain ⟨P,A,hP,count⟩ := hcount c hc hp he
  obtain ⟨Q,B,hQ,run⟩ := hrun c hc hp he
  let w := B+1
  let N := (A+1)*w
  refine ⟨P ∪ Q,N,fun r hr => (Finset.mem_union.mp hr).elim (hP r) (hQ r),?_⟩
  intro a S b u ha hs hsub hpr bal
  intro d T q hq
  by_contra! stuck
  let x := fun i : ℕ => d^[i] q
  have mem (i : ℕ) (hi : i ≤ N) := Finset.mem_filter.mp (stuck i hi)
  have sm (i : ℕ) (hi : i ≤ N) : x i ∈ S := (mem i hi).1
  let marks := (Finset.range N).filter (fun i => 2*x (i+1) ≠ 1+x i)
  have cap : marks.card ≤ A := count a S ha hs hsub hpr bal q N (fun i hi =>
    Finset.mem_filter.mpr ⟨sm i hi, fun r hr => (mem i hi).2 r (Finset.mem_union_left _ hr)⟩)
  have hit (k : ℕ) (hk : k < A+1) : ∃ i ∈ marks, k*w ≤ i ∧ i < (k+1)*w := by
    have lim : k*w+w ≤ N := by
      simpa [N, Nat.succ_mul] using Nat.mul_le_mul_right w (show k+1 ≤ A+1 by omega)
    by_contra! miss
    have path : ∀ i < w, 2*x (k*w+(i+1)) = 1+x (k*w+i) := by
      intro i hi
      by_contra bad
      have hm : k*w+i ∈ marks := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.add_assoc] using bad⟩
      have := miss _ hm (by omega)
      rw [Nat.succ_mul] at this
      omega
    let t := x (k*w+w)-1
    have large := (Finset.mem_Icc.mp (hsub (sm _ lim))).1
    have ht : 0 < t := by dsimp [t]; omega
    have eqs := progression (x := fun i => x (k*w+i)) path (by omega)
    have bound := run a S ha hs hsub hpr bal t w ht (by
      intro i hi
      change 1+2^i*(x (k*w+w)-1) ∈ _
      rw [←eqs i hi]
      have hiN : k*w+(w-i) ≤ N := by omega
      exact Finset.mem_filter.mpr ⟨sm _ hiN, fun r hr =>
        (mem _ hiN).2 r (Finset.mem_union_right _ hr)⟩)
    dsimp [w] at bound
    omega
  choose f hf using fun k : Fin (A+1) => hit k k.isLt
  have disj (i j : Fin (A+1)) (lt : i.val < j.val) : f i < f j :=
    ((hf i).2.2).trans_le ((Nat.mul_le_mul_right w lt).trans (hf j).2.1)
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((disj i j h).ne eq)
    · exact Fin.ext h
    · exact False.elim ((disj j i h).ne eq.symm)
  have size := Finset.card_le_card_of_injOn (s := Finset.univ) (t := marks) f
    (fun k _ => (hf k).1) inj.injOn
  simp at size
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R1
