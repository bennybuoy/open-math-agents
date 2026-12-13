import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1_H2_R1

/-! Count ordered pairs in common blocks, then remove the diagonal. -/
open Set

private def block (N x : ℕ) := (x-1)/N

private def energy (N : ℕ) (S : Set ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ S ∧ block N p.1 = block N p.2}

private lemma ef {N : ℕ} {S : Set ℕ} (h : S.Finite) : (energy N S).Finite :=
  (h.prod h).subset fun _ hp => ⟨hp.1,hp.2.1⟩

private lemma csBlocks {N q : ℕ} (hn : 0 < N) {S : Set ℕ} (h : S.Finite)
    (hu : ∀ x ∈ S, 0 < x ∧ x ≤ q*N) :
    S.ncard ^ 2 ≤ q * (energy N S).ncard := by
  classical
  let t := Finset.range q
  let F := fun i => h.toFinset.filter fun x => block N x = i
  have hm : MapsTo (block N) (↑h.toFinset) (↑t) := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := hu x (h.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr (by omega))
  have hc : S.ncard = ∑ i ∈ t, (F i).card := by
    rw [ncard_eq_toFinset_card S h]
    exact Finset.card_eq_sum_card_fiberwise hm
  let G := fun i => F i ×ˢ F i
  have hd : (↑t : Set ℕ).PairwiseDisjoint G := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hij ((Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2)
  have hb : (t.biUnion G).card ≤ (energy N S).ncard := by
    rw [ncard_eq_toFinset_card _ (ef h)]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hi
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hb
    exact (ef h).mem_toFinset.mpr ⟨h.mem_toFinset.mp ha,h.mem_toFinset.mp hb,he.trans hf.symm⟩
  rw [Finset.card_biUnion hd] at hb
  rw [hc]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  simpa [t,G,pow_two] using Nat.mul_le_mul_left q hb

private lemma orientBlocks {N : ℕ} (hn : 0 < N) {B : Set ℕ} (h : B.Finite)
    (hp : ∀ x ∈ B, 0 < x) :
    (energy N B).ncard ≤ B.ncard + 2 *
      {p : ℕ × ℕ | p.1 ∈ B ∧ p.2 ∈ B ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ N}.ncard := by
  let P := {p : ℕ × ℕ | p.1 ∈ B ∧ p.2 ∈ B ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ N}
  let D := fun x : ℕ => (x,x)
  have hf : P.Finite := (h.prod h).subset fun _ hx => ⟨hx.1,hx.2.1⟩
  have close : ∀ x ∈ B, ∀ y ∈ B, block N x = block N y → x-y ≤ N := by
    intro x hx y hy he
    have a := Nat.lt_mul_div_succ (x-1) hn
    unfold block at he
    rw [he,mul_add,mul_one,mul_comm N] at a
    have b := Nat.div_mul_le_self (y-1) N
    have := hp y hy
    omega
  have sub : energy N B ⊆ D '' B ∪ (P ∪ Prod.swap '' P) := by
    rintro ⟨x,y⟩ ⟨hx,hy,he⟩
    change x ∈ B at hx
    change y ∈ B at hy
    rcases lt_trichotomy x y with ht | rfl | ht
    · exact Or.inr (Or.inr ⟨(y,x),⟨hy,hx,ht,close y hy x hx he.symm⟩,rfl⟩)
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr (Or.inl ⟨hx,hy,ht,close x hx y hy he⟩)
  refine (ncard_le_ncard sub ((h.image D).union (hf.union (hf.image _)))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add (ncard_image_le h) ?_))
  rw [two_mul]
  exact (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le hf) _)

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1_H2_R1.H1 := by
  intro d C s hd hs
  let A := 24*d*s
  refine ⟨6*A, max s ((2*A)^2*C), by unfold A; positivity, ?_⟩
  intro m hm B hB hu ha
  let N := 2^(2*m)
  have hn : 0 < N := by unfold N; positivity
  have hf := (finite_Ioc _ _).subset hB
  let T := fun k : ℕ => B ∩ Iic (2^(2*m+k*s))
  have acc : ∀ k : ℕ, k*s ≤ m →
      k*N ≤ 12*d*m * (energy N (T k)).ncard := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul] at hk
      let j := 2*m+k*s
      let S := B ∩ Ioc (2^j) (2^(j+s))
      let q := 2^(k*s+s)
      have eq : 2^(j+s) = q*N := by
        unfold q N j
        rw [← pow_add]
        congr 1
        omega
      have hj : j+s ≤ 3*m := by unfold j; omega
      have fs : S.Finite := hf.subset inter_subset_left
      have ft (i : ℕ) : (T i).Finite := hf.subset inter_subset_left
      have cs := csBlocks (q := q) hn fs (by
        intro x hx
        rw [← eq]
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) hx.2.1,hx.2.2⟩)
      have lower : N ≤ 12*d*m * (energy N S).ncard := by
        apply Nat.le_of_mul_le_mul_left (c := q) _ (by unfold q; positivity)
        calc
          q*N = 2^(j+s) := eq.symm
          _ ≤ 4*d*S.ncard^2*(j+s) := (ha j (by unfold j; omega) hj).le
          _ ≤ 4*d*(q*(energy N S).ncard)*(3*m) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ cs) hj
          _ = _ := by ring
      have dis : Disjoint (energy N (T k)) (energy N S) :=
        Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.1.2) hy.1.2.1
      have sub : energy N (T k) ∪ energy N S ⊆ energy N (T (k+1)) := by
        have e : 2*m+(k+1)*s = j+s := by unfold j; ring
        have a : T k ⊆ T (k+1) := by
          unfold T
          rw [e]
          exact inter_subset_inter_right _ (Iic_subset_Iic.mpr
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right j s)))
        have b : S ⊆ T (k+1) := by
          unfold T
          rw [e]
          exact fun _ hx => ⟨hx.1,hx.2.2⟩
        rintro p (h|h)
        · exact ⟨a h.1,a h.2.1,h.2.2⟩
        · exact ⟨b h.1,b h.2.1,h.2.2⟩
      have hc := ncard_le_ncard sub (ef (ft _))
      rw [ncard_union_eq dis (ef (ft k)) (ef fs)] at hc
      rw [Nat.succ_mul]
      refine (Nat.add_le_add (ih (by omega)) lower).trans ?_
      rw [← mul_add]
      exact Nat.mul_le_mul_left _ hc
  let k := m/s
  have hms : s ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := hs.trans_le hms
  have hk : m ≤ 2*s*k := by
    have h1 : 1 ≤ k := (Nat.le_div_iff_mul_le hs).mpr (by simpa)
    have h2 := Nat.mul_le_mul_left s h1
    have h3 : m < s*(k+1) := Nat.lt_mul_div_succ m hs
    rw [mul_add,mul_one] at h3
    rw [mul_assoc]
    omega
  have sub : energy N (T k) ⊆ energy N B := fun _ h => ⟨h.1.1,h.2.1.1,h.2.2⟩
  have big : N ≤ A*(energy N B).ncard := by
    apply Nat.le_of_mul_le_mul_left (c := m) _ hm0
    calc
      m*N ≤ 2*s*k*N := Nat.mul_le_mul_right _ hk
      _ = 2*s*(k*N) := by ring
      _ ≤ 2*s*(12*d*m*(energy N B).ncard) := Nat.mul_le_mul_left _
        ((acc k (Nat.div_mul_le_self m s)).trans
          (Nat.mul_le_mul_left _ (ncard_le_ncard sub (ef hf))))
      _ = _ := by unfold A; ring
  have small : 2*A*B.ncard ≤ N := by
    have hC : (2*A)^2*C ≤ 2^m :=
      ((le_max_right _ _).trans hm).trans Nat.lt_two_pow_self.le
    have sq : (2*A*B.ncard)^2 ≤ N^2 := by
      rw [mul_pow]
      calc
        _ ≤ (2*A)^2*(C*2^(3*m)) := Nat.mul_le_mul_left _
          ((Nat.le_mul_of_pos_right _ (by omega : 0 < 3*m)).trans hu)
        _ ≤ 2^m*2^(3*m) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hC
        _ = N^2 := by
          unfold N
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
    nlinarith
  have ho := orientBlocks hn hf (fun x hx => hn.trans (hB hx).1)
  have h := big.trans (Nat.mul_le_mul_left A ho)
  rw [mul_add, ← mul_assoc, mul_comm A 2] at h
  rw [mul_assoc 2 A] at small
  rw [show 6*A = 3*(2*A) by ring, mul_assoc 3 (2*A)]
  unfold N at h
  omega
