import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2

/-! A finite sampling argument for two rounds of petal hits. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Petals

variable {X I : Type}

def ind (D S : Finset X) : ℝ := if D ⊆ S then 1 else 0

theorem sample (Q : Finset X) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ E : (Finset X → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, ∃ S ⊆ Q, f S ≤ E f) ∧
      ∀ D ⊆ Q, E (ind D) = p ^ D.card := by
  induction Q using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj ∅, fun f => ⟨∅, Subset.rfl, le_rfl⟩, ?_⟩
    intro D h
    obtain rfl := Finset.subset_empty.mp h
    change ind ∅ (∅ : Finset X) = _
    simp [ind]
  | @insert a Q ha ih =>
    obtain ⟨E, low, mom⟩ := ih
    let F : (Finset X → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => E (fun S => f (insert a S))
        map_add' := fun f g => E.map_add (fun S => f (insert a S)) (fun S => g (insert a S))
        map_smul' := fun r f => E.map_smul r (fun S => f (insert a S)) }
    refine ⟨p • F + (1-p) • E, ?_, ?_⟩
    · intro f
      obtain ⟨S, hs, h⟩ := low (fun S => f (insert a S))
      obtain ⟨T, ht, k⟩ := low f
      change f (insert a S) ≤ F f at h
      change ∃ U ⊆ insert a Q, f U ≤ p * F f + (1-p) * E f
      rcases le_total (F f) (E f) with l|l
      · exact ⟨_, insert_subset_insert a hs, by nlinarith⟩
      · exact ⟨_, ht.trans (subset_insert _ _), by nlinarith⟩
    intro D hd
    change p * E (fun S => ind D (insert a S)) + (1-p) * E (ind D) = _
    have erase_subset_iff {S : Finset X} : D.erase a ⊆ S ↔ D ⊆ insert a S := by
      simp only [Finset.subset_iff, mem_erase, mem_insert]
      grind
    have eq : (fun S => ind D (insert a S)) = ind (D.erase a) := by
      ext S
      simp [ind, erase_subset_iff]
    rw [eq]
    by_cases h : a ∈ D
    · have zero : E (ind D) = 0 := by
        obtain ⟨S, hs, k⟩ := low (ind D)
        obtain ⟨T, ht, l⟩ := low (-ind D)
        have hn : ¬ D ⊆ S := fun u => ha (hs (u h))
        have hn' : ¬ D ⊆ T := fun u => ha (ht (u h))
        rw [map_neg, Pi.neg_apply] at l
        simp [ind, hn, hn'] at k l
        linarith
      rw [zero, mom _ (erase_subset_iff.mpr hd), mul_zero, add_zero,
        ← pow_succ', card_erase_add_one h]
    · rw [erase_eq_of_notMem h, mom D (by
        intro b hb
        exact (mem_insert.mp (hd hb)).resolve_left (by rintro rfl; contradiction))]
      ring

variable {Q : Finset X} {p : ℝ} (E : (Finset X → ℝ) →ₗ[ℝ] ℝ)
  (low : ∀ f, ∃ S ⊆ Q, f S ≤ E f)
  (mom : ∀ D ⊆ Q, E (ind D) = p ^ D.card)

include low in
theorem mono (f g : Finset X → ℝ) (h : ∀ S ⊆ Q, f S ≤ g S) : E f ≤ E g := by
  obtain ⟨S, hs, k⟩ := low (g - f)
  rw [map_sub, Pi.sub_apply] at k
  linarith [h S hs]

theorem esum (U : Finset I) (f : I → Finset X → ℝ) :
    E (fun S => ∑ i ∈ U, f i S) = ∑ i ∈ U, E (f i) := by
  rw [← map_sum]
  congr 1
  ext
  simp

theorem scale (a : ℝ) (f : Finset X → ℝ) :
    E (fun S => a * f S) = a * E f := E.map_smul a f

include mom in
theorem constE (a : ℝ) : E (fun _ => a) = a := by
  have h := mom ∅ (empty_subset _)
  have k := scale E a (ind ∅)
  rw [h] at k
  simpa [ind] using k

def flag (P : Prop) : ℝ := if P then 1 else 0

theorem count (U : Finset I) (P : I → Prop) [DecidablePred P] :
    (↑(U.filter P).card : ℝ) = ∑ i ∈ U, flag (P i) := by
  rw [← show (∑ _i ∈ U.filter P, (1 : ℝ)) = ↑(U.filter P).card by simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [flag,h]

include low mom in
theorem rare (U : Finset I) (D : I → Finset X)
    (sub : ∀ i ∈ U, D i ⊆ Q) (two : ∀ i ∈ U, (D i).card = 2)
    (dj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (D i) (D j))
    (L : ℝ) (hl : 0 < L) (big : 4*L+2 ≤ U.card * p^2)
    (bad : Finset X → Prop)
    (hb : ∀ S, bad S → (U.filter (fun i => D i ⊆ S)).card ≤ 1) :
    L * E (fun S => flag (bad S)) ≤ 1 := by
  let N := fun S => ∑ i ∈ U, ind (D i) S
  let μ := (U.card : ℝ) * p^2
  have hm : 4*L+2 ≤ μ := big
  have pos : 0 < μ := by linarith
  have mean : E N = μ := by
    unfold N
    rw [esum E U (fun i => ind (D i))]
    exact (sum_congr rfl (fun i hi => (mom _ (sub i hi)).trans
      (congrArg (p ^ ·) (two i hi)))).trans (by simp [μ])
  have sq : E (fun S => N S * N S) ≤ μ + μ * μ := by
    have ex : (fun S => N S * N S) =
        fun S => ∑ i ∈ U, ∑ j ∈ U, ind (D i ∪ D j) S := by
      ext S
      simp only [N, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      simp [ind, union_subset_iff, mul_ite, ite_and]
    rw [ex, esum E U (fun i S => ∑ j ∈ U, ind (D i ∪ D j) S)]
    calc
      _ ≤ ∑ i ∈ U, ∑ j ∈ U, ((if i = j then p^2 else 0) + p^4) := by
        apply sum_le_sum
        intro i hi
        rw [esum E U (fun j => ind (D i ∪ D j))]
        apply sum_le_sum
        intro j hj
        rw [mom _ (union_subset (sub i hi) (sub j hj))]
        split
        · subst j
          simp [two i hi, show 0 ≤ p^4 by positivity]
        · next h =>
            rw [card_union_of_disjoint (dj i hi j hj h), two i hi, two j hj, zero_add]
      _ = _ := by
        simp [sum_add_distrib, μ]
        ring
  let F := fun S => flag (bad S)
  have h := mono E low ((μ*L) • F)
    ((fun S => N S * N S) - (2*μ) • N + (fun _ => μ*μ)) (by
      intro S _
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, F, flag]
      split
      · next h =>
          have k : N S ≤ 1 := by
            have t : (↑(U.filter (fun i => D i ⊆ S)).card : ℝ) ≤ 1 := by exact_mod_cast hb S h
            rw [count] at t
            refine le_trans (le_of_eq (sum_congr rfl ?_)) t
            intro i _
            by_cases u : D i ⊆ S <;> simp [ind,flag,u]
          nlinarith [mul_nonneg pos.le (show 0 ≤ μ - L - 2 by linarith)]
      · nlinarith [sq_nonneg (N S - μ)])
  rw [map_add, map_sub, map_smul, map_smul, constE E mom, mean,
      smul_eq_mul, smul_eq_mul] at h
  change L * E F ≤ 1
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem survive (U : Finset I) (D : I → Finset X)
    (sub : ∀ i ∈ U, D i ⊆ Q)
    (dj : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (D i) (D j))
    (T : Finset X) (h : (Q \ T).card + 1 < U.card) :
    1 < (U.filter (fun i => D i ⊆ T)).card := by
  let V := U.filter (fun i => ¬ D i ⊆ T)
  have ex : ∀ i ∈ V, ∃ y, y ∈ D i ∧ y ∉ T := by
    intro i hi
    simpa [Finset.subset_iff] using (mem_filter.mp hi).2
  by_cases e : Nonempty X
  · let _ : Inhabited X := ⟨e.some⟩
    choose! f hf hg using ex
    have le : V.card ≤ (Q \ T).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        exact mem_sdiff.mpr ⟨sub i (mem_filter.mp hi).1 (hf i hi), hg i hi⟩
      · intro i hi j hj eq
        by_contra ne
        exact disjoint_left.mp (dj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)
          (hf i hi) (eq.symm ▸ hf j hj)
    have sum : (U.filter (fun i => D i ⊆ T)).card + V.card = U.card :=
      card_filter_add_card_filter_not _
    omega
  · have eq : U.filter (fun i => D i ⊆ T) = U :=
      filter_true_of_mem fun _ _ y _ => (e ⟨y⟩).elim
    rw [eq]
    omega

include low mom in
theorem pick (hp : 0 < p) (L : ℝ) (hl : 0 < L)
    (bad : X → Finset X → Prop)
    (h : ∀ x ∈ Q, L * E (fun S => flag (bad x S)) ≤ 1) :
    ∃ S ⊆ Q, (S.card : ℝ) ≤ 2 * Q.card * p ∧
      L * (Q.filter (fun x => bad x S)).card ≤ 2 * (Q.card : ℝ) := by
  let F := fun S => ∑ x ∈ Q, ind {x} S
  let G := fun S => ∑ x ∈ Q, flag (bad x S)
  have ef : E F = Q.card * p := by
    unfold F
    rw [esum E Q (fun x => ind {x})]
    calc
      _ = ∑ _x ∈ Q, p := sum_congr rfl fun x hx => by
        rw [mom _ (singleton_subset_iff.mpr hx)]
        simp
      _ = _ := by simp
  have eg : L * E G ≤ Q.card := by
    unfold G
    rw [esum E Q (fun x S => flag (bad x S)), mul_sum]
    exact (sum_le_sum h).trans (by simp)
  obtain ⟨S, hs, k⟩ := low (F + (p * L) • G)
  rw [map_add, map_smul, ef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at k
  have fs : F S = S.card := by
    simp [F, ind, inter_eq_right.mpr hs]
  have gs : G S = (Q.filter (fun x => bad x S)).card := (count _ _).symm
  rw [fs, gs] at k
  refine ⟨S, hs, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left eg hp.le,
      show 0 ≤ p * L * ((Q.filter (fun x => bad x S)).card : ℝ) by positivity]
  · apply le_of_mul_le_mul_left _ hp
    linarith [mul_le_mul_of_nonneg_left eg hp.le, Nat.cast_nonneg (α := ℝ) S.card]

end Petals
end

open Petals

theorem OMA.solution : OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2.H2 := by
  classical
  intro c hc
  let L := 8 / c
  let K := (4*L+2) / c
  have hl : 0 < L := by unfold L; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)]
    with m mk ml X I Q hQ A B hd petals dj
  have mp : 0 < (m : ℝ) := hk.trans_le mk
  let p := Real.sqrt (K / m)
  have hp : 0 < p := by unfold p; positivity
  have ps : p^2 = K / m := Real.sq_sqrt (by positivity)
  have hp' : p ≤ 1 := by
    nlinarith [(div_le_one mp).mpr mk]
  have cm : 8 ≤ c * m := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ml
  obtain ⟨E, low, mom⟩ := sample Q p hp.le hp'
  let hit := fun (S : Finset X) (x : X) =>
    ∃ i ∈ A x, ∃ j ∈ A x, i ≠ j ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x i ∧ z ∈ B x i) ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x j ∧ z ∈ B x j)
  have localBound (x : X) (hx : x ∈ Q) :
      L * E (fun S => flag (¬ hit S x)) ≤ 1 ∧
      ∀ T : Finset X, ((Q \ T).card : ℝ) + 1 < c*m → hit T x := by
    have dx := hd x hx
    have fin : (A x).Finite := by
      by_contra h
      rw [Set.Infinite.ncard h, Nat.cast_zero] at dx
      linarith
    let U := fin.toFinset
    have mem (i : I) : i ∈ U ↔ i ∈ A x := fin.mem_toFinset
    have du : c * m ≤ (U.card : ℝ) := by
      simpa [U, Set.ncard_eq_toFinset_card _ fin] using dx
    let _ : Inhabited X := ⟨x⟩
    have pairs : ∀ i ∈ U, ∃ y z, y ∈ B x i ∧ z ∈ B x i ∧ y ≠ z := by
      intro i hi
      obtain ⟨y, hy, z, hz, ne⟩ := (petals x hx i ((mem i).mp hi)).2
      exact ⟨y,z,hy,hz,ne⟩
    choose! y z hy hz hn using pairs
    let D := fun i => ({y i, z i} : Finset X)
    have inc (i : I) (hi : i ∈ U) : (D i : Set X) ⊆ B x i := by
      intro a ha
      simp [D] at ha
      rcases ha with rfl|rfl
      · exact hy i hi
      · exact hz i hi
    have sub (i : I) (hi : i ∈ U) : D i ⊆ Q :=
      fun _ ha => (petals x hx i ((mem i).mp hi)).1 (inc i hi ha)
    have dis (i : I) (hi : i ∈ U) (j : I) (hj : j ∈ U) (ne : i ≠ j) :
        Disjoint (D i) (D j) :=
      Finset.disjoint_left.mpr fun _ ha hb =>
        Set.disjoint_left.mp (dj x hx i ((mem i).mp hi) j ((mem j).mp hj) ne)
          (inc i hi ha) (inc j hj hb)
    have good (S : Finset X) (h : 1 < (U.filter (fun i => D i ⊆ S)).card) :
        hit S x := by
      obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp h
      simp only [mem_filter, D, insert_subset_iff, singleton_subset_iff] at hi hj
      exact ⟨i, (mem i).mp hi.1, j, (mem j).mp hj.1, ne,
        ⟨_, hi.2.1, _, hi.2.2, hn i hi.1, hy i hi.1, hz i hi.1⟩,
        ⟨_, hj.2.1, _, hj.2.2, hn j hj.1, hy j hj.1, hz j hj.1⟩⟩
    constructor
    · refine rare E low mom U D sub (fun i hi => by simp [D, hn i hi]) dis L hl ?_
        (fun S => ¬ hit S x) (fun S h => le_of_not_gt (fun t => h (good S t)))
      apply le_trans _ (mul_le_mul_of_nonneg_right du (sq_nonneg p))
      rw [ps]
      unfold K
      field_simp
      exact le_rfl
    · intro T ht
      apply good T
      apply survive U D sub dis
      exact_mod_cast ht.trans_le du
  obtain ⟨S, hs, size, miss⟩ := pick E low mom hp L hl (fun x S => ¬ hit S x)
    (fun x hx => (localBound x hx).1)
  rw [hQ] at size miss
  let T := Q.filter (hit S)
  refine ⟨S, hs, T, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2, ?_⟩
  · calc
      _ ≤ (2 * (m : ℝ) * p)^2 := pow_le_pow_left₀ (by positivity) size _
      _ = 4*K*m := by
        rw [mul_pow, ps]
        field_simp
        <;> ring
  · have eq (d : DecidablePred (fun x => ¬ hit S x)) : Q \ T = @Finset.filter X (fun x => ¬ hit S x) d Q := by
      ext x
      simp [T]
      tauto
    intro x hx
    apply (localBound x hx).2
    rw [← eq] at miss
    unfold L at miss
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at miss
    linarith only [miss, cm]
