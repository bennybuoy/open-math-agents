import OMAReductions.R_Erdos101_erdos_101_R14_H2_R2_H2_R1

/-! Counting clean cliques by greedy embedding in a regular partition. -/
open Finset SimpleGraph SzemerediRegularity
open scoped Classical
namespace CleanFour
variable {V I : Type} [DecidableEq V] {D : Finset I} {A : I → Finset V}

structure Linear (D : Finset I) (A : I → Finset V) : Prop where
  size : ∀ i ∈ D, #(A i) = 4
  uniq : ∀ i ∈ D, ∀ j ∈ D, ∀ x ∈ A i, ∀ y ∈ A i,
    x ≠ y → x ∈ A j → y ∈ A j → i = j

def Clean (D : Finset I) (A : I → Finset V) (Q : Finset V) : Prop :=
  (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
    ∃ i ∈ D, x ∈ A i ∧ y ∈ A i ∧ ∀ z ∈ Q, z ∈ A i → z = x ∨ z = y) ∧
  (∀ i ∈ D, ∀ j ∈ D, i ≠ j →
    2 ≤ (Q ∩ A i).card → 2 ≤ (Q ∩ A j).card →
    ∀ z ∈ A i, z ∈ A j → z ∈ Q)

noncomputable def cl (D : Finset I) (A : I → Finset V) (T : Finset V) :=
  T ∪ (T ×ˢ T).biUnion fun p =>
    (D.filter fun i => p.1 ≠ p.2 ∧ p.1 ∈ A i ∧ p.2 ∈ A i).biUnion A

lemma clSize (L : Linear D A) (T : Finset V) :
    #(cl D A T) ≤ #T + #T * #T * 4 := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [← card_product]
  apply card_biUnion_le_card_mul
  intro p _
  refine (card_biUnion_le_card_mul _ _ 4 (fun i hi => L.size i (mem_filter.mp hi).1 |>.le)).trans ?_
  suffices #(D.filter fun i => p.1 ≠ p.2 ∧ p.1 ∈ A i ∧ p.2 ∈ A i) ≤ 1 by omega
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨di, ne, a, b⟩ := mem_filter.mp hi
  obtain ⟨dj, _, c, d⟩ := mem_filter.mp hj
  exact L.uniq i di j dj _ a _ b ne c d

lemma incl {T : Finset V} : T ⊆ cl D A T := subset_union_left

lemma expand {T : Finset V} {i : I} (hi : i ∈ D) (h : 2 ≤ #(T ∩ A i)) :
    A i ⊆ cl D A T := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp h
  obtain ⟨u,v⟩ := mem_inter.mp ha
  obtain ⟨w,t⟩ := mem_inter.mp hb
  exact fun z hz => mem_union_right _ (mem_biUnion.mpr
    ⟨(a,b), mem_product.mpr ⟨u,w⟩, mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi,ne,v,t⟩, hz⟩⟩)

lemma extend (L : Linear D A) {T : Finset V} (C : Clean D A T) {x : V}
    (out : x ∉ cl D A (cl D A T))
    (adj : ∀ y ∈ T, ∃ i ∈ D, x ∈ A i ∧ y ∈ A i) :
    Clean D A (insert x T) := by
  have no : x ∉ cl D A T := fun h => out (incl h)
  have small : ∀ i ∈ D, x ∈ A i → ∀ a ∈ cl D A T, a ∈ A i →
      ∀ b ∈ cl D A T, b ∈ A i → a = b := by
    intro i hi hx a ha ai b hb bi
    by_contra ne
    exact out (expand hi (one_lt_card.mpr ⟨a,mem_inter.mpr ⟨ha,ai⟩,b,
      mem_inter.mpr ⟨hb,bi⟩,ne⟩) hx)
  have fresh : ∀ y ∈ T, ∃ i ∈ D, x ∈ A i ∧ y ∈ A i ∧
      ∀ z ∈ insert x T, z ∈ A i → z = x ∨ z = y := by
    intro y hy
    obtain ⟨i,hi,a,b⟩ := adj y hy
    refine ⟨i,hi,a,b,fun z hz zi => ?_⟩
    rcases mem_insert.mp hz with rfl|h
    · exact Or.inl rfl
    exact Or.inr (small i hi a z (incl h) zi y (incl hy) b)
  have split : ∀ i ∈ D, 2 ≤ #(insert x T ∩ A i) →
      2 ≤ #(T ∩ A i) ∨ (x ∈ A i ∧ ∃ a ∈ T, a ∈ A i) := by
    intro i _ h
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp h
    simp only [mem_inter, mem_insert] at ha hb
    rcases ha with ⟨rfl|u,v⟩ <;> rcases hb with ⟨rfl|w,t⟩
    · contradiction
    · exact Or.inr ⟨v,_,w,t⟩
    · exact Or.inr ⟨t,_,u,v⟩
    · exact Or.inl (one_lt_card.mpr ⟨_,mem_inter.mpr ⟨u,v⟩,_,mem_inter.mpr ⟨w,t⟩,ne⟩)
  constructor
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · contradiction
    · exact fresh b v
    · obtain ⟨i,h,p,q,r⟩ := fresh a u
      exact ⟨i,h,q,p,fun z hz zi => (r z hz zi).symm⟩
    obtain ⟨i,h,p,q,r⟩ := C.1 a u b v ne
    refine ⟨i,h,p,q,fun z hz zi => ?_⟩
    rcases mem_insert.mp hz with rfl|w
    · exact (no (expand h (one_lt_card.mpr ⟨_,mem_inter.mpr ⟨u,p⟩,_,
        mem_inter.mpr ⟨v,q⟩,ne⟩) zi)).elim
    exact r z w zi
  intro i hi j hj ne h k z zi zj
  rcases split i hi h with u|⟨xi,a,ha,ai⟩ <;> rcases split j hj k with v|⟨xj,b,hb,bj⟩
  · exact mem_insert_of_mem (C.2 i hi j hj ne u v z zi zj)
  · exact mem_insert_of_mem ((small j hj xj z (expand hi u zi) zj b (incl hb) bj).symm ▸ hb)
  · exact mem_insert_of_mem ((small i hi xi z (expand hj v zj) zi a (incl ha) ai).symm ▸ ha)
  · by_cases e : x = z
    · exact mem_insert.mpr (Or.inl e.symm)
    exact (ne (L.uniq i hi j hj x xi z zi e xj zj)).elim


variable {α : Type} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {d e : ℝ}

noncomputable def bad (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℝ)
    (s t : Finset α) := s.filter fun x => (#(t.filter (G.Adj x)) : ℝ) < d * #t

lemma few {s t u : Finset α} (hd : 0 < d) (he : e ≤ d)
    (reg : G.IsUniform e s t) (den : 2*d ≤ G.edgeDensity s t)
    (sub : u ⊆ t) (big : (#t : ℝ)*e ≤ #u) :
    (#(bad G d s u) : ℝ) ≤ #s * e := by
  by_contra! h
  have eq := abs_sub_lt_iff.mp (reg (filter_subset _ _) sub h.le big)
  suffices (G.edgeDensity (bad G d s u) u : ℝ) ≤ d by unfold bad at this; linarith
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) hd.le ?_
  rw [mul_comm]
  refine (Nat.cast_le.2 ((card_le_card (subset_of_eq (Rel.interedges_eq_biUnion _))).trans
    card_biUnion_le)).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#u : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx => (mem_filter.mp hx).2.le

lemma many (R : Finset α) (P U : α → Finset α) (a : α) (F : Finset α)
    (hd : 0 < d) (he : e ≤ d) (hr : #R ≤ 4)
    (reg : ∀ y ∈ R, G.IsUniform e (P a) (P y) ∧ 2*d ≤ G.edgeDensity (P a) (P y))
    (sub : ∀ y ∈ R, U y ⊆ P y)
    (big : ∀ y ∈ R, (#(P y) : ℝ)*e ≤ #(U y))
    (hp : 0 < e) (ha : (#(P a) : ℝ)* (16*e) ≤ #(U a))
    {b : ℝ} (hb : b ≤ (#(U a) : ℝ)) (hf : (#F : ℝ) ≤ b/4) :
    b/2 ≤ (#(U a \ (F ∪ R.biUnion (fun y => bad G d (P a) (U y)))) : ℝ) := by
  let B := R.biUnion (fun y => bad G d (P a) (U y))
  have boundB : (#B : ℝ) ≤ 4 * (#(P a) * e) := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (#(P a) * e) (fun y hy =>
      few hd he (reg y hy).1 (reg y hy).2 (sub y hy) (big y hy))).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast hr
  have h : #(U a) ≤ #(U a \ (F ∪ B)) + (#F + #B) := by
    have := card_sdiff_add_card (U a) (F ∪ B)
    have h' : #(U a) ≤ #(U a ∪ (F ∪ B)) := card_le_card subset_union_left
    have := card_union_le F B
    omega
  have h' : (#(U a) : ℝ) ≤ #(U a \ (F ∪ B)) + ((#F : ℝ) + #B) := by exact_mod_cast h
  change b/2 ≤ (#(U a \ (F ∪ B)) : ℝ)
  linarith

omit [DecidableEq α] in
lemma forbidden (L : Linear D A) {T : Finset V} (ht : #T ≤ 4)
    (f : α → V) (inj : Function.Injective f) [Fintype α] :
    #(univ.filter fun x => f x ∈ cl D A (cl D A T)) ≤ 20000 := by
  refine (card_le_card_of_injOn f (t := cl D A (cl D A T))
    (fun _ h => (mem_filter.mp h).2) inj.injOn).trans ?_
  have h : #(cl D A T) ≤ 68 := (clSize L T).trans (by
    calc
      _ ≤ 4 + 4*4*4 := by gcongr
      _ = _ := by decide)
  refine (clSize L _).trans ?_
  calc
    _ ≤ 68 + 68*68*4 := by gcongr
    _ ≤ _ := by decide


variable [Fintype α]

set_option maxHeartbeats 1000000 in
lemma count (L : Linear D A) (S : Finset V) (f : α → V) (inj : Function.Injective f)
    (fs : ∀ x, f x ∈ S)
    (edge : ∀ x y, G.Adj x y → ∃ i ∈ D, f x ∈ A i ∧ f y ∈ A i)
    (P : α → Finset α) (hd : 0 < d) (hd1 : d ≤ 1) (he : e = d^4/16)
    {b : ℝ} (hb : 80000 ≤ b) (large : ∀ y, b ≤ #(P y) * (16*e))
    (k : ℕ) (R : Finset α) (hk : #R = k)
    (reg : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      G.IsUniform e (P x) (P y) ∧ 2*d ≤ G.edgeDensity (P x) (P y))
    (T : Finset V) (ht : #T + k = 4) (ts : T ⊆ S) (ct : Clean D A T)
    (U : α → Finset α) (sub : ∀ y ∈ R, U y ⊆ P y)
    (big : ∀ y ∈ R, (#(P y) : ℝ)*d^(4-k) ≤ #(U y))
    (adj : ∀ y ∈ R, ∀ x ∈ U y, ∀ z ∈ T, ∃ i ∈ D, f x ∈ A i ∧ z ∈ A i) :
    (b/8)^k ≤ (#((S.powersetCard 4).filter fun Q => Clean D A Q ∧ T ⊆ Q) : ℝ) := by
  induction k generalizing R T U with
  | zero =>
    rw [pow_zero]
    exact_mod_cast (show 1 ≤ #((S.powersetCard 4).filter fun Q => Clean D A Q ∧ T ⊆ Q) from
      Finset.Nonempty.card_pos ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ts,by omega⟩,ct,Subset.rfl⟩⟩)
  | succ k ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #R by omega)
    let W := R.erase a
    have hw : #W = k := by simp [W,card_erase_of_mem ha,hk]
    have ws : W ⊆ R := erase_subset _ _
    let F := univ.filter fun x => f x ∈ cl D A (cl D A T)
    let X := U a \ (F ∪ W.biUnion (fun y => bad G d (P a) (U y)))
    have ep : 0 < e := by rw [he]; positivity
    have ed : e ≤ d := by
      have h : d^4 ≤ d^1 := pow_le_pow_of_le_one hd.le hd1 (by decide)
      rw [pow_one] at h
      linarith
    have size : ∀ y ∈ R, (#(P y) : ℝ)*(16*e) ≤ #(U y) := by
      intro y hy
      refine le_trans ?_ (big y hy)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [he, mul_div_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
      exact pow_le_pow_of_le_one hd.le hd1 (by omega)
    have hx : b/2 ≤ (#X : ℝ) := by
      refine many W P U a F hd ed (by omega)
        (fun y hy => reg a ha y (ws hy) (ne_of_mem_erase hy).symm)
        (fun y hy => sub y (ws hy)) ?_ ep (size a ha) ((large a).trans (size a ha)) ?_
      · intro y hy
        refine le_trans ?_ (size y (ws hy))
        gcongr
        linarith
      · have hf : (#F : ℝ) ≤ 20000 := by
          exact_mod_cast forbidden L (T := T) (by omega) f inj
        linarith
    let Z := (S.powersetCard 4).filter fun Q => Clean D A Q ∧ T ⊆ Q
    have dc : #X • ((b/8)^k) ≤ #Z • (4:ℝ) := by
      apply card_nsmul_le_card_nsmul (fun x Q => f x ∈ Q)
      · intro x h
        obtain ⟨xu,xn⟩ := mem_sdiff.mp h
        have out : f x ∉ cl D A (cl D A T) :=
          fun m => xn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,m⟩))
        have xt : f x ∉ T := fun m => out (incl (incl m))
        let U' := fun y => (U y).filter (G.Adj x)
        refine (ih W hw (fun i hi j hj => reg i (ws hi) j (ws hj))
          (insert (f x) T) (by rw [card_insert_of_notMem xt]; omega)
          (insert_subset (fs x) ts) (extend L ct out (adj a ha x xu))
          U' (fun y hy => (filter_subset _ _).trans (sub y (ws hy))) ?_ ?_).trans ?_
        · intro y hy
          have ok : x ∉ bad G d (P a) (U y) :=
            fun m => xn (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,m⟩))
          have le : d * #(U y) ≤ (#(U' y) : ℝ) :=
            le_of_not_gt fun m => ok (mem_filter.mpr ⟨sub a ha xu,m⟩)
          rw [show 4-k = 4-(k+1)+1 by omega, pow_succ, ← mul_assoc, mul_comm _ d]
          exact le_trans (mul_le_mul_of_nonneg_left (big y (ws hy)) hd.le) le
        · intro y hy v hv z hz
          obtain ⟨vu,av⟩ := mem_filter.mp hv
          rcases mem_insert.mp hz with rfl|m
          · exact edge v x av.symm
          exact adj y (ws hy) v vu z m
        apply Nat.cast_le.mpr
        apply card_le_card
        intro Q hQ
        obtain ⟨q,c,t⟩ := mem_filter.mp hQ
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨q,c,(subset_insert _ _).trans t⟩,
          t (mem_insert_self _ _)⟩
      · intro Q hQ
        have q := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
        exact_mod_cast (card_le_card_of_injOn (s := X.bipartiteBelow (fun x Q => f x ∈ Q) Q)
          (t := Q) f (fun _ h => (mem_filter.mp h).2) inj.injOn).trans q.le
    simp only [nsmul_eq_mul] at dc
    have bp : 0 < b := by linarith
    change (b/8)^(k+1) ≤ (#Z : ℝ)
    rw [pow_succ]
    nlinarith only [dc, mul_le_mul_of_nonneg_right hx (show 0 ≤ (b/8)^k by positivity)]


lemma discard [Nonempty α] {P : Finpartition (univ : Finset α)}
    (hd : 0 < d) (ep : 0 < e) (ed : e ≤ d)
    (eq : P.IsEquipartition) (uni : P.IsUniform G e) (pl : 4/d ≤ #P.parts) :
    ∃ B : Finset (α × α), (#B : ℝ) < 13*d*(Fintype.card α : ℝ)^2 ∧
      ∀ x y, G.Adj x y → (x,y) ∉ B →
        G.IsUniform e (P.part x) (P.part y) ∧ 2*d ≤ G.edgeDensity (P.part x) (P.part y) := by
  let X := (P.nonUniforms G e).biUnion fun p => p.1 ×ˢ p.2
  let Y := P.parts.biUnion offDiag
  let Z := (P.sparsePairs G (2*d)).biUnion fun p => G.interedges p.1 p.2
  refine ⟨X ∪ Y ∪ Z, ?_, ?_⟩
  · have hx := eq.sum_nonUniforms_lt univ_nonempty ep uni
    have hy := eq.card_biUnion_offDiag_le hd pl
    have hz := eq.card_interedges_sparsePairs_le (G := G) (ε := 2*d) (by positivity)
    rw [card_univ] at hx hy hz
    calc
      _ ≤ (#(X ∪ Y) : ℝ) + #Z := by exact_mod_cast card_union_le _ _
      _ ≤ (#X : ℝ) + #Y + #Z := by gcongr; exact_mod_cast card_union_le _ _
      _ < 4*e*(Fintype.card α : ℝ)^2 + d/2*(Fintype.card α : ℝ)^2 +
          4*(2*d)*(Fintype.card α : ℝ)^2 :=
        add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hx hy) hz
      _ ≤ _ := by
        rw [← add_mul, ← add_mul]
        gcongr
        linarith
  intro x y xy out
  obtain ⟨U,hu,xu⟩ := P.exists_mem (mem_univ x)
  obtain ⟨W,hw,yw⟩ := P.exists_mem (mem_univ y)
  rw [P.part_eq_of_mem hu xu, P.part_eq_of_mem hw yw]
  have ne : U ≠ W := by
    rintro rfl
    exact out (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨U,hu,mem_offDiag.mpr ⟨xu,yw,xy.ne⟩⟩)))
  constructor
  · by_contra h
    exact out (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨(U,W), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,hw,ne⟩,h⟩, mem_product.mpr ⟨xu,yw⟩⟩)))
  · by_contra! h
    exact out (mem_union_right _ (mem_biUnion.mpr
      ⟨(U,W), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,hw,ne⟩,h⟩,
        Rel.mem_interedges_iff.mpr ⟨xu,yw,xy⟩⟩))


lemma intact (L : Linear D A) (S : Finset V) (sub : ∀ i ∈ D, A i ⊆ S)
    (B : Finset (S × S)) (lt : #B < #D) :
    ∃ R : Finset S, #R = 4 ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      (∃ i ∈ D, x.val ∈ A i ∧ y.val ∈ A i) ∧ (x,y) ∉ B := by
  let R := fun i => (univ : Finset S).filter fun x => x.val ∈ A i
  suffices ∃ i ∈ D, ∀ x ∈ R i, ∀ y ∈ R i, x ≠ y → (x,y) ∉ B by
    obtain ⟨i,hi,h⟩ := this
    refine ⟨R i, ?_, fun x hx y hy ne =>
      ⟨⟨i,hi,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩, h x hx y hy ne⟩⟩
    have eq : (R i).image Subtype.val = A i := by
      ext x
      constructor
      · rintro hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hz).2
      · exact fun hx => mem_image.mpr ⟨⟨x,sub i hi hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, eq, L.size i hi]
  by_contra! h
  have badPair : ∀ i : D, ∃ p ∈ B, p.1.val ∈ A i.val ∧ p.2.val ∈ A i.val ∧ p.1.val ≠ p.2.val := by
    intro i
    obtain ⟨x,hx,y,hy,ne,m⟩ := h i i.property
    exact ⟨(x,y),m,(mem_filter.mp hx).2,(mem_filter.mp hy).2,fun e => ne (Subtype.ext e)⟩
  choose p mem hp using badPair
  have inj : Function.Injective p := by
    intro i j eq
    have u := hp i
    rw [eq] at u
    exact Subtype.ext (L.uniq _ i.property _ j.property _ u.1 _ u.2.1 u.2.2 (hp j).1 (hp j).2.1)
  apply lt.not_ge
  simpa using card_le_card_of_injOn (s := univ) (t := B) p (fun i _ => mem i) inj.injOn

lemma partSize [Nonempty α] (P : Finpartition (univ : Finset α)) (eq : P.IsEquipartition)
    {M : ℕ} (pm : #P.parts ≤ M) (x : α) :
    (Fintype.card α : ℝ) ≤ 2 * (M : ℝ) * #(P.part x) := by
  have pos := (P.parts_nonempty univ_nonempty.ne_empty).card_pos
  have h := eq.average_le_card_part (P.part_mem.mpr (mem_univ x))
  rw [card_univ] at h
  have one : 1 ≤ Fintype.card α / #P.parts := (Nat.one_le_div_iff pos).mpr
    (by simpa using P.card_parts_le_card)
  have h1 := Nat.mod_lt (Fintype.card α) pos
  have h2 := Nat.mod_add_div (Fintype.card α) (#P.parts)
  have h3 := Nat.mul_le_mul_left (#P.parts) one
  suffices Fintype.card α ≤ 2*M*#(P.part x) by exact_mod_cast this
  calc
    _ ≤ 2 * #P.parts * (Fintype.card α / #P.parts) := by rw [mul_assoc]; omega
    _ ≤ _ := by gcongr

lemma pack {p : V → Prop} {dec : DecidablePred p} {s : Finset V} {x : V}
    (h : x ∈ s ∧ p x) : x ∈ @Finset.filter V p dec s := Finset.mem_filter.mpr h

end CleanFour
open CleanFour


set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R2_H2_R1.H1 := by
  intro δ hδ
  let d := min 1 (δ/16)
  let e := d^4/16
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_left _ _
  have ep : 0 < e := by unfold e; positivity
  have ed : e ≤ d := by
    have h : d^4 ≤ d^1 := pow_le_pow_of_le_one hd.le hd1 (by decide)
    rw [pow_one] at h
    unfold e
    linarith
  let l := ⌈4/d⌉₊
  let M := bound e l + 1
  have mp : 0 < M := Nat.succ_pos _
  let c : ℝ := 16*e/(2*M)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨(c/8)^4, by positivity, max l ⌈80000/c⌉₊, ?_⟩
  intro V I inst S D A hn dense ha unique
  have L : Linear D A := ⟨fun i hi => (ha i hi).2,unique⟩
  have big : 80000 ≤ c * (#S : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ cp]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have sp : 0 < #S := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at big
    norm_num at big
  letI : Nonempty S := (card_pos.mp sp).to_subtype
  let G : SimpleGraph S :=
    { Adj := fun x y => x ≠ y ∧ ∃ i ∈ D, x.val ∈ A i ∧ y.val ∈ A i
      symm := by
        constructor
        rintro x y ⟨ne,i,hi,u,v⟩
        exact ⟨ne.symm,i,hi,v,u⟩
      loopless := by constructor; exact fun x h => h.1 rfl }
  letI : DecidableRel G.Adj := Classical.decRel _
  have nl : l ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    exact (le_max_left _ _).trans hn
  obtain ⟨P,eq,pl,pm,uni⟩ := szemeredi_regularity G ep nl
  obtain ⟨B,bl,ok⟩ := discard hd ep ed eq uni ((Nat.le_ceil _).trans (Nat.cast_le.mpr pl))
  rw [Fintype.card_coe] at bl
  have lt : #B < #D := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    refine bl.trans_le (le_trans ?_ dense)
    gcongr
    linarith [show d ≤ δ/16 from min_le_right _ _]
  obtain ⟨R,hr,hR⟩ := intact L S (fun i hi => (ha i hi).1) B lt
  have large : ∀ y : S, c * (#S : ℝ) ≤ #(P.part y) * (16*e) := by
    intro y
    have h := partSize P eq (pm.trans (Nat.le_succ _)) y
    rw [Fintype.card_coe] at h
    unfold c
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 16*e by positivity)).trans (by apply le_of_eq; ring)
  have result := CleanFour.count (G := G) L S Subtype.val Subtype.val_injective
    (fun x => x.property) (fun _ _ h => h.2) P.part hd hd1 rfl big large 4 R hr
    (fun x hx y hy ne => ok x y ⟨ne,(hR x hx y hy ne).1⟩ (hR x hx y hy ne).2)
    ∅ (by simp) (empty_subset _) (by simp [Clean]) P.part
    (fun _ _ => Subset.rfl) (by simp) (by simp)
  rw [show c * (#S : ℝ) / 8 = c/8 * #S by ring, mul_pow] at result
  refine result.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro Q hQ
  obtain ⟨q,clean,_⟩ := mem_filter.mp hQ
  apply CleanFour.pack
  exact ⟨q,clean⟩
