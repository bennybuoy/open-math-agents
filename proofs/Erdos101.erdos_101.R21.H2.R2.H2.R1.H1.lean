import OMAReductions.R_Erdos101_erdos_101_R21_H2_R2_H2_R1

/-!
# Clean quadrangles by regularity
We retain a whole block in the reduced graph, then embed its vertices one
at a time. Closing the prefix twice under blocks excludes all collisions.
-/

open Finset SimpleGraph SzemerediRegularity
open scoped Classical

namespace CleanQuad

variable {α : Type} [DecidableEq α]

def Linear (Q : Finset (Finset α)) : Prop :=
  ∀ F ∈ Q, ∀ G ∈ Q, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a ∈ G → b ∈ G → F = G

noncomputable def block (Q : Finset (Finset α)) (e : Finset α) :=
  if h : ∃ F ∈ Q, e ⊆ F then h.choose else ∅

variable {Q : Finset (Finset α)} {T W : Finset α}

lemma spec {e F : Finset α} (hf : F ∈ Q) (he : e ⊆ F) :
    block Q e ∈ Q ∧ e ⊆ block Q e := by
  have h : ∃ G ∈ Q, e ⊆ G := ⟨F,hf,he⟩
  rw [block, dif_pos h]
  exact h.choose_spec

noncomputable def close (Q : Finset (Finset α)) (T : Finset α) :=
  T ∪ (T ×ˢ T).biUnion fun p => block Q {p.1,p.2}

lemma sizeClose (hq : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4) (T : Finset α) :
    #(close Q T) ≤ #T + #T * #T * 4 := by
  unfold close
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [← card_product]
  apply card_biUnion_le_card_mul
  intro p _
  unfold block
  split
  · rename_i h
    exact (hq _ h.choose_spec.1).2.le
  · simp

lemma inside (T : Finset α) : T ⊆ close Q T := subset_union_left

lemma generated (hl : Linear Q) {a b : α} (ha : a ∈ T) (hb : b ∈ T)
    (hne : a ≠ b) {F : Finset α} (hf : F ∈ Q) (haf : a ∈ F) (hbf : b ∈ F) :
    F ⊆ close Q T := by
  have hs := spec hf (show ({a,b} : Finset α) ⊆ F by simp [insert_subset_iff,haf,hbf])
  have eq := hl F hf _ hs.1 a haf b hbf hne (hs.2 (by simp)) (hs.2 (by simp))
  intro z hz
  exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq ▸ hz⟩)

def Clean (Q : Finset (Finset α)) (T : Finset α) : Prop :=
  (∀ e ∈ T.powersetCard 2, block Q e ∈ Q ∧ block Q e ∩ T = e) ∧
  Set.PairwiseDisjoint (↑(T.powersetCard 2) : Set (Finset α)) (fun e => block Q e \ T)

lemma extend (hl : Linear Q) (ht : Clean Q T) {x : α}
    (hx : x ∉ close Q (close Q T))
    (hadj : ∀ a ∈ T, ∃ F ∈ Q, x ∈ F ∧ a ∈ F) :
    Clean Q (insert x T) := by
  have hx' : x ∉ close Q T := fun h => hx (inside _ h)
  have aux (e : Finset α) (he : e ∈ (insert x T).powersetCard 2) :
      block Q e ∈ Q ∧ block Q e ∩ insert x T = e ∧
      ((e ∈ T.powersetCard 2 ∧ block Q e ⊆ close Q T) ∨
       (x ∈ block Q e ∧ ∀ z ∈ block Q e, z ∈ close Q T → z ∈ T)) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    by_cases h : x ∈ e
    · obtain ⟨a,ha,eq⟩ : ∃ a ∈ T, e = {x,a} := by
        obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hc
        simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hs h
        rcases h with rfl | rfl
        · exact ⟨b,hs.2.resolve_left hn.symm,rfl⟩
        · exact ⟨a,hs.1.resolve_left hn, pair_comm _ _⟩
      subst e
      obtain ⟨F,hf,hxf,haf⟩ := hadj a ha
      obtain ⟨hb,hsb⟩ := spec hf (show ({x,a} : Finset α) ⊆ F by simp [insert_subset_iff,hxf,haf])
      have xb := hsb h
      have ab := hsb (show a ∈ ({x,a} : Finset α) by simp)
      have onlyA (z : α) (hz : z ∈ block Q {x,a}) (hc' : z ∈ close Q T) : z = a :=
        Classical.byContradiction fun hn => hx (generated hl hc' (inside _ ha) hn hb hz ab xb)
      refine ⟨hb, Subset.antisymm ?_ (subset_inter hsb hs),
        Or.inr ⟨xb, fun z hz hc' => (onlyA z hz hc').symm ▸ ha⟩⟩
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz' with rfl | hz'
      · simp
      · simp [onlyA z hz (inside _ hz')]
    · have old := mem_powersetCard.mpr (show e ⊆ T ∧ #e = 2 from
        ⟨fun z hz => (mem_insert.mp (hs hz)).resolve_left (by rintro rfl; contradiction),hc⟩)
      obtain ⟨hb,eq⟩ := ht.1 e old
      have sub : block Q e ⊆ close Q T := by
        obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hc
        have hab := (mem_powersetCard.mp old).1
        intro z hz
        exact mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr
          ⟨hab (by simp),hab (by simp)⟩,hz⟩)
      refine ⟨hb, ?_, Or.inl ⟨old,sub⟩⟩
      have nx : x ∉ block Q e := fun h' => hx' (sub h')
      ext z
      have eqz := Finset.ext_iff.mp eq z
      simp only [mem_inter,mem_insert] at eqz ⊢
      grind
  refine ⟨fun e he => ⟨(aux e he).1,(aux e he).2.1⟩, ?_⟩
  intro e he f hf hn
  obtain ⟨be,ee,de⟩ := aux e he
  obtain ⟨bf,ef,df⟩ := aux f hf
  apply Finset.disjoint_left.mpr
  intro z ze zf
  obtain ⟨ze,nz⟩ := mem_sdiff.mp ze
  have zf := (mem_sdiff.mp zf).1
  simp only [mem_insert,not_or] at nz
  rcases de with de | de <;> rcases df with df | df
  · exact Finset.disjoint_left.mp (ht.2 de.1 df.1 hn) (mem_sdiff.mpr ⟨ze,nz.2⟩)
      (mem_sdiff.mpr ⟨zf,nz.2⟩)
  · exact nz.2 (df.2 z zf (de.2 ze))
  · exact nz.2 (de.2 z ze (df.2 zf))
  · rw [hl _ be _ bf z ze x de.1 nz.1 zf df.1,ef] at ee
    exact hn ee.symm

section Graph
variable {β : Type} [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj]
  {s t u : Finset β} {r ε : ℝ}

-- The degree estimate follows the interedge count in Mathlib's Triangle.Counting.
noncomputable def bad (r : ℝ) (s t : Finset β) :=
  s.filter fun x => ((t.filter (G.Adj x)).card : ℝ) < r * #t

lemma fewBad (hr : 0 < r) (he : ε ≤ r) (hu : G.IsUniform ε s u)
    (hd : 2*r ≤ G.edgeDensity s u) (ht : t ⊆ u) (ht' : (#u : ℝ)*ε ≤ #t) :
    (#(bad G r s t) : ℝ) ≤ #s * ε := by
  by_contra! h
  have hh := hu (filter_subset (fun x => ((t.filter (G.Adj x)).card : ℝ) < r * #t) s)
    ht h.le ht'
  have low : r < G.edgeDensity (bad G r s t) t := by
    change |(G.edgeDensity (bad G r s t) t : ℝ) - G.edgeDensity s u| < ε at hh
    rw [abs_sub_lt_iff] at hh
    linarith
  apply low.not_ge
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) hr.le ?_
  rw [mul_comm]
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (#t : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx => (mem_filter.mp hx).2.le

variable [Fintype β] {P : Finpartition (univ : Finset β)}

lemma lost (hβ : (univ : Finset β).Nonempty) (hp : P.IsEquipartition)
    (hu : P.IsUniform G ε) (he : 0 < ε) (hr : 0 < r)
    (hk : 4/r ≤ #P.parts) :
    (#((univ ×ˢ univ).filter (fun (x,y) => G.Adj x y ∧
      ¬ (G.regularityReduced P ε (2*r)).Adj x y)) : ℝ) <
      (4*ε + r/2 + 4*(2*r)) * #(univ : Finset β) ^ 2 := by
  let A := (P.nonUniforms G ε).biUnion fun (U, V) => U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (2*r)).biUnion fun (U, V) => G.interedges U V
  calc
    _ ≤ (#(A ∪ B ∪ C) : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      unfold A B C
      rintro ⟨x, y⟩
      simp only [mem_filter, regularityReduced_adj, not_and, not_exists,
        not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
        or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
      intro hx hy h h'
      replace h' := h' h
      obtain ⟨U, hU, hx⟩ := P.exists_mem hx
      obtain ⟨V, hV, hy⟩ := P.exists_mem hy
      obtain rfl | hUV := eq_or_ne U V
      · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
      by_cases h₂ : G.IsUniform ε U V
      · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
      · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩
    _ ≤ (#(A ∪ B) : ℝ) + #C := mod_cast (card_union_le _ _)
    _ ≤ #A + #B + (#C : ℝ) := by gcongr; exact_mod_cast card_union_le _ _
    _ < _ := by
      rw [add_mul,add_mul]
      exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
        (hp.sum_nonUniforms_lt hβ he hu) (hp.card_biUnion_offDiag_le hr hk))
        (hp.card_interedges_sparsePairs_le (G := G) (ε := 2*r) (by positivity))

end Graph

noncomputable def answers (W : Finset α) (Q : Finset (Finset α)) (T : Finset α) :=
  (W.powersetCard 4).filter fun S => Clean Q S ∧ T ⊆ S

lemma incidence (X : Finset W) :
    ∑ x ∈ X, #(answers W Q (insert x.val T)) ≤ #(answers W Q T) * 4 := by
  have eq (x : W) : answers W Q (insert x.val T) =
      (answers W Q T).filter fun S => x.val ∈ S := by
    ext S
    simp only [answers,mem_filter,insert_subset_iff]
    tauto
  simp_rw [eq, Finset.card_filter]
  rw [sum_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro S hS
  rw [← card_filter]
  have h4 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
  rw [← h4]
  exact card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
    Subtype.val_injective.injOn

def shadow (W : Finset α) (Q : Finset (Finset α)) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ F ∈ Q, x.val ∈ F ∧ y.val ∈ F
  symm.symm := by
    rintro x y ⟨h,F,hf,hx,hy⟩
    exact ⟨h.symm,F,hf,hy,hx⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma survive (hq : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4) (hl : Linear Q)
    (R : SimpleGraph W) [DecidableRel R.Adj]
    (h : #((univ ×ˢ univ).filter (fun (x,y) => (shadow W Q).Adj x y ∧ ¬ R.Adj x y)) < #Q) :
    ∃ I : Finset W, #I = 4 ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → R.Adj i j := by
  by_contra! hn
  apply h.not_ge
  apply card_le_card_of_surjOn (fun p : W × W => block Q {p.1.val,p.2.val})
  intro F hf
  obtain ⟨hs,hc⟩ := hq F hf
  let I := F.attach.image (fun a => (⟨a.val,hs a.property⟩ : W))
  have hi : #I = 4 := by
    unfold I
    rw [card_image_of_injective,card_attach,hc]
    exact fun a b hab => Subtype.ext (congrArg (fun z : W => z.val) hab)
  have mem (i : W) (h : i ∈ I) : i.val ∈ F := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.property
  obtain ⟨i,hi,j,hj,hne,hnr⟩ := hn I hi
  have a := mem i hi
  have b := mem j hj
  refine ⟨(i,j),mem_filter.mpr ⟨by simp,⟨hne,F,hf,a,b⟩,hnr⟩,?_⟩
  obtain ⟨hb,hsb⟩ := spec hf (show ({i.val,j.val} : Finset α) ⊆ F by
    simp [insert_subset_iff,a,b])
  exact (hl _ hf _ hb _ a _ b (fun e => hne (Subtype.ext e)) (hsb (by simp))
    (hsb (by simp))).symm

lemma embed (hq : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4) (hl : Linear Q)
    {r ε L : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 < ε) (he4 : 16*ε ≤ r^4)
    (hL : 0 < L) (U : W → Finset W) (I : Finset W)
    (hu : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (shadow W Q).IsUniform ε (U i) (U j) ∧ 2*r ≤ (shadow W Q).edgeDensity (U i) (U j))
    (hsize : ∀ i ∈ I, 20000 + L ≤ (#(U i) : ℝ)*ε)
    (V : W → Finset W) (hv : ∀ i ∈ I, V i ⊆ U i ∧
      (#(U i) : ℝ)*r^#T ≤ #(V i) ∧
      ∀ x ∈ V i, ∀ a ∈ T, ∃ F ∈ Q, x.val ∈ F ∧ a ∈ F)
    (ht : T ⊆ W) (hc : Clean Q T) (hn : #T + #I = 4) :
    L ^ #I ≤ (#(answers W Q T) : ℝ) := by
  induction I using Finset.induction_on generalizing T V with
  | empty =>
    simp only [card_empty,add_zero] at hn
    rw [card_empty,pow_zero]
    exact_mod_cast (show 1 ≤ #(answers W Q T) from card_pos.mpr
      ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht,hn⟩,hc,Subset.rfl⟩⟩)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hn ⊢
    have hpow : 16*ε ≤ r^#T :=
      he4.trans (pow_le_pow_of_le_one hr.le hr1 (by omega))
    have her : ε ≤ r := by
      have h := pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ 4 by decide)
      rw [pow_one] at h
      linarith
    let G := shadow W Q
    let D := close Q (close Q T)
    let A := (V i).filter fun x => x.val ∈ D
    let B := I.biUnion fun j => bad G r (U i) (V j)
    let X := V i \ (A ∪ B)
    have ha : #A ≤ 20000 := by
      have h1 := sizeClose hq T
      have h2 := sizeClose hq (close Q T)
      have h3 : #T * #T ≤ 4*4 := Nat.mul_le_mul (by omega) (by omega)
      have h4 : #(close Q T) * #(close Q T) ≤ 68*68 :=
        Nat.mul_le_mul (by omega) (by omega)
      refine (card_le_card_of_injOn (t := D) Subtype.val
        (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn).trans ?_
      unfold D
      omega
    have hb : (#B : ℝ) ≤ 4 * (#(U i)*ε) := by
      calc
        _ ≤ ∑ j ∈ I, (#(bad G r (U i) (V j)) : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ #I • ((#(U i) : ℝ)*ε) := by
          apply sum_le_card_nsmul
          intro j hj
          have hj' : j ∈ insert i I := mem_insert_of_mem hj
          obtain ⟨u,d⟩ := hu i (mem_insert_self _ _) j hj' (by rintro rfl; contradiction)
          obtain ⟨s,v,_⟩ := hv j hj'
          exact fewBad G hr her u d s ((mul_le_mul_of_nonneg_left
            (show ε ≤ r^#T by linarith) (Nat.cast_nonneg _)).trans v)
        _ ≤ _ := by
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast (show #I ≤ 4 by omega)
    have hx : 4 * L ≤ (#X : ℝ) := by
      have hi' := mem_insert_self i I
      have vl := (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans (hv i hi').2.1
      have un : (#(A ∪ B) : ℝ) ≤ #A + (#B : ℝ) := by exact_mod_cast card_union_le A B
      have sd : (#(V i) : ℝ) ≤ #X + (#(A ∪ B) : ℝ) := by
        exact_mod_cast (show #(V i) ≤ #X + #(A ∪ B) by
          have h := card_sdiff_add_card_inter (V i) (A ∪ B)
          have k := card_le_card (inter_subset_right (s₁ := V i) (s₂ := A ∪ B))
          unfold X
          omega)
      have ha' : (#A : ℝ) ≤ 20000 := by exact_mod_cast ha
      linarith [hsize i hi']
    have step (x : W) (h : x ∈ X) : L ^ #I ≤ (#(answers W Q (insert x.val T)) : ℝ) := by
      obtain ⟨xv,xn⟩ := mem_sdiff.mp h
      have xd : x.val ∉ D := fun z => xn (mem_union_left _ (mem_filter.mpr ⟨xv,z⟩))
      have xt : x.val ∉ T := fun z => xd (inside _ (inside _ z))
      refine ih (fun j hj k hk => hu j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
        (fun j hj => hsize j (mem_insert_of_mem hj))
        (fun j => (V j).filter (G.Adj x)) ?_ (insert_subset x.property ht)
        (extend hl hc xd ((hv i (mem_insert_self _ _)).2.2 x xv)) ?_
      · intro j hj
        obtain ⟨s,v,a⟩ := hv j (mem_insert_of_mem hj)
        refine ⟨(filter_subset _ _).trans s,?_,?_⟩
        · have nx : x ∉ bad G r (U i) (V j) :=
            fun z => xn (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,z⟩))
          have deg : r * #(V j) ≤ (#((V j).filter (G.Adj x)) : ℝ) :=
            le_of_not_gt fun z => nx (mem_filter.mpr ⟨(hv i (mem_insert_self _ _)).1 xv,z⟩)
          rw [card_insert_of_notMem xt,pow_succ,← mul_assoc,mul_comm _ r]
          exact (mul_le_mul_of_nonneg_left v hr.le).trans deg
        · intro y hy b hb
          obtain ⟨yv,xy⟩ := mem_filter.mp hy
          rcases mem_insert.mp hb with rfl | hb
          · exact xy.symm.2
          · exact a y yv b hb
      · rw [card_insert_of_notMem xt]
        omega
    have sum : (#X : ℝ) * L ^ #I ≤ (#(answers W Q T) : ℝ)*4 := by
      calc
        _ = ∑ _x ∈ X, L ^ #I := by simp
        _ ≤ ∑ x ∈ X, (#(answers W Q (insert x.val T)) : ℝ) := sum_le_sum step
        _ ≤ _ := by exact_mod_cast (incidence (Q := Q) (T := T) X)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hx (pow_pos hL #I).le]

-- Equipartition rounding as in Mathlib's Triangle.Removal.
lemma partSize {β : Type} [DecidableEq β] [Fintype β]
    {P : Finpartition (univ : Finset β)} (hp : P.IsEquipartition)
    {M : ℕ} (hm : #P.parts ≤ M) {s : Finset β} (hs : s ∈ P.parts) :
    Fintype.card β / (2 * M : ℝ) ≤ #s := by
  have aux {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by
    rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
      Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
    apply (Nat.mod_lt n hk).trans_le
    simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn)
  have hk := Finset.Nonempty.card_pos ⟨_, hs⟩
  calc
    _ ≤ Fintype.card β / (2 * #P.parts : ℝ) := by gcongr
    _ ≤ ↑(Fintype.card β / #P.parts) :=
      (div_le_iff₀' (by positivity)).2 <| mod_cast (aux hk P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hp.average_le_card_part hs

end CleanQuad
open CleanQuad

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R21_H2_R2_H2_R1.H1 := by
  intro d hd
  let r := min 1 (d/16)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  let ε := r^4 / 16
  have he : 0 < ε := by unfold ε; positivity
  have he4 : 16*ε ≤ r^4 := by unfold ε; linarith
  have her : ε ≤ r := by
    have h := pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ 4 by decide)
    rw [pow_one] at h
    linarith
  let l := ⌈4/r⌉₊
  let M := bound ε l + 1
  let b := ε / (4 * M)
  have hb : 0 < b := by unfold b M; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (20000 / b)
  refine ⟨b^4, by positivity, max N l, ?_⟩
  intro α inst W Q hw hq hl hdq
  have hn : 20000 < b * #W := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (hN.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hw)))
  have hw' : 0 < #W := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hn
    norm_num at hn
  haveI : Nonempty W := by
    obtain ⟨a,ha⟩ := card_pos.mp hw'
    exact ⟨⟨a,ha⟩⟩
  let G := shadow W Q
  have hL : l ≤ Fintype.card W := by
    rw [Fintype.card_coe]
    exact (le_max_right _ _).trans hw
  obtain ⟨P,hp,hk,hm,hu⟩ := szemeredi_regularity G he hL
  let R := G.regularityReduced P ε (2*r)
  have loss := lost G univ_nonempty hp hu he hr
    ((Nat.le_ceil (4/r)).trans (Nat.cast_le.mpr hk))
  rw [card_univ,Fintype.card_coe] at loss
  have small : 4*ε + r/2 + 4*(2*r) ≤ d := by
    have : r ≤ d/16 := min_le_right _ _
    linarith
  have hlt := loss.trans_le ((mul_le_mul_of_nonneg_right small (sq_nonneg _)).trans hdq)
  obtain ⟨I,hi,hadj⟩ := survive hq hl R (Nat.cast_lt.mp hlt)
  choose U hU hx using fun x : W => P.exists_mem (mem_univ x)
  have pairs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      G.IsUniform ε (U i) (U j) ∧ 2*r ≤ G.edgeDensity (U i) (U j) := by
    intro i hii j hjj ne
    obtain ⟨_,A,ha,B,hb',ia,jb,_,u,v⟩ := hadj i hii j hjj ne
    cases P.disjoint.elim (hU i) ha (not_disjoint_iff.mpr ⟨i,hx i,ia⟩)
    cases P.disjoint.elim (hU j) hb' (not_disjoint_iff.mpr ⟨j,hx j,jb⟩)
    exact ⟨u,v⟩
  have sizes : ∀ i ∈ I, 20000 + b * #W ≤ (#(U i) : ℝ)*ε := by
    intro i _
    have h := partSize hp (show #P.parts ≤ M from hm.trans (Nat.le_succ _)) (hU i)
    rw [Fintype.card_coe] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h he.le)
    calc
      _ ≤ b * #W + b * #W := by linarith
      _ = _ := by unfold b; ring
  have empty : Clean Q ∅ := by
    simp [Clean,Set.PairwiseDisjoint,Set.Pairwise]
  have count := embed (T := ∅) hq hl hr hr1 he he4
    (show 0 < b * #W by linarith) U I pairs sizes U
    (by intro i _; simp) (empty_subset _) empty (by simp [hi])
  rw [hi,mul_pow] at count
  refine count.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro S hS
  obtain ⟨hs,hc,_⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hs,block Q,hc⟩
