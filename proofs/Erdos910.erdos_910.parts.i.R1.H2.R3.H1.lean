import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R3

open Set

private theorem side_connected {X : Type*} [TopologicalSpace X] {K A B : Set X}
    {p : X} (hc : IsPreconnected K) (ha : IsClosed A) (hb : IsClosed B)
    (hs : A ⊆ K) (h : K ⊆ A ∪ B) (hp : p ∈ A)
    (he : ∀ x ∈ A, x ∈ B → x = p) : IsPreconnected A := by
  have aux : ∀ u v : Set X, IsClosed u → IsClosed v → A ⊆ u ∪ v →
      p ∈ u → (A ∩ v).Nonempty → (A ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv huv pu hv'
    obtain ⟨x, _, hx, ax, vx⟩ := isPreconnected_closed_iff.mp hc (u ∪ B) (A ∩ v)
      (hu.union hb) (ha.inter hv) (by grind) ⟨p, hs hp, Or.inl pu⟩
      (by obtain ⟨y, ay, vy⟩ := hv'; exact ⟨y, hs ay, ay, vy⟩)
    exact ⟨x, ax, hx.elim id (fun bx => (he x ax bx).symm ▸ pu), vx⟩
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv huv nu nv
  rcases huv hp with pu | pv
  · exact aux u v hu hv huv pu nv
  · rw [inter_comm u v]
    exact aux v u hv hu (by rwa [union_comm]) pv nu

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R3.H1 := by
  classical
  intro n K hk hc ht
  obtain ⟨a, ha, b, hb, hab⟩ := ht
  by_contra bad
  let X := EuclideanSpace ℝ (Fin n)
  let I := ↥(K \ {a})
  haveI : Nonempty I := ⟨⟨b, hb, Ne.symm hab⟩⟩
  have split : ∀ p : I, ∃ A B : Set X, IsPreconnected A ∧ IsClosed A ∧ IsClosed B ∧
      A ⊆ K ∧ B ⊆ K ∧ K ⊆ A ∪ B ∧ a ∈ A ∧ a ∉ B ∧ p.val ∈ A ∧ p.val ∈ B ∧
      (∀ x ∈ A, x ∈ B → x = p.val) ∧ ∃ x ∈ B, x ∉ A := by
    intro p
    have pa : a ≠ p.val := Ne.symm p.property.2
    have pk := p.property.1
    have hn : ¬ IsPreconnected (K \ {p.val}) :=
      fun h => bad ⟨p.val, pk, ⟨a, ha, pa⟩, h⟩
    rw [isPreconnected_closed_iff] at hn
    push Not at hn
    obtain ⟨u, v, hu, hv, cov, ⟨x, hx, xu⟩, ⟨y, hy, yv⟩, dis⟩ := hn
    have sep : ∀ z ∈ K, z ∈ u → z ∈ v → z = p.val := by
      intro z hz zu zv
      by_contra ne
      exact (not_nonempty_iff_eq_empty.mpr dis) ⟨z, ⟨hz, ne⟩, zu, zv⟩
    have make : ∀ U V : Set X, IsClosed U → IsClosed V → K \ {p.val} ⊆ U ∪ V →
        (∀ z ∈ K, z ∈ U → z ∈ V → z = p.val) → a ∈ U →
        ((K \ {p.val}) ∩ V).Nonempty → ∃ A B : Set X, IsPreconnected A ∧ IsClosed A ∧ IsClosed B ∧
      A ⊆ K ∧ B ⊆ K ∧ K ⊆ A ∪ B ∧ a ∈ A ∧ a ∉ B ∧ p.val ∈ A ∧ p.val ∈ B ∧
      (∀ x ∈ A, x ∈ B → x = p.val) ∧ ∃ x ∈ B, x ∉ A := by
      intro U V hU hV cover d au w
      obtain ⟨z, ⟨zk, zn⟩, zv⟩ := w
      let A := K ∩ insert p.val U
      let B := K ∩ insert p.val V
      have ca : IsClosed A := hk.isClosed.inter (isClosed_singleton.union hU)
      have cb : IsClosed B := hk.isClosed.inter (isClosed_singleton.union hV)
      have c : K ⊆ A ∪ B := by
        intro t tk
        by_cases et : t = p.val
        · exact Or.inl ⟨tk, Or.inl et⟩
        rcases cover ⟨tk, et⟩ with tu | tv
        · exact Or.inl ⟨tk, Or.inr tu⟩
        · exact Or.inr ⟨tk, Or.inr tv⟩
      have e : ∀ t ∈ A, t ∈ B → t = p.val := by
        rintro t ⟨tk, et | tu⟩ ⟨_, ft | tv⟩
        · exact et
        · exact et
        · exact ft
        · exact d t tk tu tv
      have ap : p.val ∈ A := ⟨pk, Or.inl rfl⟩
      exact ⟨A, B, side_connected hc.2 ca cb inter_subset_left c ap e, ca, cb,
        inter_subset_left, inter_subset_left, c, ⟨ha, Or.inr au⟩,
        fun ab => pa (e a ⟨ha, Or.inr au⟩ ab), ap, ⟨pk, Or.inl rfl⟩, e,
        z, ⟨zk, Or.inr zv⟩, fun az => zn (e z az ⟨zk, Or.inr zv⟩)⟩
    rcases cov ⟨ha, pa⟩ with au | av
    · exact make u v hu hv cov sep au ⟨y, hy, yv⟩
    · exact make v u hv hu (by rwa [union_comm]) (fun z h s t => sep z h t s) av ⟨x, hx, xu⟩
  choose A B conn ca cb ak bk cover aa ab ap bp eqp more using split
  let r : I → I → Prop := fun p q => q.val ∈ B p
  have avoid : ∀ p q : I, q.val ∉ A p → ∀ x ∈ A p, x ∉ B q := by
    intro p q nq x hx bx
    obtain ⟨z, za, zu, zv⟩ := isPreconnected_closed_iff.mp (conn p) _ _ (ca q) (cb q)
      ((ak p).trans (cover q)) ⟨a, aa p, aa q⟩ ⟨x, hx, bx⟩
    exact nq (eqp q z zu zv ▸ za)
  have nest : ∀ {p q : I}, r p q → B q ⊆ B p := by
    intro p q h
    by_cases g : q.val ∈ A p
    · have e : q = p := Subtype.ext (eqp p _ g h)
      rw [e]
    · intro x hx
      exact ((cover p) (bk q hx)).resolve_left fun ax => avoid p q g x ax hx
  have bound : ∀ c : Set I, IsChain r c → c.Nonempty → ∃ q, ∀ p ∈ c, r p q := by
    intro c chain ne
    letI : Nonempty c := ne.to_subtype
    have dir : Directed (· ⊇ ·) (fun i : c => B i.val) := by
      intro i j
      by_cases e : i.val = j.val
      · exact ⟨j, (congrArg B e).symm.subset, Subset.rfl⟩
      rcases chain i.property j.property e with ij | ji
      · exact ⟨j, nest ij, Subset.rfl⟩
      · exact ⟨i, Subset.rfl, nest ji⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun i : c => B i.val) dir (fun i => ⟨_, bp i.val⟩)
      (fun i => hk.of_isClosed_subset (cb i.val) (bk i.val)) (fun i => cb i.val)
    obtain ⟨i, hi⟩ := ne
    have xi : x ∈ B i := mem_iInter.mp hx ⟨i, hi⟩
    have xa : x ≠ a := fun e => ab i (e ▸ xi)
    exact ⟨⟨x, bk i xi, xa⟩, fun p hp => mem_iInter.mp hx ⟨p, hp⟩⟩
  obtain ⟨p, maxp⟩ := exists_maximal_of_nonempty_chains_bounded bound
    (fun h g => nest h g)
  obtain ⟨x, hx, nx⟩ := more p
  have xa : x ≠ a := fun e => ab p (e ▸ hx)
  let q : I := ⟨x, bk p hx, xa⟩
  exact avoid p q nx _ (ap p) (maxp q hx)
