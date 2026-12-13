import OMAReductions.R_Erdos714_erdos_714_R2_H2_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos714_erdos_714_R2_H2_R1.H1 := by
  classical
  intro r m n hr hn E clean
  let L : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  let R : Fin m → Fin n := fun i => ⟨m + i.val, by omega⟩
  have li : Function.Injective L := by
    intro i j h
    apply Fin.ext
    simpa [L] using h
  have ri : Function.Injective R := by
    intro i j h
    apply Fin.ext
    simpa [R] using h
  have sep (i j : Fin m) : L i ≠ R j := by
    simp only [L, R, ne_eq, Fin.mk.injEq]
    omega
  let edge (p : Fin m × Fin m) := s(L p.1, R p.2)
  let G := fromEdgeSet (↑(E.image edge) : Set (Sym2 (Fin n)))
  have count : E.card ≤ G.edgeFinset.card := by
    apply card_le_card_of_injOn edge
    · intro p hp
      exact mem_edgeFinset.mpr ⟨mem_image_of_mem edge hp, sep _ _⟩
    · intro p _ q _ h
      rcases Sym2.eq_iff.mp h with h | h
      · exact Prod.ext (li h.1) (ri h.2)
      · exact (sep _ _ h.1).elim
  have orient {x y : Fin n} (h : G.Adj x y) :
      ∃ a b, (a,b) ∈ E ∧ ((L a = x ∧ R b = y) ∨ (L a = y ∧ R b = x)) := by
    obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp h.1
    exact ⟨a,b,hab,Sym2.eq_iff.mp he⟩
  let z : Fin r := ⟨0, by omega⟩
  have impossible (u v : Fin r → Fin n) (hu : Function.Injective u)
      (hv : Function.Injective v) (adj : ∀ i j, G.Adj (u i) (v j))
      (b : Fin m) (hb : R b = v z) : False := by
    have rows (i : Fin r) : ∃ a, L a = u i := by
      obtain ⟨a,c,_,h|h⟩ := orient (adj i z)
      · exact ⟨a,h.1⟩
      · exact (sep a b (h.1.trans hb.symm)).elim
    choose A ha using rows
    have cols (j : Fin r) : ∃ c, R c = v j := by
      obtain ⟨a,c,_,h|h⟩ := orient (adj z j)
      · exact ⟨c,h.2⟩
      · exact (sep (A z) c ((ha z).trans h.2.symm)).elim
    choose B hc using cols
    have ia : Function.Injective A := fun i j h =>
      hu ((ha i).symm.trans ((congrArg L h).trans (ha j)))
    have ib : Function.Injective B := fun i j h =>
      hv ((hc i).symm.trans ((congrArg R h).trans (hc j)))
    apply clean (univ.image A) (univ.image B)
      (by rw [card_image_of_injective _ ia]; simp)
      (by rw [card_image_of_injective _ ib]; simp)
    rintro ⟨a,c⟩ hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨i,_,hi⟩ := mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := mem_image.mp h₂
    obtain ⟨x,y,hxy,h|h⟩ := orient (adj i j)
    · have hx := (li (h.1.trans (ha i).symm)).trans hi
      have hy := (ri (h.2.trans (hc j).symm)).trans hj
      exact (congrArg₂ Prod.mk hx hy) ▸ hxy
    · exact (sep x (B j) (h.1.trans (hc j).symm)).elim
  have free : (completeBipartiteGraph (Fin r) (Fin r)).Free G := by
    rintro ⟨f⟩
    let u : Fin r → Fin n := fun i => f (.inl i)
    let v : Fin r → Fin n := fun j => f (.inr j)
    have hu : Function.Injective u := f.injective.comp Sum.inl_injective
    have hv : Function.Injective v := f.injective.comp Sum.inr_injective
    have adj (i j : Fin r) : G.Adj (u i) (v j) :=
      f.toHom.map_adj (by simp)
    obtain ⟨a,b,_,h|h⟩ := orient (adj z z)
    · exact impossible u v hu hv adj b h.2
    · exact impossible v u hv hu (fun i j => (adj j i).symm) b h.2
  have bound := card_edgeFinset_le_extremalNumber free
  rw [Fintype.card_fin] at bound
  apply le_trans _ bound
  convert! count using 2
  ext e
  simp only [mem_edgeFinset]
