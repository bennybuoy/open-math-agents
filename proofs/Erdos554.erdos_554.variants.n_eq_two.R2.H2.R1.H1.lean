import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R1

open SimpleGraph

private theorem triangleCopy {V : Type} {G : SimpleGraph V} {x y z : V}
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj x z) :
    (completeGraph (Fin 3)).IsContained G := by
  let v : Fin 3 → V := ![x,y,z]
  have edge : ∀ i j, i ≠ j → G.Adj (v i) (v j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact a | exact b | exact c |
        exact a.symm | exact b.symm | exact c.symm
  refine ⟨⟨⟨v, fun {i j} h => edge i j h.ne⟩, ?_⟩⟩
  intro i j e
  exact by_contra fun h => (edge i j h).ne e

private def limitSize (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => k * limitSize k r + 1

-- In a monochromatic neighbourhood, the colour of the star cannot recur.
private theorem boundedSize {k n : ℕ} (hk : 0 < k)
    (C : TopEdgeLabeling (Fin n) (Fin k))
    (avoid : ¬ ∃ i, (completeGraph (Fin 3)).IsContained (C.labelGraph i))
    (r : ℕ) (t : Finset (Fin k)) (s : Finset (Fin n)) (ht : t.card = r)
    (allowed : ∀ x ∈ s, ∀ y ∈ s, ∀ h : x ≠ y, C.get x y h ∈ t) :
    s.card ≤ limitSize k r := by
  classical
  induction r generalizing t s with
  | zero =>
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra h
    exact (Finset.card_pos.mpr ⟨_, allowed x hx y hy h⟩).ne' ht
  | succ r ih =>
    rw [limitSize]
    by_contra! big
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    let f := fun y => if h : x ≠ y then C.get x y h else ⟨0,hk⟩
    have maps : ∀ y ∈ s.erase x, f y ∈ t := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      simpa [f, ne.symm] using allowed x hx y mem ne.symm
    have le := Finset.card_le_univ t
    rw [Fintype.card_fin] at le
    obtain ⟨i,hi,large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      maps (n := limitSize k r) (by
        rw [Finset.card_erase_of_mem hx]
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (by omega))
    let u := (s.erase x).filter fun y => f y = i
    have star : ∀ y ∈ u, y ∈ s ∧ (C.labelGraph i).Adj x y := by
      intro y hy
      obtain ⟨hy,e⟩ := Finset.mem_filter.mp hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      exact ⟨mem, (TopEdgeLabeling.labelGraph_adj _ _).mpr
        ⟨ne.symm, by simpa [f, ne.symm] using e⟩⟩
    apply large.not_ge
    apply ih (t.erase i) u (by rw [Finset.card_erase_of_mem hi, ht]; omega)
    intro y hy z hz h
    obtain ⟨my,a⟩ := star y hy
    obtain ⟨mz,c⟩ := star z hz
    refine Finset.mem_erase.mpr ⟨fun e => avoid ⟨i, triangleCopy a ?_ c⟩, allowed y my z mz h⟩
    exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨h,e⟩

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R2_H2_R1.H1 := by
  classical
  intro k n hk f sym tri
  let S := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
    ∃ i, (completeGraph (Fin 3)).IsContained (C.labelGraph i)}
  have ex : S.Nonempty := by
    refine ⟨limitSize k k + 1, ?_⟩
    intro C
    by_contra h
    have b := boundedSize hk C h k Finset.univ Finset.univ (by simp) (by simp)
    simp at b
  change n ≤ sInf S
  by_contra! small
  let v := Fin.castLE small.le
  let C : TopEdgeLabeling (Fin (sInf S)) (Fin k) :=
    EdgeLabeling.mk (fun x y _ => f (v x) (v y)) (fun x y _ => sym _ _)
  obtain ⟨i, ⟨p⟩⟩ := (show sInf S ∈ S from Nat.sInf_mem ex) C
  have edge (x y : Fin 3) (h : x ≠ y) :
      v (p x) ≠ v (p y) ∧ f (v (p x)) (v (p y)) = i := by
    obtain ⟨ne,e⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp (p.toHom.map_adj
      (show (completeGraph (Fin 3)).Adj x y from h))
    exact ⟨fun eq => ne (Fin.ext (congrArg (@Fin.val n) eq)), e⟩
  obtain ⟨a,ha⟩ := edge 0 1 (by decide)
  obtain ⟨b,hb⟩ := edge 1 2 (by decide)
  obtain ⟨c,hc⟩ := edge 0 2 (by decide)
  exact tri _ _ _ a b c (ha.trans hb.symm) (hb.trans hc.symm)
