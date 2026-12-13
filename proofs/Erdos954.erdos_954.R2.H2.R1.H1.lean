import OMAReductions.R_Erdos954_erdos_954_R2_H2_R1

open Finset Erdos954

private theorem stable (n i : ℕ) (h : i ≤ n+1) : rosenAux n i = rosen i := by
  unfold rosen
  induction n generalizing i with
  | zero =>
    interval_cases i <;> simp [rosenAux]
  | succ n ih =>
    by_cases e : i = n+2
    · subst i
      rw [show rosenAux (n+2) (n+2) = rosenAux (n+1) (n+2) by rw [rosenAux]; simp]
    · rw [rosenAux]
      simp only [if_neg e]
      exact ih i (by omega)

private theorem greedy (k : ℕ) :
    IsLeast {t : ℕ | pairCount rosen k t < t} (rosen (k+1)) := by
  cases k with
  | zero =>
    rw [rosen_one]
    refine ⟨by decide, ?_⟩
    intro t ht
    change pairCount rosen 0 t < t at ht
    omega
  | succ k =>
    have eq : pairCount (rosenAux k) (k+1) = pairCount rosen (k+1) := by
      funext t
      unfold pairCount
      congr 1
      apply filter_congr
      intro p hp
      simp only [mem_product, mem_range] at hp
      rw [stable k p.1 (by omega), stable k p.2 (by omega)]
    rw [← stable (k+1) (k+2) le_rfl, rosenAux]
    simp only [if_true, eq]
    refine ⟨Nat.sInf_mem ?_, fun _ ht => Nat.sInf_le ht⟩
    refine ⟨(k+2)*(k+2)+1, ?_⟩
    change pairCount rosen (k+1) ((k+2)*(k+2)+1) < (k+2)*(k+2)+1
    unfold pairCount
    apply Nat.lt_succ_of_le
    exact (card_filter_le _ _).trans (by simp)

private theorem increasing : StrictMono rosen := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simp [rosen_zero, rosen_one]
  | succ k =>
    let a := rosen (k+1)
    let b := rosen (k+1+1)
    have hb : pairCount rosen (k+1) b < b := (greedy (k+1)).1
    have ha : a ≤ b := by
      apply (greedy k).2
      change pairCount rosen k b < b
      refine lt_of_le_of_lt (card_le_card ?_) hb
      intro p hp
      simp only [mem_filter, mem_product, mem_range] at *
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    have pos : 0 < a := Nat.zero_lt_of_lt (show pairCount rosen k a < a from (greedy k).1)
    have low : a-1 ≤ pairCount rosen k (a-1) := by
      by_contra! h
      have : a ≤ a-1 := (greedy k).2 h
      omega
    have more : pairCount rosen k (a-1) < pairCount rosen (k+1) b := by
      apply card_lt_card
      constructor
      · intro p hp
        simp only [mem_filter, mem_product, mem_range] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, hp.2.1, hp.2.2.1, by omega⟩
      · intro sub
        have bad := sub (x := (0,k+1)) (by simp [rosen_zero, show rosen (k+1) ≤ b from ha])
        simp at bad
    change a < b
    omega

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R2_H2_R1.H1 := by
  refine ⟨increasing, fun k => ⟨greedy k, ?_⟩⟩
  intro t hk ht
  let s := ((range (t+1) ×ˢ range (t+1)).filter (fun p : ℕ × ℕ =>
        0 < p.1 ∧ p.1 ≤ p.2 ∧ rosen p.1+rosen p.2 ≤ t))
  let z := (range k).image (fun j => (0,j+1))
  have dz : Disjoint s z := by
    simp [Finset.disjoint_left, s, z]
    intros; omega
  have cz : z.card = k := by
    unfold z
    rw [card_image_of_injective, card_range]
    intro i j h
    simpa using h
  change pairCount rosen k t = s.card + k
  rw [← card_union_of_disjoint dz |>.trans (congrArg (s.card + ·) cz)]
  unfold pairCount
  congr 1
  ext ⟨i,j⟩
  simp only [s,z,mem_union,mem_filter,mem_product,mem_range,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,hj⟩,hij,hj',hs⟩
    by_cases h : i = 0
    · exact Or.inr ⟨j-1,by omega,h.symm,by omega⟩
    · have hkt : k ≤ rosen k := increasing.id_le k
      exact Or.inl ⟨⟨by omega,by omega⟩,by omega,hij,hs⟩
  · rintro (⟨_,hi,hij,hs⟩ | ⟨l,hl,rfl,rfl⟩)
    · have hj : j < k+1 := increasing.lt_iff_lt.mp (by omega)
      exact ⟨⟨by omega,hj⟩,hij,by omega,hs⟩
    · have h := (increasing.monotone (show l+1 ≤ k by omega)).trans hk
      simp [rosen_zero,h,hl]
