import OMAReductions.R_Erdos885_erdos_885_R2

/-! Split a sequence with square pair sums into an anchor, rows and columns.
Subtracting the anchor from each row makes every column a square offset. -/

namespace OMA.R_Erdos885_erdos_885_R2_H2_R1

open Erdos885

/-- Arbitrarily long increasing sequences with square sums at distinct indices. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ x : ℕ → ℕ, StrictMono x ∧
    ∀ i j : ℕ, i < j → j ≤ m → ∃ t : ℕ, x i + x j = t ^ 2

/-- The factorization (v-u)(v+u) realizes the gap 2u. -/
def H2 : Prop :=
  ∀ n u v : ℕ, n + u ^ 2 = v ^ 2 → 2 * u ∈ factorDifferenceSet n

theorem main : H1 → H2 → OMA.R_Erdos885_erdos_885_R2.H2 := by
  intro hs hf k hk _
  obtain ⟨x, hx, sq⟩ := hs (2 * k + 2)
  let row := fun i : ℕ => x (i + 1) - x 0
  have pos (i : ℕ) : 1 ≤ row i := Nat.sub_pos_of_lt (hx (Nat.zero_lt_succ i))
  have mono : StrictMono row := by
    intro i j hij
    have ha : x 0 < x (i + 1) := hx (Nat.zero_lt_succ i)
    have hb : x (i + 1) < x (j + 1) := hx (Nat.succ_lt_succ hij)
    unfold row
    omega
  let col := fun j : ℕ => k + 2 + j
  have roots (j : ℕ) (hj : j < k + 1) : ∃ u : ℕ, x 0 + x (col j) = u ^ 2 :=
    sq 0 (col j) (by unfold col; omega) (by unfold col; omega)
  choose! u hu using roots
  let I := Finset.range (k + 1)
  let N := I.image row
  let D := I.image (fun j => 2 * u j)
  have dc : D.card = k + 1 := by
    unfold D
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    have he' : u i = u j := by dsimp at he; omega
    have hi' := hu i (Finset.mem_range.mp hi)
    have hj' := hu j (Finset.mem_range.mp hj)
    rw [he'] at hi'
    have e := hx.injective (Nat.add_left_cancel (hi'.trans hj'.symm))
    unfold col at e
    omega
  refine ⟨N, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact pos i
  · exact (Finset.card_image_of_injective I mono.injective).trans (Finset.card_range _)
  · have hzero : row 0 ∈ N := Finset.mem_image.mpr ⟨0, by simp [I], rfl⟩
    have fin : (⋂ n ∈ N, factorDifferenceSet n).Finite :=
      (factorDifferenceSet_finite (pos 0)).subset (Set.iInter₂_subset _ hzero)
    calc
      k + 1 = (D : Set ℕ).ncard := by rw [Set.ncard_coe_finset, dc]
      _ ≤ _ := Set.ncard_le_ncard (by
        intro d hd
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
        simp only [Set.mem_iInter]
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        have hi' := Finset.mem_range.mp hi
        have hj' := Finset.mem_range.mp hj
        obtain ⟨v, hv⟩ := sq (i + 1) (col j) (by unfold col; omega) (by unfold col; omega)
        apply hf _ _ v
        rw [← hu j hj', ← hv]
        have ha : x 0 < x (i + 1) := hx (Nat.zero_lt_succ i)
        unfold row
        omega) fin

end OMA.R_Erdos885_erdos_885_R2_H2_R1
