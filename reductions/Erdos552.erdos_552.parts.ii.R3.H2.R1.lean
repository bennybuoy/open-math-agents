import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3

/-!
At order t², an average degree strictly below t - k - 1 forces a vertex
with at least t² - (t - k - 1) nonneighbors. This choice of star size
leaves room for rounding the square root down to t - 1.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1

open SimpleGraph

/-- Count degrees when the complement contains no star with n leaves.
Each vertex has at most n - 1 nonneighbors other than itself. -/
def H1 : Prop :=
  ∀ (N n : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    ¬ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ →
    N * (N - n) ≤ ∑ v, G.degree v

/-- Extremal edge deficit along square orders, measured in units of the
number of vertices. The degree sum counts each edge twice. -/
def H2 : Prop :=
  ∀ (b L : ℕ), ∃ t : ℕ, L < t ∧
    ∀ (G : SimpleGraph (Fin (t ^ 2))) [DecidableRel G.Adj],
      ¬ (cycleGraph 4).IsContained G →
      (∑ v, G.degree v) < t ^ 2 * (t - b)

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R3.H2 := by
  classical
  intro hstar hedge k
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨t, ht, hG⟩ := hedge (k + 1) (m + k + 2)
  let n := t ^ 2 - (t - (k + 1))
  have hs : 2 * t ≤ t ^ 2 := by nlinarith
  have hn : m < n := by unfold n; omega
  refine ⟨n, ?_, hn⟩
  have hr : graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin 1) (Fin n)) ≤ t ^ 2 := by
    unfold graphRamsey
    apply Nat.sInf_le
    intro G
    by_cases hc : (cycleGraph 4).IsContained G
    · exact Or.inl hc
    right
    by_contra h
    have hl := hstar (t ^ 2) n G h
    have he : t ^ 2 - n = t - (k + 1) := by unfold n; omega
    rw [he] at hl
    exact (hG G hc).not_ge hl
  change (graphRamsey (cycleGraph 4)
    (completeBipartiteGraph (Fin 1) (Fin n)) + k - n) ^ 2 ≤ n
  have ht' : (t - 1) ^ 2 ≤ n := by
    have e : t - 1 + 1 = t := by omega
    have e' : t ^ 2 = (t - 1) ^ 2 + 2 * (t - 1) + 1 := by
      calc
        _ = (t - 1 + 1) ^ 2 := by rw [e]
        _ = _ := by ring
    unfold n
    omega
  have hnDef : n = t ^ 2 - (t - (k + 1)) := rfl
  apply le_trans _ ht'
  apply Nat.pow_le_pow_left
  omega

end OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1
