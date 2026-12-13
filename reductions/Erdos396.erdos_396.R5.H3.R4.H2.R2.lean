import OMAReductions.R_Erdos396_erdos_396_R5_H3_R4

/-!
Split the carry problem into a marginal estimate and a lower bound on correlations.
Work at exact powers T = Y^(u+2). Only the marginal estimate needs to hold
eventually. The correlation estimate may select an unbounded subsequence.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R2

open Finset

open scoped Classical

/-- One carry suffices, by Kummer's theorem. -/
def H1 : Prop :=
  ∀ n p r : ℕ, p.Prime → 0 < r → p ^ r ≤ 2 * (n % p ^ r) → p ∣ n.centralBinom

/-- A uniform lower density for each individual linear form. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ B u : ℕ, 3 ≤ B → k < B → 2 ≤ u →
    ∃ L : ℕ, ∀ Y : ℕ, L ≤ Y → ∀ i : ℕ, i ≤ k →
      let T := Y ^ (u + 2)
      let M := B.factorial ^ ((k + 1) ^ 2)
      let P := fun (i t : ℕ) =>
        let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → Y < p → p ∣ n - i →
          ∃ r : ℕ, 0 < r ∧ p ^ r ≤ 2 * (n % p ^ r)
      T ≤ a * ((range T).filter (P i)).card

/-- Along arbitrarily large scales, the intersection has at least 1/d
of its independent prediction. This gives no absolute lower density. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ B u : ℕ, 3 ≤ B → k < B → 2 ≤ u →
    ∀ L : ℕ, ∃ Y : ℕ, L ≤ Y ∧ ∀ i : ℕ, i ≤ k →
      let T := Y ^ (u + 2)
      let M := B.factorial ^ ((k + 1) ^ 2)
      let P := fun (i t : ℕ) =>
        let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → Y < p → p ∣ n - i →
          ∃ r : ℕ, 0 < r ∧ p ^ r ≤ 2 * (n % p ^ r)
      let A := fun j : ℕ => (range T).filter fun t => ∀ l : ℕ, l < j → P l t
      (A i).card * ((range T).filter (P i)).card ≤
        d * (A (i + 1)).card * T

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R5_H3_R4.H2 := by
  intro carry marginal corr k
  obtain ⟨a, ha, hm⟩ := marginal k
  obtain ⟨d, hd, hc⟩ := corr k
  let c := (a * d) ^ (k + 1) + 1
  have hcp : 0 < c := Nat.succ_pos _
  refine ⟨c, hcp, ?_⟩
  intro B hB hk u hu
  let M := B.factorial ^ ((k + 1) ^ 2)
  let N := 64 * c ^ 2 * (k + 1) ^ 2 * M + 16 * c * (k + 1)
  obtain ⟨L, hL⟩ := hm B u hB hk hu
  obtain ⟨Y, hY, hcorr⟩ := hc B u hB hk hu (L + N + 1)
  let T := Y ^ (u + 2)
  have hYT : Y ≤ T := Nat.le_self_pow (by omega) Y
  have ht : 0 < T := by omega
  let P := fun (i t : ℕ) =>
        let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → Y < p → p ∣ n - i →
          ∃ r : ℕ, 0 < r ∧ p ^ r ≤ 2 * (n % p ^ r)
  let A := fun j : ℕ => (range T).filter fun t => ∀ l : ℕ, l < j → P l t
  have bound : ∀ j : ℕ, j ≤ k + 1 → T ≤ (a * d) ^ j * (A j).card := by
    intro j
    induction j with
    | zero => simp [A]
    | succ j ih =>
      intro hj
      have hjk : j ≤ k := by omega
      have hs : T ≤ a * ((range T).filter (P j)).card := hL Y (by omega) j hjk
      have hstep : (A j).card ≤ a * d * (A (j+1)).card := by
        apply Nat.le_of_mul_le_mul_right _ ht
        calc
          _ ≤ (A j).card * (a * ((range T).filter (P j)).card) :=
            Nat.mul_le_mul_left _ hs
          _ = a * ((A j).card * ((range T).filter (P j)).card) := by ring
          _ ≤ a * (d * (A (j+1)).card * T) :=
            Nat.mul_le_mul_left _ (hcorr j hjk)
          _ = _ := by ring
      rw [pow_succ, mul_assoc]
      exact (ih (by omega)).trans (Nat.mul_le_mul_left _ hstep)
  let G := A (k + 1)
  have hb : T ≤ (a * d) ^ (k + 1) * G.card := bound _ le_rfl
  have hg : 0 < G.card := Nat.pos_of_mul_pos_left (ht.trans_le hb)
  refine ⟨T, Y, ht, le_rfl, show N ≤ T by omega, G, ?_, ?_, ?_⟩
  · intro t ht'
    exact (mem_filter.mp ht').1
  · apply (Nat.div_lt_iff_lt_mul hcp).mpr
    rw [mul_comm, show c = (a * d) ^ (k + 1) + 1 from rfl, add_mul, one_mul]
    omega
  · intro t ht' p hp hyp n hdiv
    obtain ⟨i, hi, hpi⟩ := OMA.R_Erdos396_erdos_396_R5.exists_shift_dvd hp hdiv
    obtain ⟨r, hr, hcarry⟩ :=
      (mem_filter.mp ht').2 i (by omega) p hp hyp hpi
    exact carry n p r hp hr hcarry

end OMA.R_Erdos396_erdos_396_R5_H3_R4_H2_R2
