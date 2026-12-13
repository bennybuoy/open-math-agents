import OMAReductions.R_Erdos107_erdos_107_R2_H2_R3

open Finset Filter Topology

namespace OMA.R_Erdos107_erdos_107_R2_H2_R3_H2_R1

variable {N : ℕ}

/-- The seventeen-point hexagon case, allowing unused indices. -/
def H1 : Prop :=
  ∀ (N : ℕ) (Q : Fin N → ℚ × ℚ),
  let det := fun (P : Fin N → ℝ × ℝ) (i j k : Fin N) =>
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  let Poly := fun (P : Fin N → ℝ × ℝ) (S : Finset (Fin N)) =>
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < det P a b c) = decide (0 < det P a b d) ∧
      decide (0 < det P a c d) = decide (0 < det P b c d)
  let liftQ := fun (Q : Fin N → ℚ × ℚ) (i : Fin N) => (((Q i).1 : ℝ), ((Q i).2 : ℝ))
  let P := liftQ Q
  StrictMono (fun i => (P i).1) →
  (∀ i j k, i < j → j < k → det P i j k ≠ 0) →
  (∀ B : Finset (Fin N), B.card = 9 → ∃ S ⊆ B, S.card = 5 ∧ Poly P S) →
    ∀ A : Finset (Fin N), A.card = 17 →
      ∃ S ⊆ A, S.card = 6 ∧ Poly P S

/-- A transversal bound for the hypergraph of k-gons in the absence of a
(k+1)-gon. The deletion budget leaves exactly the previous threshold or more. -/
def H2 : Prop :=
  ∀ (k : ℕ), 6 ≤ k → ∀ (N : ℕ) (Q : Fin N → ℚ × ℚ),
  let det := fun (P : Fin N → ℝ × ℝ) (i j k : Fin N) =>
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  let Poly := fun (P : Fin N → ℝ × ℝ) (S : Finset (Fin N)) =>
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < det P a b c) = decide (0 < det P a b d) ∧
      decide (0 < det P a c d) = decide (0 < det P b c d)
  let liftQ := fun (Q : Fin N → ℚ × ℚ) (i : Fin N) => (((Q i).1 : ℝ), ((Q i).2 : ℝ))
  let P := liftQ Q
  StrictMono (fun i => (P i).1) →
  (∀ i j k, i < j → j < k → det P i j k ≠ 0) →
  (∀ B : Finset (Fin N), B.card = 9 → ∃ S ⊆ B, S.card = 5 ∧ Poly P S) →
    ∀ A : Finset (Fin N), A.card = 2 ^ (k - 1) + 1 →
      (∀ T ⊆ A, T.card = k + 1 → ¬ Poly P T) →
      ∃ D ⊆ A, D.card ≤ 2 ^ (k - 2) ∧
        ∀ S ⊆ A, S.card = k → Poly P S → (S ∩ D).Nonempty

section

private lemma growth (F : Finset (Fin N) → Prop)
    (base : ∀ A : Finset (Fin N), A.card = 17 → ∃ S ⊆ A, S.card = 6 ∧ F S)
    (step : ∀ k : ℕ, 6 ≤ k → ∀ A : Finset (Fin N), A.card = 2 ^ (k - 1) + 1 →
      (∀ T ⊆ A, T.card = k + 1 → ¬ F T) →
      ∃ D ⊆ A, D.card ≤ 2 ^ (k - 2) ∧ ∀ S ⊆ A, S.card = k → F S → (S ∩ D).Nonempty)
    (n : ℕ) (hn : 6 ≤ n) :
    ∀ A : Finset (Fin N), A.card = 2 ^ (n - 2) + 1 →
      ∃ S ⊆ A, S.card = n ∧ F S := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    intro A ha
    by_contra h
    push Not at h
    rw [show k + 1 - 2 = k - 1 by omega] at ha
    obtain ⟨D, hd, hc, hit⟩ := step k hk A ha h
    rw [show k - 1 = k - 2 + 1 by omega, pow_succ] at ha
    have bound : 2 ^ (k - 2) + 1 ≤ (A \ D).card := by
      rw [card_sdiff_of_subset hd]
      omega
    obtain ⟨B, hb, size⟩ := exists_subset_card_eq bound
    obtain ⟨S, hs, sz, hp⟩ := ih B size
    have sub := hs.trans hb
    obtain ⟨i, hi⟩ := hit S (sub.trans sdiff_subset) sz hp
    exact (mem_sdiff.mp (sub (mem_inter.mp hi).1)).2 (mem_inter.mp hi).2

end

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2_H2_R3.H2 := by
  intro h₁ h₂ n hn P hx ht hl
  let N := 2 ^ (n - 2) + 1
  let det := fun (P : Fin N → ℝ × ℝ) (i j k : Fin N) =>
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
    ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  let Poly := fun (P : Fin N → ℝ × ℝ) (S : Finset (Fin N)) =>
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < det P a b c) = decide (0 < det P a b d) ∧
      decide (0 < det P a c d) = decide (0 < det P b c d)
  let liftQ := fun (Q : Fin N → ℚ × ℚ) (i : Fin N) => (((Q i).1 : ℝ), ((Q i).2 : ℝ))
  have hr : StrictMono (fun i => (P i).1) ∧
      ∀ i j k, i < j → j < k → det P i j k ≠ 0 := ⟨hx, ht⟩
  have hx : ∀ᶠ R : Fin N → ℝ × ℝ in 𝓝 P, StrictMono (fun i => (R i).1) := by
    unfold StrictMono
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => ?_
    have ci : Continuous (fun R : Fin N → ℝ × ℝ => (R i).1) := by fun_prop
    have cj : Continuous (fun R : Fin N → ℝ × ℝ => (R j).1) := by fun_prop
    exact (isOpen_lt ci cj).eventually_mem (x := P) (hr.1 hij)
  have ht : ∀ᶠ R in 𝓝 P, ∀ i j k, i < j → j < k →
      det R i j k ≠ 0 ∧ decide (0 < det P i j k) = decide (0 < det R i j k) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun hij =>
      eventually_all.mpr fun hjk => ?_
    have ct : Continuous (fun R => det R i j k) := by unfold det; fun_prop
    rcases (hr.2 i j k hij hjk).lt_or_gt with h | h
    · filter_upwards [(isOpen_lt ct (continuous_const (y := (0 : ℝ)))).eventually_mem h] with R hR
      change det R i j k < 0 at hR
      exact ⟨hR.ne, by simp [h.not_gt, hR.not_gt]⟩
    · filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) ct).eventually_mem h] with R hR
      change 0 < det R i j k at hR
      exact ⟨hR.ne', by simp [h, hR]⟩
  have dr : DenseRange (liftQ) :=
    DenseRange.piMap (X := fun _ : Fin N => ℚ × ℚ) (Y := fun _ => ℝ × ℝ)
      (f := fun _ => Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ)))
      (fun _ => Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  obtain ⟨Q, hm, hs⟩ := dr.mem_nhds (hx.and ht)
  have he : ∀ S, Poly P S ↔ Poly (liftQ Q) S := by
    intro S
    unfold Poly
    refine forall_congr' fun a => forall_congr' fun _ => forall_congr' fun b =>
      forall_congr' fun _ => forall_congr' fun c => forall_congr' fun _ =>
      forall_congr' fun d => forall_congr' fun _ => forall_congr' fun u =>
      forall_congr' fun v => forall_congr' fun w => ?_
    rw [(hs a b c u v).2, (hs a b d u (v.trans w)).2,
      (hs a c d (u.trans v) w).2, (hs b c d v w).2]
  have hg : ∀ i j k, i < j → j < k → det (liftQ Q) i j k ≠ 0 :=
    fun i j k u v => (hs i j k u v).1
  have hq : ∀ B : Finset (Fin N), B.card = 9 → ∃ S ⊆ B, S.card = 5 ∧ Poly (liftQ Q) S := by
    intro A ha
    obtain ⟨S, hs, hc, hp⟩ := hl A ha
    exact ⟨S, hs, hc, (he S).mp hp⟩
  obtain ⟨S, _, hc, hp⟩ := growth (Poly (liftQ Q))
    (h₁ N Q hm hg hq) (fun k hk => h₂ k hk N Q hm hg hq) n hn univ (card_fin _)
  exact ⟨S, hc, (he S).mpr hp⟩

end OMA.R_Erdos107_erdos_107_R2_H2_R3_H2_R1
