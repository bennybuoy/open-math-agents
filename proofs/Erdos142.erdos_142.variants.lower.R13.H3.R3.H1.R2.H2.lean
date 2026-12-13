import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R2.H2 := by
  intro p hp N _ A
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let hits (x : ZMod p) := ((Icc 1 N).filter (fun j : ℕ => x + j ∈ A)).card
  have col (j : ℕ) : (∑ x : ZMod p, if x + j ∈ A then 1 else 0) = A.card := by
    calc
      _ = ∑ x : ZMod p, if x ∈ A then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (j : ZMod p)) (fun x => if x ∈ A then 1 else (0 : ℕ))
      _ = A.card := by simp
  have total : (∑ x : ZMod p, hits x) = A.card * N := by
    simp only [hits, card_filter]
    rw [sum_comm]
    simp [col, mul_comm]
  by_contra! h
  have bad : (∑ x : ZMod p, hits x * p) < ∑ _x : ZMod p, A.card * N :=
    sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x)
  rw [← sum_mul, total, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm p] at bad
  exact (lt_irrefl _ bad)
