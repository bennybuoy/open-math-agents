import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R6_H3_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R6_H3_R1.H1 := by
  intro s x m hm hx
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hmi := hx i (mem_insert_self i s)
    have hxi : 1 ≤ x i := hm.trans_le hmi
    specialize ih (fun j hj => hx j (mem_insert_of_mem hj))
    have hp : 0 < (2 : ℕ) ^ s.card := by positivity
    have hc : (1 + x i) * (m + 2 ^ s.card - 1) ≤
        (m + 2 ^ (s.card + 1) - 1) * x i := by
      have he := Nat.mul_le_mul_left (2 ^ s.card - 1) hxi
      rw [mul_one] at he
      rw [pow_succ, add_mul, one_mul, mul_comm (x i)]
      have hd : m + 2 ^ s.card * 2 - 1 =
          (m + 2 ^ s.card - 1) + (1 + (2 ^ s.card - 1)) := by omega
      rw [hd, add_mul, add_mul, one_mul]
      omega
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, mul_left_comm m]
    exact (Nat.mul_le_mul_left (1 + x i) ih).trans (by
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hc)
