import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro p a i d hi h
  have hp : 0 < p := by omega
  rw [pow_succ', Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
  calc
    p * p ^ d ≤ p * (2 * (a % p ^ d)) := Nat.mul_le_mul_left p h
    _ = 2 * (p * (a % p ^ d)) := by ring
    _ ≤ 2 * (i + p * (a % p ^ d)) := by omega
