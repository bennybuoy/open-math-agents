import OMAReductions.R_Erdos820_erdos_820_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos820_erdos_820_R1_H2_R2.H1 := by
  intro m x y h
  have hf := congrArg Nat.factorization h
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow] at hf
  apply Prod.ext
  · apply Fin.ext
    simpa using DFunLike.congr_fun hf 2
  · apply Fin.ext
    simpa using DFunLike.congr_fun hf 3
