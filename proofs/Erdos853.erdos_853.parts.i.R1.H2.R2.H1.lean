import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R2.H1 := by
  intro d
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨fun i => Nat.nth Nat.Prime (d + i), ?_, ?_⟩
  · intro i hi
    exact ⟨Nat.prime_nth_prime _, (Nat.lt_add_of_pos_right (Finset.mem_Ioo.mp hi).1).trans_le
      (hmono.id_le (d + i))⟩
  · intro i _ j _ hij
    exact (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr
      (fun heq => hij (Nat.add_left_cancel (hmono.injective heq)))
