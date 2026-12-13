import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1

open Polynomial

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R3_H1_R1.H3 := by
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hr := FiniteField.roots_X_pow_card_sub_X (ZMod 17)
  rw [ZMod.card] at hr
  have hs : Splits (X ^ 17 - X : Polynomial (ZMod 17)) := by
    rw [splits_iff_card_roots, hr, ← Finset.card_def, Finset.card_univ, ZMod.card,
      FiniteField.X_pow_card_sub_X_natDegree_eq _ (by decide)]
  have hm : Monic (X ^ 17 - X : Polynomial (ZMod 17)) := by
    apply monic_X_pow_sub
    rw [degree_X]
    norm_num
  have h := hs.eq_prod_roots_of_monic hm
  rw [hr] at h
  exact h.symm
