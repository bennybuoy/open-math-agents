import OMAReductions.R_Erdos461_erdos_461_R2

/-!
Reduce the unbounded tail to a finite cyclic covering problem at each length.
A residue is covered if it is a multiple of some divisor of (t-1)! of size
at least t/K. The open estimate asks for positive density in every arc of
length t. A fixed smooth component on covered positions has spacing at
least t/K, so recording the block number costs only a factor K.
-/
namespace OMA.R_Erdos461_erdos_461_R2_H2_R1

open Erdos461 Finset Filter OMA.R_Erdos461_erdos_461_R2

def H1 : Prop :=
  ∀ t m : ℕ, 0 < t → 0 < m → Nat.gcd (t-1).factorial m ∣ smoothComponent t m

theorem factorial_bridge : H1 := by
  intro t m ht hm
  have hs : smoothComponent t m ≠ 0 :=
    (prod_pos_of_forall_prime _ fun x hx =>
      Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)).ne'
  have hd := Nat.gcd_dvd_right (t-1).factorial m
  have hg := (Nat.pos_of_dvd_of_pos hd hm).ne'
  apply (Nat.factorization_le_iff_dvd hg hs).mp
  intro p
  by_cases hp : p.Prime
  · rw [smoothComponent_factorization hp]
    split
    · exact (Nat.factorization_le_iff_dvd hg hm.ne').mpr hd p
    · have h : ¬ p ∣ Nat.gcd (t-1).factorial m := by
        intro he
        have := hp.dvd_factorial.mp (he.trans (Nat.gcd_dvd_left _ _))
        omega
      exact le_of_eq (Nat.factorization_eq_zero_of_not_dvd h)
  · rw [(Nat.factorization_eq_zero_iff _ _).2 (Or.inl hp)]
    exact Nat.zero_le _

def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
    ∀ r : ℕ, r < (t-1).factorial → δ * t ≤ ((((range t).filter fun i => t ≤ K * Nat.gcd (t-1).factorial (r+i+1))).card : ℝ)

lemma spacing {n t K i j : ℕ} (ht : 0 < t) (hij : i < j)
    (hs : smoothComponent t (n+i+1) = smoothComponent t (n+j+1))
    (hi : t ≤ K * smoothComponent t (n+i+1)) :
    K*i/t < K*j/t := by
  have hd (a : ℕ) : smoothComponent t (n+a+1) ∣ n+a+1 :=
    ⟨_, (smoothComponent_mul_roughPart (t := t) (n := n+a+1) (by omega)).symm⟩
  have hj := hd j
  rw [← hs] at hj
  have h := Nat.le_of_dvd (show 0 < n+j+1-(n+i+1) by omega) (Nat.dvd_sub hj (hd i))
  rw [show n+j+1-(n+i+1) = j-i by omega] at h
  have he := hi.trans (Nat.mul_le_mul_left K h)
  rw [Nat.mul_sub] at he
  apply (Nat.le_div_iff_mul_le ht).mpr
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self (K*i) t
  omega

lemma count_bound (bridge : H1) (n t K : ℕ) (ht : 0 < t) (hk : 0 < K) :
    (((range t).filter fun i => t ≤ K * Nat.gcd (t-1).factorial ((n % (t-1).factorial)+i+1))).card ≤ f n t * K := by
  let M := (t-1).factorial
  have large (i : ℕ) (hi : i ∈ ((range t).filter fun i => t ≤ K * Nat.gcd (t-1).factorial ((n % M)+i+1))) :
      t ≤ K * smoothComponent t (n+i+1) := by
    have h : t ≤ K * Nat.gcd M (n%M+i+1) := (mem_filter.mp hi).2
    have e : Nat.gcd M (n+i+1) = Nat.gcd M (n%M+i+1) := by
      rw [show n+i+1 = n%M+i+1 + M*(n/M) by
            have := Nat.mod_add_div n M
            omega, Nat.gcd_add_mul_left_right]
    rw [← e] at h
    have hs : 0 < smoothComponent t (n+i+1) :=
      prod_pos_of_forall_prime _ fun x hx =>
        Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)
    exact h.trans (Nat.mul_le_mul_left K (Nat.le_of_dvd hs (bridge t _ ht (by omega))))
  let W := (Icc (n+1) (n+t)).image (smoothComponent t)
  change _ ≤ W.card * K
  rw [show W.card * K = (W ×ˢ range K).card by simp]
  apply card_le_card_of_injOn (fun i : ℕ => (smoothComponent t (n+i+1), K*i/t))
  · intro i hi
    have hil := mem_range.mp (mem_filter.mp hi).1
    exact mem_product.mpr ⟨mem_image.mpr ⟨n+i+1, mem_Icc.mpr (by omega), rfl⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr (Nat.mul_lt_mul_of_pos_left hil hk))⟩
  · intro i hi j hj he
    obtain ⟨hs, heq⟩ := Prod.mk.inj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((spacing ht h hs (large i hi)).ne heq)
    · exact h
    · exact False.elim ((spacing ht h hs.symm (large j hj)).ne heq.symm)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R2.H2 := by
  rintro hb ⟨K,hk,δ,hδ,hd⟩
  refine ⟨δ / K, by positivity, ?_⟩
  filter_upwards [hd, eventually_ge_atTop 1] with t h ht
  intro n _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < K)]
  refine (h _ (Nat.mod_lt n (Nat.factorial_pos _))).trans ?_
  exact_mod_cast count_bound hb n t K ht hk

end OMA.R_Erdos461_erdos_461_R2_H2_R1
