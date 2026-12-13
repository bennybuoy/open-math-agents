import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1_H2_R2

/-! A digit count summed multiplicatively using the prime factorization of T!. -/
open Finset

namespace DigitBound

def good (p r n : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ r → 2 * (n % p^j) < p^j

open Classical
noncomputable def box (p r b : ℕ) := (range (b*p^r)).filter (good p r)

lemma count (p r b : ℕ) (hp : 2 ≤ p) :
    (box p r b).card ≤ b * ((p+1)/2)^r := by
  induction r with
  | zero => simpa [box] using
      (card_filter_le (range b) (good p 0))
  | succ r ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    rw [← card_range ((p+1)/2), ← card_product]
    apply card_le_card_of_injOn (fun n => (n/p, n%p))
    · intro n hn
      obtain ⟨hn,hg⟩ := mem_filter.mp hn
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega), mul_assoc, ← pow_succ]
        exact mem_range.mp hn
      · intro j hj hjr
        have h := hg (j+1) (by omega) (by omega)
        rw [pow_succ'] at h
        rw [← Nat.mod_mul_right_div_self]
        have e := Nat.div_mul_le_self (n % (p*p^j)) p
        apply Nat.lt_of_mul_lt_mul_right (a := p)
        nlinarith
      · have h := hg 1 le_rfl (by omega)
        rw [pow_one] at h
        change n%p < (p+1)/2
        omega
    · intro x _ y _ h
      have e := Prod.mk.inj h
      simpa [e.1, e.2] using (Nat.mod_add_div x p).symm.trans
        (by rw [e.1, e.2, Nat.mod_add_div] : x%p + p*(x/p) = y)

lemma decay (p r : ℕ) (hp : 2 ≤ p) :
    (r+10)^2 * ((p+1)/2)^r ≤ 100 * p^r := by
  have h : 4*((p+1)/2) ≤ 3*p := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ ((p+1)/2), pow_succ p]
    calc
      _ = ((r+1+10)^2 * ((p+1)/2)) * ((p+1)/2)^r := by ring
      _ ≤ ((r+10)^2 * p) * ((p+1)/2)^r := by
        apply Nat.mul_le_mul_right
        have e : 3*(r+1+10)^2 ≤ 4*(r+10)^2 := by nlinarith [Nat.zero_le r]
        nlinarith [Nat.mul_le_mul_right ((r+1+10)^2) h,
          Nat.mul_le_mul_right p e]
      _ ≤ _ := by
        rw [mul_right_comm, ← mul_assoc 100]
        exact Nat.mul_le_mul_right _ ih


lemma cost (M i A T p r : ℕ) (s : Finset ℕ) (hm : i+2 ≤ M)
    (hp : p.Prime) (hr : 100*(A*2*M) ≤ r)
    (hl : p^(r+1) ≤ T) (hu : T < p^(r+2))
    (hs : ∀ t ∈ s, t < T ∧ p ∣ M*(t+1)-1-i ∧ good p r ((M*(t+1)-1-i)/p)) :
    T^(A*s.card) ≤ p^(T.factorial.factorization p) := by
  have hp2 := hp.two_le
  have pp := hp.pos
  let B := T / p^(r+1)
  have hB : 1 ≤ B := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have e : T ≤ 2*B*p^(r+1) := by
    have h : T < B*p^(r+1)+p^(r+1) := Nat.lt_div_mul_add (by positivity)
    nlinarith [Nat.mul_le_mul_right (p^(r+1)) hB]
  have hc : s.card ≤ (2*M*B)*((p+1)/2)^r := by
    refine le_trans ?_ (count p r (2*M*B) hp2)
    apply card_le_card_of_injOn (fun t => (M*(t+1)-1-i)/p)
    · intro t ht
      obtain ⟨ht',hd,hg⟩ := hs t ht
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hg⟩
      rw [Nat.div_lt_iff_lt_mul pp]
      calc
        _ < M*(t+1) := by rw [mul_add, mul_one]; omega
        _ ≤ M*(2*B*p^(r+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · intro x hx y hy h
      have eq := congrArg (fun z => p*z) h
      dsimp at eq
      rw [Nat.mul_div_cancel' (hs x hx).2.1, Nat.mul_div_cancel' (hs y hy).2.1,
        mul_add, mul_add, mul_one] at eq
      apply Nat.eq_of_mul_eq_mul_left (show 0 < M by omega)
      omega
  refine le_trans (Nat.pow_le_pow_left hu.le _) ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right pp
  calc
    _ ≤ (r+2)*(A*((2*M*B)*((p+1)/2)^r)) := by gcongr
    _ = ((r+2)*(A*2*M)*((p+1)/2)^r)*B := by ring
    _ ≤ p^r * B := by
      apply Nat.mul_le_mul_right
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 by decide)
      rw [← mul_assoc, mul_left_comm 100]
      exact le_trans (Nat.mul_le_mul_right _ (show (r+2)*(100*(A*2*M)) ≤ (r+10)^2 by
        nlinarith)) (decay p r hp2)
    _ ≤ T/p := by
      rw [Nat.le_div_iff_mul_le pp, mul_comm (p^r), mul_assoc, ← pow_succ]
      exact Nat.div_mul_le_self _ _
    _ ≤ _ := by
      rw [Nat.factorization_factorial hp (show Nat.log p T < Nat.log p T + 2 by omega)]
      simpa using (single_le_sum (f := fun j => T/p^j) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p T + 2) by simp))

end DigitBound

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R8_H2_R1_H2_R2.H1
  intro defects small M i A hm
  refine ⟨100*(A*2*M)+1, fun d hd => ⟨2, fun T hT => ?_⟩⟩
  let P := T.factorial.primeFactors.filter fun p => p^d ≤ T
  let S := fun p : ℕ => (range T).filter fun t => p ∈ defects (M*(t+1)-1-i)
  have sub : small M i d T ⊆ P.biUnion S := by
    intro t ht
    obtain ⟨ht, p, h⟩ := mem_filter.mp ht
    obtain ⟨hf,hle⟩ := mem_filter.mp h
    have hp := (Nat.mem_primeFactors.mp (mem_filter.mp hf).1).1
    have hpt : p ≤ T := le_trans (by
      simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ d by omega)) hle
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,Nat.dvd_factorial hp.pos hpt,Nat.factorial_ne_zero _⟩,hle⟩, mem_filter.mpr ⟨ht,hf⟩⟩
  apply le_trans (Nat.mul_le_mul_left A ((card_le_card sub).trans card_biUnion_le))
  rw [mul_sum, ← Nat.pow_le_pow_iff_right (show 1 < T by omega), ← prod_pow_eq_pow_sum]
  refine le_trans ?_ (Nat.factorial_le_pow T)
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero T)]
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le (filter_subset (fun p : ℕ => p^d ≤ T) T.factorial.primeFactors)
    (fun _ _ => Nat.zero_le _) (fun p h _ =>
      Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp h).1.pos))
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  obtain ⟨hp,hle⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primeFactors.mp hp).1
  have hl := Nat.le_log_of_pow_le pr.one_lt hle
  let r := Nat.log p T - 1
  have he : r+1 = Nat.log p T := by unfold r; omega
  apply DigitBound.cost M i A T p r (S p) hm pr (by omega)
    (by rw [he]; exact Nat.pow_log_le_self _ (by omega))
    (by rw [show r+2 = (Nat.log p T).succ by omega]; exact Nat.lt_pow_succ_log_self pr.one_lt _)
  intro t ht
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  obtain ⟨hf,hg⟩ := mem_filter.mp hf
  have dv := (Nat.mem_primeFactors.mp hf).2.1
  refine ⟨mem_range.mp ht,dv,?_⟩
  intro j hj _
  let x := M*(t+1)-1-i
  by_cases h : j ≤ x
  · exact lt_of_not_ge (filter_eq_empty_iff.mp hg (mem_Icc.mpr ⟨hj,h⟩))
  · calc
      _ ≤ p*(x/p) := Nat.mul_le_mul pr.two_le (Nat.mod_le _ _)
      _ = x := Nat.mul_div_cancel' dv
      _ < j := by omega
      _ < 2^j := Nat.lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_left pr.two_le _
