import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H2_R13

/-- Elementary sieve. Each Fermat number has a prime factor outside the
allowed class by reduction modulo three. Pairwise coprimality forces
different indices to use different prime divisors of c. -/
def H1 : Prop := ∀ c : ℕ, 0 < c → (({k : ℕ | ∃ (j : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p % 6 = 1) ∧
    2 ^ (2 ^ k) + 1 ∣ 2 ^ j * c * ∏ p ∈ T, p})).Finite

/-- One-variable orbit problem on a fixed dyadic stratum. There is no
choice of primes, squarefreeness test or unknown stopping time. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → ¬ 3 ∣ c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k ∈ ({k : ℕ | ∃ (j : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p % 6 = 1) ∧
    2 ^ (2 ^ k) + 1 ∣ 2 ^ j * c * ∏ p ∈ T, p}), {a : ℕ | (∃ m : ℕ, Odd m ∧ a = 2 ^ k * m) ∧
      (fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ (2 ^ (a + 1) * c) ∧ p % 6 = 1).sup id)^[a + 1] ((1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))) =
        2 ^ (a + 1) * c}.Finite

lemma forced {v x : ℕ} {S : Finset ℕ} (hx : 0 < x) (hs : S.Nonempty)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ v ∧ 7 ≤ p ∧ p % 6 = 1)
    (he : x * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p) :
    (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id = S.max' hs := by
  have hd := max_dvd_denominator hs
    (fun p h => ⟨(hp p h).1, by have := (hp p h).2.2.1; omega⟩) he
  have hm := hp _ (S.max'_mem hs)
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    obtain ⟨hq, hnv, _⟩ := mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hq
    have hdq : q ∣ v * ∏ p ∈ S, p := he ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hq) _
    obtain ⟨p, hps, hqp⟩ := prime_dvd_finset_prod hpr ((hpr.dvd_mul.mp hdq).resolve_left hnv)
    exact (Nat.le_of_dvd (hp p hps).1.pos hqp).trans (S.le_max' p hps)
  · exact Finset.le_sup (f := id) (mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hm.1, hd, hx.ne'⟩, hm.2.1, hm.2.2.2⟩)

lemma orbit {v : ℕ} (n x : ℕ) (S : Finset ℕ) (hx : 0 < x)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ v ∧ 7 ≤ p ∧ p % 6 = 1)
    (he : x * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p)
    (hn : S.card ≤ n) : ((fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id))^[n] x = v := by
  induction n generalizing x S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    subst S
    simpa using he
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simp at he
      subst x
      have hf : v.primeFactors.filter (fun p => ¬ p ∣ v ∧ p % 6 = 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp'
        obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hp'
        exact h₂ (Nat.dvd_of_mem_primeFactors h₁)
      have ha : (fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id) v = v := by simp [hf]
      exact Function.iterate_fixed ha (n+1) |> fun heq => by rw [Function.iterate_succ_apply] at heq; exact heq
    let p := S.max' h
    have hm : p ∈ S := S.max'_mem h
    have hd : p ∣ x := max_dvd_denominator h
      (fun q hq => ⟨(hp q hq).1, by have := (hp q hq).2.2.1; omega⟩) he
    refine ih ((fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id) x) (S.erase p) (Nat.add_pos_left hx _)
      (fun q hq => hp q (mem_of_mem_erase hq)) ?_ (by rw [card_erase_of_mem hm]; omega)
    have ha : (fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id) x * p = x * (1 + p) := by
      dsimp only
      rw [forced hx h hp he, add_mul, Nat.div_mul_cancel hd]
      ring
    apply Nat.eq_of_mul_eq_mul_right (hp p hm).1.pos
    calc
      _ = ((fun x : ℕ => x + x / (x.primeFactors.filter fun p => ¬ p ∣ v ∧ p % 6 = 1).sup id) x * p) * ∏ q ∈ S.erase p, (1 + q) := by ring
      _ = x * ∏ q ∈ S, (1 + q) := by
        rw [ha, mul_assoc, Finset.mul_prod_erase S (fun q => 1 + q) hm]
      _ = _ := by
        rw [he, mul_assoc, mul_comm (∏ q ∈ S.erase p, q) p,
          Finset.mul_prod_erase S (fun q => q) hm]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H3 := by
  intro sieve bound c hc h3 hc'
  refine ((sieve c hc.pos).biUnion (bound c hc h3 hc')).subset ?_
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  obtain ⟨_,ha,S,_,_,hp,hb,he⟩ := ha
  obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd (show a ≠ 0 by omega)
  have hu := u_split_eq (a := a) (by omega) hc
  dsimp only at he hu
  rw [hu, show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by ring] at he
  have hi : k ∈ ({k : ℕ | ∃ (j : ℕ) (T : Finset ℕ), (∀ p ∈ T, p.Prime ∧ p % 6 = 1) ∧
    2 ^ (2 ^ k) + 1 ∣ 2 ^ j * c * ∏ p ∈ T, p}) := by
    refine ⟨a+1,S,fun p h => ⟨(hp p h).1,(hp p h).2.2.2⟩,?_⟩
    rw [← he]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [hk, pow_mul, add_comm 1]
    simpa using hm.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  refine Set.mem_iUnion₂.mpr ⟨k,hi,⟨m,hm,hk⟩,?_⟩
  refine orbit _ _ S (mul_pos (by positivity) (Finset.prod_pos fun _ _ => by positivity)) ?_ he ?_
  · intro p h
    obtain ⟨hpr,hn,h7,h6⟩ := hp p h
    refine ⟨hpr,?_,h7,h6⟩
    rw [← show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by ring]
    intro hd
    exact (show ¬ p ∣ 2 from fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
      ((hpr.dvd_mul.mp hd).resolve_right hn)
  · apply le_trans _ hb
    calc
      S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p h =>
        Nat.prime_two.factorization_pos_of_dvd (by omega) (by have := (hp p h).2.2.2; omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R13_H3_R2
