import OMAReductions.R_Erdos396_erdos_396_R3_H2_R5

namespace OMA.R_Erdos396_erdos_396_R3_H2_R5_H2_R2

open Nat Finset

/-- A lower-half digit box can be covered by this many residue classes. -/
def H1 : Prop :=
  ∀ p d : ℕ, ∃ S : Finset ℕ, S.card ≤ ((p+1)/2)^d ∧
    ∀ a : ℕ, (∀ j : ℕ, 2*((a / p^j)%p) < p) →
      ∃ b ∈ S, a ≡ b [MOD p^d]

lemma box_bound : H1 := by
  intro p d
  induction d with
  | zero =>
    refine ⟨{0}, by simp, fun a _ => ⟨0, by simp, ?_⟩⟩
    simp [Nat.ModEq, Nat.mod_one]
  | succ d ih =>
    obtain ⟨S,hs,hc⟩ := ih
    refine ⟨(range ((p+1)/2) ×ˢ S).image (fun z => z.1 + p*z.2), ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product, card_range, _root_.pow_succ']
      exact Nat.mul_le_mul_left _ hs
    intro a h
    obtain ⟨b,hb,he⟩ := hc (a/p) (fun j => by
      rw [Nat.div_div_eq_div_mul, ← _root_.pow_succ']
      exact h _)
    refine ⟨a%p + p*b, ?_, ?_⟩
    · have hh := h 0
      simp at hh
      exact mem_image.mpr ⟨(a%p,b), mem_product.mpr ⟨mem_range.mpr (by omega), hb⟩, rfl⟩
    · rw [_root_.pow_succ']
      simpa only [Nat.mod_add_div] using (he.mul_left' p).add_left (a%p)

/-- Avoid products of a prime above C with a lower-half cofactor of at most B
digits. The extra allowance pays for all primes in (B,C] by a union bound. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B C T : ℕ, ∃ D : ℕ → ℕ, 2 ≤ B ∧ 2*k < B ∧ B ≤ C ∧
    let M := (k+1).factorial * primorial B
    M*T ≤ C^(B+1) ∧
    let cost := ∑ p ∈ (Ioc B C).filter Nat.Prime,
      ((p+1)/2)^(D p) * (T / p^(D p + 1) + 1)
    ∃ A : Finset ℕ, A ⊆ range T ∧
      (k+1)*(T/B + Nat.sqrt (M*T) + 1 + cost) < A.card ∧
      ∀ t ∈ A, ∀ i ≤ k, ∀ p a : ℕ, p.Prime → C < p → a < p^B →
        (∀ j < B, 2*((a / p^j)%p) < p) → M*(t+1)-1-i ≠ p*a

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R5.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨B,C,T,D,hB2,h2k,hBC,hrest⟩ := h2 k
  let M := (k+1).factorial * primorial B
  obtain ⟨hsize,A,hA,hcard,hfree⟩ := hrest
  have hprim2 : 2 ≤ primorial B := by simpa using primorial_mono hB2
  have hM_gt : k + 1 < M := by
    have h := Nat.mul_le_mul (Nat.self_le_factorial (k + 1)) hprim2
    dsimp [M]; omega
  have hSmooth : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B := by
    intro p hp dvd
    rcases hp.dvd_mul.mp dvd with inFact | inPrim
    · exact (hp.dvd_factorial.mp inFact).trans (by omega)
    · have mem : p ∈ (primorial B).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, inPrim, primorial_ne_zero B⟩
      rw [primeFactors_primorial] at mem
      exact (mem_primesLE.mp mem).1
  choose S hs hc using (fun p => h1 p (D p))
  let P := (Ioc B C).filter Nat.Prime
  let hit (i p b : ℕ) := (range T).filter fun t =>
    M*(t+1) ≡ p*b + (i+1) [MOD p^(D p+1)]
  let bad := (range (k+1)).biUnion fun i => P.biUnion fun p => (S p).biUnion (hit i p)
  let cost := ∑ p ∈ P, ((p+1)/2)^(D p) * (T / p^(D p + 1) + 1)
  have loss : bad.card ≤ (k+1)*cost := by
    have bound (i : ℕ) (p : ℕ) (hp : p ∈ P) :
        ((S p).biUnion (hit i p)).card ≤ ((p+1)/2)^(D p) * (T / p^(D p + 1) + 1) := by
      obtain ⟨hm,hpr⟩ := mem_filter.mp hp
      have co := hpr.coprime_iff_not_dvd.mpr (fun hd =>
        (mem_Ioc.mp hm).1.not_ge (hSmooth p hpr hd))
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun b (_ : b ∈ S p) =>
        OMA.R_Erdos396_erdos_396_R3_H2_R5.congruence_count M T (p^(D p+1))
          (p*b+(i+1)) (co.pow_left _))).trans
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hs p)
    apply card_biUnion_le.trans
    have aux (i : ℕ) : (P.biUnion fun p => (S p).biUnion (hit i p)).card ≤ cost :=
      card_biUnion_le.trans (sum_le_sum (bound i))
    exact (sum_le_sum (fun i _ => aux i)).trans (by simp)
  refine ⟨B,hB2,h2k,T,A \ bad,fun t ht => hA (mem_sdiff.mp ht).1,?_,?_⟩
  · change (k+1)*(T/B + Nat.sqrt (M*T) + 1 + cost) < A.card at hcard
    rw [Nat.mul_add] at hcard
    have : A.card ≤ (A \ bad).card + bad.card := card_le_card_sdiff_add_card
    change (k+1)*(T/B + Nat.sqrt (M*T) + 1) < (A \ bad).card
    omega
  intro t ht p hp hpB n i hi hd
  obtain ⟨hta,htb⟩ := mem_sdiff.mp ht
  have htT := mem_range.mp (hA hta)
  obtain ⟨a,ha⟩ := hd
  have large : ∃ j : ℕ, p ≤ 2*((a / p^j)%p) := by
    by_contra! low
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    change M*(t+1)-1-i = p*a at ha
    by_cases hpc : C < p
    · have small : a < p^B := by
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [← _root_.pow_succ']
        have hu := Nat.mul_le_mul_left M (show t+1 ≤ T by omega)
        have hv := Nat.pow_le_pow_left hpc.le (B+1)
        change M*T ≤ C^(B+1) at hsize
        omega
      exact hfree t hta i hi p a hp hpc small (fun j _ => low j) ha
    obtain ⟨b,hb,he⟩ := hc p a low
    apply htb
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB,by omega⟩,hp⟩,
        mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hA hta,?_⟩⟩⟩⟩
    rw [show M*(t+1) = p*a+(i+1) by omega, _root_.pow_succ']
    exact (he.mul_left' p).add_right _
  obtain ⟨j,hj⟩ := large
  constructor
  · have hle := (Nat.mod_le (a / p^j) p).trans (Nat.div_le_self a _)
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    rw [ha, ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro _ _
    refine ⟨j+1,by omega,?_⟩
    rw [ha,_root_.pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ hp.pos]
    exact hj

end OMA.R_Erdos396_erdos_396_R3_H2_R5_H2_R2
