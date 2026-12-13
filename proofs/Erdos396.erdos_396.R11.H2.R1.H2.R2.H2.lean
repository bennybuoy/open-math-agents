import OMAReductions.R_Erdos396_erdos_396_R11_H2_R1_H2_R2

/-! Fixed-base digit scarcity and the tail of shifted prime valuations. -/
open Finset Filter

namespace FixedDigits

def count (p n : ℕ) := ((Nat.digits p n).filter (fun d => p / 2 < d)).length

def bad (p N t : ℕ) := (range N).filter (fun n => count p n < t)

lemma step (p Q t : ℕ) (hp : 3 ≤ p) :
    (bad p (p * Q) (t+1)).card ≤
      (p-1) * (bad p Q (t+1)).card + (bad p Q t).card := by
  let A := range (p-1) ×ˢ bad p Q (t+1)
  let f : ℕ × ℕ → ℕ := fun x => x.1 + p * x.2
  let g : ℕ → ℕ := fun q => p-1 + p*q
  have sub : bad p (p * Q) (t+1) ⊆ A.image f ∪ (bad p Q t).image g := by
    intro n hn
    simp only [bad, mem_filter, mem_range] at hn
    have hq := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
      (show n < Q * p by rw [mul_comm]; exact hn.1)
    have hr := Nat.mod_lt n (by omega : 0 < p)
    have he := Nat.mod_add_div n p
    by_cases hl : n % p < p-1
    · apply mem_union_left
      refine mem_image.mpr ⟨(n%p,n/p), mem_product.mpr
        ⟨mem_range.mpr hl, mem_filter.mpr ⟨mem_range.mpr hq, ?_⟩⟩, he⟩
      by_cases hz : n / p = 0
      · simp [hz, count]
      have hd := Nat.digits_add p (by omega) (n%p) (n/p) hr (.inr hz)
      rw [he] at hd
      have hh := hn.2
      unfold count at *
      rw [hd, List.filter_cons] at hh
      split at hh
      · rw [List.length_cons] at hh
        exact lt_trans (Nat.lt_succ_self _) hh
      · exact hh
    · have hr' : n % p = p-1 := by omega
      rw [hr'] at he
      apply mem_union_right
      refine mem_image.mpr ⟨n/p, mem_filter.mpr ⟨mem_range.mpr hq, ?_⟩, he⟩
      have hd := Nat.digits_add p (by omega) (p-1) (n/p) (by omega) (.inl (by omega))
      rw [he] at hd
      have hh := hn.2
      unfold count at *
      simp [hd, show p / 2 < p-1 by omega] at hh
      exact hh
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have h := Nat.add_le_add (card_image_le (s := A) (f := f))
    (card_image_le (s := bad p Q t) (f := g))
  simpa [A] using h

lemma bound (p Q m t : ℕ) (hp : 3 ≤ p) :
    2^m * (bad p (p^m * Q) t).card ≤ (2*p-1)^m * 2^t * Q := by
  induction m generalizing t with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (card_filter_le _ _).trans (by rw [card_range]; exact Nat.le_mul_of_pos_left _ (by positivity))
  | succ m ih =>
    cases t with
    | zero => simp [bad]
    | succ t =>
      rw [pow_succ' p, mul_assoc p]
      refine (Nat.mul_le_mul_left _ (step p (p^m*Q) t hp)).trans ?_
      have h := Nat.add_le_add (Nat.mul_le_mul_left (2*(p-1)) (ih (t+1)))
        (Nat.mul_le_mul_left 2 (ih t))
      rw [show 2*p-1 = 2*(p-1)+1 by omega] at *
      simp only [pow_succ] at *
      exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))

lemma growth (a m : ℕ) : (a+m)*a^m ≤ a*(a+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a]
    exact le_trans (by nlinarith [Nat.zero_le (m*a^m)]) (Nat.mul_le_mul_right (a+1) ih)

end FixedDigits

open FixedDigits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R1_H2_R2.H2 := by
  intro k p hp hpk hk D
  have h3 : 3 ≤ p := by omega
  let t := 4*D*(k+1)
  let a := 2*p-1
  let m := a*(4*D*2^t)
  have ha : 0 < a := by unfold a; omega
  have hg : 4*D*2^t*a^m ≤ (2*p)^m := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← mul_assoc, show 2*p = a+1 by unfold a; omega]
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left m a)).trans (growth a m)
  have ht : t ≤ p^t := (Nat.lt_pow_self hp.one_lt (n := t)).le
  filter_upwards [eventually_ge_atTop (p^m), eventually_ge_atTop (p^t)] with N hm hn
  have round (P : ℕ) (h : P ≤ N) : P*(N/P+1) ≤ 2*N := by
    rw [Nat.mul_add, mul_one]
    have := Nat.mul_div_le N P
    omega
  let Q := N/p^m+1
  let A := bad p (p^m*Q) t
  let B := range (k+1) ×ˢ range (N/p^t+1)
  let f : ℕ × ℕ → ℕ := fun x => x.1 + p^t*x.2
  have hA : 4*D*A.card ≤ 2*N := by
    refine le_trans ?_ (round _ hm)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
    calc
      _ = 4*D*(2^m*A.card) := by ring
      _ ≤ 4*D*(a^m*2^t*Q) := Nat.mul_le_mul_left _ (bound p Q m t h3)
      _ = 4*D*2^t*a^m*Q := by ring
      _ ≤ (2*p)^m*Q := Nat.mul_le_mul_right _ hg
      _ = _ := by rw [mul_pow, mul_assoc]
  have hB : 4*D*(B.image f).card ≤ 2*N := by
    refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
    unfold B
    rw [card_product, card_range, card_range, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ ht).trans (round _ hn)
  refine ⟨A ∪ B.image f, ?_, ?_⟩
  · refine (Nat.mul_le_mul_left D (card_union_le _ _)).trans ?_
    rw [mul_add]
    rw [mul_assoc] at hA hB
    omega
  intro n hnN hkn i hi hbad
  by_cases hl : count p n < t
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_range.mpr (hnN.trans ?_), hl⟩
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < p^m)).mp (Nat.lt_succ_self _)
  apply mem_union_right
  have hd : p^t ∣ n-i := (hp.pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mpr
    ((le_of_not_gt hl).trans (Nat.le_of_lt hbad))
  refine mem_image.mpr ⟨(i,(n-i)/p^t), mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-i ≤ N)))⟩, ?_⟩
  change i + p^t*((n-i)/p^t) = n
  rw [Nat.mul_div_cancel' hd]
  omega
