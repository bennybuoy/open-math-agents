import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2

open Finset Function

/-- Finite descent test at the new possible minima. -/
def H1 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ r : Fin 2048, ∃ j : Fin 81, step^[j.val] (r.val + 2049) < r.val + 2049

/-- Exclude first returns from above at a large minimum. -/
def H2 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ m p : ℕ, 4096 < m → m % 4 = 3 → 0 < p →
    (∀ i : ℕ, 0 < i → i < p → m < step^[i] m) → step^[p] m ≠ m

lemma appendOdd (n k : ℕ) (S : Finset ℕ) (hs : S ⊆ range k) :
    (3 ^ (insert k S).card * n + ∑ i ∈ (insert k S), 2 ^ i * 3 ^ ((insert k S).filter fun j => i < j).card) = 3 * (3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) + 2 ^ k := by
  have lt (i : ℕ) (hi : i ∈ S) := mem_range.mp (hs hi)
  have hn : k ∉ S := fun h => (lt_irrefl k) (lt k h)
  have last : ((insert k S).filter fun j => k < j) = ∅ := by
    ext j
    simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
    rintro (rfl | hj) h
    · omega
    · have := lt j hj
      omega
  have term (i : ℕ) (hi : i ∈ S) :
      2 ^ i * 3 ^ (((insert k S).filter fun j => i < j).card) =
      3 * (2 ^ i * 3 ^ ((S.filter fun j => i < j).card)) := by
    rw [filter_insert, if_pos (lt i hi), card_insert_of_notMem, pow_succ]
    · ring
    · exact fun h => hn (mem_filter.mp h).1
  rw [card_insert_of_notMem hn, pow_succ, sum_insert hn, last, card_empty,
    pow_zero, mul_one, sum_congr rfl term, ← Finset.mul_sum]
  ring

section Realization

variable (step : ℕ → ℕ) (hstep : step = fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
include hstep

/-- Integrality of the endpoint forces integrality of every prefix. -/
lemma realize (n k m : ℕ) (S : Finset ℕ) (hs : S ⊆ range k)
    (eq : 2 ^ k * m = (3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card)) : step^[k] n = m := by
  induction k generalizing m S with
  | zero =>
    have : S = ∅ := by simpa using hs
    simpa [this] using eq.symm
  | succ k ih =>
    rw [iterate_succ_apply']
    rw [pow_succ, mul_assoc] at eq
    have cancel : 0 < (2 : ℕ) ^ k := by positivity
    by_cases h : k ∈ S
    · let A := S.erase k
      have ha : A ⊆ range k := by
        intro i hi
        obtain ⟨hne, hm⟩ := mem_erase.mp hi
        have := mem_range.mp (hs hm)
        exact mem_range.mpr (by omega)
      have he : S = insert k A := (insert_erase h).symm
      rw [he, appendOdd n k A ha] at eq
      have hd : 2 ^ k ∣ 3 * (3 ^ A.card * n + ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card) := by
        exact (Nat.dvd_add_iff_left (dvd_refl (2 ^ k))).mpr (eq ▸ dvd_mul_right _ (2 * m))
      have hc : Nat.Coprime (2 ^ k) 3 := (show Nat.Coprime 2 3 by decide).pow_left k
      obtain ⟨x, hx⟩ := hc.dvd_of_dvd_mul_left hd
      rw [ih x A ha hx.symm]
      have e : 2 * m = 3 * x + 1 := by
        apply Nat.eq_of_mul_eq_mul_left cancel
        rw [eq, hx]
        ring
      simp only [hstep]
      split <;> omega
    · have ha : S ⊆ range k := by
        intro i hi
        have := mem_range.mp (hs hi)
        have ne : i ≠ k := fun e => h (e ▸ hi)
        exact mem_range.mpr (by omega)
      rw [ih (2 * m) S ha eq]
      simp [hstep]

end Realization

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R2.H2 := by
  classical
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  intro h1 h2 k n S hn hs _ hlt _ eq
  have hk : 0 < k := by
    have hp : 0 < (3 : ℕ) ^ S.card := by positivity
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hlt
    omega
  have ret : step^[k] n = n := realize step rfl n k n S hs eq
  have ex : ∃ m : ℕ, ∃ t : ℕ, step^[t] n = m := ⟨n, 0, rfl⟩
  let m := Nat.find ex
  obtain ⟨t, ht⟩ := Nat.find_spec ex
  change step^[t] n = m at ht
  have stay (i : ℕ) : m ≤ step^[i] m := by
    apply Nat.find_min' ex
    exact ⟨i + t, by rw [iterate_add_apply, ht]⟩
  have big : 2 < m := by
    by_contra! h
    have low (j : ℕ) : step^[j] m ≤ 2 := by
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [iterate_succ_apply']
        have closed (x : ℕ) (hx : x ≤ 2) : step x ≤ 2 := by
          unfold step
          split <;> omega
        exact closed _ ih
    have rep (j : ℕ) : step^[j * k] n = n := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_mul, iterate_add_apply, ret, ih]
    have le : t ≤ t * k := Nat.le_mul_of_pos_right t hk
    have e := rep t
    rw [← Nat.sub_add_cancel le, iterate_add_apply, ht] at e
    have := low (t * k - t)
    omega
  have bound : 2048 < m := by
    by_contra! h
    let r : Fin 2047 := ⟨m - 2, by omega⟩
    obtain ⟨j, hj⟩ := OMA.R_Erdos1135_erdos_1135_R2.small_descent step rfl r
    rw [show r.val + 2 = m by dsimp [r]; omega] at hj
    exact (stay j.val).not_gt hj
  have large : 4096 < m := by
    by_contra! h
    let r : Fin 2048 := ⟨m - 2049, by omega⟩
    obtain ⟨j, hj⟩ := h1 r
    rw [show r.val + 2049 = m by dsimp [r]; omega] at hj
    exact (stay j.val).not_gt hj
  have res : m % 4 = 3 := by
    by_contra h
    have a := stay 1
    have b := stay 2
    change m ≤ step m at a
    change m ≤ step (step m) at b
    unfold step at a b
    split_ifs at a b <;> omega
  have cycle : ∃ p : ℕ, 0 < p ∧ step^[p] m = m := by
    refine ⟨k, hk, ?_⟩
    rw [← ht, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, ret]
  obtain ⟨hp, he⟩ := Nat.find_spec cycle
  apply h2 m (Nat.find cycle) large res hp _ he
  intro i hi hil
  exact lt_of_le_of_ne (stay i) fun e => Nat.find_min cycle hil ⟨hi, e.symm⟩

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2
