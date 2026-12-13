import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R2

open Finset Function
open OMA.R_Erdos1135_erdos_1135_R2 (shortcut_rec affine_identity)

/-- A Bernoulli inequality for the loss at run boundaries. -/
def H1 : Prop :=
  ∀ n m : ℕ, m ≤ n → (n - m) * (n + 1) ^ m ≤ n * n ^ m

/-- A sparse binary word with a small normalized numerator cannot have
a large integral quotient by its slope gap. -/
def H2 : Prop :=
  ∀ (k : ℕ) (S : Finset ℕ), S ⊆ range k → 0 ∈ S → 200 ≤ S.card →
    let m := ((range k).filter fun i => i ∉ S ∧ i + 1 ∈ insert k S).card
    let B := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
    2 ≤ m → m ≤ 91 → 3 ^ S.card < 2 ^ k →
    8192 * (2 ^ k - 3 ^ S.card) < B →
    B ≤ m * 2 ^ k →
    ¬ (2 ^ k - 3 ^ S.card) ∣ B

lemma bernoulli : H1 := by
  intro n m
  induction m with
  | zero => simp
  | succ m ih =>
    intro h
    have he : (n - (m + 1)) * (n + 1) ≤ n * (n - m) := by
      rw [show n - m = n - (m + 1) + 1 by omega]
      nlinarith [show n - (m + 1) ≤ n by omega]
    calc
      _ = (n - (m + 1)) * (n + 1) * (n + 1) ^ m := by rw [pow_succ]; ring
      _ ≤ n * (n - m) * (n + 1) ^ m := Nat.mul_le_mul_right _ he
      _ ≤ n * (n * n ^ m) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (ih (by omega))
      _ = _ := by rw [pow_succ]; ring

/-- Adding the parity to each orbit value absorbs every odd-step correction.
Only even-to-odd transitions incur a factor (n+1)/n. -/
lemma telescope (x : ℕ → ℕ) (n : ℕ) (hmin : ∀ i : ℕ, n ≤ x i)
    (hx : ∀ i : ℕ, 2 * x (i+1) = if x i % 2 = 1 then 3 * x i + 1 else x i)
    (k : ℕ) :
    let s := ((range k).filter fun i => x i % 2 = 1).card
    let m := ((range k).filter fun i => x i % 2 = 0 ∧ x (i+1) % 2 = 1).card
    2 ^ k * n ^ m * (x k + x k % 2) ≤ 3 ^ s * (n+1) ^ m * (x 0 + x 0 % 2) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
    have step := hx k
    have low := hmin (k+1)
    rw [range_add_one, filter_insert, filter_insert]
    by_cases ho : x k % 2 = 1
    · rw [if_pos ho] at step
      rw [if_pos ho, if_neg (by omega : ¬ (x k % 2 = 0 ∧ x (k+1) % 2 = 1)),
        card_insert_of_notMem (by simp)]
      have h : 2 * (x (k+1) + x (k+1) % 2) ≤ 3 * (x k + x k % 2) := by omega
      rw [pow_succ, pow_succ]
      apply le_trans _ (le_trans (Nat.mul_le_mul_left 3 ih) (le_of_eq (by ring)))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (2 ^ k * n ^ ((range k).filter fun i => x i % 2 = 0 ∧ x (i+1) % 2 = 1).card) h
    · rw [if_neg ho] at step
      rw [if_neg ho]
      by_cases ht : x k % 2 = 0 ∧ x (k+1) % 2 = 1
      · rw [if_pos ht, card_insert_of_notMem (by simp)]
        have h : 2 * n * (x (k+1) + x (k+1) % 2) ≤ (n+1) * (x k + x k % 2) := by
          rw [ht.1, ht.2, ← step]
          nlinarith
        simp only [pow_succ]
        apply le_trans _ (show (n+1) * (_ * _ * _) ≤ _ from le_trans (Nat.mul_le_mul_left (n+1) ih) (by ring_nf; exact le_rfl))
        simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (2 ^ k * n ^ ((range k).filter fun i => x i % 2 = 0 ∧ x (i+1) % 2 = 1).card) h
      · rw [if_neg ht, pow_succ]
        have h : 2 * (x (k+1) + x (k+1) % 2) = x k + x k % 2 := by omega
        apply le_trans _ ih
        rw [← h]
        exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H2 := by
  intro h1 h2
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT (v : ℕ) : T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := rfl
  dsimp only [OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H2]
  intro n k hn hn4 _ hk hmin _ hs hg _ hm hM hf
  let x := fun i : ℕ => T^[i] n
  let odds := fun d : ℕ => (range d).filter fun i => x i % 2 = 1
  let S := odds k
  let m := ((range k).filter fun i => x i % 2 = 0 ∧ x (i+1) % 2 = 1).card
  let B := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
  change x k = n at hf
  change m ≤ 91 at hM
  change 3 ^ S.card < 2 ^ k at hg
  have hzero : x 0 = n := rfl
  have hodd : x 0 % 2 = 1 := by omega
  have hr : ((range k).filter fun i => i ∉ S ∧ i + 1 ∈ insert k S).card = m := by
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    have hil := mem_range.mp hi
    simp only [S, odds, mem_insert, mem_filter, mem_range]
    have hend : x k % 2 = 1 := by omega
    by_cases he : i + 1 = k
    · rw [he]; omega
    · omega
  have ht := telescope x n hmin (shortcut_rec hT n) k
  change 2 ^ k * n ^ m * (x k + x k % 2) ≤ 3 ^ S.card * (n+1) ^ m * (x 0 + x 0 % 2) at ht
  rw [hf, hzero] at ht
  have hb := le_of_mul_le_mul_right ht (by omega : 0 < n + n % 2)
  have hbound : (n-m) * 2 ^ k ≤ 3 ^ S.card * n := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < n ^ m)
    calc
      _ = (n-m) * (2 ^ k * n ^ m) := by ring
      _ ≤ (n-m) * (3 ^ S.card * (n+1) ^ m) := Nat.mul_le_mul_left _ hb
      _ = 3 ^ S.card * ((n-m) * (n+1) ^ m) := by ring
      _ ≤ 3 ^ S.card * (n * n ^ m) := Nat.mul_le_mul_left _ (h1 n m (by omega))
      _ = _ := by ring
  have ha := affine_identity (x := x) (odds := odds) (shortcut_rec hT n) (fun _ => rfl) k
  change 2 ^ k * x k = 3 ^ S.card * x 0 + B at ha
  rw [hf, hzero] at ha
  have he : B = (2 ^ k - 3 ^ S.card) * n := by rw [Nat.sub_mul]; omega
  have hh := h2 k S (filter_subset _ _) (mem_filter.mpr ⟨mem_range.mpr hk, hodd⟩) hs
  dsimp only at hh
  rw [hr] at hh
  apply hh hm hM hg
  · change _ < B
    rw [he, mul_comm 8192]
    exact Nat.mul_lt_mul_of_pos_left hn (by omega)
  · change B ≤ m * 2 ^ k
    rw [Nat.sub_mul, mul_comm n] at hbound
    omega
  · exact ⟨n, he⟩

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R2
