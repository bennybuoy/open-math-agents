import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R2

open Finset Function
open OMA.R_Erdos1135_erdos_1135_R2 (shortcut_rec affine_identity product_identity orbit_correction)

/-- A segment ending at or above its start, with distinct large inputs. -/
def H1 : Prop :=
  let step := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let bits := fun n d : ℕ => (range d).filter fun i => step^[i] n % 2 = 1
  ∀ n d : ℕ, (∀ i : ℕ, 8193 ≤ step^[i] n) → n ≤ step^[d] n →
    Set.InjOn (fun i => step^[i] n) (Set.Iio d) →
    8191 * (2 ^ d) ^ 6 ≤ (8191 + 2 * (bits n d).card) * (3 ^ (bits n d).card) ^ 6

theorem segment_bound : H1 := by
  unfold H1
  intro step bits n d hlow hend hinj
  let s := (bits n d).card
  let P := ∏ i ∈ bits n d, (3 * step^[i] n + 1)
  let D := ∏ i ∈ bits n d, (3 * step^[i] n)
  have hs : Set.InjOn (fun i => step^[i] n) (bits n d) :=
    fun _ hi _ hj he => hinj (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) he
  have hc : 8191 * P ^ 6 ≤ (2 * (4095 + s) + 1) * D ^ 6 :=
    orbit_correction 4095 _ _ (fun _ hi => (mem_filter.mp hi).2) (fun i _ => hlow i) hs
  have hp := product_identity (x := fun i => step^[i] n) (odds := bits n)
    (shortcut_rec (T := step) (fun _ => rfl) n) (fun _ => rfl) d
  change (2 ^ d * step^[d] n) * D = (3 ^ s * n) * P at hp
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 8193) (hlow 0)
  have hD : 0 < D := prod_pos fun i _ => Nat.mul_pos (by decide) (by have := hlow i; omega)
  have hpd : 2 ^ d * D ≤ 3 ^ s * P := by
    apply le_of_mul_le_mul_right _ hn
    rw [mul_right_comm _ D, mul_right_comm _ P, ← hp]
    gcongr
  change 8191 * (2 ^ d) ^ 6 ≤ (8191 + 2 * s) * (3 ^ s) ^ 6
  apply le_of_mul_le_mul_right _ (show 0 < D ^ 6 by positivity)
  calc
    _ = 8191 * (2 ^ d * D) ^ 6 := by ring
    _ ≤ 8191 * (3 ^ s * P) ^ 6 := by gcongr
    _ = (3 ^ s) ^ 6 * (8191 * P ^ 6) := by ring
    _ ≤ (3 ^ s) ^ 6 * ((2 * (4095 + s) + 1) * D ^ 6) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- Pure word sieve. Each cut bounds the prefix expansion deficit and the
remaining suffix must contract. The last position wraps to an odd first bit. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ), A ⊆ range k → 200 ≤ A.card →
    92 ≤ ((range k).filter fun i => i ∉ A ∧ (i + 1 = k ∨ i + 1 ∈ A)).card →
    (∀ d : ℕ, d ≤ k →
      let r := (A.filter fun i => i < d).card
      8191 * (2 ^ d) ^ 6 ≤ (8191 + 2 * r) * (3 ^ r) ^ 6 ∧
      3 ^ (A.card - r) ≤ 2 ^ (k - d)) →
    ¬ (2 ^ k - 3 ^ A.card) ∣ ∑ i ∈ A, 2 ^ i * 3 ^ (A.filter fun j => i < j).card

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H3 := by
  intro bound sieve n k hn hn4 _ _ hmin hinj s m hs hg _ hm hfix
  let step := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let bits := fun n d : ℕ => (range d).filter fun i => step^[i] n % 2 = 1
  change step^[k] n = n at hfix
  change ∀ i : ℕ, n ≤ step^[i] n at hmin
  have htrans : m ≤ ((range k).filter fun i =>
      i ∉ bits n k ∧ (i + 1 = k ∨ i + 1 ∈ bits n k)).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi, he, ho⟩ := mem_filter.mp hi
    change step^[i] n % 2 = 0 at he
    refine mem_filter.mpr ⟨hi, fun h => ?_, ?_⟩
    · have hu : step^[i] n % 2 = 1 := (mem_filter.mp h).2
      omega
    · have := mem_range.mp hi
      exact or_iff_not_imp_left.mpr fun h => mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩
  apply sieve k (bits n k) (filter_subset _ _) hs (hm.trans htrans)
  · intro d hd
    have hcut : ((bits n k).filter fun i => i < d) = bits n d := by
      ext i
      simp only [bits, mem_filter, mem_range]
      omega
    dsimp only
    rw [hcut]
    refine ⟨bound n d (fun i => hn.trans_le (hmin i)) (hmin d)
      (fun _ hi _ hj => hinj (lt_of_lt_of_le hi hd) (lt_of_lt_of_le hj hd)), ?_⟩
    let B := bits (step^[d] n) (k - d)
    have hcount : (bits n k).card - (bits n d).card = B.card := by
      rw [← hcut, ← card_filter_add_card_filter_not (s := bits n k) (p := fun i => i < d),
        Nat.add_sub_cancel_left]
      symm
      apply card_bij (fun i _ => i + d)
      · intro i hi
        obtain ⟨hi, ho⟩ := mem_filter.mp hi
        have := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
          by rw [iterate_add_apply]; exact ho⟩, by omega⟩
      · intro i _ j _ hij
        omega
      · intro i hi
        obtain ⟨hi, hge⟩ := mem_filter.mp hi
        obtain ⟨hi, ho⟩ := mem_filter.mp hi
        have := mem_range.mp hi
        refine ⟨i - d, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : d ≤ i)]
        exact ho
    rw [hcount]
    have ha := affine_identity (x := fun i => step^[i] (step^[d] n)) (odds := bits (step^[d] n))
      (shortcut_rec (T := step) (fun _ => rfl) _) (fun _ => rfl) (k - d)
    change 2 ^ (k - d) * step^[k - d] (step^[d] n) = 3 ^ B.card * step^[d] n + _ at ha
    rw [← iterate_add_apply, Nat.sub_add_cancel hd, hfix] at ha
    apply le_of_mul_le_mul_right _ (by omega : 0 < n)
    exact (Nat.mul_le_mul_left _ (hmin d)).trans (by rw [ha]; exact Nat.le_add_right _ _)
  · have ha := affine_identity (x := fun i => step^[i] n) (odds := bits n)
      (shortcut_rec (T := step) (fun _ => rfl) n) (fun _ => rfl) k
    change 2 ^ k * step^[k] n = 3 ^ (bits n k).card * n + _ at ha
    rw [hfix] at ha
    exact ⟨n, by rw [Nat.mul_sub_right_distrib, ha, Nat.add_sub_cancel_left]⟩

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R2
