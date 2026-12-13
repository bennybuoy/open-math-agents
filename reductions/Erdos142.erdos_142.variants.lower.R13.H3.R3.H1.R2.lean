import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R2

open Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- Above the inverse cubic threshold, find a shorter progression on which
the relative density doubles, retaining at least four fifths of the exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ᶠ m : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k → 2 ^ m < m ^ 3 * S.card →
      ∃ n b e : ℕ, n < m ∧ 4 * m ≤ 5 * n ∧ 0 < e ∧ b + 2 ^ n * e ≤ 2 ^ m ∧
        2 * S.card * 2 ^ n ≤
          ((Finset.Icc 1 (2 ^ n)).filter (fun j => b + j * e ∈ S)).card * 2 ^ m

/-- Averaging over translates gives a window with at least the ambient density. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ N : ℕ, N ≤ p → ∀ A : Finset (ZMod p),
    ∃ x : ZMod p, A.card * N ≤
      ((Finset.Icc 1 N).filter (fun j : ℕ => x + j ∈ A)).card * p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3.H1 := by
  intro inc avg k hk hr
  obtain ⟨M, hM⟩ := eventually_atTop.1 (inc k hk hr)
  let C := M ^ 3 + 1
  have bound (m : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (2 ^ m))
      (hf : (S : Set ℕ).IsAPOfLengthFree k) :
      m ^ 3 * S.card ≤ C * 2 ^ m := by
    induction m using Nat.strong_induction_on generalizing S with
    | h m ih =>
      by_cases hm : m < M
      · have hc : S.card ≤ 2 ^ m := by simpa using Finset.card_le_card hs
        exact Nat.mul_le_mul ((Nat.pow_le_pow_left hm.le 3).trans (Nat.le_succ _)) hc
      by_contra! h
      have ht : 2 ^ m < m ^ 3 * S.card :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (show 0 < C by unfold C; omega)) h
      obtain ⟨n,b,e,hn,hscale,he,_,hd⟩ := hM m (by omega) S hs hf ht
      let T := (Finset.Icc 1 (2 ^ n)).filter (fun j => b + j * e ∈ S)
      have tf : (T : Set ℕ).IsAPOfLengthFree k := by
        apply (apFree_iff (by omega)).2
        rintro ⟨a,d,hpos,ha⟩
        apply (apFree_iff (by omega)).1 hf
        refine ⟨b + a * e, d * e, by positivity, fun i hi => ?_⟩
        rw [show b + a * e + i * (d * e) = b + (a + i * d) * e by ring]
        exact (Finset.mem_filter.mp (ha i hi)).2
      have hb := ih n hn T (Finset.filter_subset _ _) tf
      have hcube : m ^ 3 ≤ 2 * n ^ 3 := by
        have hpow := Nat.pow_le_pow_left hscale 3
        ring_nf at hpow
        omega
      apply h.not_ge
      apply le_of_mul_le_mul_right _ (show 0 < (2 : ℕ) ^ n by positivity)
      calc
        _ ≤ (2 * n ^ 3) * S.card * 2 ^ n := by gcongr
        _ = n ^ 3 * (2 * S.card * 2 ^ n) := by ring
        _ ≤ n ^ 3 * (T.card * 2 ^ m) := Nat.mul_le_mul_left _ hd
        _ = n ^ 3 * T.card * 2 ^ m := by ring
        _ ≤ C * 2 ^ n * 2 ^ m := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
  filter_upwards [eventually_ge_atTop C] with m hm
  intro p hp hmp A hsize
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x,hx⟩ := avg p hp (2 ^ m) hmp A
  let S := (Finset.Icc 1 (2 ^ m)).filter (fun j : ℕ => x + j ∈ A)
  by_contra hno
  have hf : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).2
    rintro ⟨a,d,hd,ha⟩
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (ha 1 (by omega))).1).2
    have h0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (ha 0 (by omega))).1).1
    simp only [one_mul, zero_mul, add_zero] at h1 h0
    have hd' : d < p := by omega
    apply hno
    refine ⟨x + a, d, ?_, fun i hi => ?_⟩
    · intro hz
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hd', ZMod.val_zero] at hv
      omega
    · simpa only [Nat.cast_add, Nat.cast_mul, nsmul_eq_mul, add_assoc] using
        (Finset.mem_filter.mp (ha i hi)).2
  have hb := bound m S (Finset.filter_subset _ _) hf
  have hpos : 0 < m := by unfold C at hm; omega
  apply (Nat.mul_lt_mul_of_pos_right hsize (show 0 < m * 2 ^ m by positivity)).not_ge
  calc
    _ = m ^ 3 * (A.card * 2 ^ m) := by ring
    _ ≤ m ^ 3 * (S.card * p) := Nat.mul_le_mul_left _ hx
    _ = m ^ 3 * S.card * p := by ring
    _ ≤ C * 2 ^ m * p := Nat.mul_le_mul_right _ hb
    _ ≤ m * 2 ^ m * p := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R2
