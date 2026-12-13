import OMAReductions.R_Erdos979_erdos_979_R2

namespace OMA.R_Erdos979_erdos_979_R2_H2_R1

open Finset

/-- A box bound for arbitrary families of words over a finite alphabet. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A : Finset ℕ) (T : Finset (Fin k → ℕ)),
    (∀ a ∈ T, ∀ i, a i ∈ A) → T.card ≤ A.card ^ k

/-- High moments of ordered representation counts have unbounded normalized roots.
The left side counts arrays of prime entries whose row power sums agree below X. -/
def H2 : Prop :=
  ∀ k ≥ 2, ∀ B : ℕ, ∃ X r : ℕ, 0 < r ∧
    X * B ^ r < ∑ n ∈ range X,
      ((Fintype.piFinset (fun _ : Fin k => range X)).filter fun a =>
        (∀ i, Nat.Prime (a i)) ∧ ∑ i, a i ^ k = n).card ^ r

theorem box_bound : H1 := by
  intro k A T h
  have hs : T ⊆ Fintype.piFinset (fun _ : Fin k => A) :=
    fun a ha => Fintype.mem_piFinset.mpr (h a ha)
  simpa using card_le_card hs

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R2.H2 := by
  intro box moments k hk M N
  let B := N ^ k + M * k ^ k
  obtain ⟨X, r, _, hr⟩ := moments k hk B
  let tuples := fun n : ℕ => (Fintype.piFinset (fun _ : Fin k => range X)).filter fun a =>
    (∀ i, Nat.Prime (a i)) ∧ ∑ i, a i ^ k = n
  let forget := fun a : Fin k → ℕ => univ.val.map a
  obtain ⟨n, _, hn⟩ : ∃ n ∈ range X, B < (tuples n).card := by
    by_contra! h
    apply hr.not_ge
    calc
      _ ≤ ∑ _n ∈ range X, B ^ r := sum_le_sum fun n hn => Nat.pow_le_pow_left (h n hn) _
      _ = _ := by simp
  let T := tuples n
  have dataT (a : Fin k → ℕ) (ha : a ∈ T) :
      (∀ i, Nat.Prime (a i)) ∧ ∑ i, a i ^ k = n := (mem_filter.mp ha).2
  have large : N ≤ n := by
    by_contra! h
    have bound : T.card ≤ (range N).card ^ k := by
      apply box
      intro a ha i
      apply mem_range.mpr
      calc
        a i ≤ a i ^ k := Nat.le_self_pow (by omega) _
        _ ≤ ∑ j, a j ^ k := single_le_sum (f := fun j => a j ^ k)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        _ = n := (dataT a ha).2
        _ < N := h
    rw [card_range] at bound
    exact hn.not_ge (bound.trans (Nat.le_add_right _ _))
  have size (a : Fin k → ℕ) : (forget a).card = k := by simp [forget]
  have many : M ≤ (T.image forget).card := by
    by_contra! h
    have few : (T.image forget).card * k ^ k < T.card :=
      lt_of_le_of_lt ((Nat.mul_le_mul_right _ h.le).trans (Nat.le_add_left _ _)) hn
    obtain ⟨P, hp, hf⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun a ha => mem_image_of_mem forget ha) few
    obtain ⟨b, _, rfl⟩ := mem_image.mp hp
    apply hf.not_ge
    refine (box k (forget b).toFinset _ ?_).trans (Nat.pow_le_pow_left ?_ k)
    · intro a ha i
      rw [← (mem_filter.mp ha).2, Multiset.mem_toFinset]
      exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
    · exact (Multiset.toFinset_card_le _).trans (size b).le
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq many
  refine ⟨n, large, S, hc, ?_⟩
  intro P hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (hS hp)
  refine ⟨size a, ?_, ?_⟩
  · intro p h
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp h
    exact (dataT a ha).1 i
  · dsimp only [forget]
    rw [Multiset.map_map]
    exact (dataT a ha).2.symm

end OMA.R_Erdos979_erdos_979_R2_H2_R1
