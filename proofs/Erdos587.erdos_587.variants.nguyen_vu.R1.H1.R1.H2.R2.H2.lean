import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R2

/-! Subset sums modulo a positive integer via their least positive period. -/

open Finset

theorem OMA.solution : OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1_H2_R2.H2 := by
  classical
  intro d hd R hR a
  letI : NeZero d := ⟨hd.ne'⟩
  let sums (A : Finset ℕ) := A.powerset.image (fun T => ((∑ b ∈ T, b : ℕ) : ZMod d))
  have mem (A : Finset ℕ) (x : ZMod d) :
      x ∈ sums A ↔ ∃ T ⊆ A, ((∑ b ∈ T, b : ℕ) : ZMod d) = x := by
    simp only [sums, mem_image, mem_powerset]
  have zero (A : Finset ℕ) : (0 : ZMod d) ∈ sums A :=
    (mem A 0).mpr ⟨∅, empty_subset _, by simp⟩
  let good := R.powerset.filter (fun A => A.card < (sums A).card)
  have hgood : good.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by simpa only [card_empty] using card_pos.mpr ⟨_, zero ∅⟩⟩⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image good Finset.card hgood
  obtain ⟨ha, hsize⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp ha
  let P (n : ℕ) := ∀ x : ZMod d, x ∈ sums A ↔ x + n ∈ sums A
  have unused (b : ℕ) (hb : b ∈ R) (hn : b ∉ A) : P b := by
    have inc : sums A ⊆ sums (insert b A) := by
      intro x hx
      obtain ⟨T, ht, rfl⟩ := (mem A x).mp hx
      exact (mem _ _).mpr ⟨T, ht.trans (subset_insert _ _), rfl⟩
    have eq : sums A = sums (insert b A) := by
      apply eq_of_subset_of_card_le inc
      by_contra! h
      have hc := card_insert_of_notMem hn
      have hm := hmax (insert b A) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hb sub), by omega⟩)
      omega
    let f := fun x : ZMod d => x + b
    have fi : Function.Injective f := fun _ _ h => add_right_cancel h
    have im : (sums A).image f ⊆ sums A := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨T, ht, rfl⟩ := (mem A x).mp hx
      rw [eq]
      refine (mem _ _).mpr ⟨insert b T, insert_subset_insert b ht, ?_⟩
      rw [sum_insert (fun h => hn (ht h)), Nat.cast_add, add_comm]
    have same := eq_of_subset_of_card_le im (card_image_of_injective _ fi).ge
    intro x
    change x ∈ sums A ↔ f x ∈ sums A
    exact ⟨fun hx => im (mem_image_of_mem f hx), fun hx => by
      obtain ⟨y, hy, h⟩ := mem_image.mp (same.symm ▸ hx : f x ∈ (sums A).image f)
      exact fi h ▸ hy⟩
  have pd : P d := by
    intro x
    simp
  have ex : ∃ n, 0 < n ∧ P n := ⟨d, hd, pd⟩
  let e := Nat.find ex
  have he : 0 < e ∧ P e := Nat.find_spec ex
  have divides (n : ℕ) (hn : P n) : e ∣ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n = 0
      · exact hz ▸ dvd_zero _
      have le : e ≤ n := Nat.find_min' ex ⟨Nat.pos_of_ne_zero hz, hn⟩
      have rem : P (n - e) := by
        intro x
        rw [he.2 (x + ↑(n - e)), add_assoc, ← Nat.cast_add, Nat.sub_add_cancel le]
        exact hn x
      simpa only [Nat.sub_add_cancel le] using
        dvd_add (ih (n - e) (by have := he.1; omega) rem) (dvd_refl e)
  have one : e = 1 := by
    by_contra h
    have count := hR e (by have := he.1; omega) (divides d pd)
    have small : R.filter (fun b => ¬ e ∣ b) ⊆ A := by
      intro b hb
      obtain ⟨hr, hn⟩ := mem_filter.mp hb
      exact by_contra fun ha' => hn (divides b (unused b hr ha'))
    have bound := card_le_univ (sums A)
    rw [ZMod.card] at bound
    exact (count.trans (card_le_card small)).not_gt (hsize.trans_le bound)
  have step : P 1 := one ▸ he.2
  have allNat (n : ℕ) : (n : ZMod d) ∈ sums A := by
    induction n with
    | zero => simpa using zero A
    | succ n ih =>
      rw [Nat.cast_succ]
      simpa using (step n).mp ih
  have target := allNat (-(a : ZMod d)).val
  rw [ZMod.natCast_zmod_val] at target
  obtain ⟨T, ht, ht'⟩ := (mem _ _).mp target
  refine ⟨T, ht.trans sub, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, ht', add_neg_cancel]
