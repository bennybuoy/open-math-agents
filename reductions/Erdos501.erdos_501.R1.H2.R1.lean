import OMAReductions.R_Erdos501_erdos_501_R1

namespace OMA.R_Erdos501_erdos_501_R1_H2_R1

open MeasureTheory

/-- Exhaust a right ray by increasing truncations, simultaneously bounding
the point and its radius. Continuity from below applies to outer volumes
even though the radius function need not be measurable. -/
def H1 : Prop :=
  ∀ (R : ℝ → ℝ) (a : ℝ) (n : ℕ), ∃ b : ℝ, a < b ∧
    (n : ENNReal) + 1 < volume {x : ℝ | a < x ∧ x < b ∧ R x < b}

/-- One-sided selection on disjoint ordered blocks of growing outer volume.
Only the restrictions of the forbidden sets to earlier blocks matter.
The selector can skip arbitrarily many blocks. -/
def H2 : Prop :=
  ∀ (S : ℕ → Set ℝ) (U : ℝ → Set ℝ),
    (∀ n : ℕ, (n : ENNReal) + 1 < volume (S n)) →
    (∀ i j : ℕ, i < j → ∀ x ∈ S i, ∀ y ∈ S j, x < y) →
    (∀ x : ℝ, IsOpen (U x)) →
    (∀ x : ℝ, volume (U x) < 1) →
    ∃ (k : ℕ → ℕ) (f : ℕ → ℝ), StrictMono k ∧
      (∀ i : ℕ, f i ∈ S (k i)) ∧
      ∀ i j : ℕ, i < j → f i ∉ U (f j)

theorem main : H1 → H2 → OMA.R_Erdos501_erdos_501_R1.H2 := by
  intro hextract hselect U R hopen hbound hvol
  unfold H1 at hextract
  choose nextB hnext using hextract R
  let t : ℕ → ℝ := Nat.rec 0 (fun n a => nextB a n)
  have step (n : ℕ) : t n < t (n+1) ∧
      (n : ENNReal) + 1 < volume {x : ℝ | t n < x ∧ x < t (n+1) ∧ R x < t (n+1)} :=
    hnext (t n) n
  have ht : StrictMono t := strictMono_nat_of_lt_succ (fun n => (step n).1)
  let S : ℕ → Set ℝ := fun n => {x | t n < x ∧ x < t (n+1) ∧ R x < t (n+1)}
  have sep (i j : ℕ) (hij : i < j) (x : ℝ) (hx : x ∈ S i) (y : ℝ) (hy : y ∈ S j) :
      x < y ∧ R x < y := by
    have h : t (i+1) < y := lt_of_le_of_lt (ht.monotone hij) hy.1
    exact ⟨hx.2.1.trans h, hx.2.2.trans h⟩
  obtain ⟨k, f, hk, hf, hav⟩ := hselect S U (fun n => (step n).2)
    (fun i j hij x hx y hy => (sep i j hij x hx y hy).1) hopen hvol
  have hpair (i j : ℕ) (hij : i < j) : f i < f j ∧ R (f i) < f j :=
    sep _ _ (hk hij) _ (hf i) _ (hf j)
  have hmono : StrictMono f := fun i j hij => (hpair i j hij).1
  refine ⟨f, hmono.injective, ?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hav i j h
  · exact fun hu => (hpair j i h).2.asymm (hbound (f j) hu).2

end OMA.R_Erdos501_erdos_501_R1_H2_R1
