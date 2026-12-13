import OMAReductions.R_Erdos102_erdos_102_variants_five_R1_H1_R1

open EuclideanGeometry Filter

namespace OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2

-- Two distinct lines cannot share a second point.
def H1 : Prop :=
  ∀ L M : AffineSubspace ℝ ℝ², IsLine L → IsLine M → L ≠ M →
    ∀ x y : ℝ², x ∈ L → x ∈ M → y ∈ L → y ∈ M → x = y

-- Abstract sampling lemma. For each x there are c*m disjoint petals of size
-- at least two. Sample with probability K/sqrt(m). For K large the expected
-- number of vertices missing two hits is < c*m/2. Deleting that many vertices
-- spoils at most c*m/2 petals at any vertex, giving the second round.
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (X I : Type) (Q : Finset X), Q.card = m →
    ∀ (A : X → Set I) (B : X → I → Set X),
    (∀ x ∈ Q, c * (m : ℝ) ≤ (A x).ncard) →
    (∀ x ∈ Q, ∀ i ∈ A x, B x i ⊆ ↑Q ∧
      ∃ y ∈ B x i, ∃ z ∈ B x i, y ≠ z) →
    (∀ x ∈ Q, ∀ i ∈ A x, ∀ j ∈ A x, i ≠ j → Disjoint (B x i) (B x j)) →
  let hit := fun (S : Finset X) (x : X) =>
    ∃ i ∈ A x, ∃ j ∈ A x, i ≠ j ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x i ∧ z ∈ B x i) ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x j ∧ z ∈ B x j)
    ∃ S ⊆ Q, ∃ T ⊆ Q, (S.card : ℝ)^2 ≤ C * m ∧
      (∀ x ∈ T, hit S x) ∧ (∀ x ∈ Q, hit T x)

-- Geometric core restricted to configurations generated in two rounds
-- from O(sqrt m) points, with no minimum degree premise.
def H3 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ c : ℝ, 0 < c → ∀ᶠ m : ℕ in atTop,
    ∀ Q : Finset ℝ², Q.card = m →
  let secant := fun (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    IsLine L ∧ ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ L ∧ z ∈ L
  let constructed := fun (S T : Finset ℝ²) =>
    ∀ x ∈ T, ∃ L M : AffineSubspace ℝ ℝ²,
    secant S L ∧ secant S M ∧ L ≠ M ∧ x ∈ L ∧ x ∈ M
    ∀ S ⊆ Q, ∀ T ⊆ Q, (S.card : ℝ)^2 ≤ C * m →
    constructed S T → constructed T Q →
    (∀ L : AffineSubspace ℝ ℝ², IsLine L → Erdos102.pointsOn Q L ≤ 4) →
    (Erdos102.richLineCount Q : ℝ) < c * (m : ℝ)^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1.H1 := by
  classical
  intro unique sample bound c hc
  obtain ⟨C, hC, hs⟩ := sample c hc
  filter_upwards [hs, bound C hC c hc] with m hm hb Q hQ hr hd
  let A := fun x : ℝ² => {L : AffineSubspace ℝ ℝ² |
    IsLine L ∧ x ∈ L ∧ 3 < Erdos102.pointsOn Q L}
  let B := fun (x : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    {y : ℝ² | y ∈ Q ∧ y ∈ L ∧ x ≠ y}
  have petals : ∀ x ∈ Q, ∀ i ∈ A x, B x i ⊆ ↑Q ∧
      ∃ y ∈ B x i, ∃ z ∈ B x i, y ≠ z := by
    intro x hx L hL
    refine ⟨fun y hy => hy.1, ?_⟩
    let F := Q.filter (· ∈ L)
    have hf : 3 < F.card := hL.2.2
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨hx, hL.2.1⟩
    have he : 1 < (F.erase x).card := by
      rw [Finset.card_erase_of_mem hxF]
      omega
    obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp he
    have sub : ∀ w ∈ F.erase x, w ∈ B x L := by
      intro w hw
      obtain ⟨hn, hw'⟩ := Finset.mem_erase.mp hw
      exact ⟨(Finset.mem_filter.mp hw').1, (Finset.mem_filter.mp hw').2, Ne.symm hn⟩
    exact ⟨y, sub y hy, z, sub z hz, hne⟩
  have disj : ∀ x ∈ Q, ∀ i ∈ A x, ∀ j ∈ A x, i ≠ j → Disjoint (B x i) (B x j) := by
    intro x hx i hi j hj hij
    exact Set.disjoint_left.mpr fun y hy hz =>
      hy.2.2 (unique i j hi.1 hj.1 hij x y hi.2.1 hj.2.1 hy.2.1 hz.2.1)
  obtain ⟨S, hS, T, hT, size, first, second⟩ :=
    hm _ _ Q hQ A B hd petals disj
  let hit := fun (S : Finset ℝ²) (x : ℝ²) =>
    ∃ i ∈ A x, ∃ j ∈ A x, i ≠ j ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x i ∧ z ∈ B x i) ∧
    (∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ B x j ∧ z ∈ B x j)
  let secant := fun (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    IsLine L ∧ ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ y ∈ L ∧ z ∈ L
  let constructed := fun (S T : Finset ℝ²) =>
    ∀ x ∈ T, ∃ L M : AffineSubspace ℝ ℝ²,
    secant S L ∧ secant S M ∧ L ≠ M ∧ x ∈ L ∧ x ∈ M
  have step : ∀ U V : Finset ℝ², (∀ x ∈ V, hit U x) → constructed U V := by
    intro U V h x hx
    obtain ⟨i, hi, j, hj, hij, ⟨a, ha, b, hbb, hab, ai, bi⟩,
      ⟨d, hd', e, he, hde, dj, ej⟩⟩ := h x hx
    exact ⟨i, j, ⟨hi.1, a, ha, b, hbb, hab, ai.2.1, bi.2.1⟩,
      ⟨hj.1, d, hd', e, he, hde, dj.2.1, ej.2.1⟩, hij, hi.2.1, hj.2.1⟩
  by_contra h
  apply (not_lt_of_ge hr) (hb Q hQ S hS T hT size (step S T first) (step T Q second) ?_)
  intro L hL
  exact Nat.lt_succ_iff.mp (lt_of_not_ge fun h5 => h ⟨L, hL, h5⟩)

end OMA.R_Erdos102_erdos_102_variants_five_R1_H1_R1_H1_R2
