import OMAReductions.R_Erdos910_erdos_910_parts_i_R1

namespace OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R3

/-- The non-cut-point theorem for Euclidean continua. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
    IsConnected K → K.Nontrivial → ∃ p ∈ K, IsConnected (K \ {p})

/-- In a connected punctiform set, find two distinct homeomorphism types
among the nondegenerate connected subsets. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton) →
    ∃ A ⊆ X, ∃ B ⊆ X, IsConnected A ∧ A.Nontrivial ∧ IsConnected B ∧ B.Nontrivial ∧
      ¬ Nonempty (A ≃ₜ B)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R1.H2 := by
  intro h1 h2 n X hX hn _
  by_contra h
  have copy : ∀ A ⊆ X, IsConnected A → A.Nontrivial → Nonempty (A ≃ₜ X) := by
    intro A hs hc ha
    by_contra he
    exact h ⟨A, hs, hc, ha, he⟩
  have punct : ∀ K ⊆ X, IsCompact K → IsConnected K → K.Subsingleton := by
    intro K hs hk hc
    by_contra hsub
    have ht := Set.not_subsingleton_iff.mp hsub
    obtain ⟨p, hp, hd⟩ := h1 n K hk hc ht
    have nc : ¬ IsClosed (K \ {p}) := by
      intro cl
      have ho : IsOpen ({p}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
        isClosed_singleton.isOpen_compl
      obtain ⟨q, hq, hqp⟩ := hd.nonempty
      obtain ⟨r, hr, hrp, hrd⟩ := hc.2 _ _ ho cl.isOpen_compl
        (fun x hx => or_iff_not_imp_left.mpr fun hx' hd' => hx' hd'.2)
        ⟨q, hq, hqp⟩ ⟨p, hp, fun hp' => hp'.2 rfl⟩
      exact hrd ⟨hr, hrp⟩
    have ht' : (K \ {p}).Nontrivial := by
      rw [← Set.not_subsingleton_iff]
      exact fun h' => nc h'.isClosed
    obtain ⟨e⟩ := copy K hs hc ht
    obtain ⟨f⟩ := copy (K \ {p}) (Set.diff_subset.trans hs) hd ht'
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
    exact nc (isCompact_iff_compactSpace.mpr (e.trans f.symm).compactSpace).isClosed
  obtain ⟨A, ha, B, hb, ca, ta, cb, tb, ne⟩ := h2 n X hX hn punct
  obtain ⟨e⟩ := copy A ha ca ta
  obtain ⟨f⟩ := copy B hb cb tb
  exact ne ⟨e.trans f.symm⟩

end OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R3
