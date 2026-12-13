import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1

open Filter ComplexityTheory

/-- Complexity closure under a binary comparison and a Boolean mask. -/
def H1 : Prop :=
  ∀ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f → IsPolyTime (fun p : ℕ × ℕ × ℕ => if p.2.1 < p.2.2 then f p else false)

/-- A one-bit two-source disperser. Each injection lists the support of a
flat source. The supports may overlap and need not be ordered. -/
def H2 : Prop :=
  ∃ d : ℕ, ∃ f : ℕ × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n in atTop, ∀ x y : Fin (Nat.log 3 n ^ d) → Fin n,
      Function.Injective x → Function.Injective y →
      ∀ b : Bool, ∃ i j, f (n, x i, y j) = b

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2.H2 := by
  rintro hmask ⟨d, f, hf, hdisp⟩
  let forward := fun (f : ℕ × ℕ × ℕ → Bool) (p : ℕ × ℕ × ℕ) => if p.2.1 < p.2.2 then f p else false
  refine ⟨d + 1, Nat.succ_pos _, forward f, hmask f hf, ?_⟩
  filter_upwards [hdisp, eventually_ge_atTop 9] with n hn hn9
  let k := Nat.log 3 n ^ d
  have hl : 2 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : n ≠ 0)).2 hn9
  have bound : k + k ≤ Nat.log 3 n ^ (d + 1) := by
    rw [pow_succ, ← mul_two]
    exact Nat.mul_le_mul_left k hl
  let G := Erdos78.stronglyExplicitGraph (forward f) n
  have both (s : Finset (Fin n)) (hs : s.card = Nat.log 3 n ^ (d + 1)) (b : Bool) :
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ (G.Adj u v ↔ b = true) := by
    let e := s.orderEmbOfFin hs
    let l : Fin k → Fin (Nat.log 3 n ^ (d + 1)) := fun i => ⟨i.val, by omega⟩
    let r : Fin k → Fin (Nat.log 3 n ^ (d + 1)) := fun i => ⟨k + i.val, by omega⟩
    have il : Function.Injective l := fun _ _ h => Fin.ext (congrArg (@Fin.val (Nat.log 3 n ^ (d + 1))) h)
    have ir : Function.Injective r := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (Nat.log 3 n ^ (d + 1))) h))
    obtain ⟨i, j, hij⟩ := hn (e ∘ l) (e ∘ r) (e.injective.comp il) (e.injective.comp ir) b
    have lt : e (l i) < e (r j) := e.strictMono (show i.val < k + j.val by omega)
    refine ⟨e (l i), s.orderEmbOfFin_mem hs _, e (r j), s.orderEmbOfFin_mem hs _, lt.ne, ?_⟩
    change f (n, (e (l i)).val, (e (r j)).val) = b at hij
    have hv : (e (l i)).val < (e (r j)).val := lt
    unfold G Erdos78.stronglyExplicitGraph
    rw [SimpleGraph.fromRel_adj]
    dsimp only [forward]
    rw [if_pos hv, if_neg (Nat.not_lt_of_ge hv.le), hij]
    simp [lt.ne]
  constructor
  · intro s h
    obtain ⟨u, hu, v, hv, huv, hb⟩ := both s h.card_eq false
    exact Bool.false_ne_true (hb.mp (h.isClique hu hv huv))
  · intro s h
    obtain ⟨u, hu, v, hv, huv, hb⟩ := both s h.card_eq true
    exact (h.isClique hu hv huv).2 (hb.mpr rfl)

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R2_H2_R1
