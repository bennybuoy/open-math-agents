import OMAReductions.R_Erdos78_erdos_78_R4

namespace OMA.R_Erdos78_erdos_78_R4_H1_R1
open Filter Real ComplexityTheory Erdos78

-- A two-source disperser for flat sources. Rows and columns need no symmetry.
def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ d : ℕ × ℕ × ℕ → Bool, IsPolyTime d ∧
    ∀ᶠ n in atTop, ∀ A B : Finset (Fin n),
      A.card = ⌈c * log n⌉₊ → B.card = ⌈c * log n⌉₊ →
      ∀ b : Bool, ∃ x ∈ A, ∃ y ∈ B, d (n, x.val, y.val) = b

-- Keep only the strict upper triangle before fromRel symmetrizes it.
def H2 : Prop := ∀ d : ℕ × ℕ × ℕ → Bool, IsPolyTime d → IsPolyTime (fun p : ℕ × ℕ × ℕ => if p.2.1 < p.2.2 then d p else false)

-- Take the first and last k elements in increasing order.
def H3 : Prop := ∀ (n k : ℕ) (S : Finset (Fin n)), 2 * k ≤ S.card →
  ∃ A B : Finset (Fin n), A ⊆ S ∧ B ⊆ S ∧ A.card = k ∧ B.card = k ∧
    ∀ x ∈ A, ∀ y ∈ B, x < y

theorem main : H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_R4.H1 := by
  rintro ⟨c, hc, d, hd, hmix⟩ htime hsplit
  let upper := fun (d : ℕ × ℕ × ℕ → Bool) (p : ℕ × ℕ × ℕ) => if p.2.1 < p.2.2 then d p else false
  refine ⟨4 * c, by positivity, upper d, htime d hd, ?_⟩
  have hlim : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmix, hlim.eventually (eventually_ge_atTop (1 / c))] with n hm hn
  have hone : 1 ≤ c * log n := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hn
  have hsize : 2 * ⌈c * log n⌉₊ ≤ ⌈4 * c * log n⌉₊ := by
    have hu := Nat.ceil_lt_add_one (show 0 ≤ c * log n by linarith)
    have hl := Nat.le_ceil (4 * c * log n)
    exact_mod_cast (show (2 : ℝ) * ↑⌈c * log n⌉₊ ≤ ↑⌈4 * c * log n⌉₊ by linarith)
  have witness (S : Finset (Fin n)) (hs : S.card = ⌈4 * c * log n⌉₊) (b : Bool) :
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ((stronglyExplicitGraph (upper d) n).Adj x y ↔ b = true) := by
    obtain ⟨A, B, ha, hb, hka, hkb, hord⟩ :=
      hsplit n _ S (hsize.trans_eq hs.symm)
    obtain ⟨x, hx, y, hy, he⟩ := hm A B hka hkb b
    have hxy := hord x hx y hy
    have hv : x.val < y.val := hxy
    refine ⟨x, ha hx, y, hb hy, hxy.ne, ?_⟩
    unfold stronglyExplicitGraph
    rw [SimpleGraph.fromRel_adj]
    change (x ≠ y ∧ ((if x.val < y.val then d (n, x.val, y.val) else false) = true ∨
      (if y.val < x.val then d (n, y.val, x.val) else false) = true)) ↔ b = true
    rw [if_pos hv, if_neg (not_lt_of_ge hv.le), he]
    exact ⟨fun h => h.2.resolve_right Bool.false_ne_true, fun h => ⟨hxy.ne, Or.inl h⟩⟩
  constructor
  · intro S h
    obtain ⟨x, hx, y, hy, hne, he⟩ := witness S h.card_eq false
    exact Bool.false_ne_true (he.mp (h.isClique hx hy hne))
  · intro S h
    obtain ⟨x, hx, y, hy, hne, he⟩ := witness S h.card_eq true
    exact (h.isClique hx hy hne).2 (he.mpr rfl)

end OMA.R_Erdos78_erdos_78_R4_H1_R1
