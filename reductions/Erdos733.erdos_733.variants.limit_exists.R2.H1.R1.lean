import OMAReductions.R_Erdos733_erdos_733_variants_limit_exists_R2

/-!
Use the low binary digits of each multiplicity. Under the rich-line
estimate the discarded quotients have arbitrarily small mean per coordinate.
The remaining counting estimate is independent of planar geometry.
-/

open Erdos733 EuclideanGeometry Finset Filter Topology

namespace OMA.R_Erdos733_erdos_733_variants_limit_exists_R2_H1_R1

/-- The square-root case of the Szemerédi–Trotter rich-line estimate. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ X ∈ allLinesSequences n,
      (∑ x ∈ range (k*n.sqrt+1), if n.sqrt ≤ k*x then X.count x else 0) ≤ C*n.sqrt

/-- Entropy for a fixed number of low bits per size. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ b : ℕ, ∃ c : ℝ, Tendsto (fun n : ℕ =>
    let record := fun (X : List ℕ) (x : ℕ) =>
      if n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt then X.count x % (2^b) else 0
    Real.log ((record '' allLinesSequences n).ncard : ℝ) / Real.sqrt n) atTop (𝓝 c)

/-- Sparse weak compositions. By stars and bars the cardinality is at most
choose(k*m+1+floor(C*m/2^b), floor(C*m/2^b)). -/
def H3 : Prop :=
  ∀ k C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ b : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ S : Set (ℕ → ℕ), S.Finite →
      (∀ f ∈ S, (∀ x : ℕ, k*m < x → f x = 0) ∧
        2^b * (∑ x ∈ range (k*m+1), f x) ≤ C*m) →
      Real.log (S.ncard : ℝ) ≤ δ*m

section Proof

-- Finite profile construction from the parent reduction (credit @Pixelstorm44).
private noncomputable def through (u v : ℝ²) (hne : u ≠ v) : Line :=
  ⟨affineSpan ℝ {u,v}, ⟨u, left_mem_affineSpan_pair _ _ _⟩, by
    rw [IsLine, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hne)⟩

private theorem through_left (u v : ℝ²) (hne : u ≠ v) : u ∈ (through u v hne).val :=
  left_mem_affineSpan_pair _ _ _

private theorem through_right (u v : ℝ²) (hne : u ≠ v) : v ∈ (through u v hne).val :=
  right_mem_affineSpan_pair _ _ _

private theorem eq_through {ℓ : Line} {u v : ℝ²} (hu : u ∈ ℓ.val) (hv : v ∈ ℓ.val) (hne : u ≠ v) :
    ℓ = through u v hne := by
  have hc : Collinear ℝ (ℓ.val : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe]
    exact ℓ.property.2.le
  apply Subtype.ext
  simp only [through]
  rw [hc.affineSpan_eq_of_ne hu hv hne, AffineSubspace.affineSpan_coe]

open scoped Classical in
private noncomputable def lines (P : Finset ℝ²) : Finset Line :=
  P.offDiag.attach.image (fun uv => through uv.val.1 uv.val.2 (mem_offDiag.mp uv.property).2.2)

private theorem mem_lines {P : Finset ℝ²} {ℓ : Line} : ℓ ∈ lines P ↔ 2 ≤ lineCount P ℓ := by
  classical
  constructor
  · intro h
    obtain ⟨uv, -, rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv,hn⟩ := mem_offDiag.mp uv.property
    unfold lineCount
    exact Nat.succ_le_of_lt (Finset.one_lt_card.mpr
      ⟨uv.val.1, mem_filter.mpr ⟨hu, through_left _ _ _⟩,
        uv.val.2, mem_filter.mpr ⟨hv, through_right _ _ _⟩, hn⟩)
  · intro h
    unfold lineCount at h
    obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp (show 1 < _ from h)
    obtain ⟨huP,huL⟩ := mem_filter.mp hu
    obtain ⟨hvP,hvL⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨⟨(u,v), mem_offDiag.mpr ⟨huP,hvP,hn⟩⟩,
      mem_attach _ _, (eq_through huL hvL hn).symm⟩

private theorem card_lines (P : Finset ℝ²) : (lines P).card ≤ P.card*P.card := by
  classical
  calc
    (lines P).card ≤ P.offDiag.card := by unfold lines; exact card_image_le.trans_eq card_attach
    _ ≤ P.card*P.card := by
      rw [← card_product]
      exact card_le_card fun _ h => mem_product.mpr ⟨(mem_offDiag.mp h).1, (mem_offDiag.mp h).2.1⟩

private theorem finite_sequences (n : ℕ) : (allLinesSequences n).Finite := by
  classical
  let W := ⋃ m : Fin (n*n+1), Set.range (fun F : Fin m.val → Fin (n+1) =>
    List.ofFn fun i => (F i).val)
  have hW : W.Finite := by
    unfold W
    exact Set.finite_iUnion fun _ => Set.finite_range _
  apply hW.subset
  intro X hX
  obtain ⟨P,hP,L,hL,rfl⟩ := hX
  have hLe : L = lines P := Finset.ext fun ℓ => (hL ℓ).trans mem_lines.symm
  subst L
  let Y := lineSizeSequence P (lines P)
  have hlen : Y.length ≤ n*n := by
    simpa [Y, lineSizeSequence, lineSizeMultiset, hP] using card_lines P
  let m : Fin (n*n+1) := ⟨Y.length, by omega⟩
  have hvals (a : ℕ) (ha : a ∈ Y) : a ≤ n := by
    simp only [Y, lineSizeSequence, lineSizeMultiset, Multiset.mem_sort, Multiset.mem_map] at ha
    obtain ⟨ℓ,hℓ,rfl⟩ := ha
    rw [← hP]
    exact Finset.card_le_card (filter_subset _ _)
  let F (i : Fin m.val) : Fin (n+1) :=
    ⟨Y[i.val], Nat.lt_succ_of_le (hvals _ (List.getElem_mem _))⟩
  change Y ∈ W
  exact Set.mem_iUnion.mpr ⟨m, ⟨F, List.ofFn_getElem⟩⟩

private theorem profiles_nonempty (n : ℕ) : (allLinesSequences n).Nonempty := by
  obtain ⟨P, hp⟩ := Finset.exists_card_eq (α := ℝ²) n
  exact ⟨lineSizeSequence P (lines P), P, hp, lines P, fun _ => mem_lines, rfl⟩

private def full (k n : ℕ) (X : List ℕ) (x : ℕ) :=
  if n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt then X.count x else 0

private def bits (k n b : ℕ) (X : List ℕ) (x : ℕ) :=
  if n.sqrt ≤ k*x ∧ x ≤ k*n.sqrt then X.count x % (2^b) else 0

private def rest (k n b : ℕ) (X : List ℕ) (x : ℕ) :=
  full k n X x / 2^b

private noncomputable def rate (n : ℕ) (f : List ℕ → ℕ → ℕ) :=
  Real.log ((f '' allLinesSequences n).ncard : ℝ) / Real.sqrt n

private theorem sandwich (k n b : ℕ) :
    rate n (bits k n b) ≤ rate n (full k n) ∧
    rate n (full k n) ≤ rate n (bits k n b) + rate n (rest k n b) := by
  let lo (f : ℕ → ℕ) (x : ℕ) := f x % (2^b)
  let hi (f : ℕ → ℕ) (x : ℕ) := f x / (2^b)
  have hlo (X : List ℕ) : lo (full k n X) = bits k n b X := by
    funext x
    simp only [lo, full, bits]
    split <;> simp
  have pos (f : List ℕ → ℕ → ℕ) :
      (0 : ℝ) < ((f '' allLinesSequences n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos ((finite_sequences n).image f)).mpr
      ((profiles_nonempty n).image f)
  constructor
  · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.log_le_log (pos _)
    apply Nat.cast_le.mpr
    have h := Set.ncard_image_le (f := lo) ((finite_sequences n).image (full k n))
    simpa only [Set.image_image, hlo] using h
  · let enc (f : ℕ → ℕ) := (lo f, hi f)
    let U := (bits k n b '' allLinesSequences n) ×ˢ (rest k n b '' allLinesSequences n)
    have maps : ∀ f ∈ full k n '' allLinesSequences n, enc f ∈ U := by
      rintro _ ⟨X,hX,rfl⟩
      exact ⟨⟨X,hX,(hlo X).symm⟩, X,hX,rfl⟩
    have inj : Set.InjOn enc (full k n '' allLinesSequences n) := by
      intro f _ g _ e
      funext x
      have h := congrArg (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 x + 2^b * p.2 x) e
      simpa only [enc, lo, hi, Nat.mod_add_div] using h
    have fin : U.Finite := ((finite_sequences n).image _).prod ((finite_sequences n).image _)
    have h := Set.ncard_le_ncard_of_injOn enc maps inj fin
    unfold U at h
    rw [Set.ncard_prod] at h
    unfold rate
    rw [← add_div, ← Real.log_mul (pos _).ne' (pos _).ne', ← Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Real.log_le_log (pos _) (Nat.cast_le.mpr h))
      (Real.sqrt_nonneg _)

theorem main : H1 → H2 → H3 → OMA.R_Erdos733_erdos_733_variants_limit_exists_R2.H1 := by
  intro rich low sparse k hk
  change ∃ c : ℝ, Tendsto (fun n => rate n (full k n)) atTop (𝓝 c)
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : 0 < ε / 4 := by linarith
  obtain ⟨C,hC⟩ := rich k hk
  obtain ⟨b,hb⟩ := sparse k C _ he
  obtain ⟨c,hc⟩ := low k hk b
  change Tendsto (fun n => rate n (bits k n b)) atTop (𝓝 c) at hc
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m*m)] with n hn
    exact Nat.le_sqrt.mpr hn
  have approx : ∀ᶠ n : ℕ in atTop,
      c - ε/4 < rate n (full k n) ∧ rate n (full k n) < c + ε/2 := by
    filter_upwards [hC, hs.eventually hb, Metric.tendsto_nhds.mp hc _ he,
      eventually_gt_atTop (0 : ℕ)] with n hn hm hd hn0
    have err : rate n (rest k n b) ≤ ε/4 := by
      apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (n : ℝ))).mpr
      have hroot : (n.sqrt : ℝ) ≤ Real.sqrt n :=
        Real.le_sqrt_of_sq_le (by simpa [pow_two] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le n))
      apply le_trans _ (mul_le_mul_of_nonneg_left hroot he.le)
      apply hm _ ((finite_sequences n).image _)
      rintro _ ⟨X,hX,rfl⟩
      constructor
      · intro x hx
        simp [rest, full, Nat.not_le.mpr hx]
      · rw [Finset.mul_sum]
        apply le_trans _ (hn X hX)
        apply Finset.sum_le_sum
        intro x hx
        have hle : x ≤ k*n.sqrt := Nat.le_of_lt_succ (mem_range.mp hx)
        simpa [rest, full, hle] using Nat.mul_div_le (full k n X x) (2^b)
    rw [Real.dist_eq, abs_lt] at hd
    obtain ⟨hl,hu⟩ := sandwich k n b
    constructor <;> linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp approx
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  obtain ⟨hm₁,hm₂⟩ := hN m hm
  obtain ⟨hn₁,hn₂⟩ := hN n hn
  constructor <;> linarith

end Proof

end OMA.R_Erdos733_erdos_733_variants_limit_exists_R2_H1_R1
