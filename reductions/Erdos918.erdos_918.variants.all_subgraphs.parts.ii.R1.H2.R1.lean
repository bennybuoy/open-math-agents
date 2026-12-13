import OMAReductions.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1

/-!
A separation problem for pairs of disjoint sets. A separator contains the
first set and misses the second. On small pieces we allow finitely many
earlier conflicts per pair. Greedy refinement removes these exceptions.
The countable cofinality argument keeps the local test strictly below ℵ_ω.
-/

open Cardinal
open scoped Ordinal

namespace OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1_H2_R1

/-- Split a set of size at most ℵ_ω into countably many smaller pieces. -/
def H1 : Prop :=
  ∀ X : Type, #X ≤ ℵ_ ω → ∃ p : X → ℕ, ∀ n, #{x | p x = n} < ℵ_ ω

/-- No countable list separates all pairs. On each smaller sample one can
group the pairs so each has only finitely many earlier incompatible pairs
in its group. The groups need not come with separators. -/
def H2 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  ∃ A B : I → Set I, (∀ x, Disjoint (A x) (B x)) ∧
    (∀ D : ℕ → Set I, ∃ x, ∀ n, ¬ (A x ⊆ D n ∧ Disjoint (B x) (D n))) ∧
    ∀ S : Set I, #S < ℵ_ ω → ∃ g : I → ℕ, ∀ x ∈ S,
      {y | y ∈ S ∧ y < x ∧ g y = g x ∧
        (¬ Disjoint (A y) (B x) ∨ ¬ Disjoint (A x) (B y))}.Finite

theorem split_small : H1 := by
  intro X hX
  let T := fun n : ℕ ↦ (ℵ_ (n : Ordinal) : Cardinal.{0}).ord.ToType
  have h : #X ≤ #(Σ n : ℕ, T n) := by
    apply hX.trans
    rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0, ciSup_le_iff' bddAbove_of_small]
    rintro ⟨a,ha⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    change ℵ_ (n : Ordinal) ≤ _
    rw [← Cardinal.mk_ord_toType (ℵ_ (n : Ordinal))]
    exact Cardinal.mk_le_of_injective (f := fun t : T n ↦ (⟨n,t⟩ : Σ m, T m))
      (fun a b he ↦ by simpa using he)
  obtain ⟨e⟩ := h
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨fun _ ↦ 0, fun n ↦ by simp [Cardinal.aleph_pos]⟩
  refine ⟨fun x ↦ (e x).1, fun j ↦ ?_⟩
  have sub : {x | (e x).1 = j} ⊆ Set.range
      (fun t : T j ↦ Function.invFun e ⟨j,t⟩) := by
    intro x hx
    change (e x).1 = j at hx
    subst j
    exact ⟨(e x).2, Function.leftInverse_invFun e.injective x⟩
  refine (Cardinal.mk_le_mk_of_subset sub).trans_lt (Cardinal.mk_range_le.trans_lt ?_)
  rw [show #(T j) = ℵ_ (j : Ordinal) from Cardinal.mk_ord_toType _]
  exact Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 j)

theorem greedy {X : Type} [LinearOrder X] [WellFoundedLT X]
    (R : X → X → Prop) (h : ∀ x, {y | y < x ∧ R y x}.Finite) :
    ∃ f : X → ℕ, ∀ x y, y < x → R y x → f y ≠ f x := by
  classical
  let step := fun (x : X) (rec : ∀ y : X, y < x → ℕ) ↦
    letI := (h x).fintype
    let v := fun y : {y | y < x ∧ R y x} ↦ rec y.val y.property.1
    Finset.univ.sup v + 1
  let f := (wellFounded_lt (α := X)).fix step
  refine ⟨f, fun x y hy hr ↦ ?_⟩
  have eq : f x = step x (fun z _ ↦ f z) := WellFounded.fix_eq _ _ _
  rw [eq]
  let := (h x).fintype
  exact (Nat.lt_succ_of_le (Finset.le_sup
    (f := fun z : {z | z < x ∧ R z x} ↦ f z.val)
    (Finset.mem_univ (⟨y,hy,hr⟩ : {z | z < x ∧ R z x})))).ne

theorem main : H1 → H2 →
    OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1.H2 := by
  classical
  intro split pairs
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  obtain ⟨A,B,hab,bad,localize⟩ := pairs
  let R := fun x y : I ↦ ¬ Disjoint (A x) (B y) ∨ ¬ Disjoint (A y) (B x)
  have column (i : I) : ∃ f : I → ℕ, ∀ x y, x ≤ i → y ≤ i → x < y →
      R x y → f x ≠ f y := by
    have hI : #I = ℵ_ (ω + 1) := Cardinal.mk_ord_toType _
    have hi : #(Set.Iic i) < #I := Cardinal.mk_Iic_lt i
      (by rw [hI]; exact (Ordinal.type_toType _).symm)
      (hI.symm ▸ Cardinal.aleph0_le_aleph _)
    obtain ⟨p,hp⟩ := split (Set.Iic i) (Order.lt_succ_iff.mp
      (hi.trans_le (hI.le.trans (Cardinal.succ_aleph ω).ge)))
    let S := fun n ↦ Subtype.val '' {x : Set.Iic i | p x = n}
    choose g hg using fun n ↦ localize (S n) (Cardinal.mk_image_le.trans_lt (hp n))
    let Q := fun n (x y : I) ↦ x ∈ S n ∧ y ∈ S n ∧ g n x = g n y ∧ R x y
    have fin (n : ℕ) (y : I) : {x | x < y ∧ Q n x y}.Finite := by
      by_cases hy : y ∈ S n
      · exact (hg n y hy).subset fun x hx ↦ ⟨hx.2.1,hx.1,hx.2.2.2⟩
      · simp [Q,hy]
    choose f hf using fun n ↦ greedy (Q n) (fin n)
    obtain ⟨code,hc⟩ := Countable.exists_injective_nat (ℕ × ℕ × ℕ)
    let d := fun x : I ↦ if h : x ≤ i then p ⟨x,h⟩ else 0
    have mem (x : I) (hx : x ≤ i) : x ∈ S (d x) :=
      ⟨⟨x,hx⟩, by simp [d,hx], rfl⟩
    refine ⟨fun x ↦ code (d x,g (d x) x,f (d x) x), fun x y hx hy hxy hr he ↦ ?_⟩
    have eq := hc he
    simp only [Prod.mk.injEq] at eq
    have hn := eq.1
    rw [← hn] at eq
    have my := mem y hy
    rw [← hn] at my
    exact hf (d x) y x hxy ⟨mem x hx,my,eq.2.1,hr⟩ eq.2.2
  choose f hf using column
  refine ⟨fun x i ↦ f i x, fun c ↦ ?_⟩
  obtain ⟨x,hx⟩ := bad (fun n ↦ {z | ∃ y, c y = n ∧ z ∈ A y})
  have h := hx (c x)
  have nd : ¬ Disjoint (B x) {z | ∃ y, c y = c x ∧ z ∈ A y} := fun hd ↦ h ⟨fun z hz ↦ ⟨x,rfl,hz⟩,hd⟩
  rw [Set.disjoint_left] at nd
  push Not at nd
  obtain ⟨z,hz,y,he,ha⟩ := nd
  have hn : ¬ Disjoint (A y) (B x) := fun hd ↦ Set.disjoint_left.mp hd ha hz
  refine ⟨y,x,he,max x y,fun k hk ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hk
  rcases lt_trichotomy y x with hy|hy|hy
  · exact hf k y x h₂ h₁ hy (.inl hn)
  · exact False.elim (hn (hy ▸ hab x))
  · exact (hf k x y h₁ h₂ hy (.inr hn)).symm

end OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1_H2_R1
