import OMAReductions.R_Erdos949_erdos_949_R2

namespace OMA.R_Erdos949_erdos_949_R2_H1_R1

open Cardinal OMA.R_Erdos949_erdos_949_R2
open scoped Pointwise

/-- A small family of pairs cannot cover continuum many points by opposite
translates when all the corresponding sum representation counts are bounded. -/
def H1 : Prop :=
  ∀ (S B X : Set ℝ), #B < 𝔠 → #X = 𝔠 →
    (∀ x ∈ X, ∃ a ∈ B, ∃ b ∈ B, a + x ∈ S ∧ b - x ∈ S) →
    ∀ κ : Cardinal, κ < 𝔠 → ∃ a ∈ B, ∃ b ∈ B,
      κ < #{y : ℝ | y ∈ S ∧ a + b - y ∈ S}

/-- Residual case. A small sum-independent set supplies centers with cofinal
representation counts. At every center almost all offsets are themselves
in S (hence also their negatives, after discarding another small set). -/
def H2 : Prop :=
  ∀ S : Set ℝ, (∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) →
    (∀ t : ℝ, #{x : ℝ | x ∉ S ∧ x - t ∈ S ∧ x + t ∈ S} < 𝔠) →
    (∀ s ∈ S, #{x : ℝ | x ∈ S ∧ 2 * s - x ∈ S} < 𝔠) →
    (∀ c : ℝ, #{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} < 𝔠) →
    (#{d : ℝ | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠} = 𝔠) →
    ∀ B ⊆ Sᶜ, #B < 𝔠 → B + B ⊆ Sᶜ →
    (∀ κ : Cardinal, κ < 𝔠 → ∃ a ∈ B, ∃ b ∈ B,
      κ < #{y : ℝ | y ∈ S ∧ a + b - y ∈ S}) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

lemma cover (X : Set ℝ) (R : ℝ → ℝ → Prop)
    (symm : ∀ {a b}, R a b → R b a) (hdiag : ∀ x ∈ X, ¬ R x x) :
    ∃ A ⊆ X, (∀ a ∈ A, ∀ b ∈ A, ¬ R a b) ∧
      ∀ x ∈ X, x ∉ A → ∃ a ∈ A, R a x := by
  let C : Set (Set ℝ) := {B | B ⊆ X ∧ ∀ a ∈ B, ∀ b ∈ B, ¬ R a b}
  have hchain : ∀ D ⊆ C, IsChain (· ⊆ ·) D →
      ∃ ub ∈ C, ∀ s ∈ D, s ⊆ ub := by
    intro D hD hc
    refine ⟨⋃₀ D, ⟨?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · rintro x ⟨B, hB, hx⟩
      exact (hD hB).1 hx
    · rintro a ⟨B, hB, ha⟩ b ⟨B', hB', hb⟩
      obtain ⟨E, hE, hBE, hB'E⟩ := hc.directedOn B hB B' hB'
      exact (hD hE).2 a (hBE ha) b (hB'E hb)
  obtain ⟨A, ⟨hAX, hA⟩, hmax⟩ := zorn_subset C hchain
  refine ⟨A, hAX, hA, ?_⟩
  intro x hx hxA
  by_contra! hN
  have hadm : insert x A ∈ C := by
    refine ⟨Set.insert_subset hx hAX, ?_⟩
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hdiag _ hx
    · exact fun h => hN b hb (symm h)
    · exact hN a ha
    · exact hA a ha b hb
  exact hxA (hmax hadm (Set.subset_insert x A) (Set.mem_insert x A))

theorem main : H1 → H2 → OMA.R_Erdos949_erdos_949_R2.H1 := by
  intro count residual S sf hm hr hd
  by_cases ho : ∀ c : ℝ, #{x : ℝ | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S} < 𝔠
  · let D : Set ℝ := {d | d ≠ 0 ∧ #{x : ℝ | x ∈ S ∧ x + d ∈ S} = 𝔠}
    let X : Set ℝ := {x | x ∉ S ∧ -x ∉ S ∧ x + x ∉ S ∧ -x + -x ∉ S}
    have hX : #X = 𝔠 := by
      let f (d : ℝ) := d / 2
      have hi : Function.Injective f := by
        intro a b e
        dsimp [f] at e
        linarith
      have sub : f '' D ⊆ X := by
        rintro _ ⟨d, h, rfl⟩
        obtain ⟨y, hy, hz, mid⟩ : ∃ y ∈ S, y + d ∈ S ∧ y + f d ∈ S := by
          by_contra! hn
          have hs : (fun y : ℝ => y + f d) '' {y : ℝ | y ∈ S ∧ y + d ∈ S} ⊆
              {x : ℝ | x ∉ S ∧ x - f d ∈ S ∧ x + f d ∈ S} := by
            rintro _ ⟨y, ⟨hy, hz⟩, rfl⟩
            refine ⟨hn y hy hz, by simpa, ?_⟩
            rwa [show y + f d + f d = y + d by dsimp [f]; ring]
          have hl := (mk_le_mk_of_subset hs).trans_lt (hm (f d))
          rw [mk_image_eq (add_left_injective (f d)), h.2] at hl
          exact lt_irrefl _ hl
        refine ⟨fun e => sf y hy _ e mid, fun e => sf _ mid _ e (by simpa),
          fun e => sf y hy _ e ?_, fun e => sf _ hz _ e ?_⟩
        · rwa [show y + (f d + f d) = y + d by dsimp [f]; ring]
        · rwa [show y + d + (-f d + -f d) = y by dsimp [f]; ring]
      have hl := mk_le_mk_of_subset sub
      rw [mk_image_eq hi, show #D = 𝔠 from hd] at hl
      exact (continuum_upper X).antisymm hl
    obtain ⟨B, hb, hind, hc⟩ := cover X (fun a b => a + b ∈ S)
      (by intro a b h; rwa [add_comm]) (fun x hx => hx.2.2.1)
    have bs : B ⊆ Sᶜ := fun _ h => (hb h).1
    have bb : B + B ⊆ Sᶜ := by
      rintro _ ⟨a, ha, b, h, rfl⟩
      exact hind a ha b h
    rcases (continuum_upper B).lt_or_eq with small | big
    · let E := B ∪ (fun x : ℝ => -x) '' B
      have he : #E < 𝔠 := (mk_union_le _ _).trans_lt
        (add_lt_of_lt aleph0_le_continuum small (mk_image_le.trans_lt small))
      apply residual S sf hm hr ho hd B bs small bb
      apply count S B (X \ E) small (continuum_diff X E hX he)
      rintro x ⟨hx, hn⟩
      obtain ⟨a, ha, hax⟩ := hc x hx (fun h => hn (Or.inl h))
      have neg : -x ∈ X := by
        simp only [X, Set.mem_setOf_eq, neg_neg]
        exact ⟨hx.2.1, hx.1, hx.2.2.2, hx.2.2.1⟩
      obtain ⟨b, hb', hbx⟩ := hc (-x) neg (fun h => hn (Or.inr ⟨-x, h, neg_neg x⟩))
      exact ⟨a, ha, b, hb', hax, by rwa [sub_eq_add_neg]⟩
    · exact ⟨B, bs, big, bb⟩
  · push Not at ho
    obtain ⟨c, h⟩ := ho
    refine ⟨{x | x ∉ S ∧ c + x ∈ S ∧ c - x ∈ S}, fun _ hx => hx.1,
      (continuum_upper _).antisymm h, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩ hab
    apply sf (c - b) hb.2.2 (a + b) hab
    rw [show c - b + (a + b) = c + a by ring]
    exact ha.2.1

end OMA.R_Erdos949_erdos_949_R2_H1_R1
