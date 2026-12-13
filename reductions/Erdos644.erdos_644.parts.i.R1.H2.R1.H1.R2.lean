import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R2

-- Four-wise intersection, allowing repetitions.
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Set (Finset V)) (k : ℕ),
    (∀ e ∈ F, e.card ≤ k) →
    (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F,
      ∃ x ∈ a, x ∈ b ∧ x ∈ c ∧ x ∈ d) →
    F.HasFiniteTransversal (k/3+1)

-- Each edge has a small-overlap partner, yet every triple has a large
-- union of pair intersections.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∃ b ∈ G, (a ∩ b).card ≤ k/4) →
    (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      (3*m+4)*k/(4*m) < ((a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c)).card + (k/3+1)) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

lemma four_bound : H1 := by
  intro V inst F k size four
  by_contra bad
  let t := k/3+1
  have miss (s : Finset V) (hs : s.card ≤ t) : ∃ e ∈ F, ∀ x ∈ s, x ∉ e := by
    by_contra! h
    exact bad ⟨s, hs, h⟩
  have shrink (s : Finset V) : ∃ e ∈ F, (s ∩ e).card ≤ s.card - t := by
    obtain ⟨u, hu, eq⟩ := Finset.exists_subset_card_eq (min_le_left s.card t)
    obtain ⟨e, he, avoid⟩ := miss u (eq.le.trans (min_le_right _ _))
    refine ⟨e, he, (Finset.card_le_card (show s ∩ e ⊆ s \ u from ?_)).trans ?_⟩
    · intro x hx
      obtain ⟨xs, xe⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨xs, fun xu => avoid x xu xe⟩
    · rw [Finset.card_sdiff_of_subset hu, eq]
      omega
  obtain ⟨a, ha, _⟩ := miss ∅ (by simp)
  obtain ⟨b, hb, h₁⟩ := shrink a
  obtain ⟨c, hc, h₂⟩ := shrink (a ∩ b)
  obtain ⟨d, hd, h₃⟩ := shrink (a ∩ b ∩ c)
  obtain ⟨x, xa, xb, xc, xd⟩ := four a ha b hb c hc d hd
  have pos : 0 < (a ∩ b ∩ c ∩ d).card :=
    Finset.card_pos.mpr ⟨x, by simp [xa, xb, xc, xd]⟩
  have := size a ha
  dsimp [t] at *
  omega

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1.H1 := by
  intro four dense m hm
  obtain ⟨K, core⟩ := dense m hm
  refine ⟨max K m, ?_⟩
  intro k hk V inst G uniform seven hard
  by_contra bad
  apply bad
  have mk : m ≤ k := by omega
  apply core k (by omega) V G uniform seven hard
  · intro a ha
    by_contra! large
    obtain ⟨s, sub, eq⟩ := Finset.exists_subset_card_eq
      (show k/4 ≤ a.card by rw [uniform a ha]; omega)
    apply bad
    refine ⟨a \ s, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub, uniform a ha, eq]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*m)).mpr
      nlinarith [Nat.mul_le_mul_left m (show 4*(k-k/4) ≤ 3*k+3 by omega)]
    · intro e he
      by_contra! miss
      have sub' : a ∩ e ⊆ s := by
        intro x hx
        obtain ⟨xa, xe⟩ := Finset.mem_inter.mp hx
        exact of_not_not fun xs => miss x (Finset.mem_sdiff.mpr ⟨xa,xs⟩) xe
      exact (large e he).not_ge ((Finset.card_le_card sub').trans eq.le)
  · intro a ha b hb c hc
    let P := (a ∩ b) ∪ (a ∩ c) ∪ (b ∩ c)
    let F := {e : Finset V | e ∈ G ∧ ∀ x ∈ P, x ∉ e}
    by_contra! small
    obtain ⟨t, ht, hit⟩ := four V F k (fun e he => (uniform e he.1).le) (by
      intro d hd e he f hf g hg
      let E : Finset (Finset V) := {a,b,c,d,e,f,g}
      have sub : E ⊆ G := by
        intro u hu
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hc
        · exact hd.1
        · exact he.1
        · exact hf.1
        · exact hg.1
      have few : E.card ≤ 7 := by
        dsimp [E]
        iterate 6 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        simp
      obtain ⟨s, hs, cover⟩ := seven E sub few
      obtain ⟨x, xs, xa⟩ := cover a (by simp [E])
      obtain ⟨y, ys, yb⟩ := cover b (by simp [E])
      obtain ⟨z, zs, zc⟩ := cover c (by simp [E])
      have shared : ∃ p ∈ s, p ∈ P := by
        by_cases xy : x = y
        · subst y
          exact ⟨x, xs, by simp [P, xa, yb]⟩
        by_cases xz : x = z
        · subst z
          exact ⟨x, xs, by simp [P, xa, zc]⟩
        by_cases yz : y = z
        · subst z
          exact ⟨y, ys, by simp [P, yb, zc]⟩
        have h := Finset.card_le_card (show ({x,y,z} : Finset V) ⊆ s by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl|rfl|rfl <;> assumption)
        simp [xy,xz,yz] at h
        omega
      obtain ⟨p, ps, pp⟩ := shared
      have rest (u : Finset V) (hu : u ∈ F) (ue : u ∈ E) : ∃ q ∈ s.erase p, q ∈ u := by
        obtain ⟨q, qs, qu⟩ := cover u ue
        exact ⟨q, Finset.mem_erase.mpr ⟨fun eq => hu.2 p pp (eq ▸ qu), qs⟩, qu⟩
      obtain ⟨q, qs, qd⟩ := rest d hd (by simp [E])
      have unique := Finset.card_le_one.mp (show (s.erase p).card ≤ 1 by
        rw [Finset.card_erase_of_mem ps]; omega)
      have all (u : Finset V) (hu : u ∈ F) (ue : u ∈ E) : q ∈ u := by
        obtain ⟨r, rs, ru⟩ := rest u hu ue
        rwa [unique q qs r rs]
      exact ⟨q, qd, all e he (by simp [E]), all f hf (by simp [E]), all g hg (by simp [E])⟩)
    apply bad
    refine ⟨P ∪ t, (Finset.card_union_le _ _).trans ((Nat.add_le_add_left ht _).trans small), ?_⟩
    intro e he
    by_cases h : ∃ x ∈ P, x ∈ e
    · obtain ⟨x, hx, xe⟩ := h
      exact ⟨x, Finset.mem_union_left _ hx, xe⟩
    · push Not at h
      obtain ⟨x, hx, xe⟩ := hit e ⟨he,h⟩
      exact ⟨x, Finset.mem_union_right _ hx, xe⟩

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R2
