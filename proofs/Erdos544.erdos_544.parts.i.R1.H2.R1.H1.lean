import OMAReductions.R_Erdos544_erdos_544_parts_i_R1_H2_R1

/-! Triangle-free graphs with arbitrarily large order to independence number ratio. -/
namespace ProbeConstruction

-- Each label indexes an independent set (a probe). Every independent
-- family admits distinct representatives among the probes containing it.
structure System (X Y : Type) where
  E : X → X → Prop
  P : Y → X → Prop
  symm : ∀ a b, E a b → E b a
  tri : ∀ a b c, E a b → E b c → E a c → False
  free : ∀ i a b, P i a → P i b → E a b → False
  assign : ∀ I : X → Prop, (∀ a b, I a → I b → E a b → False) →
    ∃ f : X → Y, (∀ a, I a → P (f a) a) ∧
      ∀ a b, I a → I b → f a = f b → a = b

variable {X Y : Type} (G : System X Y)
open Sum

def edge : X ⊕ X ⊕ Y → X ⊕ X ⊕ Y → Prop
  | inl a, inl b => G.E a b
  | inr (inl a), inr (inl b) => G.E a b
  | inr (inl a), inr (inr i) => G.P i a
  | inr (inr i), inr (inl a) => G.P i a
  | _, _ => False

def probe (i : Y × Y × Bool) : X ⊕ X ⊕ Y → Prop
  | inl a => G.P i.1 a
  | inr (inl a) => i.2.2 = false ∧ G.P i.2.1 a
  | inr (inr j) => i.2.2 = true ∧ i.2.1 = j

theorem triangle (a b c : X ⊕ X ⊕ Y) :
    edge G a b → edge G b c → edge G a c → False := by
  have ht := G.tri
  have hf := G.free
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    rcases c with _ | (_ | _) <;> simp only [edge] <;> grind

-- Reserve one bit at each second coordinate for the first copy.
-- The other bit serves either the second copy or its adjacent new vertex.
def step : System ((X ⊕ X ⊕ Y) × Y) (Y × Y × Bool) where
  E a b := edge G a.1 b.1
  P i a := probe G i a.1
  symm := by
    rintro ⟨a,_⟩ ⟨b,_⟩
    have hs := G.symm
    dsimp
    rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp [edge] <;> grind
  tri a b c := triangle G a.1 b.1 c.1
  free := by
    rintro i ⟨a,_⟩ ⟨b,_⟩
    have hf := G.free
    dsimp
    grind [edge, probe, cases Sum]
  assign := by
    classical
    intro I h
    obtain ⟨f,hf,fi⟩ := G.assign (fun a => ∃ y, I (inl a,y)) (by
      rintro a b ⟨y,hy⟩ ⟨z,hz⟩
      exact h _ _ hy hz)
    obtain ⟨g,hg,gi⟩ := G.assign (fun a => ∃ y, I (inr (inl a),y)) (by
      rintro a b ⟨y,hy⟩ ⟨z,hz⟩
      exact h _ _ hy hz)
    let bit := fun j : Y => decide (¬ ∃ y, I (inr (inr j),y))
    have left (a : X) (y : Y) (ha : I (inr (inl a),y)) : bit (g a) = true := by
      apply decide_eq_true
      rintro ⟨z,hz⟩
      exact h _ _ ha hz (hg a ⟨y,ha⟩)
    have right (j y : Y) (hj : I (inr (inr j),y)) : bit j = false := by
      simp [bit, show ∃ z, I (inr (inr j),z) from ⟨y,hj⟩]
    refine ⟨fun p => match p.1 with
      | inl a => (f a,p.2,bit p.2)
      | inr (inl a) => (p.2,g a,false)
      | inr (inr j) => (p.2,j,true), ?_, ?_⟩
    · rintro ⟨a | (a | j), y⟩ ha
      · exact hf a ⟨y,ha⟩
      · exact ⟨rfl,hg a ⟨y,ha⟩⟩
      · exact ⟨rfl,rfl⟩
    · rintro ⟨a | (a | j), y⟩ ⟨b | (b | k), z⟩ ha hb <;>
        simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] <;> try grind
      · exact fun h => ⟨fi a b ⟨y,ha⟩ ⟨z,hb⟩ h.1, h.2.1⟩
      · exact fun h => ⟨gi a b ⟨y,ha⟩ ⟨z,hb⟩ h.2.1, h.1⟩

open Fintype in
theorem build (n : ℕ) : ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B),
    Nonempty (System A B) ∧ 2 ≤ card B ∧ 2 * card A = card B * n := by
  induction n with
  | zero =>
    refine ⟨Empty, Fin 2, inferInstance, inferInstance, ⟨{
      E := fun _ _ => False
      P := fun _ _ => False
      symm := by simp
      tri := by simp
      free := by simp
      assign := by intro I _; exact ⟨fun _ => 0, by simp, by simp⟩
    }⟩, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A,B,iA,iB,⟨H⟩,hb,he⟩ := ih
    refine ⟨_,_,inferInstance,inferInstance,⟨step H⟩,?_,?_⟩
    · simp only [card_prod, card_bool]
      calc
        2 ≤ 1 * (1 * 2) := by decide
        _ ≤ _ := by gcongr <;> omega
    · simp only [card_prod, card_sum, card_bool]
      linear_combination 2 * card B * he

end ProbeConstruction

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R1_H2_R1.H1 := by
  classical
  intro r
  obtain ⟨A,B,iA,iB,⟨G⟩,hb,he⟩ := ProbeConstruction.build (2 * r)
  have eq : Fintype.card A = Fintype.card B * r := by
    rw [← mul_assoc, mul_comm _ 2, mul_assoc] at he
    omega
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨Fintype.card B,hb,⟨{
    Adj := fun a b => G.E (e a) (e b)
    symm := ⟨fun a b => G.symm (e a) (e b)⟩
    loopless := ⟨fun _ h => G.tri _ _ _ h h h⟩
  }, ?_, ?_⟩⟩
  · rintro a b c ⟨h,k,l⟩
    exact G.tri _ _ _ h k l
  · intro S hs
    by_contra! h
    obtain ⟨f,_,hi⟩ := G.assign (fun a => e.symm a ∈ S) (by
      intro a b ha hb
      have t : ¬ G.E (e (e.symm a)) (e (e.symm b)) := h _ ha _ hb
      simpa using t)
    have bound := Fintype.card_le_of_injective (fun a : S => f (e a)) (by
      intro a b hab
      exact Subtype.ext (e.injective (hi _ _ (by simp) (by simp) hab)))
    rw [Fintype.card_coe, hs] at bound
    omega
