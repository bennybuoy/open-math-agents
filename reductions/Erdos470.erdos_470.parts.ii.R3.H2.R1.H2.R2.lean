import OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R1

/-!
# Two independent prime counts at square-root scale

Use the zero quotient band with center 1024 v². Each window has width
2 v, one sixteenth of the square root of the center. It suffices for each
side separately to hit a strict majority of exponents in every sufficiently
long prefix. To get unbounded overlap we ask for this also after deleting
any fixed initial segment (automatic for lower density greater than 1/2).
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1_H2_R2

/-- Uniform arithmetic bounds for the whole rectangle of offsets. -/
def H1 : Prop :=
  ∀ v x y : ℕ, 1 ≤ v → x ≤ v → y ≤ v →
    let M := 512*v^2
    let a := 8*v+2*y+5
    let b := 4*v+2*x+1
    ∃ u : ℕ, a < M ∧ a = b+4+2*u ∧ u*b ≤ (a-1)*(b+1) ∧
      (a-1)*(b+1)+(u+1)*a < M

theorem rectangle : H1 := by
  intro v x y hv hx hy
  let a := 8*v+2*y+5
  let b := 4*v+2*x+1
  let u := 2*v+y-x
  have ua : u ≤ a-1 := by dsimp [u,a]; omega
  have sq : v ≤ v^2 := by nlinarith
  refine ⟨u, ?_, ?_, Nat.mul_le_mul ua (Nat.le_succ b), ?_⟩
  · omega
  · dsimp [u]; omega
  · have h := Nat.mul_le_mul (show a-1 ≤ 10*v+4 by dsimp [a]; omega)
      (show b+1 ≤ 6*v+2 by dsimp [b]; omega)
    have g := Nat.mul_le_mul (show u+1 ≤ 3*v+1 by dsimp [u]; omega)
      (show a ≤ 10*v+5 by dsimp [a]; omega)
    change (a-1)*(b+1)+(u+1)*a < 512*v^2
    nlinarith only [h,g,sq,hv]

open scoped Classical

/-- Strict majority of exponents with a prime below the center. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    N < 2*((Finset.range N).filter fun i =>
      let v : ℕ := 2^(K+i)
      ∃ y : ℕ, y ≤ v ∧ (1024*v^2-(8*v+2*y+5)).Prime).card

/-- Strict majority of exponents with a prime above the center. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N : ℕ, L ≤ N →
    N < 2*((Finset.range N).filter fun i =>
      let v : ℕ := 2^(K+i)
      ∃ x : ℕ, x ≤ v ∧ (1024*v^2+(4*v+2*x+1)).Prime).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1.H2 := by
  intro bounds lower upper K
  obtain ⟨L,hL⟩ := lower K
  obtain ⟨U,hU⟩ := upper K
  let N := max L U
  let A := (Finset.range N).filter fun i =>
    let v : ℕ := 2^(K+i)
    ∃ y : ℕ, y ≤ v ∧ (1024*v^2-(8*v+2*y+5)).Prime
  let B := (Finset.range N).filter fun i =>
    let v : ℕ := 2^(K+i)
    ∃ x : ℕ, x ≤ v ∧ (1024*v^2+(4*v+2*x+1)).Prime
  have ha : N < 2*A.card := hL N (le_max_left _ _)
  have hb : N < 2*B.card := hU N (le_max_right _ _)
  have sub : A ∪ B ⊆ Finset.range N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card sub
  rw [Finset.card_range] at hc
  have hd := Finset.card_union_add_card_inter A B
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ia,ib⟩ := Finset.mem_inter.mp hi
  obtain ⟨y,hy,hp⟩ := (Finset.mem_filter.mp ia).2
  obtain ⟨x,hx,hq⟩ := (Finset.mem_filter.mp ib).2
  let j := K+i
  let v : ℕ := 2^j
  have hv : 1 ≤ v := by change 0 < v; positivity
  obtain ⟨u,ha',he,hl,hr⟩ := bounds v x y hv hx hy
  have eqM : 2^(8+2*j+1) = 512*v^2 := by
    rw [show 8+2*j+1 = 9+j*2 by omega, pow_add, pow_mul]
    norm_num [v]
  refine ⟨8+2*j,8*v+2*y+5,4*v+2*x+1,u,0,
    (8*v+2*y+5-1)*(4*v+2*x+1+1),?_⟩
  dsimp only
  rw [eqM]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  refine ⟨by dsimp [j]; omega, ⟨by positivity, ha', he, True.intro, hl, hr⟩, ?_, ?_⟩
  · rw [show 2*(512*v^2) = 1024*v^2 by ring]
    exact hp
  · rw [show 2*(512*v^2) = 1024*v^2 by ring]
    exact hq

end OMA.R_Erdos470_erdos_470_parts_ii_R3_H2_R1_H2_R2
