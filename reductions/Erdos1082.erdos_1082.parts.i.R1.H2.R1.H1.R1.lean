import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1

/-!
# Pinned distance profiles at diameter endpoints

Let D be the number of ordered bases with two bisector centers minus the number
with none. Write E for the number of oriented diameter edges. Let G count points
that see the diameter twice and every distance two or three times. We prove

    D + E + G ≥ 6n.

If G < n/2, then D > 11n/2 - E ≥ 7n/2 by the planar diameter bound. Otherwise
two of the G points have the same tripled radius, which is below the diameter.
In both cases the distance occurring at least n+2 times is also below the diameter.
-/

open AffineSubspace EuclideanGeometry OMA.R_Erdos1082_erdos_1082_parts_i_R1 OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1
open scoped Classical

namespace OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H1_R1

/-- The planar diameter graph has at most n edges, counted here in both orientations. -/
def H1 : Prop := ∀ (A : Finset ℝ²) (M : ℝ), M∈distanceSet A →
    (∀ d∈distanceSet A, d≤M) → (∑ p∈A, ((A.erase p).filter fun x => dist p x=M).card) ≤ 2*A.card

/-- High surplus of bases with two perpendicular bisector centers. -/
def H2 : Prop := ∀ A : Finset ℝ², NonTrilinear (A:Set ℝ²) →
    A.card=2*distinctDistances A+2 → 5≤distinctDistances A →
    (∀ (c : ℝ²) (r : ℝ), 3*(A.filter (fun z => dist z c=r)).card≤4*distinctDistances A+2) →
    (∀ (T : Finset Circle) (G : Subgroup Circle) (m : ℕ) (P : Finset ℂ) (f : ℂ→ℝ²) (s : ℝ),
      (G:Set Circle)=T → 2 ≤ m → m.Coprime T.card → 0<s →
      (∀ x y, dist (f x) (f y)=s*dist x y) → (∀ z∈T, f (z:ℂ)∈A) → (∀ p∈P, f p∈A) →
      (∀ p∈P, p≠0 ∧ ‖p‖≠1) → Set.InjOn (fun p : ℂ => ‖p‖) (P:Set ℂ) →
      P.card*T.card+(2*min m 9)*P.card ≤ 2*distinctDistances A+(2*min m 9)*P.card*P.card) →
    ∀ M∈distanceSet A, (∀ d∈distanceSet A, d≤M) →
    (let k := fun b : ℝ²×ℝ² => (A.filter fun p => dist p b.1=dist p b.2).card
     let E := (A.offDiag.filter fun b => dist b.1 b.2=M).card
     E ≤ 2*A.card ∧ 11*A.card + 2*(A.offDiag.filter fun b => k b=0).card <
       2*(A.offDiag.filter fun b => k b=2).card + 2*E) →
    (∃ B⊆A, A.card/2≤B.card ∧ ∀ x∈B, ∀ y∈B, dist x y<M) →
    (∃ d∈(distanceSet A).erase M, A.card+2≤distanceMultiplicity A d) →
    (∃ a b c d e f : A, [a,b,c,d,e,f].Nodup ∧ dist a.1 b.1=M ∧ dist c.1 d.1=M ∧ dist e.1 f.1=M) →
    ∃ x∈A, ∃ y∈A.erase x, ∃ d∈distanceSet A, d∉distanceSet ((A.erase x).erase y)

/-- At least half the vertices see all radii twice except for a single triple,
and see the diameter twice. Two of them share their tripled radius. -/
def H3 : Prop := ∀ A : Finset ℝ², NonTrilinear (A:Set ℝ²) →
    A.card=2*distinctDistances A+2 → 5≤distinctDistances A →
    (∀ (c : ℝ²) (r : ℝ), 3*(A.filter (fun z => dist z c=r)).card≤4*distinctDistances A+2) →
    (let k := fun b : ℝ²×ℝ² => (A.filter fun p => dist p b.1=dist p b.2).card
    3*A.card+(A.offDiag.filter fun b => k b=0).card ≤ (A.offDiag.filter fun b => k b=2).card) → (∀ (T : Finset Circle) (G : Subgroup Circle) (m : ℕ) (P : Finset ℂ) (f : ℂ→ℝ²) (s : ℝ),
      (G:Set Circle)=T → 2 ≤ m → m.Coprime T.card → 0<s →
      (∀ x y, dist (f x) (f y)=s*dist x y) → (∀ z∈T, f (z:ℂ)∈A) → (∀ p∈P, f p∈A) →
      (∀ p∈P, p≠0 ∧ ‖p‖≠1) → Set.InjOn (fun p : ℂ => ‖p‖) (P:Set ℂ) →
      P.card*T.card+(2*min m 9)*P.card ≤ 2*distinctDistances A+(2*min m 9)*P.card*P.card) →
    ∀ M∈distanceSet A, (∀ d∈distanceSet A, d≤M) →
    (∃ B⊆A, A.card/2≤B.card ∧ ∀ x∈B, ∀ y∈B, dist x y<M) →
    (∃ d∈(distanceSet A).erase M, A.card+2≤distanceMultiplicity A d) →
    (∃ a b c d e f : A, [a,b,c,d,e,f].Nodup ∧ dist a.1 b.1=M ∧ dist c.1 d.1=M ∧ dist e.1 f.1=M) →
    (∃ B⊆A, A.card ≤ 2*B.card ∧
      (∀ p∈B, ((A.erase p).filter fun x => dist p x=M).card=2 ∧
        ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3) ∧
      ∃ p∈B, ∃ q∈B, p≠q ∧ ∃ r∈(distanceSet A).erase M,
        ((A.erase p).filter fun x => dist p x=r).card=3 ∧
        ((A.erase q).filter fun x => dist q x=r).card=3) →
    ∃ x∈A, ∃ y∈A.erase x, ∃ d∈distanceSet A, d∉distanceSet ((A.erase x).erase y)

/-- Sum the inequality 4j ≤ j(j-1)+6 over the distance fibers at p.
A fiber outside [2,3] gives at least two extra units, and an empty one gives six. -/
lemma profile_count (A : Finset ℝ²) (hcard : A.card=2*distinctDistances A+2) (M : ℝ) (hm : M∈distanceSet A) (p : ℝ²) (hp : p∈A) :
    A.card+5 ≤ (A.offDiag.filter fun b => dist p b.1=dist p b.2).card +
      ((A.erase p).filter fun x => dist p x=M).card + (if ((A.erase p).filter fun x => dist p x=M).card=2 ∧ ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3 then 1 else 0) := by
  classical
  let B := A.erase p
  let F (r : ℝ) := B.filter fun x => dist p x=r
  let P := A.offDiag.filter fun b => dist p b.1=dist p b.2
  have hBx (x : ℝ²) (hx : x∈B) : dist p x∈distanceSet A := by
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact dist_mem hp hx hne.symm
  have hmap (b : ℝ²×ℝ²) (hb : b∈P) : b.1∈B ∧ b.2∈B := by
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
    obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp hb
    have hx' : b.1≠p := by intro h; rw [h,dist_self] at he; exact hn (h.trans (dist_eq_zero.mp he.symm))
    have hy' : b.2≠p := by intro h; rw [h,dist_self] at he; exact hn ((dist_eq_zero.mp he).symm.trans h.symm)
    exact ⟨Finset.mem_erase.mpr ⟨hx',hx⟩,Finset.mem_erase.mpr ⟨hy',hy⟩⟩
  have hsum : B.card=∑ r∈distanceSet A, (F r).card := Finset.card_eq_sum_card_fiberwise hBx
  have hpair : P.card=∑ r∈distanceSet A, (F r).offDiag.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f:=fun b : ℝ²×ℝ² => dist p b.1)
      (t:=distanceSet A) (fun b hb => hBx _ (hmap b hb).1)]
    apply Finset.sum_congr rfl
    intro r hr
    congr 1
    ext b
    constructor
    · intro h
      obtain ⟨hb,hr⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy⟩ := hmap b hb
      obtain ⟨ho,he⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hx,hr⟩,
        Finset.mem_filter.mpr ⟨hy,he.symm.trans hr⟩,(Finset.mem_offDiag.mp ho).2.2⟩
    · intro h
      obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp h
      obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy,ht⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase hx,Finset.mem_of_mem_erase hy,hn⟩,hr.trans ht.symm⟩,hr⟩
  have term (r : ℝ) : 4*(F r).card≤(F r).offDiag.card+6 := by
    rw [Finset.offDiag_card]
    generalize (F r).card=k
    match k with
    | 0 | 1 | 2 => decide
    | k+3 =>
      have he : (k+3)*(k+3)=(k+3)+(k*k+5*k+6) := by ring
      rw [he,Nat.add_sub_cancel_left]; nlinarith
  have hb : B.card+1=A.card := Finset.card_erase_add_one hp
  have boost (r : ℝ) (hr : r∈distanceSet A) (t : ℕ)
      (ht : 4*(F r).card+t ≤ (F r).offDiag.card+6) : A.card+2+t ≤ P.card := by
    have hs := Finset.sum_le_sum (s:=(distanceSet A).erase r) (fun u _ => term u)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
    have h₁ := Finset.sum_erase_add (s:=distanceSet A) (fun u => (F u).card) hr
    have h₂ := Finset.sum_erase_add (s:=distanceSet A) (fun u => (F u).offDiag.card) hr
    have h₃ := Finset.card_erase_add_one hr
    change ((distanceSet A).erase r).card+1=distinctDistances A at h₃
    linarith only [hs, h₁, h₂, h₃, hsum, hpair, hb, hcard, ht]
  have base := boost M hm 0 (by simpa using term M)
  change A.card+5 ≤ P.card + (F M).card + (if ((A.erase p).filter fun x => dist p x=M).card=2 ∧ ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3 then 1 else 0)
  by_cases hd : (F M).card=2
  · by_cases hall : ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3
    · split_ifs with h
      · omega
      · exact False.elim (h ⟨hd,hall⟩)
    push Not at hall
    obtain ⟨r,hr,hn⟩ := hall
    change (F r).card ∉ Set.Icc 2 3 at hn
    rw [Set.mem_Icc] at hn
    have extra := boost r hr 2 (by
      rw [Finset.offDiag_card]
      generalize (F r).card=k at *
      have hle : k ≤ k*k := by nlinarith
      have hh := Nat.sub_add_cancel hle
      rcases show k≤1 ∨ 4≤k by omega with hk|hk <;> nlinarith)
    omega
  by_cases hl : (F M).card≤1
  · have extra := boost M hm (3-(F M).card) (by
      rw [Finset.offDiag_card]
      interval_cases (F M).card <;> decide)
    omega
  omega

/-- Counting by the first endpoint gives the oriented multiplicity. -/
lemma degree_sum (A : Finset ℝ²) (M : ℝ) :
    (A.offDiag.filter fun b => dist b.1 b.2=M).card =
      ∑ p∈A, ((A.erase p).filter fun x => dist p x=M).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=A)
    (fun b hb => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hb).1).1)]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.card_bij (fun b _ => b.2)
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hx⟩ := Finset.mem_filter.mp h
    change x=p at hx
    subst x
    obtain ⟨ho,hd⟩ := Finset.mem_filter.mp hxy
    obtain ⟨_,hy,hn⟩ := Finset.mem_offDiag.mp ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn.symm,hy⟩,hd⟩
  · intro a ha b hb he
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
  · intro x hx
    obtain ⟨hx,hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    exact ⟨(p,x),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hp,hx,hne.symm⟩,hd⟩,rfl⟩,rfl⟩

/-- Double count ordered isosceles triangles, retaining the diameter and profile terms. -/
lemma profile_surplus (A : Finset ℝ²) (hA : NonTrilinear (A:Set ℝ²))
    (hcard : A.card=2*distinctDistances A+2) (M : ℝ) (hm : M∈distanceSet A) :
    let k := fun b : ℝ²×ℝ² => (A.filter fun p => dist p b.1=dist p b.2).card
    6*A.card+(A.offDiag.filter fun b => k b=0).card ≤
      (A.offDiag.filter fun b => k b=2).card + (A.offDiag.filter fun b => dist b.1 b.2=M).card +
      (∑ p∈A, if ((A.erase p).filter fun x => dist p x=M).card=2 ∧
        ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3 then 1 else 0) := by
  classical
  dsimp only
  let R (p : ℝ²) (b : ℝ²×ℝ²) := dist p b.1=dist p b.2
  let k (b : ℝ²×ℝ²) := (A.filter fun p => R p b).card
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=A) (t:=A.offDiag) R
  change (∑ p∈A,(A.offDiag.filter (R p)).card)=∑ b∈A.offDiag,k b at hdouble
  have hs := Finset.sum_le_sum (s:=A) (fun p hp => profile_count A hcard M hm p hp)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
  change A.card*(A.card+5) ≤ (∑ p∈A,(A.offDiag.filter (R p)).card) +
    (∑ p∈A, ((A.erase p).filter fun x => dist p x=M).card) + (∑ p∈A, if ((A.erase p).filter fun x => dist p x=M).card=2 ∧ ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3 then 1 else 0) at hs
  rw [hdouble] at hs
  have hk (b : ℝ²×ℝ²) (hb : b∈A.offDiag) : k b ≤ 2 :=
    bisector_limit A hA _ _ (Finset.mem_offDiag.mp hb).2.2
  have hsum := Finset.sum_congr (s₁:=A.offDiag) rfl (fun b hb => show
    k b+(if k b=0 then 1 else 0) = 1 + (if k b=2 then 1 else 0) by
      have := hk b hb
      split_ifs <;> omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  simp only [Finset.sum_boole] at hsum
  rw [Finset.offDiag_card] at hsum
  rw [degree_sum]
  have hn : 1≤A.card := by omega
  have hmul := Nat.mul_le_mul_left A.card hn
  simp only [Nat.mul_one] at hmul
  nlinarith [Nat.sub_add_cancel hmul]


/-- Each of these vertices has 2k+1 neighbors distributed among k radii.
A triple must occur, and there are fewer possible triple radii than vertices. -/
lemma common_triple (A : Finset ℝ²) (hc : A.card=2*distinctDistances A+2)
    (M : ℝ) (Q : ℝ² → Prop) [DecidablePred Q]
    (hQ : ∀ p : ℝ², Q p → ((A.erase p).filter fun x => dist p x=M).card=2 ∧
      ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3)
    (h : A.card ≤ 2*(∑ p∈A, if Q p then 1 else 0)) :
    (∃ B⊆A, A.card ≤ 2*B.card ∧
      (∀ p∈B, ((A.erase p).filter fun x => dist p x=M).card=2 ∧
        ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3) ∧
      ∃ p∈B, ∃ q∈B, p≠q ∧ ∃ r∈(distanceSet A).erase M,
        ((A.erase p).filter fun x => dist p x=r).card=3 ∧
        ((A.erase q).filter fun x => dist q x=r).card=3) := by
  classical
  let B := A.filter Q
  rw [Finset.sum_boole] at h
  have hB : B ⊆ A := Finset.filter_subset _ _
  have hpQ (p : ℝ²) (hp : p∈B) := hQ p (Finset.mem_filter.mp hp).2
  refine ⟨B,hB,h,hpQ,?_⟩
  have triple (p : ℝ²) (hp : p∈B) :
      ∃ r∈(distanceSet A).erase M, ((A.erase p).filter fun x => dist p x=r).card=3 := by
    have hpA := hB hp
    have hmap (x : ℝ²) (hx : x∈A.erase p) : dist p x∈distanceSet A :=
      dist_mem hpA (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1.symm
    have hlarge : (distanceSet A).card * 2 < (A.erase p).card := by
      change distinctDistances A * 2 < (A.erase p).card
      have := Finset.card_erase_add_one hpA
      omega
    obtain ⟨r,hr,ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hlarge
    have ht' := (Set.mem_Icc.mp ((hpQ p hp).2 r hr)).2
    have hne : r≠M := by
      rintro rfl
      exact (ne_of_gt ht) (hpQ p hp).1
    exact ⟨r,Finset.mem_erase.mpr ⟨hne,hr⟩,by omega⟩
  choose! f hf hthree using triple
  have hlt : ((distanceSet A).erase M).card < B.card := by
    have hle : ((distanceSet A).erase M).card ≤ distinctDistances A := Finset.card_erase_le
    change A.card ≤ 2*B.card at h
    omega
  obtain ⟨p,hp,q,hq,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hf
  exact ⟨p,hp,q,hq,hne,f p,hf p hp,hthree p hp,by rw [he]; exact hthree q hq⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1.H1 := by
  intro bound rich many A ha hc hk hs hb hr M hm hmax hav hh mat
  have hE := (degree_sum A M).trans_le (bound A M hm hmax)
  obtain ⟨d,hd,hheavy⟩ := hh
  have hne : d≠M := by
    rintro rfl
    unfold distanceMultiplicity at hheavy
    omega
  have shorter := Finset.mem_erase.mpr ⟨hne,hd⟩
  let Q := fun p : ℝ² => ((A.erase p).filter fun x => dist p x=M).card=2 ∧
    ∀ r∈distanceSet A, ((A.erase p).filter fun x => dist p x=r).card ∈ Set.Icc 2 3
  by_cases h : A.card ≤ 2*(∑ p∈A, if Q p then 1 else 0)
  · exact many A ha hc hk hs hb hr M hm hmax hav ⟨d,shorter,hheavy⟩ mat
      (common_triple A hc M Q (fun _ hq => hq) h)
  refine rich A ha hc hk hs hr M hm hmax ⟨hE,?_⟩ hav ⟨d,shorter,hheavy⟩ mat
  have hcount := profile_surplus A ha hc M hm
  dsimp only [Q] at hcount h ⊢
  linarith! only [hcount, Nat.lt_of_not_ge h]

end OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H1_R1
