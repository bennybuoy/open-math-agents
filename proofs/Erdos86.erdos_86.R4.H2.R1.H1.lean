import OMAReductions.R_Erdos86_erdos_86_R4_H2_R1

/-! Average translated subcubes over cyclic shifts of their coordinates. -/

open SimpleGraph Finset
open scoped Classical

namespace CubeSample

variable {n k : ℕ}

def flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)

lemma commute (v : Fin n → Bool) {i j : Fin n} (h : i ≠ j) :
    flip (flip v i) j = flip (flip v j) i := by
  simp [flip, h, h.symm, Function.update_comm h]

lemma square {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  refine ⟨⟨⟨![a,b,c,d], ?_⟩, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm | exact absurd h (by decide)
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact (ab.ne h).elim | exact (bc.ne h).elim
      | exact (cd.ne h).elim | exact (da.ne h).elim | exact (ac h).elim | exact (bd h).elim
      | exact (ab.ne' h).elim | exact (bc.ne' h).elim | exact (cd.ne' h).elim
      | exact (da.ne' h).elim | exact (ac.symm h).elim | exact (bd.symm h).elim

noncomputable def weight (G : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool) (i : Fin n) : ℝ :=
  if G.Adj v (flip v i) then 1 else 0

lemma total (G : SimpleGraph (Fin n → Bool)) (sub : G ≤ hypercube n) :
    2 * (G.edgeSet.ncard : ℝ) ≤ ∑ v, ∑ i, weight G v i := by
  have eq : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [eq, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← G.sum_degrees_eq_twice_card_edges,
    Nat.cast_sum]
  refine sum_le_sum fun v _ => ?_
  unfold weight
  rw [sum_boole, ← G.card_neighborFinset_eq_degree]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card (t := (univ.filter fun i => G.Adj v (flip v i)).image
    (flip v)) ?_) card_image_le
  intro w hw
  have adj := (G.mem_neighborFinset v w).mp hw
  have one : #(univ.filter fun i => v i ≠ w i) = 1 := sub adj
  obtain ⟨i, hi⟩ := card_eq_one.mp one
  have e : flip v i = w := by
    funext j
    have hj : v j ≠ w j ↔ j = i := by
      simpa using (show j ∈ (univ.filter fun i => v i ≠ w i) ↔ j ∈ ({i} : Finset _) by rw [hi])
    by_cases h : j = i
    · subst j
      have ne := hj.mpr rfl
      simp only [flip, Function.update_self]
      cases hv : v i <;> cases hw' : w i <;> simp [hv, hw'] at ne ⊢
    · simp [flip, h, not_ne_iff.mp (mt hj.mp h)]
  exact mem_image.mpr ⟨i, by simp [e, adj], e⟩

noncomputable def shift (f : Fin k → Fin n) (x : Fin k → Bool) :
    Equiv.Perm (Fin n → Bool) :=
  let t := fun (v : Fin n → Bool) (j : Fin n) =>
    if Function.extend f x (fun _ => false) j then !v j else v j
  have inv : Function.Involutive t := by
    intro v
    funext j
    simp only [t]
    split <;> simp
  ⟨t,t,inv,inv⟩

lemma shift_flip {f : Fin k → Fin n} (hf : Function.Injective f)
    (x : Fin k → Bool) (v : Fin n → Bool) (i : Fin k) :
    shift f (flip x i) v = flip (shift f x v) (f i) := by
  funext j
  by_cases hj : ∃ l, f l = j
  · obtain ⟨l,rfl⟩ := hj
    by_cases h : l = i
    · subst l
      cases hx : x i <;> simp [shift, flip, hf.extend_apply, hx]
    · simp [shift, flip, hf.extend_apply, h, hf.ne h]
  · simp [shift, flip, Function.extend_apply' _ _ _ hj, show j ≠ f i from
      fun e => hj ⟨i,e.symm⟩]

lemma valid (G : SimpleGraph (Fin n → Bool)) (free : ¬ cycleGraph 4 ⊑ G)
    {f : Fin k → Fin n} (hf : Function.Injective f) (v : Fin n → Bool) :
    let a := fun x i => decide (G.Adj (shift f x v) (flip (shift f x v) (f i)))
    (∀ x i, a x i = a (flip x i) i) ∧
    ∀ x i j, i ≠ j → a x i = true → a x j = true →
      a (flip x i) j = true → a (flip x j) i = false := by
  dsimp only
  constructor
  · intro x i
    rw [shift_flip hf]
    have twice (w : Fin n → Bool) (l : Fin n) : flip (flip w l) l = w := by
      simp [flip]
    rw [twice, adj_comm]
  · intro x i j h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, shift_flip hf]
    intro ab ad bc dc
    rw [commute _ (hf.ne h)] at bc
    apply free
    refine square ab bc dc.symm ad.symm ?_ ?_
    · intro e
      have := congrFun e (f i)
      simp [flip, hf.ne h] at this
    · intro e
      have := congrFun e (f i)
      simp [flip, hf.ne h] at this

end CubeSample

open CubeSample

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R4_H2_R1.H1 := by
  intro k n hk kn G sub free
  have hn := hk.trans_le kn
  letI : NeZero n := ⟨hn.ne'⟩
  let f := fun (r : Fin n) (i : Fin k) => r + Fin.castLE kn i
  have inj (r : Fin n) : Function.Injective (f r) :=
    fun _ _ h => Fin.castLE_injective kn (add_left_cancel h)
  let W := fun (x : Fin k → Bool) (i : Fin k) (p : Fin n × (Fin n → Bool)) =>
    weight G (shift (f p.1) x p.2) (f p.1 i)
  let score := fun p => ∑ x, ∑ i, W x i p
  obtain ⟨p, _, best⟩ := exists_max_image univ score univ_nonempty
  have sample (x : Fin k → Bool) (i : Fin k) :
      2 * (G.edgeSet.ncard : ℝ) ≤ ∑ q, W x i q := by
    rw [Fintype.sum_prod_type]
    apply (total G sub).trans
    rw [sum_comm]
    refine le_of_eq ?_
    calc
      _ = ∑ r : Fin n, ∑ v, weight G v (f r i) :=
        (Equiv.sum_comp (Equiv.addRight (Fin.castLE kn i))
          (fun j => ∑ v, weight G v j)).symm
      _ = _ := sum_congr rfl fun r _ =>
        (Equiv.sum_comp (shift (f r) x) (fun v => weight G v (f r i))).symm
  have avg : (∑ _x : Fin k → Bool, ∑ _i : Fin k, 2 * (G.edgeSet.ncard : ℝ)) ≤
      ∑ _q : Fin n × (Fin n → Bool), score p := by
    refine (sum_le_sum fun x _ => sum_le_sum fun i _ => sample x i).trans ?_
    simp_rw [show ∀ x, (∑ i, ∑ q, W x i q) = ∑ q, ∑ i, W x i q from fun _ => sum_comm]
    rw [sum_comm]
    exact sum_le_sum best
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at avg
  refine ⟨fun x i => decide (G.Adj (shift (f p.1) x p.2)
    (flip (shift (f p.1) x p.2) (f p.1 i))), valid G free (inj p.1) p.2, ?_⟩
  simp only [decide_eq_true_eq]
  change _ ≤ score p * _
  have pow : (2 : ℝ)^n = 2^(n-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [pow] at avg
  linarith only [avg]
