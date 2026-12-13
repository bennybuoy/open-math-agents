import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1_H2_R1

/-! Five-step growth by graph join and a finite first moment argument. -/

open Finset Filter Real
namespace FiveStep

variable {V W : Type}

def Has (r : V → V → Prop) (k : ℕ) (s : Finset V) : Prop :=
  ∃ t ⊆ s, t.card = k ∧ (t : Set V).Pairwise r

lemma extendSet [DecidableEq V] {r : V → V → Prop} (hr : ∀ x y, r x y → r y x)
    {s : Finset V} {x : V} (hx : x ∈ s) {u : Finset V} (hu : u ⊆ s.erase x)
    (h : ∀ y ∈ u, r x y) {k : ℕ} (a : Has r k u) : Has r (k+1) s := by
  obtain ⟨t, ht, he, hp⟩ := a
  have sub := ht.trans hu
  refine ⟨insert x t, insert_subset hx (sub.trans (erase_subset _ _)), ?_, ?_⟩
  · rw [card_insert_of_notMem (fun h => notMem_erase _ _ (sub h)), he]
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl | hti <;> rcases mem_insert.mp hj with rfl | hj
    · exact (hij rfl).elim
    · exact h _ (ht hj)
    · exact hr _ _ (h _ (ht hti))
    · exact hp hti hj hij

lemma ramsey (G : SimpleGraph V) (a b : ℕ) (s : Finset V) (hs : 2^(a+b) ≤ s.card) :
    Has G.Adj a s ∨ Has (fun x y => ¬ G.Adj x y) b s := by
  classical
  induction a generalizing b s with
  | zero => left; exact ⟨∅, by simp⟩
  | succ a ih =>
    induction b generalizing s with
    | zero => right; exact ⟨∅, by simp⟩
    | succ b jh =>
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let u := (s.erase x).filter (G.Adj x)
      let v := (s.erase x).filter (fun y => ¬ G.Adj x y)
      have part : u.card + v.card = s.card - 1 :=
        (card_filter_add_card_filter_not (s := s.erase x) (G.Adj x)).trans (card_erase_of_mem hx)
      have us : u ⊆ s.erase x := filter_subset _ _
      have vs : v ⊆ s.erase x := filter_subset _ _
      have liftSub {r : V → V → Prop} {k : ℕ} {w : Finset V} (hw : w ⊆ s.erase x)
          (p : Has r k w) : Has r k s := by
        obtain ⟨t, ht, h⟩ := p
        exact ⟨t, ht.trans (hw.trans (erase_subset _ _)), h⟩
      by_cases h : 2^(a+b.succ) ≤ u.card
      · exact (ih _ u h).imp (extendSet (fun _ _ => G.adj_symm) hx us
          (fun _ hy => (mem_filter.mp hy).2)) (liftSub us)
      · rw [Nat.succ_add, pow_succ] at hs
        have hv : 2^(a.succ+b) ≤ v.card := by rw [Nat.succ_add, ← Nat.add_succ]; simp only [Nat.succ_eq_add_one] at h ⊢; omega
        exact (jh v hv).imp (liftSub vs) (extendSet (fun _ _ hn ha => hn ha.symm) hx vs
          (fun _ hy => (mem_filter.mp hy).2))

def Forces (n m : ℕ) := ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
     (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))

noncomputable def R (n : ℕ) := sInf {m | Forces n m}

lemma forced (n : ℕ) : Forces n (R n) := by
  apply Nat.sInf_mem (s := {m | Forces n m})
  refine ⟨2^(n+n), ?_⟩
  intro G
  rcases ramsey G n n univ (by simp) with ⟨t, _, e, p⟩ | ⟨t, _, e, p⟩
  · exact ⟨t, e, .inl (fun _ h _ k => p h k)⟩
  · exact ⟨t, e, .inr (fun _ h _ k => p h k)⟩

def Avoid (G : SimpleGraph V) (a b : ℕ) :=
  ∀ t : Finset V, ((t : Set V).Pairwise G.Adj → t.card < a) ∧
    ((t : Set V).Pairwise (fun x y => ¬ G.Adj x y) → t.card < b)

lemma small {r : V → V → Prop} {k : ℕ}
    (h : ∀ t : Finset V, t.card = k → ¬ (t : Set V).Pairwise r)
    (s : Finset V) (p : (s : Set V).Pairwise r) : s.card < k := by
  by_contra! le
  obtain ⟨t, ht, e⟩ := exists_subset_card_eq le
  exact h t e (p.mono (by exact_mod_cast ht))

def joinGraphs (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | _, _ => True
  symm := ⟨by rintro (x|x) (y|y) h; exact G.adj_symm h; exact h; exact h; exact H.adj_symm h⟩
  loopless := ⟨by rintro (x|x) h; exact G.loopless.irrefl x h; exact H.loopless.irrefl x h⟩

lemma growth {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin (n^2))) (hH : Avoid H 6 n) :
    R n + n^2 ≤ R (n+5) := by
  have pos : 0 < R n := by
    obtain ⟨t,e,_⟩ := forced n ⊥
    have := card_le_univ t
    rw [Fintype.card_fin] at this
    omega
  have fail : ¬ Forces n (R n - 1) := fun h =>
    Nat.not_le_of_lt (show R n - 1 < R n by omega) (Nat.sInf_le (s := {m | Forces n m}) h)
  unfold Forces at fail
  rw [not_forall] at fail
  obtain ⟨G,hG⟩ := fail
  have bad : Avoid G n n := by
    intro t
    exact ⟨small (fun u e p => hG ⟨u,e,.inl (fun _ h _ k => p h k)⟩) t,
      small (fun u e p => hG ⟨u,e,.inr (fun _ h _ k => p h k)⟩) t⟩
  by_contra! lt
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin (R (n+5))) (β := Fin (R n - 1) ⊕ Fin (n^2)) (by simp; omega)
  obtain ⟨t,e,h⟩ := forced (n+5) ((joinGraphs G H).comap f)
  let s := t.map f
  have total : s.toLeft.card + s.toRight.card = n+5 := by
    rw [card_toLeft_add_card_toRight, show s = t.map f from rfl, card_map, e]
  have transfer {r : (Fin (R n - 1) ⊕ Fin (n^2)) → (Fin (R n - 1) ⊕ Fin (n^2)) → Prop}
      (p : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → r (f i) (f j)) : (s : Set _).Pairwise r := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    exact p x hx y hy (fun he => ne (congrArg f he))
  rcases h with h | h
  · have p := transfer (r := (joinGraphs G H).Adj) h
    have l := (bad s.toLeft).1 (fun i hi j hj ne =>
      p (mem_toLeft.mp hi) (mem_toLeft.mp hj) (by simpa using ne))
    have r := (hH s.toRight).1 (fun i hi j hj ne =>
      p (mem_toRight.mp hi) (mem_toRight.mp hj) (by simpa using ne))
    omega
  · have p := transfer (r := fun i j => ¬ (joinGraphs G H).Adj i j) h
    have l := (bad s.toLeft).2 (fun i hi j hj ne =>
      p (mem_toLeft.mp hi) (mem_toLeft.mp hj) (by simpa using ne))
    have r := (hH s.toRight).2 (fun i hi j hj ne =>
      p (mem_toRight.mp hi) (mem_toRight.mp hj) (by simpa using ne))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.toLeft.card by omega)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.toRight.card by omega)
    exact p (mem_toLeft.mp hi) (mem_toRight.mp hj) (by simp) True.intro

section Count

variable [Fintype V] [LinearOrder V]

def graph (f : V × V → Bool) : SimpleGraph V where
  Adj x y := (x < y ∧ f (x,y) = true) ∨ (y < x ∧ f (y,x) = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by simp⟩

def pairs (s : Finset V) := (s ×ˢ s).filter (fun i => i.1 < i.2)

variable (w : Bool → ℝ)

noncomputable def cost (b : Bool) (s : Finset V) (f : V × V → Bool) :=
  ∏ i, if i ∈ pairs s ∧ f i ≠ b then (0 : ℝ) else w (f i)

noncomputable def totalCost (b : Bool) (k : ℕ) (f : V × V → Bool) :=
  ∑ s ∈ powersetCard k (univ : Finset V), cost w b s f

lemma costSum (hw : w true + w false = 1) (b : Bool) (k : ℕ) :
    ∑ f : V × V → Bool, totalCost w b k f =
    ((Fintype.card V).choose k : ℝ) * w b ^ (k.choose 2) := by
  unfold totalCost
  rw [sum_comm]
  have single (s : Finset V) (hs : s ∈ powersetCard k univ) :
      ∑ f, cost w b s f = w b ^ (k.choose 2) := by
    let g := fun (i : V × V) (j : Bool) => if i ∈ pairs s ∧ j ≠ b then (0 : ℝ) else w j
    change (∑ f : V × V → Bool, ∏ i, g i (f i)) = _
    rw [← Fintype.prod_sum g]
    have val (i : V × V) : ∑ j, g i j = if i ∈ pairs s then w b else 1 := by
      rw [Fintype.sum_bool]
      by_cases h : i ∈ pairs s <;> cases b <;> simp [g, h, hw]
    simp_rw [val]
    rw [prod_ite_mem univ (pairs s) (fun _ => w b), univ_inter, prod_const]
    unfold pairs
    rw [card_product_filter_lt, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl single, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]

lemma randomGraph (a b : ℕ) (hw : w true + w false = 1) (pos : ∀ j, 0 ≤ w j)
    (bound : ((Fintype.card V).choose a : ℝ) * w true ^ (a.choose 2) +
      ((Fintype.card V).choose b : ℝ) * w false ^ (b.choose 2) < 1) :
    ∃ G : SimpleGraph V, Avoid G a b := by
  classical
  let mass := fun f : V × V → Bool => ∏ i, w (f i)
  have norm : ∑ f, mass f = 1 := by
    unfold mass
    rw [← Fintype.prod_sum (fun (_ : V × V) (j : Bool) => w j)]
    simp [hw]
  have ex : ∃ f : V × V → Bool, totalCost w true a f + totalCost w false b f < mass f := by
    by_contra! h
    have le := sum_le_sum (s := univ) (fun f _ => h f)
    rw [norm, sum_add_distrib, costSum w hw, costSum w hw] at le
    exact bound.not_ge le
  obtain ⟨f,hf⟩ := ex
  have nn (c : Bool) (k : ℕ) : 0 ≤ totalCost w c k f := by
    unfold totalCost cost
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by split <;> simp [pos]
  have lower (c : Bool) (k : ℕ) (s : Finset V) (e : s.card = k)
      (p : ∀ x ∈ s, ∀ y ∈ s, x < y → f (x,y) = c) : mass f ≤ totalCost w c k f := by
    have eq : mass f = cost w c s f := by
      apply prod_congr rfl
      rintro ⟨x,y⟩ _
      refine (if_neg ?_).symm
      rintro ⟨hm,ne⟩
      obtain ⟨hm,lt⟩ := mem_filter.mp hm
      exact ne (p x (mem_product.mp hm).1 y (mem_product.mp hm).2 lt)
    rw [eq]
    apply single_le_sum _ (mem_powersetCard.mpr ⟨subset_univ s,e⟩)
    intro t _
    exact prod_nonneg fun _ _ => by split <;> simp [pos]
  refine ⟨graph f, fun t => ⟨small ?_ t, small ?_ t⟩⟩
  · intro s e p
    have le := lower true a s e fun x hx y hy lt => by
      rcases p hx hy lt.ne with h | h
      · exact h.2
      · exact (lt.asymm h.1).elim
    exact hf.not_ge (le.trans (le_add_of_nonneg_right (nn false b)))
  · intro s e p
    have le := lower false b s e fun x hx y hy lt => by
      cases h : f (x,y) with
      | false => rfl
      | true => exact (p hx hy lt.ne (.inl ⟨lt,h⟩)).elim
    exact hf.not_ge (le.trans (le_add_of_nonneg_left (nn true a)))

end Count

lemma estimates : ∀ᶠ n : ℕ in atTop, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
    ((n^2).choose 6 : ℝ) * p ^ (Nat.choose 6 2) +
    ((n^2).choose n : ℝ) * (1-p) ^ (n.choose 2) < 1 := by
  have ha := (isLittleO_log_rpow_rpow_atTop (15 : ℕ) (show 0 < ((3 : ℕ) : ℝ) by norm_num)).bound
    (show (0 : ℝ) < 1 / (4 * 16^15) by positivity)
  have hb := isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha,
    tendsto_natCast_atTop_atTop.eventually hb, eventually_ge_atTop 4] with n h1 h2 hn
  have hx : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have xp : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ log n := log_nonneg (by linarith)
  simp only [rpow_natCast, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_pos xp,
    abs_of_nonneg (pow_nonneg hl 15), abs_of_pos (pow_pos xp 3), id_eq] at h1 h2
  let p := 16 * log n / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hu : p ≤ 1 := (div_le_iff₀ xp).mpr (by linarith)
  refine ⟨p,hp,hu,?_⟩
  have ch (k : ℕ) : ((n^2).choose k : ℝ) ≤ ((n : ℝ)^2)^k := by
    exact_mod_cast Nat.choose_le_pow (n^2) k
  have first : ((n^2).choose 6 : ℝ) * p ^ (Nat.choose 6 2) ≤ 1/4 := by
    rw [show Nat.choose 6 2 = 15 by decide]
    apply (mul_le_mul_of_nonneg_right (ch 6) (pow_nonneg hp 15)).trans
    calc
      _ = 16^15 * (log n)^15 / (n : ℝ)^3 := by unfold p; field_simp
      _ ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc : (n : ℝ)^2 ≤ 4 * (n.choose 2 : ℝ) := by
    have h : n^2 ≤ 4 * n.choose 2 := by
      rw [Nat.choose_two_right]
      have : n^2 + 2 ≤ 2 * (n * (n-1)) := by
        rw [Nat.mul_sub, Nat.mul_one]
        have he : n ≤ n*n := by nlinarith
        have hg : n^2 + 2 + 2*n ≤ 2*(n*n) := by nlinarith
        omega
      omega
    exact_mod_cast h
  have he : (n : ℝ) * (2 * log n) + (n.choose 2 : ℝ) * (-p) ≤ -(2 * log n) := by
    have H := mul_le_mul_of_nonneg_right hc hp
    have eq : (n : ℝ)^2 * p = 16 * n * log n := by unfold p; field_simp
    rw [eq] at H
    nlinarith
  have second : ((n^2).choose n : ℝ) * (1-p) ^ (n.choose 2) ≤ 1/4 := by
    calc
      _ ≤ ((n : ℝ)^2)^n * exp (-p) ^ (n.choose 2) := by
        apply mul_le_mul (ch n) _ (pow_nonneg (by linarith) _) (by positivity)
        exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _
      _ = exp ((n : ℝ) * (2 * log n) + (n.choose 2 : ℝ) * (-p)) := by
        rw [exp_add, exp_nat_mul, exp_nat_mul, two_mul, exp_add, exp_log xp, sq]
      _ ≤ exp (-(2 * log n)) := exp_le_exp.mpr he
      _ ≤ 1/4 := by
        rw [exp_neg, two_mul, exp_add, exp_log xp, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

end FiveStep

open FiveStep in
theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1.H2 := by
  change ∃ N : ℕ, ∀ n ≥ N, R n + n^2 ≤ R (n+5)
  apply eventually_atTop.1
  filter_upwards [estimates, eventually_ge_atTop 1] with n h hn
  obtain ⟨p,hp,hu,hb⟩ := h
  obtain ⟨G,hG⟩ := randomGraph (V := Fin (n^2)) (fun j => if j then p else 1-p) 6 n
    (by simp) (by intro j; cases j <;> simp <;> linarith) (by simpa using hb)
  exact growth hn G hG
