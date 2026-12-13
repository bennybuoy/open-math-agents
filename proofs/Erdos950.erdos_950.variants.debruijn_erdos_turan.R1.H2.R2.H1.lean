import OMAReductions.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R2

/-!
# A finite orthogonal sieve for pairs of primes

For a positive shift `h`, sieve the two forms `x` and `x+h` by odd primes
that do not divide `h`. The local function `f` has mean zero and second
moment `g`. Products indexed by different prime sets are orthogonal over
a full period. On surviving inputs the sum of these products equals `L`.

We bound `L` from below by grouping pairs of integers up to `z` according
to the primes in their product outside `bad h`. The resulting loss
`W (bad h) ^ 2` has bounded average by a divisor sum. Taking the largest
`z` with `z^12 ≤ n` controls the errors from incomplete periods.
-/
open Finset Filter
namespace PairBound
noncomputable section

abbrev D (s : Finset ℕ) := ∏ p ∈ s, p
def g (p : ℕ) : ℝ := 2 / (p - 2 : ℝ)
def good (h p : ℕ) := p.Prime ∧ 2 < p ∧ ¬p ∣ h
def f (h p x : ℕ) : ℝ := if p ∣ x ∨ p ∣ x+h then -1 else g p

lemma blocks (a b : ℕ) (u : ℕ → ℝ) :
    ∑ x ∈ range (a*b), u x = ∑ i ∈ range a, ∑ x ∈ range b, u (i*b+x) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma residue (p m x : ℕ) (hp : 0 < p) (hc : p.Coprime m) :
    ∑ i ∈ range p, (if p ∣ i*m+x then (1:ℝ) else 0) = 1 := by
  let r (i : ℕ) := (i*m+x)%p
  have hi : Set.InjOn r ↑(range p) := by
    intro i hi j hj e
    have e' : i*m+x ≡ j*m+x [MOD p] := e
    have E := Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) e'
    rw [mul_comm i, mul_comm j] at E
    exact (Nat.ModEq.cancel_left_of_coprime hc E).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range p).image r = range p := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hp))
    (by rw [card_image_of_injOn hi])
  have H := sum_image (f := fun y => if y = 0 then (1:ℝ) else 0) hi
  rw [he] at H
  simpa [r, Nat.dvd_iff_mod_eq_zero, hp] using H.symm

lemma localMean {h p m : ℕ} (hp : good h p) (hc : p.Coprime m) (x : ℕ)
    (u : ℝ → ℝ) :
    ∑ i ∈ range p, u (f h p (i*m+x)) =
      (p-2:ℝ)*u (g p) + 2*u (-1) := by
  have e (i : ℕ) : u (f h p (i*m+x)) = u (g p) +
      ((if p ∣ i*m+x then (1:ℝ) else 0) +
       (if p ∣ i*m+(x+h) then (1:ℝ) else 0)) * (u (-1) - u (g p)) := by
    rw [← add_assoc]
    unfold f
    by_cases a : p ∣ i*m+x
    · simp [a, Nat.dvd_add_right a, hp.2.2]
    · split_ifs <;> simp_all [good]
  simp_rw [e]
  rw [sum_add_distrib, ← sum_mul, sum_add_distrib, residue p m x hp.1.pos hc,
    residue p m (x+h) hp.1.pos hc, sum_const, card_range, nsmul_eq_mul]
  ring

lemma periodicF {p m : ℕ} (hd : p ∣ m) (h i x : ℕ) :
    f h p (i*m+x) = f h p x := by
  simp only [f, add_assoc, Nat.dvd_add_right (dvd_mul_of_dvd_right hd i)]

lemma crt (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (u : ℕ → ℕ → ℝ) (v : ℕ → ℝ)
    (per : ∀ p ∈ s, ∀ i m x, p ∣ m → u p (i*m+x) = u p x)
    (avg : ∀ p ∈ s, ∀ m x, p.Coprime m →
      ∑ i ∈ range p, u p (i*m+x) = p * v p) :
    ∑ x ∈ range (D s), ∏ p ∈ s, u p x = (D s:ℝ) * ∏ p ∈ s, v p := by
  induction s using Finset.induction_on with
  | empty => simp [D]
  | @insert p s hn ih =>
    have sub := subset_insert p s
    have hc : p.Coprime (D s) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hs p (mem_insert_self ..)) (hs q (sub hq))).mpr
        (by rintro rfl; contradiction)
    have ih' := ih (fun q hq => hs q (sub hq)) (fun q hq => per q (sub hq))
      (fun q hq => avg q (sub hq))
    simp only [D, prod_insert hn, Nat.cast_mul]
    rw [blocks, sum_comm]
    have E (i x : ℕ) : ∏ q ∈ s, u q (i*D s+x) = ∏ q ∈ s, u q x :=
      prod_congr rfl fun q hq => per q (sub hq) _ _ _ (dvd_prod_of_mem _ hq)
    change (∑ x ∈ range (D s), ∑ i ∈ range p, u p (i*D s+x) *
      ∏ q ∈ s, u q (i*D s+x)) = _
    simp_rw [E, ← sum_mul, avg p (mem_insert_self ..) (D s) _ hc]
    rw [← mul_sum, ih']
    ring


def F (h : ℕ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, f h p x
def G (s : Finset ℕ) := ∏ p ∈ s, g p

lemma gp {p : ℕ} (hp : 2 < p) : 0 < g p := by
  have : (2:ℝ) < p := by exact_mod_cast hp
  unfold g
  exact div_pos (by norm_num) (by linarith)

lemma orth {h : ℕ} {s t : Finset ℕ} (hs : ∀ p ∈ s ∪ t, good h p) :
    ∑ x ∈ range (D (s ∪ t)), F h s x * F h t x =
      (D (s ∪ t):ℝ) * (if s = t then G s else 0) := by
  let u (p x : ℕ) := if p ∈ s ∩ t then (f h p x)^2 else f h p x
  let v (p : ℕ) := if p ∈ s ∩ t then g p else 0
  have E (x : ℕ) : F h s x * F h t x = ∏ p ∈ s ∪ t, u p x := by
    unfold F
    rw [← prod_union_inter]
    have A : ∏ p ∈ s ∩ t, f h p x = ∏ p ∈ s ∪ t, if p ∈ s ∩ t then f h p x else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans subset_union_left)]
    rw [A, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    by_cases k : p ∈ s ∩ t <;> simp only [k,u,sq,↓reduceIte,mul_one]
  have V : ∏ p ∈ s ∪ t, v p = if s = t then G s else 0 := by
    split
    · subst t
      simp only [union_idempotent, inter_self, G, v]
      exact prod_congr rfl fun p hp => if_pos hp
    · rename_i ne
      have : ¬ s ∪ t ⊆ s ∩ t := by
        intro a
        exact ne (Subset.antisymm (subset_union_left.trans (a.trans inter_subset_right))
          (subset_union_right.trans (a.trans inter_subset_left)))
      obtain ⟨p,hp,hn⟩ := Set.not_subset.mp this
      exact prod_eq_zero hp (if_neg hn)
  simp_rw [E]
  rw [← V]
  refine crt _ (fun p hp => (hs p hp).1) u v ?_ ?_
  · intro p hp i m x hd
    simp only [u, periodicF hd]
  intro p hp m x hc
  have a : (2:ℝ) < p := by exact_mod_cast (hs p hp).2.1
  have b : (p:ℝ)-2 ≠ 0 := by linarith
  by_cases k : p ∈ s ∩ t
  · simp only [u,v,if_pos k]
    rw [localMean (hs p hp) hc x (fun y => y^2)]
    unfold g
    field_simp
    ring
  · simp only [u,v,if_neg k]
    rw [localMean (hs p hp) hc x (fun y => y)]
    unfold g
    field_simp
    ring

lemma periodicBound (m : ℕ) (hm : 0 < m) (u : ℕ → ℝ) (a B : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ B) (hu : ∀ x, u x ≤ B)
    (per : ∀ i x, u (i*m+x) = u x)
    (mean : ∑ x ∈ range m, u x = m*a) (n : ℕ) :
    ∑ x ∈ range n, u x ≤ n*a + m*B := by
  have E := (Nat.div_add_mod n m).symm
  rw [mul_comm] at E
  conv_lhs => rw [E, sum_range_add, blocks]
  simp_rw [per, mean, sum_const, card_range, nsmul_eq_mul]
  have A : ((n/m:ℕ):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have C : ((n%m:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
  rw [← mul_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_right A ha)
  exact (sum_le_sum (s := range (n%m)) fun x _ => hu x).trans (by
    rw [sum_const, card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right C hb)

lemma dp {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < D s :=
  prod_pos fun p hp => (hs p hp).pos

lemma fb {h : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, good h p) (x : ℕ) :
    |F h s x| ≤ D s := by
  rw [F, abs_prod, D, Nat.cast_prod]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p hp
  have a : (3:ℝ) ≤ p := by exact_mod_cast (hs p hp).2.1
  unfold f
  split
  · rw [abs_neg,abs_one]; linarith
  rw [abs_of_pos (gp (hs p hp).2.1), g, div_le_iff₀ (by linarith)]
  nlinarith


open scoped Classical

def family (z h : ℕ) := ((Icc 1 z).filter (good h)).powerset.filter fun s => D s ≤ z^2
def L (z h : ℕ) := ∑ s ∈ family z h, G s

lemma spec {s : Finset ℕ} {z h : ℕ} (hs : s ∈ family z h) :
    (∀ p ∈ s, good h p) ∧ D s ≤ z^2 :=
  ⟨fun _ hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)).2, (mem_filter.mp hs).2⟩

lemma size (z h : ℕ) : #(family z h) ≤ z^2 := by
  have E (s : Finset ℕ) (hs : s ∈ family z h) : (D s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => ((spec hs).1 p hp).1
  have hi : Set.InjOn D ↑(family z h) := fun s hs t ht e =>
    (E s hs).symm.trans ((congrArg Nat.primeFactors e).trans (E t ht))
  rw [← card_image_of_injOn hi]
  refine (card_le_card (t := Icc 1 (z^2)) (image_subset_iff.mpr ?_)).trans (by simp)
  exact fun s hs => mem_Icc.mpr ⟨dp fun p hp => ((spec hs).1 p hp).1,(spec hs).2⟩

/-- For each pair of prime sets, both the period and the absolute value
of the summand are at most `z^4`. There are at most `z^4` such pairs. -/
lemma moment (z h n : ℕ) (hn : z^12 ≤ n) :
    ∑ x ∈ range n, (∑ s ∈ family z h, F h s x)^2 ≤ n * L z h + n := by
  have term (s : Finset ℕ) (hs : s ∈ family z h) (t : Finset ℕ) (ht : t ∈ family z h) :
      ∑ x ∈ range n, F h s x * F h t x ≤
        n * (if s = t then G s else 0) + (z:ℝ)^8 := by
    have H : ∀ p ∈ s ∪ t, good h p := fun p hp =>
      (mem_union.mp hp).elim ((spec hs).1 p) ((spec ht).1 p)
    have M := dp (s := s ∪ t) fun p hp => (H p hp).1
    have A : (D s:ℝ) * D t ≤ (z:ℝ)^4 := by
      rw [show 4 = 2+2 by decide, pow_add]
      exact_mod_cast Nat.mul_le_mul (spec hs).2 (spec ht).2
    have U : (D (s ∪ t):ℝ) ≤ (z:ℝ)^4 := by
      refine le_trans ?_ A
      have b := dp (s := s ∩ t) fun p hp => ((spec hs).1 p (mem_inter.mp hp).1).1
      have e : D (s ∪ t) * D (s ∩ t) = D s * D t := prod_union_inter
      exact_mod_cast (Nat.le_mul_of_pos_right (D (s ∪ t)) b).trans_eq e
    have per (r : Finset ℕ) (hr : r ⊆ s ∪ t) (i x : ℕ) :
        F h r (i*D (s ∪ t)+x) = F h r x :=
      prod_congr rfl fun p hp => periodicF (dvd_prod_of_mem _ (hr hp)) _ _ _
    refine (periodicBound _ M (fun x => F h s x * F h t x) _ ((z:ℝ)^4)
      ?_ (by positivity) ?_ ?_ (orth H) n).trans ?_
    · split
      · exact prod_nonneg fun p hp => (gp ((spec hs).1 p hp).2.1).le
      · exact le_rfl
    · intro x
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_mul (fb (spec hs).1 x) (fb (spec ht).1 x) (abs_nonneg _) (by positivity)).trans A
    · intro i x
      rw [per s subset_union_left, per t subset_union_right]
    · gcongr
      rw [show 8 = 4+4 by decide, pow_add]
      gcongr
  simp only [sq, sum_mul, mul_sum, L]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ family z h, ∑ t ∈ family z h,
        ((n:ℝ) * (if s = t then G s else 0) + (z:ℝ)^8) := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      exact sum_le_sum fun t ht => by simpa only [mul_comm (F h s _)] using term s hs t ht
    _ ≤ _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl (g := G) (fun s hs => if_pos hs)]
      have C : (#(family z h):ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast size z h
      have N : (z:ℝ)^12 ≤ n := by exact_mod_cast hn
      refine add_le_add le_rfl (le_trans ?_ N)
      calc
        _ ≤ (z:ℝ)^2 * ((z:ℝ)^2 * (z:ℝ)^8) := by gcongr
        _ = _ := by ring


lemma imageBound {α : Type} [DecidableEq α] {t : Finset α} {j : α → α} {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ t.image j, w x ≤ ∑ x ∈ t, w (j x) := by
  rw [← sum_fiberwise_of_maps_to (g := j) (t := t.image j) (fun x hx => mem_image_of_mem j hx)]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact single_le_sum (f := fun a => w (j a)) (fun a _ => hw _) (mem_filter.mpr ⟨hx,rfl⟩)

lemma unionBound {α : Type} [DecidableEq α] {s t : Finset α} {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s ∪ t, w x ≤ ∑ x ∈ s, w x + ∑ x ∈ t, w x :=
  (le_add_of_nonneg_right (sum_nonneg fun x _ => hw x)).trans_eq sum_union_inter
def smooth (z : ℕ) (b : Finset ℕ) := (Icc 1 z).filter fun x => x.primeFactors ⊆ b
def W (b : Finset ℕ) := ∏ p ∈ b, (1 + 2 / (p:ℝ))

lemma smoothBound (z : ℕ) (b : Finset ℕ) (hb : ∀ p ∈ b, Nat.Prime p) :
    ∑ x ∈ smooth z b, (1:ℝ)/x ≤ W b := by
  induction b using Finset.induction_on with
  | empty =>
    have S : smooth z ∅ ⊆ {1} := by
      intro x hx
      simp [smooth, Nat.primeFactors_eq_empty] at hx
      simp; omega
    simpa [W] using sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1:ℝ)/x)
      S (fun _ _ _ => by positivity)
  | @insert p b hn ih =>
    have hp := hb p (mem_insert_self ..)
    have a : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have H := ih fun q hq => hb q (mem_insert_of_mem hq)
    let S := smooth z (insert p b)
    have sub : S ⊆ smooth z b ∪ S.image (p * ·) := by
      intro x hx
      obtain ⟨hx,hs⟩ := mem_filter.mp hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp hx
      by_cases k : p ∣ x
      · obtain ⟨y,rfl⟩ := k
        have hy : 0 < y := Nat.pos_of_mul_pos_left lo
        rw [Nat.primeFactors_mul hp.ne_zero hy.ne'] at hs
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_Icc.mpr
          ⟨hy,(Nat.le_mul_of_pos_left y hp.pos).trans hi⟩,subset_union_right.trans hs⟩,rfl⟩)
      · refine mem_union_left _ (mem_filter.mpr ⟨hx, fun q hq => ?_⟩)
        rcases mem_insert.mp (hs hq) with rfl|h
        · exact (k (Nat.dvd_of_mem_primeFactors hq)).elim
        exact h
    let w (x : ℕ) := (1:ℝ)/x
    have A : ∑ x ∈ S, w x ≤ W b + (∑ x ∈ S, w x) / p := by
      refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w; positivity)).trans ?_
      refine (unionBound (fun _ => by unfold w; positivity)).trans
        (add_le_add H ?_)
      refine (imageBound (fun _ => by unfold w; positivity)).trans ?_
      rw [sum_div]
      exact sum_le_sum fun x _ => by simp [w, div_eq_mul_inv, mul_comm]
    change ∑ x ∈ S, w x ≤ _
    rw [W, prod_insert hn]
    change _ ≤ (1 + 2 / (p:ℝ)) * W b
    have B : 0 ≤ W b := prod_nonneg fun _ _ => by positivity
    have P : (p:ℝ) * (∑ x ∈ S, w x) ≤ p * W b + ∑ x ∈ S, w x := by
      have K := (le_div_iff₀ (show (0:ℝ) < p by linarith)).mp
        (sub_le_iff_le_add'.mpr A)
      linarith
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)-1 by linarith)
    have R : 0 ≤ ((p:ℝ)-2)*W b / p := by
      have : (0:ℝ) ≤ p-2 := by linarith
      positivity
    calc
      _ ≤ (p:ℝ)*W b := by linarith
      _ ≤ _ := by
        convert le_add_of_nonneg_right R (a := (p:ℝ)*W b) using 1
        have : (0:ℝ) < p := by linarith
        field_simp
        ring


def supp (b : Finset ℕ) (x : ℕ × ℕ) := (x.1*x.2).primeFactors \ b
def box (z : ℕ) := Icc 1 z ×ˢ Icc 1 z
def fiber (z : ℕ) (b s : Finset ℕ) := (box z).filter fun x => supp b x = s
def wt (x : ℕ × ℕ) : ℝ := 1 / ↑(x.1*x.2)
lemma wt0 (x : ℕ × ℕ) : 0 ≤ wt x := by unfold wt; positivity

lemma peel {z p : ℕ} {b s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s)
    (x y : ℕ × ℕ) (hx : x ∈ fiber z b (insert p s)) (hy : y ∈ box z)
    (e : x.1*x.2 = p*(y.1*y.2)) : y ∈ fiber z b s ∪ fiber z b (insert p s) := by
  have E := (mem_filter.mp hx).2
  obtain ⟨a,c⟩ := mem_product.mp hy
  have pos := Nat.mul_pos (mem_Icc.mp a).1 (mem_Icc.mp c).1
  unfold supp at E
  rw [e,Nat.primeFactors_mul hp.ne_zero pos.ne',hp.primeFactors] at E
  have A : ∀ q, q ≠ p → (q ∈ supp b y ↔ q ∈ s) := by
    intro q hq
    simpa [supp,hq] using (show q ∈ ({p} ∪ (y.1*y.2).primeFactors) \ b ↔ q ∈ insert p s by rw [E])
  by_cases k : p ∈ supp b y
  · refine mem_union_right _ (mem_filter.mpr ⟨hy,?_⟩)
    ext q
    by_cases hq : q = p
    · subst q; simp [k]
    · simp [hq,A q hq]
  · refine mem_union_left _ (mem_filter.mpr ⟨hy,?_⟩)
    ext q
    by_cases hq : q = p
    · subst q; simp [k,hn]
    · exact A q hq

/-- Removing a prime from either coordinate costs a factor of `1/p`.
The smaller pair may still have that prime in its support. Moving this
contribution to the left gives the factor `2/(p-2)`. -/
lemma fiberBound (z : ℕ) (b s : Finset ℕ) (hb : ∀ p ∈ b, Nat.Prime p)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    ∑ x ∈ fiber z b s, wt x ≤ W b ^ 2 * G s := by
  induction s using Finset.induction_on with
  | empty =>
    have sub : fiber z b ∅ ⊆ smooth z b ×ˢ smooth z b := by
      rintro ⟨x,y⟩ h
      obtain ⟨h,e⟩ := mem_filter.mp h
      obtain ⟨a,c⟩ := mem_product.mp h
      have A : (x*y).primeFactors ⊆ b := sdiff_eq_empty_iff_subset.mp e
      rw [Nat.primeFactors_mul (Nat.ne_of_gt (mem_Icc.mp a).1)
        (Nat.ne_of_gt (mem_Icc.mp c).1)] at A
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,subset_union_left.trans A⟩,
        mem_filter.mpr ⟨c,subset_union_right.trans A⟩⟩
    refine (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => wt0 x)).trans ?_
    have B := pow_le_pow_left₀ (by positivity) (smoothBound z b hb) 2
    simpa [G,sq,sum_product,sum_mul,mul_sum,wt,div_eq_mul_inv] using B
  | @insert p s hn ih =>
    obtain ⟨hp,hp2⟩ := hs p (mem_insert_self ..)
    have a : (2:ℝ) < p := by exact_mod_cast hp2
    let T := fiber z b (insert p s)
    let U := fiber z b s ∪ T
    let j (x : ℕ × ℕ) := (p*x.1,x.2)
    let k (x : ℕ × ℕ) := (x.1,p*x.2)
    have sub : T ⊆ U.image j ∪ U.image k := by
      rintro ⟨x,y⟩ h
      obtain ⟨a,c⟩ := mem_product.mp (mem_filter.mp h).1
      have d : p ∈ supp b (x,y) := (mem_filter.mp h).2.symm ▸ mem_insert_self p s
      rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp d).1) with hx|hy
      · obtain ⟨r,rfl⟩ := hx
        have hr : r ∈ Icc 1 z := mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (mem_Icc.mp a).1,
          (Nat.le_mul_of_pos_left r hp.pos).trans (mem_Icc.mp a).2⟩
        exact mem_union_left _ (mem_image.mpr ⟨(r,y),peel hp hn _ _ h
          (mem_product.mpr ⟨hr,c⟩) (mul_assoc ..),rfl⟩)
      · obtain ⟨r,rfl⟩ := hy
        have hr : r ∈ Icc 1 z := mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (mem_Icc.mp c).1,
          (Nat.le_mul_of_pos_left r hp.pos).trans (mem_Icc.mp c).2⟩
        exact mem_union_right _ (mem_image.mpr ⟨(x,r),peel hp hn _ _ h
          (mem_product.mpr ⟨a,hr⟩) (mul_left_comm ..),rfl⟩)
    have B : ∑ x ∈ T, wt x ≤ (∑ x ∈ U, wt x)/p + (∑ x ∈ U, wt x)/p := by
      refine (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => wt0 x)).trans
        ((unionBound wt0).trans (add_le_add ((imageBound wt0).trans ?_) ((imageBound wt0).trans ?_)))
      all_goals
        rw [sum_div]
        apply sum_le_sum
        intro x _
        simp [j,k,wt,div_eq_mul_inv,mul_comm,mul_left_comm]
    have C : ∑ x ∈ U, wt x ≤ W b ^ 2 * G s + ∑ x ∈ T, wt x :=
      (unionBound wt0).trans (add_le_add (ih fun q hq => hs q (mem_insert_of_mem hq)) le_rfl)
    rw [G,prod_insert hn]
    change ∑ x ∈ T, wt x ≤ W b ^ 2 * (g p * G s)
    rw [g, ← mul_div_right_comm, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    rw [← add_div, le_div_iff₀ (by linarith)] at B
    linarith

/-- The primes omitted from the sieve for a given shift. -/
def bad (h : ℕ) := insert 2 h.primeFactors

def H (n : ℕ) : ℝ := harmonic n

lemma Hsum (n : ℕ) : H n = ∑ i ∈ range n, (1:ℝ)/(↑(i+1:ℕ)) := by
  simp [H,harmonic]

lemma Hicc (n : ℕ) : H n = ∑ x ∈ Icc 1 n, (1:ℝ)/x := by
  rw [Hsum]
  refine sum_nbij (· + 1) (by simp) (fun _ _ _ _ h => Nat.add_right_cancel h) ?_ (by simp)
  intro y hy
  obtain ⟨a,b⟩ := mem_Icc.mp hy
  exact ⟨y-1,mem_range.mpr (by omega),by dsimp; omega⟩

lemma supportIn {x : ℕ × ℕ} {z h : ℕ} (hx : x ∈ box z) (hh : h ≠ 0) :
    supp (bad h) x ∈ family z h := by
  obtain ⟨a,c⟩ := mem_product.mp hx
  obtain ⟨a₁,a₂⟩ := mem_Icc.mp a
  obtain ⟨c₁,c₂⟩ := mem_Icc.mp c
  apply mem_filter.mpr
  constructor
  · apply mem_powerset.mpr
    intro p hp
    obtain ⟨d,b⟩ := mem_sdiff.mp hp
    have pr := (Nat.mem_primeFactors.mp d).1
    have le : p ≤ z := by
      rw [Nat.primeFactors_mul (by omega) (by omega)] at d
      exact (mem_union.mp d).elim (fun u => (Nat.le_of_mem_primeFactors u).trans a₂)
        (fun u => (Nat.le_of_mem_primeFactors u).trans c₂)
    have ne : p ≠ 2 := fun e => b (mem_insert.mpr (Or.inl e))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,le⟩,pr,lt_of_le_of_ne pr.two_le ne.symm,
      fun dv => b (mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨pr,dv,hh⟩))⟩
  · have d : D (supp (bad h) x) ∣ x.1*x.2 :=
      (prod_dvd_prod_of_subset _ _ id sdiff_subset).trans (Nat.prod_primeFactors_dvd _)
    rw [sq]
    exact (Nat.le_of_dvd (Nat.mul_pos a₁ c₁) d).trans (Nat.mul_le_mul a₂ c₂)

lemma lower (z h : ℕ) (hh : h ≠ 0) : H z ^ 2 ≤ W (bad h) ^ 2 * L z h := by
  have e : H z ^ 2 = ∑ x ∈ box z, wt x := by
    simp [Hicc,sq,box,sum_product,sum_mul,mul_sum,wt,div_eq_mul_inv]
  rw [e, ← sum_fiberwise_of_maps_to (fun _ hx => supportIn hx hh) wt,L,mul_sum]
  apply sum_le_sum
  intro s hs
  refine fiberBound _ _ _ ?_ (fun p hp => ⟨((spec hs).1 p hp).1,((spec hs).1 p hp).2.1⟩)
  intro p hp
  rcases mem_insert.mp hp with rfl | hp
  · exact Nat.prime_two
  · exact (Nat.mem_primeFactors.mp hp).1

lemma Lone (z h : ℕ) (hz : 1 ≤ z) : 1 ≤ L z h := by
  have em : ∅ ∈ family z h := by simp [family,D,one_le_pow₀ hz]
  have A : G ∅ ≤ L z h := single_le_sum (f := G) (fun s hs =>
    prod_nonneg fun p hp => (gp ((spec hs).1 p hp).2.1).le) em
  simpa [G] using A

lemma Wone (s : Finset ℕ) : 1 ≤ W s :=
  one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))

def hits (n h : ℕ) := (range n).filter fun x => x.Prime ∧ (x+h).Prime

/-- Count survivors above the cutoff using the second moment, and
bound the contribution of smaller primes by the size of the interval. -/
lemma sift (z h n : ℕ) (hz : 1 ≤ z) (hn : z^12 ≤ n) (hh : h ≠ 0) :
    (#(hits n h):ℝ) * H z ^ 2 ≤ 3 * n * W (bad h) ^ 2 := by
  let T := (hits n h).filter fun x => z < x
  have A : (#T:ℝ) * L z h ^ 2 ≤ n * L z h + n := by
    have E (x : ℕ) (hx : x ∈ T) : (∑ s ∈ family z h, F h s x) = L z h := by
      obtain ⟨hx,lt⟩ := mem_filter.mp hx
      obtain ⟨px,py⟩ := (mem_filter.mp hx).2
      refine sum_congr rfl fun s hs => prod_congr rfl fun p hp => ?_
      have u := mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)
      have le := (mem_Icc.mp u.1).2
      have pr := u.2.1
      rw [f, if_neg]
      rw [Nat.prime_dvd_prime_iff_eq pr px, Nat.prime_dvd_prime_iff_eq pr py]
      omega
    refine le_trans ?_ (moment z h n hn)
    have sub : T ⊆ range n := (filter_subset ..).trans (filter_subset ..)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
    rw [sum_congr rfl (g := fun _ => L z h ^ 2) (fun x hx => congrArg (· ^ 2) (E x hx)),
      sum_const,nsmul_eq_mul]
  have B : (#T:ℝ) * L z h ≤ 2*n := by
    have l := Lone z h hz
    apply le_of_mul_le_mul_right _ (show 0 < L z h by linarith)
    nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)]
  have C : (#(hits n h):ℝ) ≤ #T + (z:ℝ) := by
    have sub : hits n h ⊆ T ∪ Icc 1 z := by
      intro x hx
      by_cases lt : z < x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,lt⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_filter.mp hx).2.1.pos,le_of_not_gt lt⟩)
    exact_mod_cast (card_le_card sub).trans ((card_union_le ..).trans (by simp))
  have D₁ : #T * H z ^ 2 ≤ 2*n*W (bad h) ^ 2 := calc
    _ ≤ #T * (W (bad h) ^ 2 * L z h) := by gcongr; exact lower z h hh
    _ = #T * L z h * W (bad h) ^ 2 := by ring
    _ ≤ _ := by gcongr
  have D₂ : z * H z ^ 2 ≤ n * W (bad h) ^ 2 := by
    have u : H z ≤ z := by
      rw [Hsum]
      simpa using sum_le_sum (s := range z) (f := fun i => (1:ℝ)/↑(i+1:ℕ))
        (g := fun _ => (1:ℝ)) (fun i _ => by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
    have v : 0 ≤ H z := by rw [Hsum]; exact sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ (z:ℝ) * (z:ℝ)^2 := by gcongr
      _ = (z:ℝ)^3 := by ring
      _ ≤ (n:ℝ) := by exact_mod_cast (Nat.pow_le_pow_right hz (show 3 ≤ 12 by decide)).trans hn
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Wone _))
  linarith [mul_le_mul_of_nonneg_right C (sq_nonneg (H z))]

/-- A majorant for the factors contributed by primes dividing the shift. -/
def V (s : Finset ℕ) : ℝ := ∏ p ∈ s, 6 / (p:ℝ)

lemma Vnonneg (s : Finset ℕ) : 0 ≤ V s := prod_nonneg fun _ _ => by positivity

lemma Wprime (h : ℕ) : W (bad h) ^ 2 ≤ 4 * ∑ s ∈ h.primeFactors.powerset, V s := by
  have e : W (bad h) ≤ 2 * W h.primeFactors := by
    by_cases u : 2 ∈ h.primeFactors
    · rw [bad,insert_eq_of_mem u]
      linarith [Wone h.primeFactors]
    · unfold W bad
      rw [prod_insert u]
      norm_num
  refine le_trans (pow_le_pow_left₀ (zero_le_one.trans (Wone _)) e 2) ?_
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  have E : ∑ s ∈ h.primeFactors.powerset, V s =
      ∏ p ∈ h.primeFactors, (1 + 6 / (p:ℝ)) := (prod_one_add _).symm
  rw [E,W,← prod_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod (fun _ _ => sq_nonneg _)
  intro p hp
  have a : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
  have b : (0:ℝ) < p := by linarith
  field_simp
  linarith

def K : ℝ := Real.exp (∑' p : ℕ, 6 / (p:ℝ)^2)

lemma productBound (a : Finset ℕ) : ∑ s ∈ a.powerset, V s / D s ≤ K := by
  have E (s : Finset ℕ) : V s / D s = ∏ p ∈ s, 6 / (p:ℝ)^2 := by
    rw [V,D,Nat.cast_prod,← prod_div_distrib]
    exact prod_congr rfl fun p _ => by simp [div_eq_mul_inv,sq,mul_assoc]
  have sm : Summable (fun p : ℕ => 6 / (p:ℝ)^2) := by
    simpa [div_eq_mul_inv] using
      ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (6:ℝ))
  simp_rw [E]
  rw [← prod_one_add]
  calc
    _ ≤ ∏ p ∈ a, Real.exp (6 / (p:ℝ)^2) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ K := by
      rw [← Real.exp_sum,K]
      exact Real.exp_le_exp.mpr (sm.sum_le_tsum a (fun _ _ => by positivity))

/-- A set of prime divisors can occur only on multiples of its product. -/
lemma average (t : ℕ) : ∑ i ∈ range t, W (bad (i+1)) ^ 2 ≤ 4 * (t * K) := by
  let a := Icc 1 t
  have term (i : ℕ) (hi : i ∈ range t) :
      W (bad (i+1)) ^ 2 ≤ 4 * ∑ s ∈ a.powerset, if D s ∣ i+1 then V s else 0 := by
    refine (Wprime _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Vnonneg _)
    intro s hs
    have sub := mem_powerset.mp hs
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,
      (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)⟩
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (sub hp)).1.pos,
      (Nat.le_of_mem_primeFactors (sub hp)).trans (mem_range.mp hi)⟩
  refine (sum_le_sum term).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (productBound a) (Nat.cast_nonneg t))
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  calc
    _ ≤ (t / (D s:ℝ)) * V s := mul_le_mul_of_nonneg_right Nat.cast_div_le (Vnonneg s)
    _ = _ := by ring

def primes (n : ℕ) := (range n).filter Nat.Prime

def pairs (n t : ℕ) : ℝ :=
  ∑ p ∈ primes n, ∑ q ∈ (primes n).erase p, if Nat.dist p q ≤ t then 1 else 0

lemma pairs_le (n t : ℕ) :
    pairs n t ≤ 2 * ∑ i ∈ range t, (#(hits n (i+1)):ℝ) := by
  let A (p q : ℕ) : ℝ := if p < q ∧ Nat.dist p q ≤ t then 1 else 0
  have nn (p q : ℕ) : 0 ≤ A p q := by unfold A; split <;> norm_num
  have row (p : ℕ) (hp : p ∈ primes n) :
      ∑ q ∈ primes n, A p q ≤
        ∑ i ∈ range t, if p ∈ hits n (i+1) then (1:ℝ) else 0 := by
    let S := (range t).filter fun i => p ∈ hits n (i+1)
    have sub : (primes n).filter (fun q => p < q ∧ Nat.dist p q ≤ t) ⊆
        S.image (fun i => p+(i+1)) := by
      intro q hq
      obtain ⟨hq,lt,dist⟩ := mem_filter.mp hq
      rw [Nat.dist_eq_sub_of_le lt.le] at dist
      have e : p + (q-p-1+1) = q := by omega
      refine mem_image.mpr ⟨q-p-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,e⟩
      refine mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,?_⟩
      rw [e]
      exact (mem_filter.mp hq).2
    unfold A
    rw [← sum_filter,← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card sub).trans card_image_le
  have forward : (∑ p ∈ primes n, ∑ q ∈ primes n, A p q) ≤
      ∑ i ∈ range t, (#(hits n (i+1)):ℝ) := by
    refine (sum_le_sum row).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card (fun p hp => (mem_filter.mp hp).2))
  calc
    pairs n t ≤ ∑ p ∈ primes n, ∑ q ∈ primes n, (A p q + A q p) := by
      refine sum_le_sum fun p _ => ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset p _)
        (fun q _ _ => add_nonneg (nn p q) (nn q p)))
      refine sum_le_sum fun q hq => ?_
      have ne := (mem_erase.mp hq).1
      rcases lt_or_gt_of_ne ne with lt|lt
      · simp [A,lt,not_lt_of_ge lt.le,Nat.dist_comm q p]
      · simp [A,lt,not_lt_of_ge lt.le,Nat.dist_comm q p]
    _ = 2 * ∑ p ∈ primes n, ∑ q ∈ primes n, A p q := by
      simp only [sum_add_distrib,two_mul]
      congr 1
      rw [sum_comm]
    _ ≤ _ := by gcongr

lemma scale (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℕ, 1 ≤ z ∧ z^12 ≤ n ∧ H n ≤ 13 * H z := by
  let z := Nat.findGreatest (fun x : ℕ => x^12 ≤ n) n
  have hz : 1 ≤ z := Nat.le_findGreatest hn (by simpa)
  have lo : z^12 ≤ n := Nat.findGreatest_spec (P := fun x => x^12 ≤ n) hn (by simpa)
  have hi : n < (z+1)^12 := by
    by_cases a : z+1 ≤ n
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun x => x^12 ≤ n)
        (show z < z+1 by omega) a)
    · exact lt_of_not_ge (fun h => a ((Nat.le_self_pow (by decide) _).trans h))
  refine ⟨z,hz,lo,?_⟩
  have u : 1 ≤ H z := by
    rw [Hicc]
    simpa using single_le_sum (f := fun x : ℕ => (1:ℝ)/x) (fun _ _ => by positivity)
      (mem_Icc.mpr ⟨le_rfl,hz⟩)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have a := Real.log_le_log hn' (show (n:ℝ) ≤ ((↑(z+1:ℕ)):ℝ)^12 by exact_mod_cast hi.le)
  rw [Real.log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  unfold H at *
  linarith [log_add_one_le_harmonic z,harmonic_le_one_add_log n]

def mass (n : ℕ) := ∑ i ∈ range n, H (i+1) / ↑(i+1:ℕ)

lemma mass_le (n : ℕ) : mass n ≤ H n ^ 2 := by
  have mono (i : ℕ) (hi : i ∈ range n) : H (i+1) ≤ H n := by
    rw [Hsum,Hsum]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi)) (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ i ∈ range n, H n / ↑(i+1:ℕ) :=
      sum_le_sum fun i hi => div_le_div_of_nonneg_right (mono i hi) (by positivity)
    _ = H n ^ 2 := by
      simp only [Hsum,sq,mul_sum,div_eq_mul_inv,one_mul]

lemma total (n t z : ℕ) (hz : 1 ≤ z) (hn : z^12 ≤ n) :
    pairs n t * H z ^ 2 ≤ 24 * K * n * t := by
  calc
    _ ≤ (2 * ∑ i ∈ range t, (#(hits n (i+1)):ℝ)) * H z ^ 2 :=
      mul_le_mul_of_nonneg_right (pairs_le n t) (sq_nonneg _)
    _ ≤ 2 * ∑ i ∈ range t, 3 * n * W (bad (i+1)) ^ 2 := by
      rw [mul_assoc,sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        sift z (i+1) n hz hn (Nat.succ_ne_zero _)) (by norm_num)
    _ ≤ 2 * (3 * n * (4 * (t * K))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (average t)
        (by positivity)) (by norm_num)
    _ = _ := by ring

end
end PairBound

open PairBound

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_debruijn_erdos_turan_R1_H2_R2.H1 := by
  have k : 0 < K := Real.exp_pos _
  refine ⟨169 * (24 * K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro t _
  change pairs n t ≤ 169 * (24 * K) * (n / mass n) * t
  obtain ⟨z,hz,lo,hi⟩ := scale n hn
  have pos : 0 < mass n := by
    apply sum_pos _ (nonempty_range_iff.mpr (show n ≠ 0 by omega))
    intro i _
    unfold H
    have u := harmonic_pos (Nat.succ_ne_zero i)
    positivity
  have h0 : 0 ≤ H n := by rw [Hsum]; exact sum_nonneg fun _ _ => by positivity
  have p0 : 0 ≤ pairs n t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have b : mass n ≤ 169 * H z ^ 2 := calc
    _ ≤ H n ^ 2 := mass_le n
    _ ≤ (13 * H z) ^ 2 := pow_le_pow_left₀ h0 hi 2
    _ = _ := by ring
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ pairs n t * (169 * H z ^ 2) := mul_le_mul_of_nonneg_left b p0
    _ = 169 * (pairs n t * H z ^ 2) := by ring
    _ ≤ 169 * (24 * K * n * t) := mul_le_mul_of_nonneg_left (total n t z hz lo) (by norm_num)
    _ = _ := by field_simp
