import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1

/-! A finite orthogonal sieve for the forms `r` and `4 * q * r + 1`.

For each odd prime `p ≠ q`, the two forms exclude two distinct residues. The local
function `u` has mean zero and is constant on the allowed residues. The Chinese
remainder theorem makes the products `U` orthogonal over complete periods.

We sum these products over squarefree moduli up to `N = n^8`. On surviving
integers the sum equals the total weight, which `lower` bounds from below using
an Euler product and a logarithmic moment. The second moment bound `energy`
costs at most `N^6` for incomplete periods. Choosing `n` as the integer 96th
root of `x` keeps this error within `x / q` whenever `q^2 ≤ x`.
-/
noncomputable section
open Finset Filter Real
open scoped Classical
namespace PairBound

abbrev P (n : ℕ) := (range (n+1)).filter Nat.Prime
lemma pm {n p : ℕ} : p ∈ P n ↔ p ≤ n ∧ Nat.Prime p := by simp [P]

lemma euler (n : ℕ) :
    log (n+1 : ℝ) ≤ ∏ p ∈ P n, (1 - (p:ℝ)⁻¹)⁻¹ := by
  let f := fun m : ℕ => (m:ℝ)⁻¹
  have h {p : ℕ} (hp : p.Prime) : |(p:ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := f) (by simp [f]) (by intros; simp [f, mul_comm])
    (by intro p hp; simpa [f, ← abs_pow] using summable_geometric_of_lt_one (abs_nonneg _) (h hp)) (P n)).2
  rw [filter_true_of_mem (fun p hp => (pm.mp hp).2)] at H
  let g : ↥(Icc 1 n) → Nat.factoredNumbers (P n) := fun i =>
    ⟨i, Nat.mem_factoredNumbers'.mpr fun p hp hd => pm.mpr
      ⟨(Nat.le_of_dvd (mem_Icc.mp i.prop).1 hd).trans (mem_Icc.mp i.prop).2,hp⟩⟩
  have hg : Function.Injective g := fun i j e => Subtype.ext (congrArg (fun z : Nat.factoredNumbers (P n) => z.val) e)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  refine (log_add_one_le_harmonic n).trans ?_
  rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← sum_attach]
  push_cast
  refine le_trans ?_ (le_of_eq (prod_congr (s₁ := P n) rfl
    (f := fun p => ∑' k : ℕ, f (p^k)) fun p hp => ?_))
  · rw [← H.tsum_eq]
    have B := H.summable.sum_le_tsum ((Icc 1 n).attach.image g)
      (fun i _ => by unfold f; positivity)
    rw [sum_image hg.injOn] at B
    exact B
  · simpa [f] using tsum_geometric_of_norm_lt_one (ξ := (p:ℝ)⁻¹)
      (by rw [Real.norm_eq_abs]; exact h (pm.mp hp).2)

def D (s : Finset ℕ) := ∏ p ∈ s, p

lemma dp {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < D s :=
  prod_pos fun p hp => (hs p hp).pos

lemma logs (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ P n, log p / p ≤ 2 * log n := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  calc
    _ = ∑ p ∈ P n, (n:ℝ) * (log p / p) := mul_sum ..
    _ ≤ ∑ p ∈ P n, ∑ i ∈ range n, if p ∣ i+1 then 2 * log p else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hle,hp⟩ := pm.mp hp
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
      have h : n ≤ 2 * (n/p) * p := by
        have := Nat.mod_lt n hp.pos
        have := Nat.mod_add_div n p
        have := Nat.mul_le_mul_right p (Nat.div_pos hle hp.pos)
        nlinarith
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
      convert mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2 * ↑(n/p) * p by exact_mod_cast h)
        (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.pos)) using 1 ; ring
    _ ≤ ∑ _i ∈ range n, 2 * log n := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, ← mul_sum, ← Real.log_prod (fun p hp =>
        Nat.cast_ne_zero.mpr (pm.mp (mem_filter.mp hp).1).2.ne_zero), ← Nat.cast_prod]
      let s := (P n).filter fun p => p ∣ i+1
      have hs : s ⊆ (i+1).primeFactors := fun p hp => Nat.mem_primeFactors.mpr
        ⟨(pm.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,by omega⟩
      have hd : D s ∣ i+1 := (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
      have hpos := dp (s := s) fun p hp => (pm.mp (mem_filter.mp hp).1).2
      exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr hpos)
        (Nat.cast_le.mpr ((Nat.le_of_dvd (by omega) hd).trans (mem_range.mp hi)))) (by norm_num)
    _ = _ := by simp


def w (p : ℕ) : ℝ := 2 / ((p:ℝ)-2)
def W (s : Finset ℕ) := ∏ p ∈ s, w p
def good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p ∧ 2 < p
lemma good.sub {s t : Finset ℕ} (h : good s) (ht : t ⊆ s) : good t :=
  fun p hp => h p (ht hp)
lemma good.pr {s : Finset ℕ} (h : good s) : ∀ p ∈ s, Nat.Prime p :=
  fun p hp => (h p hp).1
lemma wp {p : ℕ} (hp : 2 < p) : 0 < w p := by
  have : (2:ℝ) < p := by exact_mod_cast hp
  unfold w
  exact div_pos (by norm_num) (by linarith)
lemma Wp {s : Finset ℕ} (h : good s) : 0 < W s :=
  prod_pos fun p hp => wp (h p hp).2

lemma moment (s : Finset ℕ) (h : good s) :
    ∑ t ∈ s.powerset, W t * log (D t) =
      (∑ t ∈ s.powerset, W t) * (∑ p ∈ s, 2 * (log p / p)) := by
  induction s using Finset.induction with
  | empty => simp [D]
  | @insert p s hp ih =>
    have hp' := (h p (mem_insert_self ..)).2
    have hs := h.sub (subset_insert p s)
    have e (t : Finset ℕ) (ht : t ∈ s.powerset) :
        W (insert p t) = w p * W t ∧
        log (D (insert p t)) = log p + log (D t) := by
      have hn : p ∉ t := fun a => hp (mem_powerset.mp ht a)
      have hd := dp (hs.sub (mem_powerset.mp ht)).pr
      constructor
      · exact prod_insert hn
      · rw [show D (insert p t) = p * D t from prod_insert hn, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    rw [sum_powerset_insert hp, sum_powerset_insert hp, sum_insert hp]
    have a : (∑ t ∈ s.powerset, W (insert p t)) = w p * ∑ t ∈ s.powerset, W t := by
      rw [mul_sum]
      exact sum_congr rfl fun t ht => (e t ht).1
    have b : (∑ t ∈ s.powerset, W (insert p t) * log (D (insert p t))) =
        w p * (log p * (∑ t ∈ s.powerset, W t) + ∑ t ∈ s.powerset, W t * log (D t)) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t ht => by rw [(e t ht).1,(e t ht).2]; ring
    rw [a,b,ih hs]
    have hpR : (2:ℝ) < p := by exact_mod_cast hp'
    have h2 : (0:ℝ) < p - (2:ℝ) := by linarith
    unfold w
    field_simp
    ring

def family (s : Finset ℕ) (N : ℕ) := s.powerset.filter fun t => D t ≤ N

lemma lower (n q : ℕ) (hn : 2 ≤ n) :
    log (n+1:ℝ) ^ 2 ≤ 32 * ∑ t ∈ family (P n \ {2,q}) (n^8), W t := by
  let s := P n \ {2,q}
  have hs : good s := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    have h := (pm.mp a).2
    have := h.two_le
    simp at b
    exact ⟨h,by omega⟩
  let E := fun p : ℕ => (1 - (p:ℝ)⁻¹)⁻¹
  have ep (p : ℕ) (hp : p ∈ P n) : 0 < E p ∧ E p ≤ 2 := by
    have h : (2:ℝ) ≤ p := by exact_mod_cast (pm.mp hp).2.two_le
    have h' : (p:ℝ)⁻¹ ≤ 2⁻¹ := one_div_le_one_div_of_le (by norm_num) h |>.trans_eq (by simp) |>.trans' (by simp)
    unfold E
    exact ⟨inv_pos.mpr (by linarith), (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)⟩
  have sub : s ⊆ P n := sdiff_subset
  have he : log (n+1:ℝ) ≤ 4 * ∏ p ∈ s, E p := by
    refine (euler n).trans ?_
    change (∏ p ∈ P n, E p) ≤ _
    rw [← prod_sdiff sub]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun p hp => (ep p (sub hp)).1.le)
    have hcard : #(P n \ s) ≤ 2 := by
      have hsub : P n \ s ⊆ {2,q} := by unfold s; grind
      exact (card_le_card hsub).trans ((card_insert_le ..).trans (by simp))
    calc
      _ ≤ ∏ _p ∈ P n \ s, (2:ℝ) := prod_le_prod
        (fun p hp => (ep p (mem_sdiff.mp hp).1).1.le) (fun p hp => (ep p (mem_sdiff.mp hp).1).2)
      _ ≤ 4 := by rw [prod_const]; exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard).trans (by norm_num)
  have hw : (∏ p ∈ s, E p)^2 ≤ ∑ t ∈ s.powerset, W t := by
    unfold W
    rw [← prod_pow, ← prod_one_add]
    refine prod_le_prod (fun i _ => sq_nonneg _) fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (hs p hp).2
    unfold E w
    rw [← one_div, ← one_div (p:ℝ), show 1 - 1 / (p:ℝ) = ((p:ℝ)-1)/p by field_simp]
    have h2 : (0:ℝ) < (p:ℝ)-2 := by linarith
    have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
    field_simp
    nlinarith
  have B : 0 ≤ ∑ t ∈ s.powerset, W t :=
    sum_nonneg fun t ht => (Wp (hs.sub (mem_powerset.mp ht))).le
  have m := moment s hs
  have M : (∑ t ∈ s.powerset, W t * log (D t)) ≤ (∑ t ∈ s.powerset, W t) * (4 * log n) := by
    rw [m, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ B
    have l := (sum_le_sum_of_subset_of_nonneg sub (f := fun p : ℕ => log p / p)
      (fun p hp _ => div_nonneg (log_nonneg (by exact_mod_cast (pm.mp hp).2.one_lt.le)) (by positivity))).trans
        (logs n (by omega))
    linarith
  have L : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  have T : (∑ t ∈ s.powerset, W t) ≤ 2 * ∑ t ∈ family s (n^8), W t := by
    apply le_of_mul_le_mul_right _ L
    have A : (∑ t ∈ s.powerset, W t) * (8 * log n) ≤
        (∑ t ∈ family s (n^8), W t) * (8 * log n) + ∑ t ∈ s.powerset, W t * log (D t) := by
      unfold family
      rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun t ht => ?_
      have h := hs.sub (mem_powerset.mp ht)
      have d := dp h.pr
      have a := Wp h
      split
      · exact le_add_of_nonneg_right (mul_nonneg a.le (log_nonneg (by exact_mod_cast d)))
      · rw [zero_mul, zero_add]
        apply mul_le_mul_of_nonneg_left _ a.le
        have b := log_le_log (show (0:ℝ) < (n:ℝ)^8 by positivity)
          (show (n:ℝ)^8 ≤ D t by exact_mod_cast (show n^8 ≤ D t by omega))
        simpa [log_pow] using b
    linarith
  have a := pow_le_pow_left₀ (log_nonneg (by simp : (1:ℝ) ≤ n+1)) he 2
  change _ ≤ 32 * ∑ t ∈ family s (n^8), W t
  linarith


lemma crt (s : Finset ℕ) (hs : good s) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range (D s), ∏ p ∈ s, f p (i%p) =
    ∏ p ∈ s, ∑ j ∈ range p, f p j := by
  let g : Fin (D s) → ((p : ↥s) → Fin p.val) := fun i p =>
    ⟨i.val % p.val, Nat.mod_lt _ (hs.pr _ p.prop).pos⟩
  have inj : Function.Injective g := by
    intro a b e
    have h (i j : Fin (D s)) (hij : i.val ≤ j.val) (eq : g i = g j) : i = j := by
      have hd : D s ∣ j.val - i.val := by
        apply Finset.prod_primes_dvd _ (fun p hp => (hs.pr p hp).prime)
        intro p hp
        exact (Nat.modEq_iff_dvd' hij).mp (congrArg Fin.val (congrFun eq ⟨p,hp⟩))
      exact Fin.ext (by have := j.isLt; by_contra hn; have := Nat.le_of_dvd (by omega) hd; omega)
    rcases le_total a.val b.val with hab|hab
    · exact h a b hab e
    · exact (h b a hab e.symm).symm
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨inj, ?_⟩
    simp only [Fintype.card_pi, Fintype.card_fin]
    exact (prod_attach s (fun p => p)).symm
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ x : ((p : ↥s) → Fin p.val), ∏ p : ↥s, f p.val (x p).val := by
      refine Fintype.sum_bijective g bij _ _ fun i => ?_
      exact (prod_attach s (fun p => f p (i.val % p))).symm
    _ = _ := by
      rw [← Fintype.prod_sum (fun (p : ↥s) (j : Fin p.val) => f p.val j.val)]
      simp_rw [Fin.sum_univ_eq_sum_range]
      exact prod_attach s (fun p => ∑ j ∈ range p, f p j)

def u (b p i : ℕ) : ℝ := if i = 0 ∨ i = b then -1 else w p

lemma localSum (b p : ℕ) (h : 2 < p) (hb : 0 < b) (hl : b < p) :
    (∑ i ∈ range p, u b p i) = 0 ∧ (∑ i ∈ range p, u b p i * u b p i) = p * w p := by
  have e (a c : ℝ) :
      (∑ i ∈ range p, if i = 0 ∨ i = b then a else c) = 2*a + (p-2:ℝ)*c := by
    calc
      _ = ∑ i ∈ range p, (c + (if i = 0 then a-c else 0) + (if i = b then a-c else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i = 0
        · simp [hi,hb.ne]
        · by_cases hi' : i = b <;> simp [hi,hi',hb.ne']
      _ = _ := by simp [sum_add_distrib, hl, show 0 < p by omega]; ring
  have hp : (0:ℝ) < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast h)
  constructor
  · unfold u
    rw [e]
    unfold w
    field_simp
    ring
  · have a := e 1 (w p * w p)
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) (a.trans ?_)
    · unfold u; split <;> simp
    · unfold w; field_simp; ring


def U (b : ℕ → ℕ) (t : Finset ℕ) (i : ℕ) := ∏ p ∈ t, u (b p) p (i%p)

lemma Ubound (b : ℕ → ℕ) (t : Finset ℕ) (ht : good t) (i : ℕ) :
    |U b t i| ≤ D t := by
  unfold U D
  rw [abs_prod, Nat.cast_prod]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
  have h := (ht p hp).2
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  unfold u
  split
  · rw [abs_neg, abs_one]; linarith
  · rw [abs_of_pos (wp h)]
    unfold w
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma corr (b : ℕ → ℕ) (t v : Finset ℕ) (h : good (t ∪ v))
    (hb : ∀ p ∈ t ∪ v, 0 < b p ∧ b p < p) :
    ∑ i ∈ range (D (t ∪ v)), U b t i * U b v i =
      (D (t ∪ v) : ℝ) * (if t = v then W t else 0) := by
  let f := fun p i => if p ∈ t ∩ v then u (b p) p i * u (b p) p i else u (b p) p i
  have e (i : ℕ) : U b t i * U b v i = ∏ p ∈ t ∪ v, f p (i%p) := by
    unfold U
    rw [← prod_union_inter]
    have d : (t ∪ v).filter (· ∈ t ∩ v) = t ∩ v := by ext; simp; tauto
    conv_lhs => rhs; rw [← d, prod_filter]
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by unfold f; split <;> simp
  simp_rw [e]
  rw [crt _ h]
  split
  next he =>
    subst v
    rw [union_idempotent, D, Nat.cast_prod, W, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have a : p ∈ t ∪ t := by simp [hp]
    simpa [f,hp] using (localSum (b p) p (h p a).2 (hb p a).1 (hb p a).2).2
  next he =>
    rw [mul_zero]
    obtain ⟨p,hp⟩ : ∃ p ∈ t ∪ v, p ∉ t ∩ v := by
      by_contra! ha
      apply he
      ext p
      specialize ha p
      simp at ha
      tauto
    apply prod_eq_zero hp.1
    simpa only [f, if_neg hp.2] using (localSum (b p) p (h p hp.1).2 (hb p hp.1).1 (hb p hp.1).2).1

lemma periodic (F : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (per : ∀ i, F (m+i) = F i) (bd : ∀ i, F i ≤ B)
    (full : ∑ i ∈ range m, F i = m*A) (L : ℕ) :
    ∑ i ∈ range L, F i ≤ L*A + m*B := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hl : L < m
    · calc
        _ ≤ ∑ _i ∈ range L, B := sum_le_sum fun i _ => bd i
        _ ≤ _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact le_add_of_nonneg_of_le (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) hb)
    · have a := ih (L-m) (by omega)
      conv_lhs => rw [show L = m+(L-m) by omega, sum_range_add, full]
      simp_rw [per]
      rw [Nat.cast_sub (by omega : m ≤ L)] at a
      linarith


lemma energy (s : Finset ℕ) (hs : good s) (b : ℕ → ℕ)
    (hb : ∀ p ∈ s, 0 < b p ∧ b p < p) (N L : ℕ) :
    ∑ i ∈ range L, (∑ t ∈ family s N, U b t i)^2 ≤
      L * (∑ t ∈ family s N, W t) + (N:ℝ)^6 := by
  let T := family s N
  have sub (t : Finset ℕ) (ht : t ∈ T) := mem_powerset.mp (mem_filter.mp ht).1
  have small (t : Finset ℕ) (ht : t ∈ T) : D t ≤ N := (mem_filter.mp ht).2
  have card : #T ≤ N := by
    calc
      _ ≤ #(Icc 1 N) := card_le_card_of_injOn D
        (fun t ht => mem_Icc.mpr ⟨dp (hs.sub (sub t ht)).pr, small t ht⟩)
        (fun t ht v hv he => by
          have a := Nat.primeFactors_prod (hs.sub (sub t ht)).pr
          have c := Nat.primeFactors_prod (hs.sub (sub v hv)).pr
          exact a.symm.trans ((congrArg Nat.primeFactors he).trans c))
      _ = _ := by simp
  have pair (t : Finset ℕ) (ht : t ∈ T) (v : Finset ℕ) (hv : v ∈ T) :
      ∑ i ∈ range L, U b t i * U b v i ≤
        L * (if t = v then W t else 0) + (N:ℝ)^4 := by
    have su := union_subset (sub t ht) (sub v hv)
    have hu := hs.sub su
    have per (a : Finset ℕ) (ha : a ⊆ t ∪ v) (i : ℕ) :
        U b a (D (t ∪ v)+i) = U b a i := by
      refine prod_congr rfl fun p hp => ?_
      have hd : p ∣ D (t ∪ v) := dvd_prod_of_mem (fun x => x) (ha hp)
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]
    have bound (a : Finset ℕ) (ha : a ∈ T) (i : ℕ) : |U b a i| ≤ N :=
      (Ubound b a (hs.sub (sub a ha)) i).trans (Nat.cast_le.mpr (small a ha))
    have d : D (t ∪ v) ≤ N^2 := by
      have eq : D (t ∪ v) * D (t ∩ v) = D t * D v := prod_union_inter
      rw [sq]
      exact (Nat.le_of_dvd (Nat.mul_pos (dp (hs.sub (sub t ht)).pr)
        (dp (hs.sub (sub v hv)).pr)) ⟨_,eq.symm⟩).trans (Nat.mul_le_mul (small t ht) (small v hv))
    refine (periodic (fun i => U b t i * U b v i) _ (dp hu.pr) _ ((N:ℝ)^2)
      (by split; exact (Wp (hs.sub (sub t ht))).le; exact le_rfl) (sq_nonneg _)
      (fun i => by rw [per t subset_union_left,per v subset_union_right])
      (fun i => ?_) (corr b t v hu (fun p hp => hb p (su hp))) L).trans ?_
    · rw [sq]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (bound t ht i) (bound v hv i) (abs_nonneg _) (by positivity))
    · apply add_le_add_right
      rw [show (N:ℝ)^4 = (N:ℝ)^2 * (N:ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) (sq_nonneg _)
  calc
    _ = ∑ t ∈ T, ∑ v ∈ T, ∑ i ∈ range L, U b t i * U b v i := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => by ac_rfl
    _ ≤ ∑ t ∈ T, ∑ v ∈ T, ((L:ℝ) * (if t = v then W t else 0) + (N:ℝ)^4) :=
      sum_le_sum fun t ht => sum_le_sum fun v hv => pair t ht v hv
    _ = L * (∑ t ∈ T, W t) + (#T:ℝ)^2 * (N:ℝ)^4 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rw [sq, mul_assoc]
      congr 2
      exact sum_congr rfl fun t ht => by simp [ht]
    _ ≤ _ := by
      apply add_le_add_right
      rw [show (N:ℝ)^6 = (N:ℝ)^2 * (N:ℝ)^4 by ring]
      gcongr


lemma residue (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (h : 2 < p) (hne : p ≠ q) :
    ∃ b : ℕ, (0 < b ∧ b < p) ∧ ∀ i : ℕ, i % p = b → p ∣ 4 * (q*i) + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have a : (2 : ZMod p) ≠ 0 := by
    have h2 : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have c : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp
    (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hne)
  have d : (4:ZMod p) * q ≠ 0 := mul_ne_zero (by rw [show (4:ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero a a) c
  let z : ZMod p := -((4:ZMod p) * q)⁻¹
  refine ⟨z.val, ⟨Nat.pos_of_ne_zero ?_, z.val_lt⟩, ?_⟩
  · intro hz
    have e := ZMod.natCast_zmod_val z
    rw [hz, Nat.cast_zero] at e
    exact (neg_ne_zero.mpr (inv_ne_zero d)) e.symm
  · intro i hi
    have e : (i:ZMod p) = z := by
      rw [← ZMod.natCast_zmod_val (i:ZMod p), ZMod.val_natCast, hi, ZMod.natCast_zmod_val]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [e, ← mul_assoc]
    unfold z
    rw [mul_neg, mul_inv_cancel₀ d, neg_add_cancel]

def pairs (x q : ℕ) := (range (x+1)).filter fun p =>
  p.Prime ∧ ∃ r : ℕ, r.Prime ∧ p = 4 * (q * r) + 1

lemma count (n q x : ℕ) (hq : q.Prime) (hn : 2 ≤ n)
    (hx : n^48 ≤ x/q) :
    (#(pairs x q) : ℝ) * log (n+1:ℝ)^2 ≤ 98 * ((x/q:ℕ):ℝ) := by
  let s := P n \ {2,q}
  have hs : good s := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    have h := (pm.mp a).2
    have := h.two_le
    simp at b
    exact ⟨h,by omega⟩
  have res (p : ℕ) (hp : p ∈ s) := residue q p hq (hs p hp).1 (hs p hp).2
    (by have := (mem_sdiff.mp hp).2; simp at this; tauto)
  choose! b hb hr using res
  let T := family s (n^8)
  let S := ∑ t ∈ T, W t
  have one : 1 ≤ S := by
    have h0 : ∅ ∈ T := by
      have : 1 ≤ n^8 := Nat.one_le_pow _ _ (by omega)
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [D] using this⟩
    exact (show (1:ℝ) = W ∅ by simp [W]).le.trans
      (single_le_sum (fun t ht => (Wp (hs.sub (mem_powerset.mp (mem_filter.mp ht).1))).le) h0)
  let L := x/q + 1
  let A := (range L).filter fun i => n < i ∧ i.Prime ∧ (4*(q*i)+1).Prime
  have card : #(pairs x q) ≤ n+1 + #A := by
    have sub : pairs x q ⊆ ((range (n+1)) ∪ A).image (fun i => 4*(q*i)+1) := by
      intro p hp
      obtain ⟨hl,hp,i,hi,rfl⟩ := mem_filter.mp hp
      have hiL : i < L := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq.pos).mpr
        (by rw [mul_comm]; have := mem_range.mp hl; omega))
      refine mem_image.mpr ⟨i,mem_union.mpr ?_,rfl⟩
      by_cases h : n < i
      · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr hiL,h,hi,hp⟩)
      · exact Or.inl (mem_range.mpr (by omega))
    exact (card_le_card sub).trans (card_image_le.trans ((card_union_le ..).trans (by simp)))
  have eq (i : ℕ) (hi : i ∈ A) (t : Finset ℕ) (ht : t ∈ T) : U b t i = W t := by
    obtain ⟨_,hil,hi,hp⟩ := mem_filter.mp hi
    refine prod_congr rfl fun p hpt => ?_
    have hps := mem_powerset.mp (mem_filter.mp ht).1 hpt
    have hpn := (pm.mp (mem_sdiff.mp hps).1).1
    have hpp := hs.pr p hps
    unfold u
    refine if_neg ?_
    rintro (hz|hz)
    · have := (Nat.prime_dvd_prime_iff_eq hpp hi).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hpp hp).mp (hr p hps i hz)
      have := Nat.mul_le_mul_right i hq.pos
      nlinarith
  let y : ℝ := ↑(x/q : ℕ)
  have y48 : (n:ℝ)^48 ≤ y := by unfold y; exact_mod_cast hx
  have nr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have y1 : 1 ≤ y := le_trans (one_le_pow₀ (by linarith : (1:ℝ) ≤ n)) y48
  have main : (#A:ℝ)*S^2 ≤ (y+1)*S + y := by
    calc
      _ = ∑ _i ∈ A, S^2 := by simp
      _ = ∑ i ∈ A, (∑ t ∈ T, U b t i)^2 := sum_congr rfl fun i hi =>
        congrArg (· ^ 2) (sum_congr rfl fun t ht => (eq i hi t ht).symm)
      _ ≤ ∑ i ∈ range L, (∑ t ∈ T, U b t i)^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := (energy s hs b hb _ _).trans (by
        simp only [L, Nat.cast_add,Nat.cast_one,Nat.cast_pow,← pow_mul]
        exact add_le_add le_rfl y48)
  have ma : (#A:ℝ)*S ≤ 2*y+1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < S)
    nlinarith
  have big : (#A:ℝ)*log (n+1:ℝ)^2 ≤ 96*y := by
    have := mul_le_mul_of_nonneg_left (lower n q hn) (Nat.cast_nonneg (α := ℝ) #A)
    change _ ≤ _ * (32 * S) at this
    linarith
  have sm : ((n:ℝ)+1)*log (n+1:ℝ)^2 ≤ 2*y := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)
    have a := log_nonneg (show (1:ℝ) ≤ n+1 by simp)
    have b := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ n) (by decide : 3 ≤ 48)
    calc
      _ ≤ (2*(n:ℝ)) * (n:ℝ)^2 := by gcongr <;> linarith
      _ = 2*(n:ℝ)^3 := by ring
      _ ≤ _ := by linarith
  have cr : (#(pairs x q):ℝ) ≤ n+1+(#A:ℝ) := by exact_mod_cast card
  have := mul_le_mul_of_nonneg_right cr (sq_nonneg (log (n+1:ℝ)))
  change _ ≤ 98*y
  linarith


lemma rescale (n q x : ℕ) (hx2 : 2 ≤ x) (hlt : x < (n+1)^96)
    (h : (#(pairs x q) : ℝ) * log (n+1:ℝ)^2 ≤ 98 * ((x/q:ℕ):ℝ)) :
    (#(pairs x q) : ℝ) ≤ (98 * 96^2 * x / log x ^ 2) * (q : ℝ)⁻¹ := by
  have lp : 0 < log x := log_pos (by exact_mod_cast (show 1 < x by omega))
  have lg : log x ≤ 96 * log (n+1:ℝ) := by
    have a := log_le_log (show (0:ℝ) < x by positivity)
      (show (x:ℝ) ≤ (n+1:ℝ)^96 by exact_mod_cast hlt.le)
    simpa [log_pow] using a
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (#(pairs x q):ℝ) * (96 * log (n+1:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le lg 2) (Nat.cast_nonneg _)
    _ = 96^2 * ((#(pairs x q):ℝ) * log (n+1:ℝ)^2) := by ring
    _ ≤ 96^2 * (98 * ((x:ℝ)/q)) := by
      exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le
        (by norm_num))) (by norm_num)
    _ = _ := by rw [div_eq_mul_inv]; ring


end PairBound
open PairBound

theorem OMA.solution :
    OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R2_H1_R1.H2 := by
  refine ⟨98 * 96^2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2^96 : ℕ)] with x hx
  intro q hq hsq
  have hx2 : 2 ≤ x := le_trans (by decide : 2 ≤ (2:ℕ)^96) hx
  let n := Nat.findGreatest (fun k : ℕ => k^96 ≤ x) x
  have hn : 2 ≤ n := Nat.le_findGreatest hx2 hx
  have hn' : n^96 ≤ x := Nat.findGreatest_spec (P := fun k : ℕ => k^96 ≤ x) hx2 hx
  have hlt : x < (n+1)^96 := by
    by_contra! h
    have le : n+1 ≤ x := (Nat.le_self_pow (by decide : 96 ≠ 0) (n+1)).trans h
    exact Nat.findGreatest_is_greatest (show n < n+1 by omega) le h
  have div : n^48 ≤ x/q := by
    rw [Nat.le_div_iff_mul_le hq.pos]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le x)
    rw [mul_pow, ← pow_mul, sq x]
    exact Nat.mul_le_mul hn' hsq
  exact rescale n q x hx2 hlt (PairBound.count n q x hq hn div)
