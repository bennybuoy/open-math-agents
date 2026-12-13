import OMAReductions.R_Erdos943_erdos_943_R1_H2_R3

/-! Uniform bounds for representations by positive diagonal binary quadratic forms. -/

open scoped Classical
open Finset Filter
namespace Form943

private lemma root {x y D m : ℕ} (hc : x.Coprime y) (e : x^2 + D*y^2 = m) :
    ∃ r : ℤ, (m : ℤ) ∣ r^2 + D ∧ (m : ℤ) ∣ (x : ℤ) - r*y := by
  have h : IsCoprime (m : ℤ) (y : ℤ) := by
    rw [← e]
    push_cast
    rw [show (D : ℤ)*y^2 = D*y*(y : ℤ) by ring]
    exact (hc.isCoprime.pow_left (m := 2)).add_mul_right_left _
  obtain ⟨a,b,hb⟩ := h
  refine ⟨b*x, ?_, a*x, ?_⟩
  · have he : (x : ℤ)^2 + D*(y : ℤ)^2 = m := by exact_mod_cast e
    refine ⟨b^2 + D*a*(1+b*y), ?_⟩
    linear_combination b^2 * he - (D : ℤ)*(1+b*y)*hb
  · linear_combination -(x : ℤ)*hb

noncomputable def base (D m : ℕ) : ℤ :=
  if h : ∃ r : ℤ, (m : ℤ) ∣ r^2 + D then h.choose else 0

-- A common gcd with the reference root determines the root modulo m up to a factor of four.
private lemma close {m D : ℕ} (hm : 0 < m) (hs : Squarefree D)
    {r s : ℤ} (hr : (m : ℤ) ∣ r^2 + D) (ht : (m : ℤ) ∣ s^2 + D)
    (eq : Int.gcd m (r - base D m) = Int.gcd m (s - base D m)) :
    (m : ℤ) ∣ 4*(r-s) := by
  let b := base D m
  have hb : (m : ℤ) ∣ b^2 + D := by
    have h : ∃ z : ℤ, (m : ℤ) ∣ z^2 + D := ⟨r, hr⟩
    simpa [b, base, dif_pos h] using h.choose_spec
  let g := Int.gcd m (r-b)
  have dg : g ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  obtain ⟨q,hq⟩ := dg
  have gp : 0 < g := Nat.pos_of_dvd_of_pos ⟨q,hq⟩ hm
  have aux (z : ℤ) (hz : (m : ℤ) ∣ z^2 + D) (eg : g = Int.gcd m (z-b)) :
      (g : ℤ) ∣ z-b ∧ (q : ℤ) ∣ z+b := by
    refine ⟨eg.symm ▸ Int.gcd_dvd_right _ _, ?_⟩
    have hd : (m : ℤ) ∣ (z-b)*(z+b) := by
      rw [show (z-b)*(z+b) = (z^2 + D) - (b^2 + D) by ring]
      exact dvd_sub hz hb
    apply Int.dvd_of_mul_dvd_mul_left (a := g) (by positivity)
    rw [← Int.natCast_mul, ← hq, eg, Int.gcd_eq_gcd_ab, add_mul, mul_assoc,
      mul_assoc (z-b), mul_left_comm (z-b)]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hd _)
  obtain ⟨dr,er⟩ := aux r hr rfl
  obtain ⟨ds,es⟩ := aux s ht eq
  let h := Nat.gcd g q
  have hg : h ∣ g := Nat.gcd_dvd_left _ _
  have hq' : h ∣ q := Nat.gcd_dvd_right _ _
  have hh : h*h ∣ m := hq.symm ▸ Nat.mul_dvd_mul hg hq'
  have hd : (h : ℤ) ∣ 2*b := by
    rw [show 2*b = (r+b)-(r-b) by ring]
    exact dvd_sub ((Int.natCast_dvd_natCast.mpr hq').trans er)
      ((Int.natCast_dvd_natCast.mpr hg).trans dr)
  have h4 : h ∣ 4 := by
    apply hs.dvd_of_squarefree_of_mul_dvd_mul_left
    apply Int.natCast_dvd_natCast.mp
    push_cast
    have h1 := (Int.natCast_dvd_natCast.mpr hh).trans hb
    rw [Int.natCast_mul] at h1
    rw [show 4*(D : ℤ) = 4*(b^2+D)-(2*b)*(2*b) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (mul_dvd_mul hd hd)
  have dl : Nat.lcm g q ∣ (r-s).natAbs := by
    apply Nat.lcm_dvd <;> apply Int.natCast_dvd.mp
    · simpa using dvd_sub dr ds
    · simpa using dvd_sub er es
  rw [Int.natCast_dvd, Int.natAbs_mul, hq, ← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul h4 dl

-- In one interval of length m/16 for y², the determinant is too small to be nonzero.
private lemma sep {x y z w D m : ℕ} (hm : 0 < m)
    (e : x^2 + D*y^2 = m) (f : z^2 + D*w^2 = m)
    (h : 16*y^2/m = 16*w^2/m)
    (hd : (m : ℤ) ∣ 4*((x : ℤ)*w-z*(y : ℤ))) : w^2 ≤ y^2 := by
  by_contra! lt
  have hi := Nat.lt_mul_div_succ (16*w^2) hm
  rw [← h, mul_add, mul_one, mul_comm m] at hi
  have hi' : 16*w^2 < 16*y^2 + m := by have := Nat.div_mul_le_self (16*y^2) m; omega
  have id : (x*w)^2 + m*y^2 = (z*y)^2 + m*w^2 := by
    linear_combination (w^2)*e - (y^2)*f
  have l : z*y < x*w := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    have := Nat.mul_lt_mul_of_pos_left lt hm
    omega
  obtain ⟨u,hu⟩ := hd
  have hp : 0 < (x : ℤ)*w-z*(y : ℤ) := sub_pos.mpr (by exact_mod_cast l)
  have um : 1 ≤ u := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (show u ≤ 0 by omega)
    omega
  have lo : (m : ℤ) + 4*(z*(y : ℤ)) ≤ 4*(x*(w : ℤ)) := by
    nlinarith [mul_le_mul_of_nonneg_left um (Int.natCast_nonneg m)]
  have lo' : m + 4*(z*y) ≤ 4*(x*w) := by exact_mod_cast lo
  have high := Nat.mul_lt_mul_of_pos_left hi' hm
  nlinarith only [id, high, Nat.pow_le_pow_left lo' 2, Nat.zero_le (m*(z*y))]

structure Rep (N D X : ℕ) where
  g : ℕ
  m : ℕ
  x : ℕ
  y : ℕ
  r : ℤ
  norm : g^2*m = N
  form : x^2 + D*y^2 = m
  val : x^2*g^2 = X
  rt : (m : ℤ) ∣ r^2 + D
  res : (m : ℤ) ∣ (x : ℤ) - r*y

variable {N D X Y : ℕ}

noncomputable def Rep.code (p : Rep N D X) : ℕ × ℕ × ℕ :=
  (p.g, Int.gcd p.m (p.r - base D p.m), 16*p.y^2/p.m)

private lemma inject (hn : 0 < N) (hs : Squarefree D)
    (p : Rep N D X) (q : Rep N D Y) (eq : p.code = q.code) : X = Y := by
  simp only [Rep.code, Prod.mk.injEq] at eq
  obtain ⟨eg,er,eb⟩ := eq
  have hp := p.norm
  have gp : 0 < p.g := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
  have mp : 0 < p.m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
  have em : q.m = p.m := Nat.eq_of_mul_eq_mul_left (pow_pos gp 2)
    (by rw [hp, eg, q.norm])
  rw [em] at er eb
  have f := q.form
  have t := q.rt
  have v := q.res
  rw [em] at f t v
  have d := close mp hs p.rt t er
  have hd : (p.m : ℤ) ∣ 4*((p.x : ℤ)*q.y-q.x*(p.y : ℤ)) := by
    obtain ⟨a,ha⟩ := p.res
    obtain ⟨b,hb⟩ := v
    obtain ⟨c,hc⟩ := d
    refine ⟨4*a*q.y-4*b*p.y+c*p.y*q.y, ?_⟩
    linear_combination 4*(q.y : ℤ)*ha - 4*(p.y : ℤ)*hb + (p.y : ℤ)*q.y*hc
  have l := sep mp p.form f eb hd
  have u := sep mp f p.form eb.symm (by
    rw [show (q.x : ℤ)*p.y-p.x*(q.y : ℤ) = -((p.x : ℤ)*q.y-q.x*(p.y : ℤ)) by ring,
      mul_neg]
    exact dvd_neg.mpr hd)
  rw [le_antisymm l u] at f
  have ex := Nat.add_right_cancel (p.form.trans f.symm)
  rw [← p.val, ← q.val, eg, ex]

private lemma count {a d n : ℕ} (ha : 0 < a) (_hd : 0 < d) (hn : 0 < n)
    (S : Finset ℕ) (hS : ∀ i ∈ S, ∃ u v : ℕ, i = a*u^2 ∧ i+d*v^2=n) :
    S.card ≤ (a*n).divisors.card * ((a*n).divisors.card * 17) := by
  obtain ⟨D,b,e,hs⟩ := Nat.sq_mul_squarefree (a*d)
  have hD : 0 < D := Nat.pos_of_ne_zero hs.ne_zero
  have hp : 0 < a*n := by positivity
  have rep (i : ℕ) (hi : i ∈ S) : Nonempty (Rep (a*n) D (a*i)) := by
    obtain ⟨u,v,rfl,he⟩ := hS i hi
    obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime (a*u) (b*v)
    obtain ⟨r,hr,ht⟩ := root (D := D) hc rfl
    refine ⟨⟨(a*u).gcd (b*v),_,x,y,r,?_,rfl,?_,hr,ht⟩⟩
    · exact (show ((a*u).gcd (b*v))^2*(x^2+D*y^2) =
          (x*((a*u).gcd (b*v)))^2 + D*(y*((a*u).gcd (b*v)))^2 by ring).trans (by
        rw [← hx, ← hy, ← he]
        linear_combination v^2 * e)
    · rw [← mul_pow, ← hx]; ring
  let P := fun i hi => Classical.choice (rep i hi)
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (t := (a*n).divisors ×ˢ ((a*n).divisors ×ˢ range 17))
    (fun i => (P i.val i.property).code) _ _ |>.trans
  · simp
  · intro i _
    let p := P i.val i.property
    have hm : p.m ∣ a*n := ⟨p.g^2, by rw [mul_comm p.m, p.norm]⟩
    have mp := Nat.pos_of_dvd_of_pos hm hp
    have le : p.y^2 ≤ p.m := by
      have := p.form
      nlinarith [Nat.mul_le_mul_right (p.y^2) hD]
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.g*p.m, by change a*n = p.g*(p.g*p.m); rw [← mul_assoc, ← sq, p.norm]⟩,
      hp.ne'⟩, mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Int.natCast_dvd_natCast.mp
        (Int.gcd_dvd_left _ _)).trans hm, hp.ne'⟩, mem_range.mpr
          ((Nat.div_lt_iff_lt_mul mp).mpr (by change 16*p.y^2 < 17*p.m; omega))⟩⟩
  · intro i _ j _ eq
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left ha (inject hp hs _ _ eq))

-- Only the finitely many primes below 2^k require a constant in the divisor estimate.
private lemma tau (k : ℕ) : ∃ C : ℕ, ∀ n : ℕ, 0 < n → n.divisors.card^k ≤ C*n := by
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k (show (1 : ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let B := (L+1)^k + 2
  refine ⟨B^(2^k), fun n hn => ?_⟩
  have aux (p e : ℕ) (hp : 2 ≤ p) :
      (e+1)^k ≤ (if p < 2^k then B else 1)*p^e := by
    split
    · by_cases h : L ≤ e+1
      · have hh := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(e+1))).mp (hL _ h)
        rw [one_mul] at hh
        have h' : (e+1)^k < 2^(e+1) := by exact_mod_cast hh
        rw [pow_succ, mul_comm] at h'
        exact h'.le.trans (Nat.mul_le_mul (by unfold B; omega) (Nat.pow_le_pow_left hp e))
      · exact (Nat.pow_le_pow_left (by omega : e+1 ≤ L+1) k).trans
          (le_trans (by unfold B; omega : (L+1)^k ≤ B) (Nat.le_mul_of_pos_right _ (by positivity)))
    · rw [one_mul]
      refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := e)) k).trans ?_
      rw [← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => aux p (n.factorization p)
    (Nat.prime_of_mem_primeFactors hp).two_le)).trans ?_
  rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    ← Finset.prod_filter, Finset.prod_const]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by unfold B; omega)
  exact (Finset.card_le_card (t := range (2^k)) (fun p hp =>
    mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le

end Form943

theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1_H2_R3.H3 := by
  intro k hk
  obtain ⟨C,hC⟩ := Form943.tau (2*(k*3))
  refine ⟨17^(k*3)*C + 1, fun n hn => ?_⟩
  have np : 0 < n := by omega
  let P := fun t : ℕ => t^k ≤ n
  refine ⟨Nat.findGreatest P (n+1), Nat.findGreatest_spec (Nat.zero_le _)
    (show P 0 by simp [P, zero_pow (show k ≠ 0 by omega)]), ?_⟩
  intro a d ha hd
  let S := (range (n+1)).filter fun i => ∃ u v : ℕ, i = a*u^2 ∧ i+d*v^2=n
  change S.card ≤ _
  apply Nat.le_findGreatest ((card_filter_le _ _).trans (card_range _).le)
  change S.card^k ≤ n
  have hS : ∀ i ∈ S, ∃ u v : ℕ, i = a*u^2 ∧ i+d*v^2=n :=
    fun _ hi => (mem_filter.mp hi).2
  by_cases an : a ≤ n
  · have hc := Form943.count ha hd np S hS
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.zero_le n)
    rw [← pow_mul]
    refine (Nat.pow_le_pow_left hc _).trans ?_
    rw [← mul_assoc, ← sq, mul_comm _ 17, mul_pow, ← pow_mul]
    refine (Nat.mul_le_mul_left _ (hC (a*n) (by positivity))).trans ?_
    rw [← mul_assoc, pow_succ n 2, mul_comm (n^2), sq]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n an)
  · have sub : S ⊆ {0} := by
      intro i hi
      obtain ⟨u,v,rfl,h⟩ := hS i hi
      by_cases hu : u = 0
      · simp [hu]
      have := Nat.le_mul_of_pos_right a (pow_pos (Nat.pos_of_ne_zero hu) 2)
      omega
    exact (Nat.pow_le_pow_left (card_le_card sub) k).trans (by simp only [card_singleton, one_pow]; omega)
