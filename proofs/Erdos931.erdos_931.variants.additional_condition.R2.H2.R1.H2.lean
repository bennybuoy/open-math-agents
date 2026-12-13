import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1

/-! Smooth pairs via Pell equations. The cubic remainder in the power formula
controls the prime powers in the second coordinate, including powers of two. -/
open Pell Pell.Solution₁

namespace SmoothPell

variable {d : ℤ}

private theorem divides (a : Solution₁ d) (n : ℕ) : a.y ∣ (a^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private theorem expansion (a : Solution₁ d) (n : ℕ) :
    (∃ c : ℤ, (a^n).x = a.x^n + a.y^2*c) ∧
    (∃ c : ℤ, (a^(n+1)).y = a.y * ((↑n+1)*a.x^n + a.y^2*c)) := by
  induction n with
  | zero => simp; exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨⟨c,h⟩,⟨b,g⟩⟩ := ih
    obtain ⟨e,he⟩ := divides a n
    have t : (a^(n+1)).x = a.x^(n+1) + a.y^2*(c*a.x+d*e) := by
      rw [pow_succ, x_mul,h,he]; ring
    refine ⟨⟨_,t⟩, c*a.x+d*e+b*a.x, ?_⟩
    rw [pow_succ _ (n+1), y_mul,t,g,Nat.cast_succ]; ring

private theorem liftPower (a : Solution₁ d) (p : ℕ) (hp : p.Prime) (ha : (p : ℤ) ∣ a.y)
    (n k : ℕ) (hn : 0 < n) (h : (p : ℤ)^k ∣ (a^n).y) :
    (p : ℤ)^k ∣ a.y * n := by
  have P : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have step {k : ℕ} (b : Solution₁ d) (hb : (p : ℤ) ∣ b.y) (m : ℕ)
      (hm : 0 < m) (hm' : ¬ p ∣ m ∨ m = p)
      (hd : (p : ℤ)^k ∣ (b^m).y) : (p : ℤ)^k ∣ b.y * m := by
    have hx : ¬ (p : ℤ) ∣ b.x := by
      intro hx
      apply P.not_dvd_one
      rw [← b.prop]
      exact dvd_sub (hx.trans (dvd_pow_self _ (by decide)))
        (dvd_mul_of_dvd_right (hb.trans (dvd_pow_self _ (by decide))) _)
    obtain _|j := m
    · omega
    obtain ⟨c,hc⟩ := (expansion b j).2
    rw [hc, ← Nat.cast_succ] at hd
    rcases hm' with h0|h0
    · apply dvd_mul_of_dvd_left
      apply P.pow_dvd_of_dvd_mul_right k _ hd
      intro bad
      have u := dvd_sub bad (dvd_mul_of_dvd_left (hb.trans (dvd_pow_self _ (show 2 ≠ 0 by decide))) c)
      rw [add_sub_cancel_right] at u
      exact (P.dvd_or_dvd u).elim (fun t => h0 (by exact_mod_cast t)) (fun t => hx (P.dvd_of_dvd_pow t))
    · obtain ⟨z,hz⟩ := hb
      rw [show j.succ = p from h0] at hd
      rw [h0]
      rw [show b.y * ((p : ℤ) * b.x^j + b.y^2*c) =
          b.y * p * (b.x^j + p*z^2*c) by rw [hz]; ring] at hd
      apply P.pow_dvd_of_dvd_mul_right k _ hd
      intro bad
      have u := dvd_sub bad (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) (z^2)) c)
      rw [add_sub_cancel_right] at u
      exact hx (P.dvd_of_dvd_pow u)
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases t : p ∣ n
    · obtain ⟨m,rfl⟩ := t
      rw [mul_comm, pow_mul] at h
      have q := step (a^m) (ha.trans (divides a m)) p hp.pos (.inr rfl) h
      cases k with
      | zero => simp
      | succ k =>
        rw [pow_succ] at q ⊢
        rw [Nat.cast_mul, mul_comm (p : ℤ), ← mul_assoc]
        exact mul_dvd_mul_right (ih m (by nlinarith [hp.two_le]) k (by nlinarith)
          ((mul_dvd_mul_iff_right (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp q)) _
    · exact step a ha n hn (.inl t) h

private theorem growth (a : Solution₁ d) (h : IsFundamental a) (n : ℕ) :
    (n : ℤ)^2 ≤ 2*(a^n).y := by
  have hx := h.1
  have hy := h.2.1
  induction n with
  | zero => simp
  | succ n ih =>
    have u := x_pow_pos h.x_pos n
    have v : 0 ≤ (a^n).y := by nlinarith
    rw [pow_succ a,y_mul,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ a.x by omega) v,
      mul_le_mul_of_nonneg_left (show 1 ≤ a.y by omega) u.le, sq_nonneg ((n : ℤ)-1)]

private theorem uniform {α : Type} (s : Finset α) (P : α → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ M, ∀ x, P i x → x ≤ M) :
    ∃ M, ∀ i ∈ s, ∀ x, P i x → x ≤ M := by
  classical
  choose! f hf using h
  exact ⟨s.sup f, fun i hi x hx => (hf i hi x hx).trans (Finset.le_sup hi)⟩

private theorem fixed (d : ℤ) (S : Finset ℕ) :
    ∃ M : ℕ, ∀ x : ℕ, (∃ b : Solution₁ d, b.x = x ∧ 1 < b.x ∧ 0 < b.y ∧
      b.y.natAbs.primeFactors = S) → x ≤ M := by
  by_cases ex : ∃ b : Solution₁ d, 1 < b.x ∧ 0 < b.y ∧ b.y.natAbs.primeFactors = S
  · obtain ⟨b,bx,by',bs⟩ := ex
    obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare
      (d_pos_of_one_lt_x bx) (d_nonsquare_of_one_lt_x bx)
    obtain ⟨m,hm⟩ := ha.eq_pow_of_nonneg (by omega : 0 < b.x) by'.le
    refine ⟨(Finset.range (2*b.y.natAbs+1)).sup (fun i => (a^i).x.natAbs), ?_⟩
    rintro x ⟨c,cx,ct,cy,cs⟩
    obtain ⟨n,hn⟩ := ha.eq_pow_of_nonneg (by omega : 0 < c.x) cy.le
    have np : 0 < n := by
      by_contra! z
      rw [show n = 0 by omega,pow_zero] at hn
      simp [hn] at cy
    have dvd : c.y.natAbs ∣ b.y.natAbs * n := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro p k hp hk
      by_cases kz : k = 0
      · simp [kz]
      have pb : p ∣ b.y.natAbs := by
        apply Nat.dvd_of_mem_primeFactors
        rw [bs,← cs]
        exact Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p kz).trans hk,by omega⟩
      have e : (p : ℤ)^k ∣ c.y := by
        rw [← Nat.cast_pow, Int.natCast_dvd]; exact hk
      have g : c.y ∣ (b^n).y := by
        rw [hm, ← pow_mul, mul_comm,pow_mul,← hn]
        exact divides c m
      have l := liftPower b p hp (by rwa [Int.natCast_dvd]) n k np (e.trans g)
      rw [← Nat.cast_pow, Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at l
      exact l
    have ub := Nat.le_of_dvd (by positivity : 0 < b.y.natAbs * n) dvd
    have low := growth a ha n
    rw [← hn] at low
    have low' : n^2 ≤ 2*c.y.natAbs := by
      have : (n : ℤ)^2 ≤ 2*(c.y.natAbs : ℤ) := by omega
      exact_mod_cast this
    have lim : n ≤ 2*b.y.natAbs := by
      apply le_of_mul_le_mul_right _ np
      nlinarith
    exact le_trans (show x ≤ (a^n).x.natAbs by rw [← hn]; omega)
      (Finset.le_sup (f := fun i => (a^i).x.natAbs) (Finset.mem_range.mpr (by omega)))
  · exact ⟨0, fun _ ⟨b,_,u,v,w⟩ => (ex ⟨b,u,v,w⟩).elim⟩

private theorem splitSquare (N : ℕ) (h : 0 < N) :
    ∃ d y : ℕ, Squarefree d ∧ N = d*y^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases sf : Squarefree N
    · exact ⟨N,1,sf,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨p,hp,m,hm⟩ := sf
    have mp : 0 < m := by by_contra! z; simp [hm,show m = 0 by omega] at h
    have lt : m < N := by
      rw [hm]
      exact lt_mul_of_one_lt_left mp (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
    obtain ⟨d,y,u,v⟩ := ih m lt mp
    exact ⟨d,p*y,u,by rw [hm,v]; ring⟩

end SmoothPell

open SmoothPell

theorem OMA.solution : OMA.R_Erdos931_erdos_931_variants_additional_condition_R2_H2_R1.H2 := by
  intro B
  let T := (Finset.range (B+3)).powerset
  let D := fun U : Finset ℕ => ∏ p ∈ U, p
  let P := fun i : Finset ℕ × Finset ℕ => fun x : ℕ =>
    ∃ b : Solution₁ (D i.1 : ℤ), b.x = x ∧ 1 < b.x ∧ 0 < b.y ∧ b.y.natAbs.primeFactors = i.2
  obtain ⟨M,hM⟩ := uniform (T ×ˢ T) P (fun i _ => fixed (D i.1) i.2)
  refine ⟨M, ?_⟩
  intro r s hr hrs hs smooth
  have spos : 0 < s := by omega
  have finish (x N : ℕ) (hx : r < x) (hn : 0 < N) (eq : x^2 = 1+N)
      (sm : ∀ p : ℕ, p.Prime → p ∣ N → p ≤ B+2) : r ≤ M := by
    obtain ⟨d,y,sf,e⟩ := splitSquare N hn
    have yp : 0 < y := by by_contra! z; simp [e,show y = 0 by omega] at hn
    have mem (z : ℕ) (hz : z ∣ N) : z.primeFactors ∈ T := by
      apply Finset.mem_powerset.mpr
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sm p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.dvd_of_mem_primeFactors hp).trans hz)))
    have md := mem d (by rw [e]; exact dvd_mul_right _ _)
    have my := mem y (by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    apply hx.le.trans (hM (d.primeFactors,y.primeFactors) (Finset.mem_product.mpr ⟨md,my⟩) x _)
    change ∃ b : Solution₁ (D d.primeFactors : ℤ), b.x = x ∧ 1 < b.x ∧ 0 < b.y ∧
      b.y.natAbs.primeFactors = y.primeFactors
    rw [show D d.primeFactors = d from Nat.prod_primeFactors_of_squarefree sf]
    have he : (x : ℤ)^2 - d*(y : ℤ)^2 = 1 := by
      rw [sub_eq_iff_eq_add]
      rw [e] at eq
      exact_mod_cast eq
    exact ⟨Solution₁.mk x y he,rfl,by simp; omega,by simpa,by simp⟩
  rcases show s = r+1 ∨ s = r+2 by omega with h|h
  · refine finish (2*r+1) (4*(r*s)) (by omega) (by positivity) (by rw [h]; ring) ?_
    intro p hp hd
    rcases hp.dvd_mul.mp hd with t|t
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow (show p ∣ 2^2 from t))
      omega
    · exact (smooth p hp t).trans (by omega)
  · exact finish (r+1) (r*s) (by omega) (by positivity) (by rw [h]; ring)
      (fun p hp hd => (smooth p hp hd).trans (by omega))
