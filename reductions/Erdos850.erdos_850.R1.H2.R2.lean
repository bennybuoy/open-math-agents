import OMAReductions.R_Erdos850_erdos_850_R1

namespace OMA.R_Erdos850_erdos_850_R1_H2_R2

/-- Clearing a denominator in a reduced fraction with smooth numerator and
smooth translated numerator. A common power absorbs both scaled terms. -/
def H1 : Prop :=
  ∀ A u p : ℕ, 0 < A → 0 < u → 0 < p →
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ u * (u + p) → ℓ ∣ A) →
    ∃ k : ℕ, (A * u) * (A * (u + p)) ∣ (A * p) ^ k

/-- Seek three reduced fractions u/p, v/q, w/r in arithmetic progression
with spacing 1/(A*p). Each numerator pair has a separate local prime test.
The intended blocks A,B,C are the gcds of successive terms with the shift,
so cancellation makes the three denominator coprimality tests lossless. -/
def H2 : Prop :=
  ∃ A B C u v w p q r : ℕ,
    2 ≤ A * u ∧ 0 < A * p ∧ A * p = B * q ∧ A * p = C * r ∧
    A * u + 1 = B * v ∧ B * v + 1 = C * w ∧
    Nat.Coprime u p ∧ Nat.Coprime v q ∧ Nat.Coprime w r ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ u * (u + p) → ℓ ∣ A) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ v * (v + q) → ℓ ∣ B) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ w * (w + r) → ℓ ∣ C)

theorem main : H1 → H2 → OMA.R_Erdos850_erdos_850_R1.H2 := by
  rintro h ⟨A,B,C,u,v,w,p,q,r,hx,hd,e,f,g,j,_,_,_,ha,hb,hc⟩
  have db : 0 < B * q := e ▸ hd
  have dc : 0 < C * r := f ▸ hd
  have xu : 0 < A * u := by omega
  have xv : 0 < B * v := by omega
  have xw : 0 < C * w := by omega
  have parts : ∀ {s t : ℕ}, 0 < s * t → 0 < s ∧ 0 < t := by
    intro s t hst
    cases s <;> cases t <;> simp at hst ⊢
  obtain ⟨a, hp⟩ := parts hd
  obtain ⟨b, hq⟩ := parts db
  obtain ⟨c, hr⟩ := parts dc
  obtain ⟨i, hi⟩ := h A u p a (parts xu).2 hp ha
  obtain ⟨k, hk⟩ := h B v q b (parts xv).2 hq hb
  obtain ⟨m, hm⟩ := h C w r c (parts xw).2 hr hc
  rw [Nat.mul_add] at hi
  rw [Nat.mul_add, ← e, ← g] at hk
  rw [Nat.mul_add, ← f, ← j, ← g] at hm
  refine ⟨A * u, A * p, i + k + m, hx, hd, ?_⟩
  rw [pow_add, pow_add]
  have prod := mul_dvd_mul (mul_dvd_mul hi hk) hm
  have rearrange (x d : ℕ) :
      x * (x+1) * (x+2) * (x+d) * (x+d+1) * (x+d+2) =
      x * (x+d) * ((x+1) * (x+1+d)) * ((x+1+1) * (x+1+1+d)) := by ring
  rw [rearrange]
  exact prod

end OMA.R_Erdos850_erdos_850_R1_H2_R2
