import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1

/-!
At resolution N = 2^(2m), use only endpoints in (N,N^(3/2)].
H1 is a finite counting problem without any Sidon assumption. Partition each
stride annulus into intervals of length N and apply Cauchy-Schwarz. The
diagonal costs at most the total number of points, negligible by the upper
bound. Each of order m annuli contributes order N/m pairs.

H2 is the remaining sparsity problem. It concerns only differences of size
comparable to N, with both witnesses in the specified window. In particular
arbitrarily late representations of small differences cannot affect this test.
The bridge uses uniqueness to discard the short differences at linear cost.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1_H2_R1

open Set

private def window (m : ℕ) := Ioc (2 ^ (2*m) : ℕ) (2 ^ (3*m))

private def pairs (B : Set ℕ) (m : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ B ∧ p.2 ∈ B ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ 2 ^ (2*m)}

private def band (A : Set ℕ) (m K : ℕ) : Set ℕ :=
  {k | 2 ^ (2*m) < K*k ∧ k ≤ 2 ^ (2*m) ∧
    ∃ a ∈ A ∩ window m, ∃ b ∈ A ∩ window m, b < a ∧ a - b = k}

private lemma count (A : Set ℕ) (hs : IsSidon A) (m K : ℕ) (hK : 0 < K) :
    (pairs (A ∩ window m) m).ncard ≤
      2 ^ (2*m) / K + (band A m K).ncard := by
  let f : ℕ × ℕ → ℕ := fun p => p.1 - p.2
  have hi : InjOn f (pairs (A ∩ window m) m) := by
    rintro ⟨a,b⟩ ⟨ha,hb,hab,_⟩ ⟨c,e⟩ ⟨hc,he,hce,_⟩ h
    change a - b = c - e at h
    change b < a at hab
    change e < c at hce
    rcases hs a ha.1 c hc.1 e he.1 b hb.1 (by omega) with h' | h'
    · exact Prod.ext h'.1 h'.2.symm
    · omega
  have hf : (band A m K).Finite :=
    (finite_Iic _).subset fun _ hk => hk.2.1
  have hsub : f '' pairs (A ∩ window m) m ⊆
      Ioc 0 (2 ^ (2*m) / K) ∪ band A m K := by
    rintro _ ⟨p, ⟨ha,hb,hlt,hle⟩, rfl⟩
    by_cases h : 2 ^ (2*m) < K * (p.1 - p.2)
    · exact Or.inr ⟨h,hle,p.1,ha,p.2,hb,hlt,rfl⟩
    · apply Or.inl
      exact ⟨Nat.sub_pos_of_lt hlt, Nat.le_div_iff_mul_le (by omega) |>.2
        (by change (p.1 - p.2) * K ≤ _; rw [mul_comm]; exact le_of_not_gt h)⟩
  rw [← ncard_image_of_injOn hi]
  refine (ncard_le_ncard hsub ((finite_Ioc _ _).union hf)).trans ?_
  simpa using ncard_union_le (Ioc 0 (2 ^ (2*m) / K)) (band A m K)

/-- Finite close-pair lower bound in a window of m dyadic scales. -/
def H1 : Prop :=
  ∀ d C s : ℕ, 0 < d → 0 < s → ∃ L M : ℕ, 0 < L ∧
    ∀ m : ℕ, M ≤ m → ∀ B : Set ℕ, B ⊆ Ioc (2 ^ (2*m)) (2 ^ (3*m)) →
      B.ncard ^ 2 * (3*m) ≤ C * 2 ^ (3*m) →
      (∀ j : ℕ, 2*m ≤ j → j+s ≤ 3*m →
        2 ^ (j+s) < 4*d*(B ∩ Ioc (2^j) (2^(j+s))).ncard ^ 2 * (j+s)) →
      2 ^ (2*m) < L * {p : ℕ × ℕ | p.1 ∈ B ∧ p.2 ∈ B ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ 2 ^ (2*m)}.ncard

/-- Localized difference sparsity along a subsequence of square dyadic scales. -/
def H2 : Prop :=
  ∀ d C s J : ℕ, 0 < d → 0 < s → ∀ A : Set ℕ, A.Infinite →
    (∀ a ∈ A, 1 ≤ a) → IsSidon A →
    (∀ j : ℕ, J ≤ j → (A ∩ Icc 1 (2^j)).ncard ^ 2 * j ≤ C * 2^j) →
    (∀ j : ℕ, J ≤ j →
      2 ^ (j+s) < 4*d*(A ∩ Ioc (2^j) (2^(j+s))).ncard ^ 2 * (j+s)) →
    ∀ K M : ℕ, 0 < K → ∃ m : ℕ, M ≤ m ∧ K * {k : ℕ | 2 ^ (2*m) < K*k ∧ k ≤ 2 ^ (2*m) ∧
      ∃ a ∈ A ∩ Ioc (2 ^ (2*m)) (2 ^ (3*m)),
      ∃ b ∈ A ∩ Ioc (2 ^ (2*m)) (2 ^ (3*m)), b < a ∧ a - b = k}.ncard ≤ 2 ^ (2*m)

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1.H2 := by
  intro h₁ h₂ d C J hd s A hinf hp hs hu ha _ _
  have hspos : 0 < s := Nat.succ_pos _
  obtain ⟨L,M,hL,hpair⟩ := h₁ d C s hd hspos
  let R := max J (max s 1)
  obtain ⟨m,hm,hsmall⟩ := h₂ d C s R hd hspos A hinf hp hs
    (fun j hj => hu j ((le_max_left _ _).trans hj)) ha (2*L) (max R M) (by omega)
  have hr : R ≤ m := (le_max_left _ _).trans hm
  have hj : J ≤ m := (le_max_left _ _).trans hr
  have hsub : A ∩ window m ⊆ A ∩ Icc 1 (2^(3*m)) :=
    fun x hx => ⟨hx.1,hp x hx.1,hx.2.2⟩
  have hcard := ncard_le_ncard hsub ((finite_Icc _ _).subset inter_subset_right)
  have hbig := hpair m ((le_max_right _ _).trans hm) (A ∩ window m) inter_subset_right
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2)).trans (hu _ (by omega))) (by
      intro j hlow hhigh
      have heq : A ∩ window m ∩ Ioc (2^j) (2^(j+s)) = A ∩ Ioc (2^j) (2^(j+s)) := by
        ext x
        exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,
          lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlow) h.2.1,
          h.2.2.trans (Nat.pow_le_pow_right (by decide) hhigh)⟩,h.2⟩⟩
      rw [heq]
      exact ha j (hr.trans (by omega)))
  change 2 ^ (2*m) < L * (pairs (A ∩ window m) m).ncard at hbig
  change 2*L * (band A m (2*L)).ncard ≤ 2 ^ (2*m) at hsmall
  have hc := Nat.mul_le_mul_left (2*L) (count A hs m (2*L) (by omega))
  rw [mul_add] at hc
  have hdiv := Nat.mul_div_le (2 ^ (2*m)) (2*L)
  rw [mul_assoc] at hc
  omega

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R1_H2_R1
