import OMAReductions.R_Erdos675_erdos_675_parts_i_R1

namespace OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R2

/-- Forward returns of all prefixes can be restricted to any progression through zero. -/
def H1 : Prop :=
  ∀ A : ℕ → Prop,
    (∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → A a → A (a + t)) →
    ∀ n m : ℕ, 0 < m → ∃ t : ℕ, 0 < t ∧ m ∣ t ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ n → A a → A (a + t)

/-- Only the positive instances need simultaneous witnesses. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) → (∀ q : ℕ, q.Prime → q % 4 = 3 → Even ((a + t).factorization q))

/-- Grow the prefix far enough to transport every earlier block of steps.
Two equal partial sums modulo m then give a suitable nonempty block. -/
theorem amplification : H1 := by
  intro A h n m hm
  choose d hd step using h
  let s : ℕ → ℕ := Nat.rec 0 (fun _ x => x + d (n + x))
  have hs (k : ℕ) : s (k+1) = s k + d (n + s k) := rfl
  have inc : StrictMono s := strictMono_nat_of_lt_succ fun k => by
    rw [hs]
    exact Nat.lt_add_of_pos_right (hd _)
  have block (i j : ℕ) (hij : i ≤ j) (a : ℕ) (ha : 1 ≤ a) (han : a ≤ n)
      (haA : A a) : A (a + (s j - s i)) := by
    induction j, hij using Nat.le_induction with
    | base => simpa using haA
    | succ k hk ih =>
      have le := inc.monotone hk
      have next := step (n + s k) (a + (s k - s i)) (by omega) (by omega) ih
      rw [hs, show a + (s k + d (n + s k) - s i) =
        a + (s k - s i) + d (n + s k) by omega]
      exact next
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨s k % m, Nat.mod_lt _ hm⟩ : Fin m))
  have eq : s i ≡ s j [MOD m] := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨_, Nat.sub_pos_of_lt (inc hij), (Nat.modEq_iff_dvd' (inc hij).le).mp eq,
      block i j hij.le⟩
  · exact ⟨_, Nat.sub_pos_of_lt (inc hji), (Nat.modEq_iff_dvd' (inc hji).le).mp eq.symm,
      block j i hji.le⟩

/-- The cofactor in a + a²k = a(1 + ak) is coprime to a. -/
theorem reflect (a t : ℕ) (ha : 1 ≤ a) (ht : a ^ 2 ∣ t) (h : (∀ q : ℕ, q.Prime → q % 4 = 3 → Even ((a + t).factorization q))) :
    (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q)) := by
  obtain ⟨k,rfl⟩ := ht
  rw [show a + a ^ 2 * k = a * (1 + a * k) by ring] at h
  intro q hq hmod
  by_cases hd : q ∣ a
  · have hn : ¬ q ∣ 1 + a * k := fun e =>
      hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd k)).mpr e)
    have he := h q hq hmod
    simpa [Nat.factorization_mul (show a ≠ 0 by omega)
      (show 1 + a * k ≠ 0 by omega), Nat.factorization_eq_zero_of_not_dvd hn] using he
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Even.zero

theorem main : H1 → H2 → OMA.R_Erdos675_erdos_675_parts_i_R1.H2 := by
  intro amp forward n
  obtain ⟨t,ht,hm,h⟩ := amp (fun a => (∀ q : ℕ, q.Prime → q % 4 = 3 → Even (a.factorization q))) forward n (n.factorial ^ 2)
    (pow_pos (Nat.factorial_pos n) 2)
  refine ⟨t, ht, ?_⟩
  intro a ha han
  exact ⟨h a ha han, reflect a t ha ((pow_dvd_pow_of_dvd (Nat.dvd_factorial ha han) 2).trans hm)⟩

end OMA.R_Erdos675_erdos_675_parts_i_R1_H2_R2
