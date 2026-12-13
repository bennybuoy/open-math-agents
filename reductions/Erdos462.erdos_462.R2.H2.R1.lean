import OMAReductions.R_Erdos462_erdos_462_R2

namespace OMA.R_Erdos462_erdos_462_R2_H2_R1

/-- Least prime factor of a product of two ordered primes.
This follows by applying Euclid's lemma to the least prime divisor. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → (p * q).minFac = p

/-- In a prime-free window, count lattice points with prime coordinates
in the hyperbolic strip, restricting the larger coordinate to K times
the integer square root. The count is on the square-root scale. -/
def H2 : Prop :=
  ∃ C K : ℕ, 0 < C ∧ 0 < K ∧ ∀ᶠ x : ℕ in Filter.atTop,
    let I := Finset.Icc x (x + C * Nat.sqrt x * Nat.log 2 x ^ 2)
    (∀ n ∈ I, ¬ Nat.Prime n) →
      Nat.sqrt x ≤ K * (((Finset.range (K * Nat.sqrt x + 1)) ×ˢ
        (Finset.range (K * Nat.sqrt x + 1))).filter fun a : ℕ × ℕ =>
          a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 ∈ I).card

theorem main : H1 → H2 → OMA.R_Erdos462_erdos_462_R2.H2 := by
  rintro fac ⟨C, K, hC, hK, h⟩
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨C, 1 / ((K : ℝ) * K), hC, by positivity, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  let s := Nat.sqrt x
  have hs : 0 < s := Nat.sqrt_pos.mpr hx1
  let I := Finset.Icc x (x + C * s * Nat.log 2 x ^ 2)
  let f := fun n : ℕ => (n.minFac : ℝ) / n
  have mono : ∀ S : Finset ℕ, S ⊆ I → ∑ n ∈ S, f n ≤ ∑ n ∈ I, f n :=
    fun _ sub => Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun n _ _ => by unfold f; positivity)
  by_cases free : ∀ n ∈ I, ¬ Nat.Prime n
  · let R := Finset.range (K * s + 1)
    let A := (R ×ˢ R).filter fun a : ℕ × ℕ =>
      a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 ∈ I
    let g := fun a : ℕ × ℕ => a.1 * a.2
    have count : s ≤ K * A.card := hx free
    have info (a : ℕ × ℕ) (ha : a ∈ A) :
        (g a).minFac = a.1 ∧ 0 < a.1 ∧ 0 < a.2 ∧ a.2 ≤ K * s ∧ g a ∈ I := by
      obtain ⟨hr, hp, hq, hle, hi⟩ := Finset.mem_filter.mp ha
      exact ⟨fac _ _ hp hq hle, hp.pos, hq.pos,
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hr).2), hi⟩
    have inj : Set.InjOn g (↑A) := by
      intro a ha b hb e
      have eq : a.1 = b.1 := (info a ha).1.symm.trans
        ((congrArg Nat.minFac e).trans (info b hb).1)
      change a.1 * a.2 = b.1 * b.2 at e
      rw [← eq] at e
      exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left (info a ha).2.1 e)
    calc
      _ ≤ (A.card : ℝ) / (K * (s : ℝ)) := by
        have hc : (s : ℝ) ≤ K * (A.card : ℝ) := by exact_mod_cast count
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
      _ = ∑ _a ∈ A, 1 / (K * (s : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ a ∈ A, f (g a) := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨he, hp, hq, hle, _⟩ := info a ha
        unfold f
        rw [he]
        change _ ≤ (a.1 : ℝ) / ↑(a.1 * a.2)
        rw [Nat.cast_mul]
        conv_rhs => rw [div_mul_eq_div_div, div_self (by positivity)]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)
      _ = ∑ n ∈ A.image g, f n := (Finset.sum_image inj).symm
      _ ≤ ∑ n ∈ I, f n := mono _ (by
        intro n hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        exact (info a ha).2.2.2.2)
  · push Not at free
    obtain ⟨p, hp, prime⟩ := free
    apply le_trans _ (mono {p} (Finset.singleton_subset_iff.mpr hp))
    have pos := prime.pos
    rw [Finset.sum_singleton]
    unfold f
    rw [prime.minFac_eq, div_self (by positivity)]
    exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hk hk) (by positivity)

end OMA.R_Erdos462_erdos_462_R2_H2_R1
