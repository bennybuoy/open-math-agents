import OMAReductions.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1

/-! Counting primes by differences of exponent triples. -/

open Finset

private abbrev T := ℕ × ℕ × ℕ
private def val3 (x : T) := 2^x.1 * 3^x.2.1 * 5^x.2.2

private theorem inj3 : Function.Injective val3 := by
  intro x y h
  have f := congrArg Nat.factorization h
  simp (disch := positivity) only [val3, Nat.factorization_mul,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    (by decide : Nat.Prime 5).factorization_pow] at f
  have a := DFunLike.congr_fun f 2
  have b := DFunLike.congr_fun f 3
  have c := DFunLike.congr_fun f 5
  norm_num [Finsupp.single_apply] at a b c
  exact Prod.ext a (Prod.ext b c)

private theorem count3 {n k : ℕ} (h : n ≤ 2^k) : n.primeFactors.card ≤ k := by
  by_cases hn : n = 0
  · simp [hn]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _i ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ i ∈ n.primeFactors, i :=
      prod_le_prod' fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd
    _ ≤ _ := h

private def box3 (a b : ℕ) := range a ×ˢ range a ×ˢ range b

private theorem shift3 (x y w : T) (h : y.1 ≤ w.1 ∧ y.2.1 ≤ w.2.1 ∧ y.2.2 ≤ w.2.2) :
    val3 (x+w-y) * val3 y = val3 x * val3 w := by
  rcases h with ⟨h1,h2,h3⟩
  simp only [val3, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  rw [show ∀ a b c d e f : ℕ, a*b*c*(d*e*f) = a*d*(b*e)*(c*f) from
    fun a b c d e f => by ring, ← pow_add, ← pow_add, ← pow_add,
    Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
    Nat.sub_add_cancel (by omega), pow_add, pow_add, pow_add]
  ring

private theorem root3 {p m : ℕ} (a : (2 : ZMod p)^m = 1)
    (b : (3 : ZMod p)^m = 1) (c : (5 : ZMod p)^m = 1) (x : T) :
    (val3 x : ZMod p)^m = 1 := by
  simp only [val3, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  rw [← pow_mul, mul_comm x.1, pow_mul, a, ← pow_mul, mul_comm x.2.1,
    pow_mul, b, ← pow_mul, mul_comm x.2.2, pow_mul, c]
  simp

private theorem bound3 {a b : ℕ} (hab : a ≤ b) {z : T}
    (hz : z ∈ box3 (2*a) (2*b)) : val3 z ≤ 2^(18*b) := by
  simp only [box3, mem_product, mem_range] at hz
  calc
    _ ≤ (2^3)^(2*b) * (2^3)^(2*b) * (2^3)^(2*b) := by
      unfold val3
      gcongr <;> omega
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; ring

theorem OMA.solution : OMA.R_Erdos985_erdos_985_variants_two_three_five_primitive_root_R3_H2_R1.H3 := by
  refine ⟨1296, ?_⟩
  intro N hN
  let a := N^24
  let b := 3*N^25
  let w : T := (a,a,b)
  let D := fun z : T => (val3 z - val3 w).primeFactors
  refine ⟨(box3 (2*a) (2*b)).biUnion D, ?_, ?_⟩
  · have hab : a ≤ b := by
      have : N^24 ≤ N^25 := by gcongr <;> omega
      unfold a b
      omega
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ box3 (2*a) (2*b), 18*b :=
        sum_le_sum fun z hz => count3 ((Nat.sub_le _ _).trans (bound3 hab hz))
      _ = 1296 * N^98 := by simp [box3, a, b]; ring
      _ ≤ N^99 := by rw [show N^99 = N * N^98 by ring]; gcongr
  intro p hp m hm hM h2 h3 h5
  let : Fact p.Prime := ⟨hp⟩
  have hc : (Polynomial.nthRootsFinset m (1 : ZMod p)).card < (box3 a b).card := by
    letI : DecidableEq (ZMod p) := Classical.decEq _
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m (1 : ZMod p))) ?_
    rw [show (box3 a b).card = 3*N^73 by simp [box3,a,b]; ring]
    have : 0 < N^73 := by positivity
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun t => (val3 t : ZMod p))
    (fun t _ => (Polynomial.mem_nthRootsFinset hm _).mpr (root3 h2 h3 h5 t))
  suffices ∀ u ∈ box3 a b, ∀ v ∈ box3 a b, val3 v < val3 u →
      (val3 u : ZMod p) = val3 v → p ∈ (box3 (2*a) (2*b)).biUnion D by
    rcases lt_or_gt_of_ne (inj3.ne hne) with h | h
    · exact this y hy x hx h he.symm
    · exact this x hx y hy h he
  intro u hu v hv h huv
  simp only [box3, mem_product, mem_range] at hu hv
  let z := u+w-v
  have eq : val3 z * val3 v = val3 u * val3 w :=
    shift3 u v w (by simp only [w]; omega)
  have lt : val3 w < val3 z := by
    have hw : 0 < val3 w := by unfold val3; positivity
    exact lt_of_mul_lt_mul_right (by rw [eq, mul_comm (val3 w)]; exact Nat.mul_lt_mul_of_pos_right h hw :
      val3 w * val3 v < val3 z * val3 v) (Nat.zero_le _)
  refine mem_biUnion.mpr ⟨z, ?_, Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩⟩
  · simp only [box3, mem_product, mem_range, z, w, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_add, Prod.snd_add]
    omega
  · have nz : (val3 v : ZMod p) ≠ 0 := by
      intro hv0
      have e := root3 h2 h3 h5 v
      rw [hv0, zero_pow hm.ne'] at e
      exact zero_ne_one e
    have e := congrArg (Nat.cast : ℕ → ZMod p) eq
    rw [Nat.cast_mul, Nat.cast_mul, huv, mul_comm (val3 v : ZMod p)] at e
    apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
    rw [Nat.cast_sub lt.le, mul_right_cancel₀ nz e, sub_self]
