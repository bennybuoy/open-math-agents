import OMAReductions.R_Erdos820_erdos_820_R1

namespace OMA.R_Erdos820_erdos_820_R1_H2_R2

/-- Unique factorization for products supported on 2 and 3. -/
def H1 : Prop :=
  ∀ m : ℕ, Function.Injective (fun x : Fin m × Fin m => (2 : ℕ) ^ x.1.val * 3 ^ x.2.val)

/-- In some interval above each threshold, fewer small primes have equal
prime orders for 2 and 3 in the interval than there are primes in the interval. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ,
    ((Finset.Icc 5 (6 ^ Nat.sqrt X)).filter (fun p =>
      p.Prime ∧ (orderOf (2 : ZMod p)).Prime ∧
      orderOf (2 : ZMod p) ∈ Finset.Icc N X ∧
      orderOf (2 : ZMod p) = orderOf (3 : ZMod p))).card <
    ((Finset.Icc N X).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Erdos820_erdos_820_R1.H2 := by
  classical
  intro hinj hcount N
  obtain ⟨X, hX⟩ := hcount N
  obtain ⟨q, hq, hmiss⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (Finset.card_image_le (f := fun p : ℕ => orderOf (2 : ZMod p))) hX)
  obtain ⟨hI, hprime⟩ := Finset.mem_filter.mp hq
  haveI : Fact q.Prime := ⟨hprime⟩
  refine ⟨q, (Finset.mem_Icc.mp hI).1, hprime.pos, ?_⟩
  intro p hp hp5
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have castPow (a : ℕ) (ha : a ^ q % p = 1) : (a : ZMod p) ^ q = 1 := by
    simpa using (ZMod.natCast_mod (a ^ q) p).symm.trans (congrArg (Nat.cast : ℕ → ZMod p) ha)
  have ne (a : ℕ) (ha : 1 < a) (hb : a < p) : (a : ZMod p) ≠ 1 := by
    rw [ne_eq, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : 1 < p)]
    omega
  have h2 : (2 : ZMod p) ^ q = 1 := by simpa using castPow 2 h.1
  have h3 : (3 : ZMod p) ^ q = 1 := by simpa using castPow 3 h.2
  have o2 : orderOf (2 : ZMod p) = q :=
    orderOf_eq_prime h2 (by simpa using ne 2 (by decide) (by omega))
  have o3 : orderOf (3 : ZMod p) = q :=
    orderOf_eq_prime h3 (by simpa using ne 3 (by decide) (by omega))
  apply hmiss
  refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp5, ?_⟩, hp, by rwa [o2], by rwa [o2], o2.trans o3.symm⟩, o2⟩
  by_contra! hbig
  let m := Nat.sqrt X + 1
  let f := fun x : Fin m × Fin m => (2 : ℕ) ^ x.1.val * 3 ^ x.2.val
  have small (x : Fin m × Fin m) : f x < p := by
    refine lt_of_le_of_lt ?_ hbig
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ x.1.isLt))
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ x.2.isLt))
  let g := fun x : Fin m × Fin m => (f x : ZMod p)
  have ig : Function.Injective g := by
    intro x y he
    apply hinj m
    exact (Nat.mod_eq_of_lt (small x)).symm.trans
      (((ZMod.natCast_eq_natCast_iff' _ _ p).mp he).trans (Nat.mod_eq_of_lt (small y)))
  have sub : Finset.univ.image g ⊆ Polynomial.nthRootsFinset q (1 : ZMod p) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    apply (Polynomial.mem_nthRootsFinset hprime.pos _).mpr
    simp only [g, f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    rw [pow_right_comm, h2, pow_right_comm (3 : ZMod p), h3, one_pow, one_pow, one_mul]
  have hc := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ ig, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at hc
  rw [Polynomial.nthRootsFinset_def] at hc
  have bound : m * m ≤ q := hc.trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q (1 : ZMod p)))
  exact (Nat.lt_succ_sqrt X).not_ge (bound.trans (Finset.mem_Icc.mp hI).2)

end OMA.R_Erdos820_erdos_820_R1_H2_R2
