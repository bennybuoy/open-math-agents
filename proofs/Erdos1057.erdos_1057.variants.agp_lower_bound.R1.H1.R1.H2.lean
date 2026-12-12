import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1

/-! A Davenport bound by greedy elimination of Dirichlet characters.
Each factor can kill at least one of at most E fibers. Orthogonality forces
a surviving character for every choice of factors if no subset works. -/

open Finset

private lemma survives {α : Type} (E : ℕ) (hE : 0 < E)
    (f : α → ℕ → ℂ) (S : Finset ℕ) (T : Finset α)
    (roots : ∀ x ∈ T, ∀ i ∈ S, f x i ^ E = 1)
    (live : ∀ c : ℕ → ℂ, ∃ x ∈ T, ∀ i ∈ S, 1 + c i * f x i ≠ 0) :
    E ^ S.card ≤ T.card * (E-1) ^ S.card := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    obtain ⟨x,hx,_⟩ := live 0
    simpa using (card_pos.mpr (show T.Nonempty from ⟨x,hx⟩))
  | @insert i S hi ih =>
    obtain ⟨x,hx,_⟩ := live 0
    have hp := card_pos.mpr (show T.Nonempty from ⟨x,hx⟩)
    let R := Polynomial.nthRootsFinset E (1 : ℂ)
    have hr : R.card ≤ E :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots E 1)
    have hm : ∀ y ∈ T, f y i ∈ R := fun y hy =>
      (Polynomial.mem_nthRootsFinset hE _).mpr (roots y hy i (mem_insert_self ..))
    obtain ⟨z,hz,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm
      (show R.card * ((T.card-1)/E) < T.card from
        lt_of_le_of_lt ((Nat.mul_le_mul_right _ hr).trans (Nat.mul_div_le _ _)) (by omega))
    let U := T.filter fun y => ¬ f y i = z
    have bound : U.card * E ≤ T.card * (E-1) := by
      have hb := (Nat.div_lt_iff_lt_mul hE).mp hbig
      have hc := card_filter_add_card_filter_not (s := T) (fun y => f y i = z)
      change _ + U.card = T.card at hc
      rw [Nat.mul_sub, mul_one]
      have heq := congrArg (fun n : ℕ => n * E) hc
      simp only [add_mul] at heq
      omega
    have nextBound := ih U (fun y hy j hj =>
      roots y (mem_filter.mp hy).1 j (mem_insert_of_mem hj)) (by
        intro c
        obtain ⟨y,hy,h⟩ := live (Function.update c i (-z⁻¹))
        refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,fun j hj => ?_⟩
        · intro he
          have hn := Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero hz
          apply h i (mem_insert_self ..)
          simp [he, hn]
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using
            h j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, pow_succ, pow_succ]
    calc
      _ ≤ U.card * (E-1)^S.card * E := Nat.mul_le_mul_right _ nextBound
      _ = U.card * E * (E-1)^S.card := by ring
      _ ≤ T.card * (E-1) * (E-1)^S.card := Nat.mul_le_mul_right _ bound
      _ = _ := by ring

private lemma halfBlock (E : ℕ) (he : 0 < E) : 2 * (E-1)^E ≤ E^E := by
  have aux (n : ℕ) : (E+n)*(E-1)^n ≤ E*E^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have h : (E+n.succ)*(E-1) ≤ (E+n)*E := by
        rw [Nat.mul_sub, mul_one]
        exact Nat.sub_le_iff_le_add.mpr (by nlinarith)
      calc
        _ = (E+n.succ)*(E-1)*(E-1)^n := by simp only [Nat.succ_eq_add_one]; ring
        _ ≤ (E+n)*E*(E-1)^n := Nat.mul_le_mul_right _ h
        _ = (E+n)*(E-1)^n*E := by ring
        _ ≤ E*E^n*E := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ he
  rw [← mul_assoc, mul_two]
  exact aux E

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1.H2 := by
  classical
  intro L E hL hE hex S hu hs
  let _ : NeZero L := ⟨hL.ne'⟩
  let k := 1 + L.log2
  obtain ⟨A,ha,hcard⟩ := exists_subset_card_eq hs.le
  by_contra bad
  have live : ∀ c : ℕ → ℂ, ∃ χ ∈ (univ : Finset (DirichletCharacter ℂ L)),
      ∀ i ∈ A, 1 + c i * χ (i : ZMod L) ≠ 0 := by
    intro c
    by_contra! h
    have hz : (∑ χ : DirichletCharacter ℂ L, ∏ i ∈ A, (1 + c i * χ (i : ZMod L))) = 0 := by
      apply sum_eq_zero
      intro χ hχ
      obtain ⟨i,hi,he⟩ := h χ hχ
      exact prod_eq_zero hi he
    simp_rw [prod_one_add, prod_mul_distrib] at hz
    rw [sum_comm] at hz
    simp_rw [← mul_sum, ← map_prod, DirichletCharacter.sum_characters_eq] at hz
    rw [sum_eq_single_of_mem ∅ (empty_mem_powerset A)] at hz
    · have hp := Nat.totient_pos.mpr hL
      simp [hp.ne'] at hz
    · intro I hi hn
      have hne : (∏ i ∈ I, (i : ZMod L)) ≠ 1 := by
        intro he
        apply bad
        refine ⟨I,(mem_powerset.mp hi).trans ha,nonempty_iff_ne_empty.mpr hn,?_⟩
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_prod, Nat.cast_one]
        exact he
      simp [hne]
  have hb := survives E hE (fun (χ : DirichletCharacter ℂ L) (i : ℕ) => χ (i : ZMod L))
    A univ (by
      intro χ _ i hi
      have he := hex i (hu i (ha hi))
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at he
      rw [← map_pow, he, map_one]) live
  rw [card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, hcard] at hb
  have hl : L.totient < 2^k := by
    unfold k
    rw [Nat.log2_eq_log_two, add_comm]
    exact (Nat.totient_le L).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  change E^(E*k) ≤ L.totient * (E-1)^(E*k) at hb
  rw [pow_mul, pow_mul] at hb
  have hpow := Nat.pow_le_pow_left (halfBlock E hE) k
  rw [mul_pow] at hpow
  have pos : 0 < ((E-1)^E)^k := Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hb
    exact (not_lt_of_ge hb) (by positivity))
  exact (Nat.mul_lt_mul_of_pos_right hl pos).not_ge (hpow.trans hb)
