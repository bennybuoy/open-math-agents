import OMAReductions.R_Erdos101_erdos_101_R15_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R15_H2_R2_H2_R1.H1 := by
  intro δ hd
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / δ)
  have kp : 0 < k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 4 / δ) hk)
  refine ⟨δ / 2 / (2 ^ k), by positivity, k, ?_⟩
  intro S x E F hn hx hf hu dense
  have np := kp.trans_le hn
  let r := fun a => (S.filter fun b => x b < x a).card
  have strict : ∀ a ∈ S, ∀ b, x a < x b → r a < r b := by
    intro a ha b h
    apply Finset.card_lt_card
    refine ⟨fun z hz => ?_, fun sub => ?_⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        ((Finset.mem_filter.mp hz).2.trans h)⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨ha,h⟩))).2
  have rinj : Set.InjOn r S := by
    intro a ha b hb eq
    apply hx ha hb
    exact le_antisymm (le_of_not_gt fun h => (strict b hb a h).ne eq.symm)
      (le_of_not_gt fun h => (strict a ha b h).ne eq)
  let m := S.card / k + 1
  have mp : 0 < m := Nat.succ_pos _
  let q := fun a => r a / m
  have small : ∀ a, q a < k := by
    intro a
    apply (Nat.div_lt_iff_lt_mul mp).mpr
    apply lt_of_le_of_lt (Finset.card_filter_le _ _)
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  let bad := fun e => ∃ a ∈ F e, ∃ b ∈ F e, a ≠ b ∧ q a = q b
  let U := E.filter bad
  let G := E.filter fun e => ¬ bad e
  have loss : U.card ≤ S.card * m := by
    have w : ∀ e ∈ U, ∃ a ∈ F e, ∃ b ∈ F e, a ≠ b ∧ q a = q b :=
      fun _ h => (Finset.mem_filter.mp h).2
    choose! a ha b hb h using w
    have sub : U ⊆ E := Finset.filter_subset _ _
    rw [← Finset.card_range m, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun e => (a e, r (b e) % m))
    · intro e he
      exact Finset.mem_product.mpr ⟨(hf e (sub he)).1 (ha e he),
        Finset.mem_range.mpr (Nat.mod_lt _ mp)⟩
    intro e he f hff eq
    obtain ⟨ea,em⟩ := Prod.mk.inj eq
    have ed : r (b e) / m = r (b f) / m :=
      (h e he).2.symm.trans ((congrArg q ea).trans (h f hff).2)
    have eb : b e = b f := by
      apply rinj ((hf e (sub he)).1 (hb e he)) ((hf f (sub hff)).1 (hb f hff))
      exact (Nat.mod_add_div (r (b e)) m).symm.trans (by rw [em, ed, Nat.mod_add_div])
    exact hu e (sub he) f (sub hff) _ (ha e he) _ (hb e he) (h e he).1
      (ea.symm ▸ ha f hff) (eb.symm ▸ hb f hff)
  have mk : m * k ≤ 2 * S.card := by
    unfold m
    rw [Nat.add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hn
  have mr : (m:ℝ) ≤ δ / 2 * S.card := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast kp : (0:ℝ) < k)
    have hmk : (m:ℝ) * k ≤ 2 * S.card := by exact_mod_cast mk
    apply hmk.trans
    nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hk).le
      (Nat.cast_nonneg (α := ℝ) S.card)]
  have many : δ / 2 * (S.card:ℝ)^2 ≤ G.card := by
    have tot : (U.card:ℝ) + G.card = E.card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := E) bad)
    have hl : (U.card:ℝ) ≤ S.card * (m:ℝ) := by exact_mod_cast loss
    linarith [mul_le_mul_of_nonneg_left mr (Nat.cast_nonneg (α := ℝ) S.card)]
  let pat := fun e => (F e).image q
  let P := (Finset.range k).powerset
  have maps : ∀ e ∈ G, pat e ∈ P := by
    intro e _
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (small a)
  obtain ⟨I,_,best⟩ := Finset.exists_max_image P
    (fun J => (G.filter fun e => pat e = J).card)
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let T := G.filter fun e => pat e = I
  have count : G.card ≤ T.card * 2 ^ k := by
    have h := Finset.card_le_mul_card_image_of_maps_to maps T.card best
    simpa [P] using h
  have large : δ / 2 / 2 ^ k * (S.card:ℝ)^2 ≤ T.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact many.trans (by exact_mod_cast count)
  have sub : T ⊆ E := fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have four : I.card = 4 := by
    have tp : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) large
    obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp tp)
    rw [← (Finset.mem_filter.mp he).2]
    apply Eq.trans (Finset.card_image_of_injOn _) (hf e (sub he)).2
    intro a ha b hb eq
    by_contra ne
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 ⟨a,ha,b,hb,ne,eq⟩
  let W := fun i => S.filter fun a => q a = i
  let j := I.orderEmbOfFin four
  have sep : ∀ i l, i < l → ∀ a ∈ W (j i), ∀ b ∈ W (j l), x a < x b := by
    intro i l il a ha b hb
    obtain ⟨as',ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨bs,eb⟩ := Finset.mem_filter.mp hb
    have lt : q a < q b := by rw [ea,eb]; exact j.strictMono il
    by_contra! h
    rcases h.eq_or_lt with eq | h
    · exact lt.ne (congrArg q (hx as' bs eq.symm))
    · exact lt.not_ge (Nat.div_le_div_right (strict b bs a h).le)
  refine ⟨W (j 0), W (j 1), W (j 2), W (j 3), T,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, sep 0 1 (by decide), sep 1 2 (by decide),
    sep 2 3 (by decide), sub, large, ?_⟩
  intro e he
  have hit : ∀ i, ∃ a ∈ W (j i), a ∈ F e := by
    intro i
    have mem : j i ∈ pat e := by
      rw [(Finset.mem_filter.mp he).2]
      exact I.orderEmbOfFin_mem four i
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mem
    exact ⟨a, Finset.mem_filter.mpr ⟨(hf e (sub he)).1 ha,eq⟩,ha⟩
  obtain ⟨a,ha,ma⟩ := hit 0
  obtain ⟨b,hb,mb⟩ := hit 1
  obtain ⟨c,hc,mc⟩ := hit 2
  obtain ⟨d,hd',md⟩ := hit 3
  exact ⟨a,ha,b,hb,c,hc,d,hd',ma,mb,mc,md⟩
