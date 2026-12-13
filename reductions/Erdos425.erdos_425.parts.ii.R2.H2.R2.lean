import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2

/-!
Split off the integers supported on primes at most √n. Each remaining integer
gives an edge from a large prime to its cofactor. Alternating edges of a short
cycle have identical endpoint multisets on both sides, hence equal products.
Only edges in excess of the number of occupied left vertices cost anything.
-/

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R2

open Filter Finset

/-- Padding two smaller subsets by the same unused elements. -/
def H1 : Prop :=
  ∀ (r : ℕ) (A : Finset ℕ), 2 * r ≤ A.card → Erdos425.RProductsDistinct r A →
    ∀ k : ℕ, k ≤ r → Erdos425.RProductsDistinct k A

/-- The smooth part, with no prime-counting term. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ᶠ n in atTop, ∀ B : Finset ℕ,
    B ⊆ Icc 1 n → (∀ a ∈ B, ∀ p : ℕ, p.Prime → p ∣ a → p * p ≤ n) →
    (∀ k : ℕ, k ≤ r → Erdos425.RProductsDistinct k B) →
    B.card ^ (2 * r) ≤ C * n ^ (r + 1)

/-- Bipartite extremal problem with edges indexed by E. The two universal
product tests express equality of endpoint multisets (one can test a single
vertex by assigning it weight two and all others weight one). -/
def H3 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ, ∀ᶠ n in atTop, ∀ (E : Finset ℕ) (u v : ℕ → ℕ),
    (∀ i ∈ E, n < u i * u i ∧ 1 ≤ v i ∧ u i * v i ≤ n) →
    (∀ S T : Finset ℕ, S ⊆ E → T ⊆ E → S.card = T.card → S.card ≤ r →
      (∀ f : ℕ → ℕ, S.prod (f ∘ u) = T.prod (f ∘ u)) →
      (∀ f : ℕ → ℕ, S.prod (f ∘ v) = T.prod (f ∘ v)) → S = T) →
    (E.card - (E.image u).card) ^ (2 * r) ≤ C * n ^ (r + 1)

theorem padding : H1 := by
  intro r A ha h k hk S T hs ht hS hT he
  have hc := card_union_le S T
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq
    (s := A \ (S ∪ T)) (n := r - k) (by have := le_card_sdiff (S ∪ T) A; omega)
  have hd : Disjoint (S ∪ T) U := disjoint_left.mpr fun x hx hxu =>
    (mem_sdiff.mp (hu hxu)).2 hx
  have ds := disjoint_of_subset_left subset_union_left hd
  have dt := disjoint_of_subset_left subset_union_right hd
  have ua : U ⊆ A := hu.trans sdiff_subset
  have eq := h (union_subset hs ua) (union_subset ht ua)
    (by rw [card_union_of_disjoint ds]; omega)
    (by rw [card_union_of_disjoint dt]; omega)
    (by rw [prod_union ds, prod_union dt, he])
  ext x
  have hx := Finset.ext_iff.mp eq x
  simp only [mem_union] at hx
  by_cases m : x ∈ U
  · exact iff_of_false (fun a => disjoint_left.mp ds a m) (fun a => disjoint_left.mp dt a m)
  · simpa [m] using hx

theorem main : H1 → H2 → H3 → OMA.R_Erdos425_erdos_425_parts_ii_R2.H2 := by
  classical
  intro pad smooth graph r hr
  obtain ⟨C, hc⟩ := smooth r hr
  obtain ⟨D, hd⟩ := graph r hr
  refine ⟨2 ^ (2 * r) * (C + D), ?_⟩
  filter_upwards [hc, hd, Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (2*r))]
    with n hn gn pn
  intro A ha h
  by_cases small : A.card ≤ Nat.primeCounting n
  · rw [Nat.sub_eq_zero_of_le small, zero_pow (by omega : 2*r ≠ 0)]
    exact Nat.zero_le _
  have sub (B : Finset ℕ) (hb : B ⊆ A) (k : ℕ) (hk : k ≤ r) :
      Erdos425.RProductsDistinct k B := by
    intro S T hs ht
    exact pad r A (by omega) h k hk (hs.trans hb) (ht.trans hb)
  let P := fun a : ℕ => ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ n < p*p
  let E := A.filter P
  let B := A \ E
  have ea : E ⊆ A := filter_subset _ _
  have ba : B ⊆ A := sdiff_subset
  have bs := hn B (ba.trans ha) (by
    intro a ma p hp dvd
    exact le_of_not_gt fun lt => (mem_sdiff.mp ma).2
      (mem_filter.mpr ⟨ba ma, p, hp, dvd, lt⟩)) (sub B ba)
  have fac : ∀ i ∈ E, ∃ p q : ℕ, p.Prime ∧ n < p*p ∧ p*q = i := by
    intro i mi
    obtain ⟨p, hp, ⟨q, eq⟩, lt⟩ := (mem_filter.mp mi).2
    exact ⟨p, q, hp, lt, eq.symm⟩
  choose! u v huv using fac
  have bound (i : ℕ) (mi : i ∈ E) := mem_Icc.mp (ha (ea mi))
  have pc : (E.image u).card ≤ Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p mp
    obtain ⟨i, mi, rfl⟩ := mem_image.mp mp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (bound i mi).1
      ⟨v i, (huv i mi).2.2.symm⟩).trans (bound i mi).2, (huv i mi).1⟩
  have prodEq (S : Finset ℕ) (hs : S ⊆ E) :
      S.prod id = S.prod u * S.prod v := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i mi => (huv i (hs mi)).2.2.symm
  have es := gn E u v (by
    intro i mi
    obtain ⟨_, lt, eq⟩ := huv i mi
    have hi := bound i mi
    refine ⟨lt, ?_, eq.le.trans hi.2⟩
    by_contra! bad
    rw [show v i = 0 by omega, mul_zero] at eq
    omega) (by
    intro S T hs ht st sr l m
    apply sub E ea S.card sr hs ht rfl st.symm
    rw [prodEq S hs, prodEq T ht]
    exact congrArg₂ Nat.mul (l id) (m id))
  let x := E.card - (E.image u).card
  have total : B.card + E.card = A.card := card_sdiff_add_card_eq_card ea
  calc
    _ ≤ (2 * max B.card x) ^ (2*r) := Nat.pow_le_pow_left (by unfold x; omega) _
    _ = 2 ^ (2*r) * (max B.card x) ^ (2*r) := mul_pow _ _ _
    _ ≤ 2 ^ (2*r) * ((C+D) * n ^ (r+1)) := by
      apply Nat.mul_le_mul_left
      rw [add_mul]
      rcases le_total B.card x with hle | hle
      · rw [max_eq_right hle]
        exact es.trans (Nat.le_add_left _ _)
      · rw [max_eq_left hle]
        exact bs.trans (Nat.le_add_right _ _)
    _ = _ := (mul_assoc _ _ _).symm

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R2
