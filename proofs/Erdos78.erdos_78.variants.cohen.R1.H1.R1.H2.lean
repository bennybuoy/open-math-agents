import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1

/-! A binary counter on two auxiliary stacks computes the first field’s bit length. -/
open ComplexityTheory Turing Turing.TM2 Turing.TM2.Stmt Computability BitstringEncoding
open Function StateTransition

namespace SizeAdapter

variable (M : FinTM2)

abbrev G : Bool ⊕ M.K → Type := Sum.elim (fun _ => Bool) M.Γ
abbrev L := Fin 5 ⊕ M.Λ
abbrev V := Option Bool × M.σ
abbrev Cmd := Stmt (G M) (L M) (V M)
abbrev Cfg' := TM2.Cfg (G M) (L M) (V M)

def liftCmd : TM2.Stmt M.Γ M.Λ M.σ → Cmd M
  | .push k f q => .push (.inr k) (fun v => f v.2) (liftCmd q)
  | .pop k f q => .pop (.inr k) (fun v x => (none, f v.2 x)) (liftCmd q)
  | .peek k f q => .peek (.inr k) (fun v x => (none, f v.2 x)) (liftCmd q)
  | .load f q => .load (fun v => (none, f v.2)) (liftCmd q)
  | .branch f p q => .branch (fun v => f v.2) (liftCmd p) (liftCmd q)
  | .goto f => .goto (fun v => .inr (f v.2))
  | .halt => .halt

def tapes (s : ∀ k, List (M.Γ k)) (a b : List Bool) : ∀ k, List (G M k)
  | .inl false => a
  | .inl true => b
  | .inr k => s k

@[simp] lemma upd (s : ∀ k, List (M.Γ k)) (a b : List Bool) (k : M.K) (x : List (M.Γ k)) :
    update (tapes M s a b) (.inr k) x = tapes M (update s k x) a b := by
  funext i
  rcases i with (_|j)
  · rename_i u; cases u <;> simp [update, tapes]
  · by_cases h : j = k
    · subst j; simp [update, tapes]
    · simp [update, tapes, h]

def embed (c : M.Cfg) : Cfg' M :=
  ⟨c.l.map Sum.inr, (none,c.var), tapes M c.stk [] []⟩

@[simp] lemma readOld (s : ∀ k, List (M.Γ k)) (a b : List Bool) (k : M.K) : tapes M s a b (.inr k) = s k := rfl
lemma sim (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : ∀ k, List (M.Γ k)) :
    stepAux (liftCmd M q) (none,v) (tapes M s [] []) = embed M (stepAux q v s) := by
  induction q generalizing v s with
  | branch f p q hp hq => cases h : f v <;> simp [liftCmd,h,hp,hq]
  | goto | halt => rfl
  | _ => simp [liftCmd, stepAux, *]

def jump (i : L M) : Cmd M :=
  .load (fun _ => (none,M.initialState)) (.goto (fun _ => i))

variable (e : M.Γ M.k₀ ≃ Bool)

def code : L M → Cmd M
  | .inr l => liftCmd M (M.m l)
  | .inl 0 => .pop (.inr M.k₀) (fun v x => (x.map e,v.2))
      (.branch (fun v => v.1.getD false)
        (.pop (.inr M.k₀) (fun v _ => v) (jump M (.inl 1)))
        (.push (.inr M.k₀) (fun _ => e.symm false) (jump M (.inl 3))))
  | .inl 1 => .pop (.inl false) (fun v x => (x,v.2))
      (.branch (fun v => v.1.getD false)
        (.push (.inl true) (fun _ => false) (jump M (.inl 1)))
        (.push (.inl false) (fun _ => true) (jump M (.inl 2))))
  | .inl 2 => .pop (.inl true) (fun v x => (x,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inl false) (fun _ => false) (jump M (.inl 2)))
        (jump M (.inl 0)))
  | .inl 3 => .pop (.inl false) (fun v x => (x,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inl true) (fun v => v.1.getD false) (jump M (.inl 3)))
        (jump M (.inl 4)))
  | .inl 4 => .pop (.inl true) (fun v x => (x,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr M.k₀) (fun v => e.symm (v.1.getD false))
          (.push (.inr M.k₀) (fun _ => e.symm true) (jump M (.inl 4))))
        (jump M (.inr M.main)))

def machine : FinTM2 where
  K := Bool ⊕ M.K
  k₀ := .inr M.k₀
  k₁ := .inr M.k₁
  Γ := G M
  Λ := L M
  main := .inl 0
  σ := V M
  initialState := (none,M.initialState)
  kFin := by letI := M.kFin; infer_instance
  ΛFin := by letI := M.ΛFin; infer_instance
  σFin := by letI := M.σFin; infer_instance
  Γk₀Fin := M.Γk₀Fin
  m := code M e




def Run (x y : Cfg' M) (n : ℕ) : Prop :=
  ∃ t ≤ n, (flip bind (TM2.step (code M e)))^[t] (some x) = some y

variable {M e}

lemma joinRun {x y z : Cfg' M} {n m k : ℕ}
    (a : Run M e x y n) (b : Run M e y z m) (h : n + m ≤ k) : Run M e x z k := by
  obtain ⟨i,hi,ui⟩ := a
  obtain ⟨j,hj,uj⟩ := b
  exact ⟨j+i, by omega, by rw [Function.iterate_add_apply, ui, uj]⟩

variable (M e)

def cfg (i : Fin 5) (x a b : List Bool) : Cfg' M :=
  ⟨some (.inl i), (none,M.initialState),
   tapes M (update (fun k => ([] : List (M.Γ k))) M.k₀ (x.map e.symm)) a b⟩

@[simp] lemma leftUpd (s : ∀ k, List (M.Γ k)) (a b x : List Bool) :
    update (tapes M s a b) (.inl false) x = tapes M s x b := by
  funext i
  rcases i with (_|j)
  · rename_i u; cases u <;> rfl
  · rfl

@[simp] lemma rightUpd (s : ∀ k, List (M.Γ k)) (a b x : List Bool) :
    update (tapes M s a b) (.inl true) x = tapes M s a x := by
  funext i
  rcases i with (_|j)
  · rename_i u; cases u <;> rfl
  · rfl

@[simp] lemma getA (s : ∀ k, List (M.Γ k)) (a b : List Bool) :
    tapes M s a b (.inl false) = a := rfl
@[simp] lemma getB (s : ∀ k, List (M.Γ k)) (a b : List Bool) :
    tapes M s a b (.inl true) = b := rfl
@[simp] lemma getS (s : ∀ k, List (M.Γ k)) (a b : List Bool) (k : M.K) :
    tapes M s a b (.inr k) = s k := rfl

lemma readBit (u : Bool) (x a : List Bool) :
    Run M e (cfg M e 0 (true :: u :: x) a []) (cfg M e 1 x a []) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma stopRead (x a : List Bool) :
    Run M e (cfg M e 0 (false :: x) a []) (cfg M e 3 (false :: x) a []) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma carry (x a b : List Bool) :
    Run M e (cfg M e 1 x (true :: a) b) (cfg M e 1 x a (false :: b)) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma setBit (x a b : List Bool) :
    Run M e (cfg M e 1 x (false :: a) b) (cfg M e 2 x (true :: a) b) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma grow (x b : List Bool) :
    Run M e (cfg M e 1 x [] b) (cfg M e 2 x [true] b) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma back (x a b : List Bool) :
    Run M e (cfg M e 2 x a (false :: b)) (cfg M e 2 x (false :: a) b) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma ready (x a : List Bool) :
    Run M e (cfg M e 2 x a []) (cfg M e 0 x a []) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma moveBit (u : Bool) (x a b : List Bool) :
    Run M e (cfg M e 3 x (u :: a) b) (cfg M e 3 x a (u :: b)) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma turn (x b : List Bool) :
    Run M e (cfg M e 3 x [] b) (cfg M e 4 x [] b) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]

lemma writeBit (u : Bool) (x b : List Bool) :
    Run M e (cfg M e 4 x [] (u :: b)) (cfg M e 4 (true :: u :: x) [] b) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux]



lemma incPos (x : List Bool) (p : PosNum) (b : List Bool) :
    Run M e (cfg M e 1 x (encodePosNum p) b)
      (cfg M e 2 x (encodePosNum p.succ) b) (2 * (encodePosNum p).length + 1) := by
  induction p generalizing b with
  | one =>
    refine joinRun (carry M e x [] b) (joinRun (grow M e x (false :: b))
      (back M e x [true] b) (k := 2) le_rfl) le_rfl
  | bit0 p ih =>
    exact joinRun (setBit M e x (encodePosNum p) b)
      (show Run M e _ _ 0 from ⟨0,le_rfl,rfl⟩) (by omega)
  | bit1 p ih =>
    refine joinRun (carry M e x (encodePosNum p) b)
      (joinRun (ih (false :: b)) (back M e x (encodePosNum p.succ) b)
        (k := 2 * (encodePosNum p).length + 2) le_rfl) ?_
    simp [encodePosNum]; omega

lemma encLen (n : ℕ) : (encodeNat n).length = Nat.size n := by
  have hp (p : PosNum) : (encodePosNum p).length = p.natSize := by
    induction p <;> simp [encodePosNum, PosNum.natSize, *]
  unfold encodeNat
  rw [← Num.to_of_nat n, Num.of_to_nat, ← Num.natSize_to_nat]
  cases (n : Num) with
  | zero => rfl
  | pos p => exact hp p


lemma inc (x : List Bool) (n : ℕ) :
    Run M e (cfg M e 1 x (encodeNat n) [])
      (cfg M e 2 x (encodeNat (n+1)) []) (2 * (encodeNat n).length + 1) := by
  have h : ((n+1 : ℕ) : Num) = (n : Num).succ := by
    apply Num.to_nat_inj.mp
    rw [Num.succ_to_nat, Num.to_of_nat, Num.to_of_nat]
  unfold encodeNat
  rw [h]
  cases (n : Num) with
  | zero => exact grow M e x []
  | pos p => exact incPos M e x p []

lemma small (n : ℕ) : (encodeNat n).length ≤ n := by
  rw [encLen]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

lemma scan (l x : List Bool) (n : ℕ) :
    Run M e (cfg M e 0 (delimit l ++ x) (encodeNat n) [])
      (cfg M e 3 (false :: x) (encodeNat (n+l.length)) [])
      (l.length * (2 * (n+l.length) + 3) + 1) := by
  induction l generalizing n with
  | nil => simpa [delimit] using stopRead M e x (encodeNat n)
  | cons u l ih =>
    simp only [delimit, List.cons_append, List.length_cons]
    rw [show n + (l.length + 1) = n + 1 + l.length by omega]
    have h := joinRun (inc M e (delimit l ++ x) n)
      (ready M e (delimit l ++ x) (encodeNat (n+1)))
      (k := 2 * (encodeNat n).length + 2) le_rfl
    refine joinRun (joinRun (readBit M e u _ _) h (k := 2*n+3) (by have := small n; omega))
      (ih (n+1)) ?_
    rw [Nat.add_mul, one_mul]
    omega

lemma revBits (l x b : List Bool) :
    Run M e (cfg M e 3 x l b) (cfg M e 4 x [] (l.reverse ++ b)) (l.length + 1) := by
  induction l generalizing b with
  | nil => exact turn M e x b
  | cons u l ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact joinRun (moveBit M e u x l b) (ih (u::b)) (by omega)

lemma emit (l x b : List Bool) :
    Run M e (cfg M e 4 (delimit b ++ x) [] l.reverse)
      (cfg M e 4 (delimit (l ++ b) ++ x) [] []) l.length := by
  induction l using List.reverseRecOn generalizing b with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | append_singleton l u ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.append_assoc, List.length_append, List.length_singleton]
    exact joinRun (writeBit M e u (delimit b ++ x) l.reverse) (ih (u::b)) (by omega)


lemma simStep (c : M.Cfg) :
    TM2.step (code M e) (embed M c) = (M.step c).map (embed M) := by
  rcases c with ⟨_|l,v,s⟩
  · rfl
  · exact congrArg some (sim M (M.m l) v s)

lemma simMany (t : ℕ) (c : Option M.Cfg) :
    (flip bind (TM2.step (code M e)))^[t] (c.map (embed M)) =
    ((flip bind M.step)^[t] c).map (embed M) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    cases (flip bind M.step)^[t] c with
    | none => rfl
    | some d => exact simStep M e d

lemma start (x : List Bool) :
    initList (machine M e) (x.map e.symm) = cfg M e 0 x [] [] := by
  unfold initList cfg
  congr 1
  funext i
  rcases i with (u|j)
  · cases u <;> rfl
  · by_cases h : j = M.k₀
    · subst j; simp [machine, update, tapes]; rfl
    · simp [machine, update, tapes,h]

lemma finish (x : List (M.Γ M.k₁)) :
    embed M (haltList M x) = haltList (machine M e) x := by
  unfold embed haltList
  congr 1
  funext i
  rcases i with (u|j)
  · cases u <;> rfl
  · by_cases h : j = M.k₁
    · subst j; simp [machine, tapes]; rfl
    · simp [machine, tapes,h]

lemma enter (x : List Bool) :
    Run M e (cfg M e 4 x [] []) (embed M (initList M (x.map e.symm))) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, flip, Option.bind_eq_bind, Option.bind_some]
  simp [cfg, code, jump, stepAux, embed, initList]
  congr 1
  funext j
  by_cases h : j = M.k₀
  · subst j; simp [update]
  · simp [update,h]

lemma dlen (l : List Bool) : (delimit l).length = 2*l.length+1 := by
  induction l <;> simp [delimit, *]; omega

lemma monoEval (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)


lemma preprocess (n : ℕ) (x : List Bool) :
    Run M e (initList (machine M e) ((delimit (encodeNat n) ++ x).map e.symm))
      (embed M (initList M ((delimit (encodeNat n.size) ++ x).map e.symm)))
      (2 * (delimit (encodeNat n) ++ x).length ^ 2 +
        5 * (delimit (encodeNat n) ++ x).length + 3) := by
  rw [start]
  have a := scan M e (encodeNat n) x 0
  rw [Nat.zero_add, encLen] at a
  have b := revBits M e (encodeNat n.size) (false :: x) []
  rw [List.append_nil] at b
  have c := emit M e (encodeNat n.size) x []
  rw [List.append_nil, delimit, List.singleton_append] at c
  refine joinRun a (joinRun b (joinRun c (enter M e _)
    (k := (encodeNat n.size).length + 1) le_rfl)
    (k := (encodeNat n.size).length + 1 + ((encodeNat n.size).length + 1)) le_rfl) ?_
  rw [List.length_append, dlen, encLen n]
  have := small n.size
  nlinarith

open Polynomial

lemma adapt (x : List Bool) (n : ℕ) (y : List (M.Γ M.k₁)) (p : Polynomial ℕ)
    (h : TM2OutputsInTime M ((delimit (encodeNat n.size) ++ x).map e.symm) (some y)
      (p.eval (delimit (encodeNat n.size) ++ x).length)) :
    Nonempty (TM2OutputsInTime (machine M e) ((delimit (encodeNat n) ++ x).map e.symm)
      (some y) ((p + (2 * X^2 + 5 * X + 3)).eval (delimit (encodeNat n) ++ x).length)) := by
  obtain ⟨t,ht,hr⟩ := preprocess M e n x
  refine ⟨⟨⟨h.steps + t, ?_⟩, ?_⟩⟩
  · change (flip bind (TM2.step (code M e)))^[h.steps + t]
      (some (initList (machine M e) ((delimit (encodeNat n) ++ x).map e.symm))) =
        some (haltList (machine M e) y)
    rw [Function.iterate_add_apply, hr, ← finish]
    have hs := simMany M e h.steps (some (initList M ((delimit (encodeNat n.size) ++ x).map e.symm)))
    rw [h.evals_in_steps] at hs
    exact hs
  · rw [eval_add]
    apply Nat.add_le_add (h.steps_le_m.trans (monoEval p ?_))
    · simpa using ht
    · simp only [List.length_append, dlen, encLen]
      have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n.size))
      omega

end SizeAdapter

open SizeAdapter Polynomial

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_cohen_R1_H1_R1.H2 := by
  intro F hF
  obtain ⟨A⟩ := hF
  refine ⟨⟨⟨machine A.tm A.inputAlphabet, A.inputAlphabet, A.outputAlphabet⟩,
    A.time + (2 * X^2 + 5 * X + 3), ?_⟩⟩
  intro a
  exact Classical.choice (adapt A.tm A.inputAlphabet (bitEncode a.2) a.1
    ((bitEncode (F (a.1.size, a.2))).map A.outputAlphabet.symm) A.time
    (A.outputsFun (a.1.size, a.2)))


