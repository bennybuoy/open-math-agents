import OMAReductions.R_Erdos78_erdos_78_R4_H1_R1

/-! A linear-time guard for a bundled stack machine. -/
open Turing TM2 TM2.Stmt Computability BitstringEncoding ComplexityTheory
namespace Upper
inductive Tape | inp | rev | tmp | lhs deriving DecidableEq
inductive Phase | skip | readX | flipX | checkBits | restore deriving DecidableEq
open Tape Phase Sum
instance : Fintype Tape := ⟨{inp,rev,tmp,lhs}, by intro k; cases k <;> simp⟩
instance : Fintype Phase := ⟨{skip,readX,flipX,checkBits,restore}, by intro k; cases k <;> simp⟩
variable (m : FinTM2)
local instance : Fintype m.K := m.kFin
local instance : Fintype m.Λ := m.ΛFin
local instance : Fintype m.σ := m.σFin

abbrev G : Tape ⊕ m.K → Type := Sum.rec (motive := fun _ => Type) (fun _ => Bool) m.Γ
abbrev V := Option Bool × Bool × m.σ
abbrev Q := Stmt (G m) (Phase ⊕ m.Λ) (V m)
abbrev S := ∀ k, List (m.Γ k)
def bank (i r t x : List Bool) (s : S m) : ∀ k, List (G m k)
  | inl inp => i
  | inl rev => r
  | inl tmp => t
  | inl lhs => x
  | inr k => s k

def liftQ : Stmt m.Γ m.Λ m.σ → Q m
  | push k f q => push (inr k) (fun v => f v.2.2) (liftQ q)
  | peek k f q => peek (inr k) (fun v a => (none,false,f v.2.2 a)) (liftQ q)
  | pop k f q => pop (inr k) (fun v a => (none,false,f v.2.2 a)) (liftQ q)
  | load f q => load (fun v => (none,false,f v.2.2)) (liftQ q)
  | branch f a b => branch (fun v => f v.2.2) (liftQ a) (liftQ b)
  | goto f => goto (fun v => inr (f v.2.2))
  | halt => halt

def embed (c : Cfg m.Γ m.Λ m.σ) : Cfg (G m) (Phase ⊕ m.Λ) (V m) :=
  ⟨c.l.map inr,(none,false,c.var), bank m [] [] [] [] c.stk⟩

theorem upd (i r t x : List Bool) (s : S m) (k : m.K) (a : List (m.Γ k)) :
    Function.update (bank m i r t x s) (inr k) a =
    bank m i r t x (Function.update s k a) := by
  funext j
  cases j with
  | inl j => cases j <;> simp [bank,Function.update]
  | inr j =>
    by_cases h : j = k
    · subst j; simp [bank,Function.update]
    · simp [Function.update, h, bank]

theorem sim (q : Stmt m.Γ m.Λ m.σ) (v : m.σ) (s : S m) :
    stepAux (liftQ m q) (none,false,v) (bank m [] [] [] [] s) =
      embed m (stepAux q v s) := by
  induction q generalizing v s with
  | branch f a b ha hb => cases h : f v <;> simp [liftQ,h,ha,hb]
  | goto | halt => rfl
  | _ => rw [liftQ,stepAux]; simp_all [ upd, show ∀ s : S m, ∀ k, bank m [] [] [] [] s (inr k) = s k from fun _ _ => rfl]

def val : List Bool → ℕ
  | [] => 0
  | b :: l => val l + val l + b.toNat

theorem value (n : ℕ) : val (encodeNat n) = n := by
  have hp (p : PosNum) : val (encodePosNum p) = (p : ℕ) := by
    induction p <;> simp_all [encodePosNum,val,PosNum.cast_bit0,PosNum.cast_bit1]
  have hn (p : Num) : val (encodeNum p) = (p : ℕ) := by
    cases p with
    | zero => rfl
    | pos p => exact hp p
  simpa [encodeNat] using hn (n : Num)

def nextP (p : Phase) : Q m := load (fun v => (none,v.2)) (goto fun _ => inl p)
def takeB (k : Tape) (q : Q m) : Q m := pop (inl k) (fun v b => (b,v.2)) q
def saveB (k : Tape) (q : Q m) : Q m := push (inl k) (fun v => v.1.getD false) q
def block (q : Q m) (after : Phase) : Q m :=
  takeB m inp (saveB m rev (branch (fun v => v.1.getD false)
    (takeB m inp (saveB m rev q)) (nextP m after)))

def updateBit (x y c : Bool) := if x = y then c else y

def prog (ia : m.Γ m.k₀ ≃ Bool) (oa : m.Γ m.k₁ ≃ Bool) :
    Phase ⊕ m.Λ → Q m
  | inr l => liftQ m (m.m l)
  | inl skip => block m (nextP m skip) readX
  | inl readX => block m (saveB m tmp (nextP m readX)) flipX
  | inl flipX => takeB m tmp (branch (fun v => v.1.isSome)
      (saveB m lhs (nextP m flipX)) (nextP m checkBits))
  | inl checkBits =>
    let go := pop (inl lhs) (fun v x =>
      (none,updateBit (x.getD false) (v.1.getD false) v.2.1,v.2.2)) (nextP m checkBits)
    takeB m inp (branch (fun v => v.1.isSome) (saveB m rev go)
      (peek (inl lhs) (fun v x => (x,v.2))
        (branch (fun v => v.1.isSome) (load (fun v => (none,v.2)) go) (nextP m restore))))
  | inl restore => takeB m rev (branch (fun v => v.1.isSome)
      (branch (fun v => v.2.1)
        (push (inr m.k₀) (fun v => ia.symm (v.1.getD false)) (nextP m restore))
        (nextP m restore))
      (branch (fun v => v.2.1)
        (load (fun _ => (none,false,m.initialState)) (goto fun _ => inr m.main))
        (push (inr m.k₁) (fun _ => oa.symm false) halt)))

variable (ia : m.Γ m.k₀ ≃ Bool) (oa : m.Γ m.k₁ ≃ Bool)
def machine : FinTM2 where
  K := Tape ⊕ m.K
  k₀ := inl inp
  k₁ := inr m.k₁
  Γ := G m
  Λ := Phase ⊕ m.Λ
  main := inl skip
  σ := V m
  initialState := (none,false,m.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog m ia oa

abbrev C := Cfg (G m) (Phase ⊕ m.Λ) (V m)
def cfg (p : Phase) (i r t x : List Bool) (b : Bool := false)
    (s : S m := fun _ => []) : C m :=
  ⟨some (inl p),(none,b,m.initialState),bank m i r t x s⟩

def Run (n : ℕ) (u w : C m) : Prop :=
  (flip bind (step (prog m ia oa)))^[n] (some u) = some w

theorem joinRun {u v w : C m} {a b c : ℕ}
    (h : Run m ia oa a u v) (g : Run m ia oa b v w) (eq : c = b + a) :
    Run m ia oa c u w := by
  unfold Run at *
  rw [eq, Function.iterate_add_apply,h,g]

theorem one {u v : C m} (h : step (prog m ia oa) u = some v) :
    Run m ia oa 1 u v := h
@[simp] theorem get0 (i r t x : List Bool) (s : S m) :
    bank m i r t x s (inl inp) = i := rfl
@[simp] theorem set0 (i r t x z : List Bool) (s : S m) :
    Function.update (bank m i r t x s) (inl inp) z =
      bank m z r t x s := by
  funext k
  rcases k with k | k
  · cases k <;> simp [bank,Function.update]
  · simp [bank,Function.update]
@[simp] theorem get1 (i r t x : List Bool) (s : S m) :
    bank m i r t x s (inl rev) = r := rfl
@[simp] theorem set1 (i r t x z : List Bool) (s : S m) :
    Function.update (bank m i r t x s) (inl rev) z =
      bank m i z t x s := by
  funext k
  rcases k with k | k
  · cases k <;> simp [bank,Function.update]
  · simp [bank,Function.update]
@[simp] theorem get2 (i r t x : List Bool) (s : S m) :
    bank m i r t x s (inl tmp) = t := rfl
@[simp] theorem set2 (i r t x z : List Bool) (s : S m) :
    Function.update (bank m i r t x s) (inl tmp) z =
      bank m i r z x s := by
  funext k
  rcases k with k | k
  · cases k <;> simp [bank,Function.update]
  · simp [bank,Function.update]
@[simp] theorem get3 (i r t x : List Bool) (s : S m) :
    bank m i r t x s (inl lhs) = x := rfl
@[simp] theorem set3 (i r t x z : List Bool) (s : S m) :
    Function.update (bank m i r t x s) (inl lhs) z =
      bank m i r t z s := by
  funext k
  rcases k with k | k
  · cases k <;> simp [bank,Function.update]
  · simp [bank,Function.update]


theorem first (l i r : List Bool) :
    Run m ia oa (l.length + 1) (cfg m skip (delimit l ++ i) r [] [])
      (cfg m readX i ((delimit l).reverse ++ r) [] []) := by
  induction l generalizing r with
  | nil =>
    apply one
    simp [cfg,prog,block,takeB,saveB,nextP,delimit]
  | cons b l ih =>
    simp only [delimit,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    refine joinRun m ia oa (a := 1) ?_ (ih (b :: true :: r)) (by simp)
    apply one
    simp [cfg,prog,block,takeB,saveB,nextP]

theorem second (l i r t : List Bool) :
    Run m ia oa (l.length + 1) (cfg m readX (delimit l ++ i) r t [])
      (cfg m flipX i ((delimit l).reverse ++ r) (l.reverse ++ t) []) := by
  induction l generalizing r t with
  | nil =>
    apply one
    simp [cfg,prog,block,takeB,saveB,nextP,delimit]
  | cons b l ih =>
    simp only [delimit,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    refine joinRun m ia oa (a := 1) ?_ (ih (b :: true :: r) (b :: t)) (by simp)
    apply one
    simp [cfg,prog,block,takeB,saveB,nextP]

theorem turn (l i r x : List Bool) :
    Run m ia oa (l.length + 1) (cfg m flipX i r l x)
      (cfg m checkBits i r [] (l.reverse ++ x)) := by
  induction l generalizing x with
  | nil =>
    apply one
    simp [cfg,prog,takeB,saveB,nextP]
  | cons b l ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    refine joinRun m ia oa (a := 1) ?_ (ih (b :: x)) (by simp)
    apply one
    simp [cfg,prog,takeB,saveB,nextP]

def less (x y : List Bool) (c : Bool) := decide (val x < val y + c.toNat)
theorem bits (x y : List Bool) (a b c : Bool) :
    less (a :: x) (b :: y) c = less x y (updateBit a b c) := by
  cases a <;> cases b <;> cases c <;> simp [less,val,updateBit] <;> omega

theorem compareRun (x y r : List Bool) (c : Bool) :
    Run m ia oa (max x.length y.length + 1) (cfg m checkBits y r [] x c)
      (cfg m restore [] (y.reverse ++ r) [] [] (less x y c)) := by
  induction x generalizing y r c with
  | nil =>
    induction y generalizing r c with
    | nil =>
      cases c <;> apply one <;> simp [cfg,prog,takeB,nextP,less,val]
    | cons b y ih =>
      have h : less [] (b :: y) c = less [] y (updateBit false b c) :=
        bits [] y false b c
      rw [h,List.reverse_cons,List.append_assoc]
      refine joinRun m ia oa (a := 1) ?_ (ih (b :: r) (updateBit false b c)) (by simp)
      apply one
      simp [cfg,prog,takeB,saveB,nextP]
  | cons a x ih =>
    cases y with
    | nil =>
      have h : less (a :: x) [] c = less x [] (updateBit a false c) :=
        bits x [] a false c
      rw [h]
      refine joinRun m ia oa (a := 1) ?_ (ih [] r (updateBit a false c)) (by simp)
      apply one
      simp [cfg,prog,takeB,nextP]
    | cons b y =>
      rw [bits,List.reverse_cons,List.append_assoc]
      refine joinRun m ia oa (a := 1) ?_ (ih y (b :: r) (updateBit a b c)) (by simp)
      apply one
      simp [cfg,prog,takeB,saveB,nextP]

def single (k : m.K) (l : List (m.Γ k)) : S m := Function.update (fun _ => []) k l

theorem empty (k : m.K) : single m k [] = fun _ => [] := by
  funext j
  by_cases h : j = k
  · subst j; simp [single]
  · simp [single,h]

theorem back (r : List Bool) (l : List (m.Γ m.k₀)) :
    Run m ia oa (r.length + 1) (cfg m restore [] r [] [] true (single m m.k₀ l))
      (embed m (initList m (r.reverse.map ia.symm ++ l))) := by
  induction r generalizing l with
  | nil =>
    apply one
    simp [cfg,prog,takeB,nextP,embed,initList,single]
    congr 1
    funext j
    by_cases h : j = m.k₀
    · subst j; simp
    · simp [h]
  | cons b r ih =>
    simp only [List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append]
    refine joinRun m ia oa (a := 1) ?_ (ih (ia.symm b :: l)) (by simp)
    apply one
    simp [cfg,prog,takeB,nextP,upd,single,bank]

theorem reject (r : List Bool) :
    Run m ia oa (r.length + 1) (cfg m restore [] r [] [])
      (embed m (haltList m [oa.symm false])) := by
  induction r with
  | nil =>
    apply one
    simp [cfg,prog,takeB,embed,haltList,upd,bank]
    congr 1
    funext j
    by_cases h : j = m.k₁
    · subst j; simp
    · simp [h]
  | cons b r ih =>
    refine joinRun m ia oa (a := 1) ?_ ih (by simp)
    apply one
    simp [cfg,prog,takeB,nextP]

theorem iterateSim (n : ℕ) (u : Option (Cfg m.Γ m.Λ m.σ)) :
    (flip bind (step (prog m ia oa)))^[n] (u.map (embed m)) =
      ((flip bind (step m.m))^[n] u).map (embed m) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← ih]
    congr 1
    rcases u with _ | ⟨_ | l,v,s⟩
    · rfl
    · rfl
    · exact congrArg some (sim m (m.m l) v s)

def word (n x y : List Bool) := delimit n ++ (delimit x ++ y)
def cost (n x y : List Bool) :=
  max x.length y.length + 1 + (x.length + 1 + (x.length + 1 + (n.length + 1)))

theorem scan (n x y : List Bool) :
    Run m ia oa (cost n x y) (cfg m skip (word n x y) [] [] [])
      (cfg m restore [] (word n x y).reverse [] [] (less x y false)) := by
  have h := first m ia oa n (delimit x ++ y) []
  have g := second m ia oa x y (delimit n).reverse []
  have t := turn m ia oa x.reverse y ((delimit x).reverse ++ (delimit n).reverse) []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h g t
  have a := joinRun m ia oa h g rfl
  have b := joinRun m ia oa a t rfl
  simpa [cost,word,List.append_assoc] using
    joinRun m ia oa b (compareRun m ia oa x y ((delimit x).reverse ++ (delimit n).reverse) false) rfl

theorem startEq (l : List Bool) :
    initList (machine m ia oa) l = cfg m skip l [] [] [] := by
  unfold initList cfg
  congr 1
  funext j
  change Tape ⊕ m.K at j
  rcases j with j | j
  · cases j <;> simp [machine,bank]; rfl
  · simp [machine,bank]

theorem endEq (l : List (m.Γ m.k₁)) :
    haltList (machine m ia oa) l = embed m (haltList m l) := by
  unfold haltList embed
  congr 1
  funext j
  change Tape ⊕ m.K at j
  rcases j with j | j
  · cases j <;> simp [machine,bank]
  · by_cases h : j = m.k₁
    · subst j; simp [machine,bank]; rfl
    · simp [machine,bank,h]

open Polynomial
theorem guard (n x y : ℕ) (b : Bool) (p : Polynomial ℕ)
    (h : TM2OutputsInTime m ((word (encodeNat n) (encodeNat x) (encodeNat y)).map ia.symm)
      (some [oa.symm b]) (p.eval (word (encodeNat n) (encodeNat x) (encodeNat y)).length)) :
    Nonempty (TM2OutputsInTime (machine m ia oa)
      (word (encodeNat n) (encodeNat x) (encodeNat y))
      (some [oa.symm (if x < y then b else false)])
      ((p + X + X + X + X + 5).eval (word (encodeNat n) (encodeNat x) (encodeNat y)).length)) := by
  let w := word (encodeNat n) (encodeNat x) (encodeNat y)
  let k := cost (encodeNat n) (encodeNat x) (encodeNat y)
  have bound : k ≤ w.length + w.length + w.length + 4 := by
    simp [k,w,cost,word,length_delimit]
    omega
  have hs := scan m ia oa (encodeNat n) (encodeNat x) (encodeNat y)
  simp only [less,value,Bool.toNat_false,Nat.add_zero] at hs
  unfold TM2OutputsInTime
  erw [startEq,Option.map_some,endEq m ia oa [oa.symm (if x < y then b else false)]]
  simp only [eval_add,eval_X,eval_ofNat]
  obtain ⟨⟨t,ht⟩,hle⟩ := h
  change t ≤ p.eval w.length at hle
  by_cases hxy : x < y
  · simp only [if_pos hxy,decide_eq_true hxy] at hs ⊢
    have hb := back m ia oa w.reverse []
    rw [empty,List.reverse_reverse,List.append_nil,List.length_reverse] at hb
    have ht' : Run m ia oa t (embed m (initList m (w.map ia.symm)))
        (embed m (haltList m [oa.symm b])) := by
      exact (iterateSim m ia oa t (some (initList m (w.map ia.symm)))).trans
        (congrArg (Option.map (embed m)) ht)
    refine ⟨⟨⟨t + (w.length + 1 + k), ?_⟩, ?_⟩⟩
    · exact joinRun m ia oa (joinRun m ia oa hs hb rfl) ht' rfl
    · change t + (w.length + 1 + k) ≤ p.eval w.length + w.length + w.length + w.length + w.length + 5
      omega
  · simp only [if_neg hxy,decide_eq_false hxy] at hs ⊢
    have hr := reject m ia oa w.reverse
    rw [List.length_reverse] at hr
    refine ⟨⟨⟨w.length + 1 + k, ?_⟩, ?_⟩⟩
    · exact joinRun m ia oa hs hr rfl
    · change w.length + 1 + k ≤ p.eval w.length + w.length + w.length + w.length + w.length + 5
      omega

end Upper

open Upper Polynomial

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R4_H1_R1.H2 := by
  intro d hd
  obtain ⟨D⟩ := hd
  refine ⟨{ tm := machine D.tm D.inputAlphabet D.outputAlphabet
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := D.outputAlphabet
            time := D.time + X + X + X + X + 5
            outputsFun := ?_ }⟩
  rintro ⟨n,x,y⟩
  have h := Upper.guard D.tm D.inputAlphabet D.outputAlphabet n x y (d (n,x,y))
    D.time (D.outputsFun (n,x,y))
  change TM2OutputsInTime (machine D.tm D.inputAlphabet D.outputAlphabet) (List.map (id : Bool → Bool) (bitEncode (n,x,y))) _ _
  erw [List.map_id]
  exact Classical.choice h
