import EF1FPO.StronglyPolynomial.TrialOutputRAM
import EF1FPO.StronglyPolynomial.Trial
import EF1FPO.StronglyPolynomial.ShortScaleRAM

/-! Reuse gate: `System.greatest_integral`, `repair_approx_postfixed`,
`eval_bounds`, `eval_mono`, and `Expr.eval_dist` provide the pure integer trial.
`V5BoundedNativeTrial.exact_driver` evaluates only bounded rows;
`V5TrialOutputRAM.readout` supplies the exact integer tape. Missing adapters:
rational-to-real min–max agreement, positive homogeneous rescaling, in-place
native division by the known public dyadic denominator, and the framed compose.
Dependency graph: trial math → cold bounded exact trial → readout → optional
rescale. The live ShortScaleRAM source is not imported until its audit passes. -/

namespace EF1FPO.V5NativeShortPoint

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable RAM.Tape BitRAM
open V5NativeGridCodec (CodecSafe WidthPredicate CodecLayout)
open V5NativeCallback (Persistent)
open V5BoundedNativeTrial (BoundedRows)
open V5TrialOutputRAM (TightInput)

abbrev Mem := Memory ℚ

noncomputable def realMap {n : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (c : κ → ℤ) :
    Vector n → Vector n := G.eval (fun e => (c e : ℝ))

def rationalMap {n : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (c : κ → ℤ) :
    (Fin n → ℚ) → Fin n → ℚ := G.eval (fun e => (c e : ℚ))

def divided {ι : Type} (p : ℕ) (y : ι → ℤ) : ι → ℚ := fun i => (y i : ℚ)/(2:ℚ)^p

def RationalInput {n : ℕ} (m : Mem) (x : Fin n → ℚ) : Prop :=
  m.index 76=n ∧ ∀ i, m.data (m.index 74+i.val) = x i

structure Workspace (L : V5NativeCallback.Layout) (m : Mem) (n B : ℕ) : Prop where
  codec : CodecLayout L m n B
  send : m.index sendBaseReg = L.send
  recv : m.index recvBaseReg = L.recv
  start : L.dataLo ≤ 64
  scaleRoom : 64 < L.send
  saveWork : L.saved 70
  saveDenom : L.saved 80
  saveScale : L.saved 84
  workAfter : L.send+B ≤ m.index 70
  decodeAfter : m.index 70+B+1 ≤ m.index 72
  resultAfter : m.index 72+n ≤ m.index 74

structure ScaledEntry (m : Mem) (n p b : ℕ) : Prop where
  cap : m.data 64 = ((2^b : ℕ) : ℚ)
  exp : m.index 84=b
  denominator : m.index 80=p
  count : m.index 26=n
  bias : m.index 28=V5TrialDriver.biasBits n (2^b)
  accuracy : m.index 30=V5TrialDriver.outputBits (2^b)

def divOne : Block := .straight [.load 4 20, .div 4 4 2, .store 20 4, .incr 20 20]

def divideBlock : Block := .seq (.op (.addrCopy 20 74))
  (.seq (V5EllipsoidRAM.pow2 2 12 80) (.forRange 23 76 divOne))

def divide : Fragment := .ofBlock divideBlock

def divisionWidth (b p : ℕ) : ℕ := 3+2*(b+p)

def divClock (p n : ℕ) : ℕ := 4*p+7*n+6

def integers (p : BitProgram) (row : Fragment) : Fragment :=
  .seq (V5BoundedNativeTrial.fragment p row) V5TrialOutputRAM.fragment

def rationals (p : BitProgram) (row : Fragment) : Fragment := .seq (integers p row) divide

def clock (p : BitProgram) (factor n b B : ℕ) : ℕ :=
  V5BoundedNativeTrial.nativeClock p factor n (V5TrialDriver.biasBits n (2^b))
    (V5TrialDriver.outputBits (2^b)) B + V5TrialOutputRAM.clock n B b

open V5RamSize (Height)

private theorem int_height {a : ℤ} {b : ℕ} (h : a.natAbs ≤ 2^b) : Height b (a : ℚ) :=
  ⟨by simpa using h, by simpa using Nat.one_le_pow b 2 (by decide)⟩

private theorem pow_height (p : ℕ) : Height p ((2:ℚ)^p) := by
  have v : ((2:ℤ)^p).natAbs ≤ 2^p := by simp [Int.natAbs_pow]
  simpa only [Int.cast_pow, Int.cast_ofNat] using int_height v

private theorem safe_put {W : ℕ} {m : Mem} (safe : CodecSafe W m) (dst : ℕ)
    {x : ℚ} (hx : ratBits x ≤ W) : CodecSafe W (m.putData dst x) :=
  (show m.AllData (WidthPredicate W) from safe).putData dst hx

private theorem div_one {b p W : ℕ} (a : ℤ) (m : Mem) (safe : CodecSafe W m)
    (width : divisionWidth b p ≤ W) (bound : a.natAbs ≤ 2^b) (src : m.data (m.index 20) = (a : ℚ))
    (base : 16 ≤ m.index 20) (den : m.data 2 = (2:ℚ)^p) :
    ∃ t, Block.Eval (CodecSafe W) divOne m 4 t ∧ t.index 20 = m.index 20+1 ∧
      t.data (m.index 20) = (a : ℚ)/(2:ℚ)^p ∧ t.data 2 = (2:ℚ)^p ∧
      (∀ i, 16 ≤ i → i ≠ m.index 20 → t.data i=m.data i) ∧
      ∀ i, i ≠ 20 → t.index i=m.index i := by
  let u := m.putData 4 (m.data (m.index 20))
  let v := u.putData 4 ((a : ℚ)/(2:ℚ)^p)
  let w := v.putData (v.index 20) (v.data 4)
  let t := w.putIndex 20 (w.index 20+1)
  have su := safe_put safe 4 (safe (m.index 20))
  have ratio : ratBits ((a:ℚ)/(2:ℚ)^p) ≤ W := ((int_height bound).div (pow_height p)).ratBits.trans width
  have sv := safe_put su 4 ratio
  have sw := safe_put sv (v.index 20) (sv 4)
  have e₁ : Block.Eval (CodecSafe W) (.op (.load 4 20)) m 1 u := .op_load m _ _ safe su
  have dv : u.data 4/u.data 2 = (a:ℚ)/(2:ℚ)^p := by simp [u,src,den]
  have nonzero : u.data 2 ≠ 0 := by simp [u,den]
  have e₂ : Block.Eval (CodecSafe W) (.op (.div 4 4 2)) u 1 v := by
    simpa only [dv] using Block.Eval.op_div (safe := CodecSafe W) u 4 4 2 nonzero su (by rw [dv]; exact sv)
  have e₃ : Block.Eval (CodecSafe W) (.op (.store 20 4)) v 1 w := .op_store v _ _ sv sw
  have e₄ : Block.Eval (CodecSafe W) (.op (.incr 20 20)) w 1 t := .op_incr w _ _ sw sw
  refine ⟨t,e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip sw)))),by simp [t,w,v,u],
    by simp [t,w,v,u],by simp [t,w,v,u,den,show 2 ≠ m.index 20 by omega],?_,?_⟩
  · intro i lo hi
    have h4 : i ≠ 4 := by omega
    simp [t,w,v,u,h4,hi]
  · intro i hi
    simp [t,w,v,u,hi]

private structure DivInv {n : ℕ} (y : GridNumerator n) (p W : ℕ)
    (m : Mem) (j : ℕ) (t : Mem) : Prop where
  safe : CodecSafe W t
  count : t.index 23=j
  cursor : t.index 20=m.index 74+j
  denominator : t.data 2=(2:ℚ)^p
  fixed : ∀ i, 31 ≤ i → t.index i=m.index i
  ready : ∀ i : Fin n, i.val<j → t.data (m.index 74+i.val)=divided p y i
  unchanged : ∀ i, 16 ≤ i → i < m.index 74 ∨ m.index 74+j ≤ i → t.data i=m.data i

theorem divide_correct {n b p W : ℕ} (y : GridNumerator n) (m : Mem)
    (safe : CodecSafe W m) (width : divisionWidth b p ≤ W) (bound : ∀ i, (y i).natAbs ≤ 2^b)
    (base : 16 ≤ m.index 74) (exponent : m.index 80=p) (inTape : TightInput m y) :
    ∃ t, divide.Run (WidthPredicate W) m (divClock p n) t ∧ RationalInput t (divided p y) ∧
      (∀ i, 16 ≤ i → i < m.index 74 ∨ m.index 74+n ≤ i → t.data i=m.data i) ∧
      ∀ i, 31 ≤ i → t.index i=m.index i := by
  let u := m.putIndex 20 (m.index 74)
  have e : Block.Eval (CodecSafe W) (.op (.addrCopy 20 74)) m 1 u := .op_addrCopy _ _ _ safe safe
  have exp : u.index 80=p := by simp [u,exponent]
  obtain ⟨v,pow,den,df,ix⟩ := V5EllipsoidRAM.pow2_correct 2 12 80 p W u e.safe_end
    (by decide) exp (by unfold divisionWidth at width; omega)
  have start : DivInv y p W m 0 (v.putIndex 23 0) := by
    refine ⟨pow.safe_end,by simp,?_,den,?_,?_,?_⟩
    · simpa [u] using ix 20 (by decide)
    · intro i hi
      exact (Memory.putIndex_ne v (by omega) _).trans ((ix i (by omega)).trans (Memory.putIndex_ne m (by omega) _))
    · intro i h; omega
    · intro i hi _; exact df i (by omega)
  obtain ⟨t,loop,done⟩ := Block.Eval.forRange_invariant_exact 23 76 n 4 (DivInv y p W m) v pow.safe_end start
    (fun _ _ h => ⟨h.safe,h.count,(h.fixed _ (by decide)).trans inTape.1⟩) (by
    intro j hj a h
    let i : Fin n := ⟨j,hj⟩
    have src : a.data (a.index 20) = (y i:ℚ) := by
      rw [h.cursor,h.unchanged _ (by omega) (Or.inr le_rfl)]
      exact inTape.2 i
    obtain ⟨w,ev,ptr,val,wd,wdf,wix⟩ := div_one (y i) a h.safe width (bound i) src (by rw [h.cursor]; omega) h.denominator
    have ctr : w.index 23=j := (wix _ (by decide)).trans h.count
    let x := w.putIndex 23 (w.index 23+1)
    have cur := h.cursor
    refine ⟨w,ev,⟨ev.safe_end,by simp [ctr],?_,wd,?_,?_,?_⟩⟩
    · simp [ptr,h.cursor,Nat.add_assoc]
    · intro k hk
      exact (Memory.putIndex_ne w (by omega) _).trans ((wix k (by omega)).trans (h.fixed k hk))
    · intro k hk
      by_cases eq : k.val=j
      · have ki : k=i := Fin.ext eq
        subst k
        simpa [x,divided,h.cursor] using val
      · exact (wdf _ (by omega) (by omega)).trans (h.ready k (by omega))
    · intro k lo hi
      exact (wdf k lo (by omega)).trans (h.unchanged k lo (by omega)))
  have ev : Block.Eval (CodecSafe W) divideBlock m (divClock p n) t := by
    unfold divClock
    rw [show 4*p+7*n+6 = 1+((4*p+3)+(n*(4+3)+2)) by omega]
    exact e.seq (pow.seq loop)
  refine ⟨t,Fragment.Run.ofBlock ev,⟨(done.fixed _ (by decide)).trans inTape.1,?_⟩,done.unchanged,done.fixed⟩
  intro i
  rw [done.fixed 74 (by decide)]
  exact done.ready i i.isLt

private theorem cast_eval {n : ℕ} {κ : Type} (e : V5Trial.Expr (Fin n) κ)
    (c : κ → ℚ) (x : Fin n → ℚ) :
    ((e.eval c x : ℚ) : ℝ) = e.eval (fun k => (c k : ℝ)) (fun j => (x j : ℝ)) := by
  induction e with
  | leaf l =>
    cases l with
    | mk t a => cases t <;> simp [V5Trial.Expr.eval,V5Trial.Leaf.eval]
  | min l r hl hr => simp [V5Trial.Expr.eval,Rat.cast_min,hl,hr]
  | max l r hl hr => simp [V5Trial.Expr.eval,Rat.cast_max,hl,hr]

private theorem eval_mul {n : ℕ} {κ : Type} (e : V5Trial.Expr (Fin n) κ)
    (c : κ → ℝ) (x : Fin n → ℝ) (d : ℝ) (hd : 0 ≤ d) :
    e.eval (fun k => d*c k) (fun j => d*x j) = d*e.eval c x := by
  induction e with
  | leaf l =>
    cases l with
    | mk t a => cases t <;> simp [V5Trial.Expr.eval,V5Trial.Leaf.eval,mul_add]
  | min l r hl hr => simp only [V5Trial.Expr.eval,hl,hr,mul_min_of_nonneg _ _ hd]
  | max l r hl hr => simp only [V5Trial.Expr.eval,hl,hr,mul_max_of_nonneg _ _ hd]

theorem greatest_divided {n : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (c : κ → ℤ)
    (y : GridNumerator n) (p : ℕ) (h : V5TrialDriver.Greatest (realMap G c) y) :
    G.Greatest (fun e => (divided p c e : ℝ)) (fun i => (divided p y i : ℝ)) := by
  let d : ℝ := (2:ℝ)^p
  let q : κ → ℝ := fun e => (divided p c e : ℝ)
  let v : Fin n → ℝ := fun i => (divided p y i : ℝ)
  have dp : 0 < d := by dsimp [d]; positivity
  have dc (e : κ) : d*q e = (c e : ℝ) := by
    simp only [q,divided,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,← show d = (2:ℝ)^p from rfl]
    exact mul_div_cancel₀ _ dp.ne'
  have dy (i : Fin n) : d*v i = (y i : ℝ) := by
    simp only [v,divided,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,← show d = (2:ℝ)^p from rfl]
    exact mul_div_cancel₀ _ dp.ne'
  have mv (x : Fin n → ℝ) (i : Fin n) :
      realMap G c (fun j => d*x j) i = d*G.eval q x i := by
    simpa only [dc,realMap,V5Trial.System.eval] using eval_mul (G.expr i) q x d dp.le
  change G.Greatest q v
  constructor
  · intro i
    apply le_of_mul_le_mul_left _ dp
    rw [dy,← mv,show (fun j => d*v j) = (fun j => (y j:ℝ)) from funext dy]
    exact h.1 i
  · intro x hx i
    apply le_of_mul_le_mul_left _ dp
    rw [dy]
    apply h.2 (fun j => d*x j) ?_ i
    intro j
    rw [mv]
    exact mul_le_mul_of_nonneg_left (hx j) dp.le

instance integers_fixedAccess (p : BitProgram) (row : Fragment) [Fragment.FixedAccess row] :
    Fragment.FixedAccess (integers p row) := by
  unfold integers
  infer_instance

private instance divideFixed : Fragment.FixedAccess divide := by
  unfold divide
  infer_instance

instance rationals_fixedAccess (p : BitProgram) (row : Fragment) [Fragment.FixedAccess row] :
    Fragment.FixedAccess (rationals p row) := by
  unfold rationals
  infer_instance

theorem trial_math {n : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ)
    (c : κ → ℤ) (C : ℕ) (bound : ∀ e, |(c e : ℝ)| ≤ C) :
    (∀ x i, -(C : ℝ) ≤ realMap G c x i ∧ realMap G c x i ≤ C) ∧
      Monotone (realMap G c) ∧ (∀ x y, dist (realMap G c x) (realMap G c y) ≤ dist x y) ∧
      V5TrialDriver.Repair (realMap G c) ∧ V5TrialDriver.EvalAgreement (realMap G c) (rationalMap G c) C ∧
      ∃ y : GridNumerator n, V5TrialDriver.Greatest (realMap G c) y := by
  refine ⟨?_,?_,?_,?_,?_,G.greatest_integral c⟩
  · intro x i
    have lo := abs_le.mp (bound (G.lower i))
    have hi := abs_le.mp (bound (G.upper i))
    have ht := G.eval_bounds (fun e => (c e : ℝ)) x i
    exact ⟨(le_min lo.1 hi.1).trans ht.1,ht.2.trans hi.2⟩
  · intro x y h
    exact G.eval_mono le_rfl h
  · intro x y
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    rw [Real.dist_eq]
    exact (G.expr i).eval_dist (fun e => (c e : ℝ)) dist_nonneg
      (fun j => by simpa only [Real.dist_eq] using dist_le_pi_dist x y j)
  · intro x ε hp hε hx
    have hsmall : (Fintype.card (Fin n) : ℝ)*ε < 1 := by simpa using hε
    simpa only [Fintype.card_fin,V5Trial.System.Feasible,realMap] using
      G.repair_approx_postfixed c x ε hp hsmall hx
  · intro p a _ i
    have point (j : Fin n) : (V5TrialDriver.trialInput C p a j : ℝ) = (C:ℝ)*dyadicPoint p a j := by
      simp [V5TrialDriver.trialInput,dyadicPoint,precisionError]
    simpa only [realMap,rationalMap,V5Trial.System.eval,Rat.cast_intCast,point] using
      cast_eval (G.expr i) (fun e => (c e:ℚ)) (V5TrialDriver.trialInput C p a)

theorem carry_context {L : V5NativeCallback.Layout} {r u t : Mem} (ctx : Persistent L r u)
    (address : ∀ i, 31 ≤ i → t.index i=u.index i)
    (data : ∀ i, L.dataLo ≤ i → i<L.send → t.data i=u.data i) : Persistent L r t := by
  refine ⟨(address _ (by decide)).trans ctx.1,(address _ (by decide)).trans ctx.2.1,?_,?_⟩
  · intro i hi
    have ih : 31 ≤ i := by rcases L.savedStable i hi with h | h <;> omega
    exact (address i ih).trans (ctx.2.2.1 i hi)
  · intro i lo hi
    exact (data i lo hi).trans (ctx.2.2.2 i lo hi)

theorem output_layout {L : V5NativeCallback.Layout} {m u : Mem} {n B pow b : ℕ}
    (ws : Workspace L m n B) (entry : ScaledEntry m n pow b) (ctx : Persistent L m u) :
    V5TrialOutputRAM.Layout u n (2^b) B b := by
  have h70 := ctx.2.2.1 70 ws.saveWork
  have h72 := ctx.2.2.1 72 ws.codec.decodeSaved
  have h74 := ctx.2.2.1 74 ws.codec.replySaved
  refine ⟨?_,?_,?_,?_,?_,(ctx.2.2.1 76 ws.codec.countSaved).trans ws.codec.count,
    (ctx.2.2.2 64 ws.start ws.scaleRoom).trans entry.cap,
    (ctx.2.2.1 84 ws.saveScale).trans entry.exp,le_rfl⟩
  · rw [ctx.1]; have := ws.scaleRoom; omega
  · rw [h70]; have := ws.scaleRoom; have := ws.workAfter; omega
  · simpa only [ctx.1,h70] using ws.workAfter
  · simpa only [h70,h72] using ws.decodeAfter
  · simpa only [h72,h74] using ws.resultAfter

theorem fromScaled : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n pow b W factor : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (c : κ → ℤ)
      (_hn : 0<n) (_costBound : ∀ e, |(c e : ℝ)| ≤ (2^b : ℕ))
      {row : Fragment} (L : V5NativeCallback.Layout) (m : Mem),
      let C := 2^b
      let B := A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d
      Workspace L m n B → ScaledEntry m n pow b → CodecSafe W m →
      V5TrialOutputRAM.width B b ≤ W →
      BoundedRows (V5TrialDriver.replyGrid (rationalMap G c) C (V5TrialDriver.biasBits n C))
        row B W L m factor →
      ∃ (t : Mem) (y : GridNumerator n), (integers p row).Run (WidthPredicate W) m (clock p factor n b B) t ∧
        Persistent L m t ∧ TightInput t y ∧ V5TrialDriver.Greatest (realMap G c) y := by
  obtain ⟨p,A,d,driver⟩ := V5BoundedNativeTrial.exact_driver
  refine ⟨p,A,d,?_⟩
  intro n pow b W factor κ G c hn cb row L m C B ws entry safe wide rows
  obtain ⟨box,mono,lipschitz,repair,agree,y,hy⟩ := trial_math G c C cb
  have Cpos : 0 < C := Nat.pow_pos (by decide)
  have wClock : 4+B ≤ W := by unfold V5TrialOutputRAM.width at wide; omega
  have room : L.send+B ≤ m.index 72 := by have := ws.workAfter; have := ws.decodeAfter; omega
  have ctx : Persistent L m m := ⟨ws.send,ws.recv,fun _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨u,bits,cold,ctxU,correct,cap,len,pkt⟩ := driver (realMap G c) (rationalMap G c) C y hn Cpos
    box mono lipschitz hy repair agree ws.codec room wClock rows m ctx safe entry.count entry.bias entry.accuracy
  have layout := output_layout ws entry ctxU
  obtain ⟨t,read,tight,values,indices⟩ := V5TrialOutputRAM.readout C B b W y u bits layout cold.safe_end wide len cap
    (ctxU.1.symm ▸ pkt) correct
  have ctxT : Persistent L m t := carry_context ctxU indices (by
    intro i lo hi
    have send : i < u.index sendBaseReg := ctxU.1.symm ▸ hi
    have work := layout.workRoom
    have dec := layout.decodeRoom
    have res := layout.resultRoom
    exact values i (ws.codec.dataLo.trans lo) ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩)
  exact ⟨t,y,cold.seq read,ctxT,tight,hy⟩

private theorem greatest_width {n : ℕ} {κ : Type} {G : V5Trial.System (Fin n) κ} {c : κ → ℤ}
    {b : ℕ} {y : GridNumerator n} (cb : ∀ e, |(c e : ℝ)| ≤ (2^b : ℕ))
    (hy : V5TrialDriver.Greatest (realMap G c) y) : ∀ i, (y i).natAbs ≤ 2^b := by
  obtain ⟨box,_,_,_,_,_⟩ := trial_math G c (2^b) cb
  intro i
  have lo : -((2^b:ℕ):ℝ) ≤ (y i:ℝ) := hy.2 (fun _ => -((2^b:ℕ):ℝ)) (fun j => (box _ j).1) i
  have hi : (y i:ℝ) ≤ (2^b:ℕ) := (hy.1 i).trans (box _ i).2
  have absY : |(y i:ℝ)| ≤ (2^b:ℕ) := abs_le.mpr ⟨lo,hi⟩
  have cast : ((y i).natAbs:ℝ) ≤ (2^b:ℕ) := by simpa only [Nat.cast_natAbs,Int.cast_abs] using absY
  exact_mod_cast cast

theorem shortPoint : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n pow b W factor : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (c : κ → ℤ)
      (_hn : 0<n) (_costBound : ∀ e, |(c e : ℝ)| ≤ (2^b : ℕ))
      {row : Fragment} (L : V5NativeCallback.Layout) (m : Mem),
      let C := 2^b
      let B := A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d
      Workspace L m n B → ScaledEntry m n pow b → CodecSafe W m →
      V5TrialOutputRAM.width B b ≤ W → divisionWidth b pow ≤ W →
      BoundedRows (V5TrialDriver.replyGrid (rationalMap G c) C (V5TrialDriver.biasBits n C))
        row B W L m factor →
      ∃ (t : Mem) (y : GridNumerator n),
        (rationals p row).Run (WidthPredicate W) m (clock p factor n b B + divClock pow n) t ∧
        Persistent L m t ∧ RationalInput t (divided pow y) ∧
        G.Greatest (fun e => (divided pow c e : ℝ)) (fun i => (divided pow y i : ℝ)) := by
  obtain ⟨p,A,d,core⟩ := fromScaled
  refine ⟨p,A,d,?_⟩
  intro n pow b W factor κ G c hn cb row L m C B ws entry safe wide dw rows
  obtain ⟨u,y,run,ctx,tape,greatest⟩ := core G c hn cb L m ws entry safe wide rows
  have wu := output_layout ws entry ctx
  have base : 16 ≤ u.index 74 := by have := wu.workLo; have := wu.decodeRoom; have := wu.resultRoom; omega
  have pAt : u.index 80=pow := (ctx.2.2.1 80 ws.saveDenom).trans entry.denominator
  obtain ⟨t,divRun,tapeRat,df,ix⟩ := divide_correct y u run.safe_end dw (greatest_width cb greatest) base pAt tape
  have ctxT : Persistent L m t := carry_context ctx ix (by
    intro i lo hi
    have send : i < u.index sendBaseReg := ctx.1.symm ▸ hi
    have := wu.workRoom
    have := wu.decodeRoom
    have := wu.resultRoom
    exact df i (ws.codec.dataLo.trans lo) (Or.inl (by omega)))
  exact ⟨t,y,run.seq divRun,ctxT,tapeRat,greatest_divided G c y pow greatest⟩


def saveCenter : Fragment := .ofBlock (.op (.addrCopy 88 6))

def fragment (p : BitProgram) (row : Fragment) : Fragment :=
  .seq V5ShortScaleRAM.fragment (.seq saveCenter (rationals p row))

def fullClock (p : BitProgram) (factor D j pow n B : ℕ) : ℕ :=
  V5ShortScaleRAM.cost D j pow n + (1 + (clock p factor n (V5ShortScaleRAM.capExp D j pow) B + divClock pow n))

def fullWidth (D j pow n B : ℕ) : ℕ :=
  max (V5ShortScaleRAM.width D j pow n)
    (max (V5TrialOutputRAM.width B (V5ShortScaleRAM.capExp D j pow))
      (divisionWidth (V5ShortScaleRAM.capExp D j pow) pow))

structure CenterResult {n D : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (name : κ → Fin D)
    (q : Fin D → ℚ) (j pow : ℕ) (L : V5NativeCallback.Layout) (m t : Mem) (y : GridNumerator n) : Prop where
  coordinates : RationalInput t (divided pow y)
  greatest : G.Greatest (fun e => (q (name e) : ℝ)) (fun i => (divided pow y i : ℝ))
  centreBase : t.index 88=m.index 6
  costBase : t.index 82=m.index 82
  centre : ∀ i : Fin D, t.data (t.index 88+i.val)=q i
  integralCosts : ∀ i : Fin D, t.data (t.index 82+i.val)=(2:ℚ)^pow*q i
  framedIndex : ∀ i, L.saved i → ¬ V5ShortScaleRAM.IndexScratch i → i ≠ 88 → t.index i=m.index i
  framedData : ∀ i, L.dataLo ≤ i → i < L.send → i ≠ 64 →
    V5ShortScaleRAM.Outside (m.index 82) D i → t.data i=m.data i

instance fragment_fixedAccess (p : BitProgram) (row : Fragment) [Fragment.FixedAccess row] :
    Fragment.FixedAccess (fragment p row) := by
  letI : Fragment.FixedAccess V5ShortScaleRAM.fragment := V5ShortScaleRAM.fixedAccess
  have h : Fragment.FixedAccess saveCenter := by unfold saveCenter; infer_instance
  letI : Fragment.FixedAccess saveCenter := h
  unfold fragment
  infer_instance

theorem transport_workspace {L : V5NativeCallback.Layout} {m t : Mem} {n B : ℕ}
    (ws : Workspace L m n B) (idx : ∀ i, ¬ V5ShortScaleRAM.IndexScratch i → i ≠ 88 → t.index i=m.index i) :
    Workspace L t n B := by
  have h70 := idx 70 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)
  have h72 := idx 72 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)
  have h74 := idx 74 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)
  have h76 := idx 76 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)
  have h78 := idx 78 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)
  refine ⟨⟨ws.codec.dataLo,ws.codec.decodeSaved,ws.codec.replySaved,ws.codec.countSaved,ws.codec.boundSaved,?_,?_,?_,?_⟩,
    (idx sendBaseReg (by norm_num [V5ShortScaleRAM.IndexScratch,sendBaseReg]) (by decide)).trans ws.send,(idx recvBaseReg (by norm_num [V5ShortScaleRAM.IndexScratch,recvBaseReg]) (by decide)).trans ws.recv,ws.start,
    ws.scaleRoom,ws.saveWork,ws.saveDenom,ws.saveScale,?_,?_,?_⟩
  · simpa only [h74] using ws.codec.replyLo
  · simpa only [h74] using ws.codec.replyRoom
  · exact h76.trans ws.codec.count
  · exact h78.trans ws.codec.bound
  · simpa only [h70] using ws.workAfter
  · simpa only [h70,h72] using ws.decodeAfter
  · simpa only [h72,h74] using ws.resultAfter

theorem fromCenter : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n D j pow W factor : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (name : κ → Fin D)
      (q : Fin D → ℚ) (_hn : 0<n) {row : Fragment} (L : V5NativeCallback.Layout) (m : Mem),
      let C := V5ShortScaleRAM.scale D j pow
      let B := A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d
      Workspace L m n B → L.saved 82 → L.saved 88 → m.index 82+D ≤ L.send →
      V5ShortScaleRAM.Entry q m j pow n → V5ShortScaleRAM.OnGrid pow q →
      (∀ i, V5RamSize.Height (V5ShortScaleRAM.height D j) (q i)) →
      CodecSafe W m → fullWidth D j pow n B ≤ W →
      (∀ v z, V5ShortScaleRAM.Output z m v j pow n →
        (∀ i, (2:ℚ)^pow*q i=(z i:ℚ)) →
        BoundedRows (V5TrialDriver.replyGrid (rationalMap G (fun e => z (name e))) C
          (V5TrialDriver.biasBits n C)) row B W L (v.putIndex 88 (m.index 6)) factor) →
      ∃ (t : Mem) (y : GridNumerator n),
        (fragment p row).Run (WidthPredicate W) m (fullClock p factor D j pow n B) t ∧
        CenterResult G name q j pow L m t y := by
  obtain ⟨p,A,d,core⟩ := shortPoint
  refine ⟨p,A,d,?_⟩
  intro n D j pow W factor κ G name q hn row L m C B ws save82 save88 costRoom entry grid short safe wide rows
  let b := V5ShortScaleRAM.capExp D j pow
  have wscl : V5ShortScaleRAM.width D j pow n ≤ W := (le_max_left _ _).trans wide
  have rest : max (V5TrialOutputRAM.width B b) (divisionWidth b pow) ≤ W := (le_max_right _ _).trans wide
  obtain ⟨v,z,scaleRun,out,qz,zBound⟩ := V5ShortScaleRAM.block_correct q m safe entry grid short wscl
  let u := v.putIndex 88 (m.index 6)
  have ser := rows v z out qz
  obtain ⟨costs,cap,exp,count,bias,acc,df,ix⟩ := out
  have v6 : v.index 6=m.index 6 := ix 6 (by norm_num [V5ShortScaleRAM.IndexScratch])
  have sv : ∀ i, WidthPredicate W (v.data i) := scaleRun.safe_end
  have saveRun : saveCenter.Run (WidthPredicate W) v 1 u :=
    Fragment.Run.ofBlock (by simpa only [v6] using Block.Eval.op_addrCopy v 88 6 sv sv)
  have ui (i : ℕ) (ns : ¬ V5ShortScaleRAM.IndexScratch i) (h88 : i ≠ 88) : u.index i=m.index i :=
    (Memory.putIndex_ne _ h88 _).trans (ix i ns)
  have wsp := transport_workspace ws ui
  have ⟨hb,hk⟩ := V5ShortScaleRAM.exact_precisions (D := D) (j := j) (p := pow) hn
  have se : ScaledEntry u n pow b := ⟨cap,by simpa [u] using exp,
    (ui 80 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide)).trans entry.2.2.1,
    by simpa [u] using count,
    (Memory.putIndex_ne v (by decide : (28:ℕ) ≠ 88) _).trans (bias.trans hb),
    (Memory.putIndex_ne v (by decide : (30:ℕ) ≠ 88) _).trans (acc.trans hk)⟩
  obtain ⟨t,y,point,ctx,tape,greatest⟩ := core G (fun e => z (name e)) hn (fun e => zBound (name e))
    L u wsp se saveRun.safe_end ((le_max_left _ _).trans rest) ((le_max_right _ _).trans rest) ser
  have denom : (2:ℚ)^pow ≠ 0 := pow_ne_zero _ (by decide)
  have values (e : κ) : divided pow (fun e => z (name e)) e = q (name e) := by
    unfold divided
    rw [← qz]
    exact mul_div_cancel_left₀ _ denom
  have great : G.Greatest (fun e => (q (name e):ℝ)) (fun i => (divided pow y i:ℝ)) := by
    simpa only [values] using greatest
  have h88 : t.index 88=m.index 6 := (ctx.2.2.1 88 save88).trans (by simp [u])
  have h82 : t.index 82=m.index 82 := (ctx.2.2.1 82 save82).trans (ui 82 (by norm_num [V5ShortScaleRAM.IndexScratch]) (by decide))
  have sourceLo := entry.2.2.2.2.1
  have sep := entry.2.2.2.2.2.1
  have source := entry.2.2.2.2.2.2
  refine ⟨t,y,(Fragment.Run.ofBlock scaleRun).seq (saveRun.seq point),tape,great,h88,h82,?_,?_,?_,?_⟩
  · intro i
    rw [h88]
    have low : L.dataLo ≤ m.index 6+i.val := by have := ws.start; omega
    have high : m.index 6+i.val < L.send := by have := i.isLt; omega
    have unchanged := df (m.index 6+i.val) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by have := i.isLt; omega))
    exact (ctx.2.2.2 _ low high).trans (unchanged.trans (source i))
  · intro i
    rw [h82]
    have low : L.dataLo ≤ m.index 82+i.val := by have := ws.start; omega
    have high : m.index 82+i.val < L.send := by have := i.isLt; omega
    exact (ctx.2.2.2 _ low high).trans ((costs i).trans (qz i).symm)
  · intro i hi ns nr
    exact (ctx.2.2.1 i hi).trans (ui i ns nr)
  · intro i lo hi ne outside
    have low := ws.codec.dataLo.trans lo
    exact (ctx.2.2.2 i lo hi).trans (df i (by omega) (by omega) (by omega) (by omega) ne outside)


/-- Integer checker variant: both primitive costs and coordinates use the common scale. -/
def integerFragment (p : BitProgram) (row : Fragment) : Fragment :=
  .seq V5ShortScaleRAM.fragment (integers p row)

def integerClock (p : BitProgram) (factor D j pow n B : ℕ) : ℕ :=
  V5ShortScaleRAM.cost D j pow n + clock p factor n (V5ShortScaleRAM.capExp D j pow) B

def integerWidth (D j pow n B : ℕ) : ℕ :=
  max (V5ShortScaleRAM.width D j pow n) (V5TrialOutputRAM.width B (V5ShortScaleRAM.capExp D j pow))

structure IntegerCenterResult {n D : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ)
    (name : κ → Fin D) (q : Fin D → ℚ) (pow : ℕ) (L : V5NativeCallback.Layout)
    (m t : Mem) (z : Fin D → ℤ) (y : GridNumerator n) : Prop where
  coordinates : TightInput t y
  greatest : V5TrialDriver.Greatest (realMap G (fun e => z (name e))) y
  costBase : t.index 82=m.index 82
  integralCosts : ∀ i : Fin D, t.data (t.index 82+i.val)=(z i : ℚ)
  scaleCosts : ∀ i : Fin D, (2:ℚ)^pow*q i=(z i:ℚ)
  framedIndex : ∀ i, L.saved i → ¬ V5ShortScaleRAM.IndexScratch i → t.index i=m.index i
  framedData : ∀ i, L.dataLo ≤ i → i < L.send → i ≠ 64 →
    V5ShortScaleRAM.Outside (m.index 82) D i → t.data i=m.data i

instance integerFragment_fixedAccess (p : BitProgram) (row : Fragment) [Fragment.FixedAccess row] :
    Fragment.FixedAccess (integerFragment p row) := by
  let inst : Fragment.FixedAccess V5ShortScaleRAM.fragment := V5ShortScaleRAM.fixedAccess
  unfold integerFragment
  infer_instance

theorem fromCenterInteger : ∃ (p : BitProgram) (A d : ℕ),
    ∀ {n D j pow W factor : ℕ} {κ : Type} (G : V5Trial.System (Fin n) κ) (name : κ → Fin D)
      (q : Fin D → ℚ) (_hn : 0<n) {row : Fragment} (L : V5NativeCallback.Layout) (m : Mem),
      let C := V5ShortScaleRAM.scale D j pow
      let B := A*(n+V5TrialDriver.biasBits n C+V5TrialDriver.outputBits C+1)^d
      Workspace L m n B → L.saved 82 → m.index 82+D ≤ L.send →
      V5ShortScaleRAM.Entry q m j pow n → V5ShortScaleRAM.OnGrid pow q →
      (∀ i, V5RamSize.Height (V5ShortScaleRAM.height D j) (q i)) →
      CodecSafe W m → integerWidth D j pow n B ≤ W →
      (∀ v z, V5ShortScaleRAM.Output z m v j pow n →
        (∀ i, (2:ℚ)^pow*q i=(z i:ℚ)) →
        BoundedRows (V5TrialDriver.replyGrid (rationalMap G (fun e => z (name e))) C
          (V5TrialDriver.biasBits n C)) row B W L v factor) →
      ∃ (t : Mem) (z : Fin D → ℤ) (y : GridNumerator n),
        (integerFragment p row).Run (WidthPredicate W) m (integerClock p factor D j pow n B) t ∧
        IntegerCenterResult G name q pow L m t z y := by
  obtain ⟨p,A,d,core⟩ := fromScaled
  refine ⟨p,A,d,?_⟩
  intro n D j pow W factor κ G name q hn row L m C B ws save82 costRoom entry grid short safe wide rows
  let b := V5ShortScaleRAM.capExp D j pow
  have scaleWidth : V5ShortScaleRAM.width D j pow n ≤ W := (le_max_left _ _).trans wide
  have readWidth : V5TrialOutputRAM.width B b ≤ W := (le_max_right _ _).trans wide
  obtain ⟨v,z,scaleRun,out,qz,zBound⟩ := V5ShortScaleRAM.block_correct q m safe entry grid short scaleWidth
  have ser := rows v z out qz
  obtain ⟨costs,cap,exp,count,bias,acc,df,ix⟩ := out
  have wsp := transport_workspace ws (fun i ns _ => ix i ns)
  have ⟨hb,hk⟩ := V5ShortScaleRAM.exact_precisions (D := D) (j := j) (p := pow) hn
  have se : ScaledEntry v n pow b := ⟨cap,exp,(ix 80 (by norm_num [V5ShortScaleRAM.IndexScratch])).trans entry.2.2.1,
    count,bias.trans hb,acc.trans hk⟩
  obtain ⟨t,y,point,ctx,tape,greatest⟩ := core G (fun e => z (name e)) hn (fun e => zBound (name e))
    L v wsp se scaleRun.safe_end readWidth ser
  have h82 : t.index 82=m.index 82 := (ctx.2.2.1 82 save82).trans (ix 82 (by norm_num [V5ShortScaleRAM.IndexScratch]))
  have sourceLo := entry.2.2.2.2.1
  have sep := entry.2.2.2.2.2.1
  refine ⟨t,z,y,(Fragment.Run.ofBlock scaleRun).seq point,tape,greatest,h82,?_,qz,?_,?_⟩
  · intro i
    rw [h82]
    have low : L.dataLo ≤ m.index 82+i.val := by have := ws.start; omega
    have high : m.index 82+i.val < L.send := by have := i.isLt; omega
    exact (ctx.2.2.2 _ low high).trans (costs i)
  · intro i hi ns
    exact (ctx.2.2.1 i hi).trans (ix i ns)
  · intro i lo hi ne outside
    have low := ws.codec.dataLo.trans lo
    exact (ctx.2.2.2 i lo hi).trans (df i (by omega) (by omega) (by omega) (by omega) ne outside)

end EF1FPO.V5NativeShortPoint
