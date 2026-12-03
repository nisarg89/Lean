import OAI.Optimization.LinearProgramming.RAM.RAMFrame
import EF1FPO.StronglyPolynomial.ShortPacking
import EF1FPO.StronglyPolynomial.NativeShortQuery
import OAI.Optimization.LinearProgramming.RAM.FrameFirstHeader

/-! The native short trial snapshots geometry, computes the exact old center's
precision and the controller's actual clock, and lays out its low pointers into
high preallocated packets. The layout, width, and outer clock arithmetic are
receipts associated with a concrete workspace. -/
set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.TrialPreparation

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape RAM.Call
open V5NativeShortQuery (budget PointEntry Snap Prepare System Roster centre source)
open V5NativeGridCodec (WidthPredicate CodecSafe)
open V5EllipsoidNativeSearch (ports Ready)
open ShortPacking

abbrev Mem := Memory ℚ
abbrev Env := Fin 350 → ℕ

def headerPlan (A d : ℕ) : Call.HeaderPlan 350 :=
  [(78, .val A * addressPower (.reg 76 + .reg 28 + .reg 30 + 1) d),
   (43, .reg 66), (47, .reg 68), (70, .reg 66 + .reg 78),
   (72, .reg 70 + .reg 78 + 1), (74, .reg 72 + .reg 76), (102, .reg 28)]

def precision : Block := .seq (.op (.addrConst 80 0)) <|
  .branch (.addrLT 88 86) (Block.straight [.addrCopy 80 41, .decr 80 80, .decr 80 80]) .skip

def block (A d : ℕ) : Block := .seq (Boot.program saveOps) <|
  .seq precision <| .seq V5ShortScaleRAM.exponents <|
    .seq V5ShortScaleRAM.controls (Call.HeaderPlan.code 424 (headerPlan A d))

def fragment (A d : ℕ) : Fragment := .ofBlock (block A d)

instance (A d : ℕ) : Fragment.FixedAccess (fragment A d) := by unfold fragment; infer_instance

def Clock (A d n D k : ℕ) (env : Env) : ℕ :=
  50 + 17*D + 9*k + 4*V5ShortScaleRAM.gridAt D k + 4*n + 4*Nat.clog 2 n + (headerPlan A d).cost env

structure Raw (L : V5NativeCallback.Layout) (n D B : ℕ) (m : Mem) (S : Set ℕ) : Prop where
  dataLo : 16 ≤ L.dataLo
  scaleLo : L.dataLo ≤ 64
  scaleHi : 64 < L.send
  send : m.index 66 = L.send
  recv : m.index 68 = L.recv
  agents : m.index 76 = n
  costs : m.index 6+D ≤ m.index 82
  costsEnd : m.index 82 + D ≤ L.send
  workEnd : L.send + 2*B + 2*n + 1 ≤ L.recv
  saved : ∀ j ∈ ([70,72,74,76,78,80,82,84,96,102,104,110,112] : List ℕ), L.saved j
  held : ∀ i ∈ S, L.dataLo ≤ i ∧ i < L.send ∧ i ≠ 64 ∧ V5ShortScaleRAM.Outside (m.index 82) D i

def frameSlots : Set ℕ := {26,28,30,43,47,70,72,74,78,80,84,90,102}

def budgetEnv (s : Mem) (b p : ℕ) : Env := fun i => if i.val = 28 then b else if i.val = 30 then p else s.index i.val

structure Result {n D : ℕ} (q : Fin D → ℚ) (L : V5NativeCallback.Layout) (k B W : ℕ)
    (S : Set ℕ) (m t : Mem) : Prop where
  point : PointEntry (n := n) q L k B W S m t
  costBase : t.index 82 = m.index 82
  replyBase : t.index 74 = L.send+2*B+1+n
  bias : t.index 102 = V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k)
  stable : ∀ j < 350, j ∉ frameSlots → t.index j = (preparedHeaders m).index j
  high : ∀ j, 450 ≤ j → t.index j = m.index j
  data : ∀ j, j ≠ 3 → j ≠ 4 → t.data j = m.data j

theorem block_footprint (A d : ℕ) : (block A d).indexWritesBelow 450 = true := by
  let size : AddressTerm 350 := .reg 76 + .reg 28 + .reg 30 + 1
  have power (e : ℕ) : ((addressPower size e).code 425).indexWritesBelow 450 = true := by
    induction e with
    | zero => decide
    | succ e ih =>
      change (((addressPower size e).code 425).indexWritesBelow 450 &&
        ((size.code 426).indexWritesBelow 450 && ((AddressOp.times.code 425).indexWritesBelow 450))) = true
      rw [ih]
      decide
  unfold block
  change (((Boot.program saveOps).indexWritesBelow 450) &&
    (precision.indexWritesBelow 450 && (V5ShortScaleRAM.exponents.indexWritesBelow 450 &&
      (V5ShortScaleRAM.controls.indexWritesBelow 450 &&
        ((Call.HeaderPlan.code 424 (headerPlan A d)).indexWritesBelow 450))))) = true
  have hHeader : (Call.HeaderPlan.code 424 (headerPlan A d)).indexWritesBelow 450 = true := by
    change ((((AddressTerm.val A : AddressTerm 350).code 424).indexWritesBelow 450 &&
      (((addressPower size d).code 425).indexWritesBelow 450 && ((AddressOp.times.code 424).indexWritesBelow 450))) && _) = true
    rw [power, show ((AddressTerm.val A : AddressTerm 350).code 424).indexWritesBelow 450 = true by rfl]
    decide
  rw [hHeader]
  decide

theorem precision_correct {D k W : ℕ} (m : Mem) (safe : m.AllData (fun q => ratBits q ≤ W))
    (j : m.index 86 = k) (z : m.index 88 = 0) (grid : m.index 41 = V5EllipsoidSqrtBounds.gridExponent D k) :
    ∃ t ticks, ticks ≤ 6 ∧ Block.Eval (Memory.AllData (fun q => ratBits q ≤ W)) precision m ticks t ∧
      t.index 80 = V5ShortScaleRAM.gridAt D k ∧ t.data = m.data ∧
      (∀ i, i ≠ 80 → t.index i = m.index i) := by
  let P := fun q : ℚ => ratBits q ≤ W
  let a := m.putIndex 80 0
  have one : Block.Eval (Memory.AllData P) (.op (.addrConst 80 0)) m 1 a :=
    Block.Eval.op_addrConst m 80 0 safe safe
  cases k with
  | zero =>
    have stop : (Cond.addrLT 88 86).test a = false := by simp [Cond.test,a,j,z]
    have tail := Block.Eval.branchFalse (a := Block.straight [.addrCopy 80 41,.decr 80 80,.decr 80 80])
      stop (Block.Eval.skip (show a.AllData P from safe))
    exact ⟨a, 2, by decide, one.seq tail, by simp [a,V5ShortScaleRAM.gridAt], rfl,
      fun i hi => Memory.putIndex_ne m hi 0⟩
  | succ k =>
    let ops := [Boot.AddressOp.copy 80 41,.decr 80 80,.decr 80 80]
    let t := Boot.applyOps ops a
    have go : (Cond.addrLT 88 86).test a = true := by simp [Cond.test,a,j,z]
    have body := Boot.ops_spec P ops a (show a.AllData P from safe)
    have all := one.seq (Block.Eval.branchTrue (c := Cond.addrLT 88 86) (b := .skip) go body)
    refine ⟨t, 6, by decide, all, ?_, Boot.ops_data ops a, ?_⟩
    · simp [t,ops,a,Boot.applyOps,Boot.AddressOp.apply,grid,V5EllipsoidSqrtBounds.gridExponent,V5ShortScaleRAM.gridAt]
      omega
    · intro i hi
      simp [t,ops,a,Boot.applyOps,Boot.AddressOp.apply,Memory.putIndex_ne _ hi]

private theorem header_clock_eq (A d : ℕ) (x y : Env)
    (h28 : x 28 = y 28) (h30 : x 30 = y 30)
    (h76 : x 76 = y 76) : (headerPlan A d).cost x = (headerPlan A d).cost y := by
  let arg : AddressTerm 350 := .reg 76 + .reg 28 + .reg 30 + 1
  have argV : arg.value x = arg.value y := by simp [arg, AddressTerm.value, AddressOp.value, h28,h30,h76]
  have argC : arg.cost x = arg.cost y := by
    simp [arg, AddressTerm.cost, AddressOp.cost, AddressTerm.value, h28,h30]
  have val (e : ℕ) : (addressPower arg e).value x = (addressPower arg e).value y := by
    rw [addressPower_value, addressPower_value, argV]
  have cost (e : ℕ) : (addressPower arg e).cost x = (addressPower arg e).cost y := by
    induction e with
    | zero => rfl
    | succ e ih =>
      simp only [addressPower, AddressTerm.cost, AddressOp.cost]
      rw [ih, argC, val, argV]
  change (Call.HeaderPlan.cost (headerPlan A d) x) = _
  unfold headerPlan
  change (Call.HeaderPlan.cost ((78, .val A * addressPower arg d) :: _) x) =
    Call.HeaderPlan.cost ((78, .val A * addressPower arg d) :: _) y
  simp [Call.HeaderPlan.cost, AddressTerm.cost, AddressOp.cost, AddressTerm.value, AddressOp.value,
    cost, val, h76]

private theorem snapshot_low (m : Mem) {j : ℕ} (hj : j < 320) : (preparedHeaders m).index j = m.index j := by
  have away (i : ℕ) (h : 320 ≤ i) : j ≠ i := by omega
  simp [preparedHeaders, saveOps, geometrySave, Boot.applyOps, Boot.AddressOp.apply,
    Memory.putIndex_ne _ (away 320 (by decide)), Memory.putIndex_ne _ (away 322 (by decide)),
    Memory.putIndex_ne _ (away 324 (by decide)), Memory.putIndex_ne _ (away 326 (by decide)),
    Memory.putIndex_ne _ (away 328 (by decide)), Memory.putIndex_ne _ (away 330 (by decide)),
    Memory.putIndex_ne _ (away 332 (by decide)), Memory.putIndex_ne _ (away 334 (by decide)),
    Memory.putIndex_ne _ (away 336 (by decide)), Memory.putIndex_ne _ (away 338 (by decide)),
    Memory.putIndex_ne _ (away 340 (by decide)), Memory.putIndex_ne _ (away 342 (by decide)),
    Memory.putIndex_ne _ (away 344 (by decide)), Memory.putIndex_ne _ (away 346 (by decide))]

theorem prepare_step {n D k W A d : ℕ} (q : Fin D → ℚ) (L : V5NativeCallback.Layout) (S : Set ℕ) (m : Mem)
    (hn : 0 < n) (raw : Raw L n D (budget A d n D k) m S) (safe : CodecSafe W m)
    (active : V5EllipsoidLoopRAM.Active ports (V5EllipsoidNativeSearch.horizon D (2*n+2)) k m)
    (snap : Snap (V5EllipsoidNativeSearch.horizon D (2*n+2)) k m)
    (dim : m.index 0 = D) (gridExp : m.index 41 = V5EllipsoidSqrtBounds.gridExponent D k)
    (centerHigh : 65 ≤ m.index 6) (center : ∀ i, m.data (m.index 6+i.val) = q i)
    (controlWidth : 3+2*n ≤ W)
    (trialWidth : V5NativeShortPoint.integerWidth D k (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ W) :
      let b := V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k)
      let p := V5ShortScaleRAM.outputPrec D k (V5ShortScaleRAM.gridAt D k)
      ∃ t, (fragment A d).Run (WidthPredicate W) m (Clock A d n D k (budgetEnv m b p)) t ∧
        Result (n := n) q L k (budget A d n D k) W S m t := by
  let pow := V5ShortScaleRAM.gridAt D k
  let b := V5ShortScaleRAM.bias n D k pow
  let p := V5ShortScaleRAM.outputPrec D k pow
  let B := budget A d n D k
  let P := fun q : ℚ => ratBits q ≤ W
  let s₀ := preparedHeaders m
  have start : Block.Eval (Memory.AllData P) (Boot.program saveOps) m 14 s₀ :=
    Boot.ops_spec P saveOps m safe
  have j0 : s₀.index 86 = k := (snapshot_low m (by decide)).trans active.iter
  have zero0 : s₀.index 88 = 0 := (snapshot_low m (by decide)).trans active.zero
  have grid0 : s₀.index 41 = V5EllipsoidSqrtBounds.gridExponent D k :=
    (snapshot_low m (by decide)).trans gridExp
  obtain ⟨s₁, tP, kP, rp, precision1, d1, i1⟩ := precision_correct s₀ start.safe_end j0 zero0 grid0
  have dim1 : s₁.index 0 = D := (i1 0 (by decide)).trans ((snapshot_low m (by decide)).trans dim)
  have j1 : s₁.index 86 = k := (i1 86 (by decide)).trans j0
  obtain ⟨s₂, re, exp2, d2, i2⟩ := V5ShortScaleRAM.exponents_correct s₁ rp.safe_end dim1 j1 precision1
  have n2 : s₂.index 76 = n := (i2 76 (by decide) (by decide)).trans
    ((i1 76 (by decide)).trans ((snapshot_low m (by decide)).trans raw.agents))
  obtain ⟨s₃, rc, n3, b3, p3, d3, i3⟩ :=
    V5ShortScaleRAM.controls_correct s₂ re.safe_end n2 exp2 controlWidth
  have old (j : ℕ) (h80 : j ≠ 80) (h84 : j ≠ 84) (h90 : j ≠ 90)
      (h26 : j ≠ 26) (h28 : j ≠ 28) (h30 : j ≠ 30) : s₃.index j = s₀.index j :=
    (i3 j h26 h28 h30 h90).trans ((i2 j h84 h90).trans (i1 j h80))
  have n3' : s₃.index 76 = n := (old 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((snapshot_low m (by decide)).trans raw.agents)
  have send3 : s₃.index 66 = L.send :=
    (old 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((snapshot_low m (by decide)).trans raw.send)
  have recv3 : s₃.index 68 = L.recv :=
    (old 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((snapshot_low m (by decide)).trans raw.recv)
  let env : Env := fun i => s₃.index i.val
  obtain ⟨t, ticks, rh, bound, dT, iT⟩ :=
    Call.HeaderPlan.correct (P := P) (headerPlan A d) 424 (by decide) s₃ env (fun _ => rfl) rc.safe_end
  have he (j : Fin 350) : t.index j = (headerPlan A d).output env j := iT j
  have cv : A*(n+b+p+1)^d = B := by
    obtain ⟨hb,hp⟩ := V5ShortScaleRAM.exact_precisions (D := D) (j := k) (p := pow) hn
    simp only [b,p,hb,hp,B,budget,pow]
  have evaluated : A * (s₃.index 76+s₃.index 28+s₃.index 30+1)^d = B := by
    rw [n3', show s₃.index 28 = b from b3, show s₃.index 30 = p from p3, cv]
  have fv : (.val A * addressPower (.reg 76 + .reg 28 + .reg 30 + 1) d : AddressTerm 350).value env = B := by
    change A * (addressPower (.reg 76 + .reg 28 + .reg 30 + 1) d : AddressTerm 350).value env = _
    rw [addressPower_value, ← cv]
    have hb : s₃.index 28 = b := b3
    have hp : s₃.index 30 = p := p3
    simp [env, AddressTerm.value, AddressOp.value, n3',hb,hp]
  have frame (i : ℕ) (hi : i < 350) (h : i ∉ frameSlots) : t.index i = s₀.index i := by
    have h' : i ≠ 26 ∧ i ≠ 28 ∧ i ≠ 30 ∧ i ≠ 43 ∧ i ≠ 47 ∧ i ≠ 70 ∧ i ≠ 72 ∧
        i ≠ 74 ∧ i ≠ 78 ∧ i ≠ 80 ∧ i ≠ 84 ∧ i ≠ 90 ∧ i ≠ 102 := by
      simpa [frameSlots] using h
    obtain ⟨h26,h28,h30,h43,h47,h70,h72,h74,h78,h80,h84,h90,h102⟩ := h'
    let j : Fin 350 := ⟨i,hi⟩
    have apart (x : Fin 350) (hx : i ≠ x.val) : j ≠ x := fun e => hx (congrArg Fin.val e)
    have corr := he j
    simp only [Call.HeaderPlan.output,headerPlan, Function.update_of_ne (apart 43 h43),
      Function.update_of_ne (apart 47 h47), Function.update_of_ne (apart 70 h70),
      Function.update_of_ne (apart 72 h72), Function.update_of_ne (apart 74 h74),
      Function.update_of_ne (apart 78 h78), Function.update_of_ne (apart 102 h102),env] at corr
    exact corr.trans (old i h80 h84 h90 h26 h28 h30)
  have named (i : ℕ) (hi : i < 320) (notWritten : i ∉ frameSlots) : t.index i = m.index i :=
    (frame i (by omega) notWritten).trans (snapshot_low m hi)
  have t76 : t.index 76 = n := (named 76 (by decide) (by simp [frameSlots])).trans raw.agents
  have t82 : t.index 82 = m.index 82 := named 82 (by decide) (by simp [frameSlots])
  have t80 : t.index 80 = pow := by
    have hold : s₃.index 80 = pow :=
      (i3 80 (by decide) (by decide) (by decide) (by decide)).trans ((i2 80 (by decide) (by decide)).trans precision1)
    simpa [Call.HeaderPlan.output,headerPlan,env,hold] using he 80
  have t78 : t.index 78 = B := by simpa [Call.HeaderPlan.output,headerPlan,fv] using he 78
  have t43 : t.index 43 = L.send := by simpa [Call.HeaderPlan.output,headerPlan,env,AddressTerm.value,AddressOp.value,send3] using he 43
  have t47 : t.index 47 = L.recv := by simpa [Call.HeaderPlan.output,headerPlan,env,AddressTerm.value,AddressOp.value,recv3] using he 47
  have t70 : t.index 70 = L.send+B := by
    simpa [Call.HeaderPlan.output,headerPlan,AddressTerm.value,AddressOp.value,env,evaluated,send3] using he 70
  have t72 : t.index 72 = L.send+B+B+1 := by
    simpa [Call.HeaderPlan.output,headerPlan,AddressTerm.value,AddressOp.value,env,evaluated,send3] using he 72
  have t74 : t.index 74 = L.send+B+B+1+n := by
    have eq : A * (n+s₃.index 28+s₃.index 30+1)^d = B := by simpa only [n3'] using evaluated
    simpa [Call.HeaderPlan.output,headerPlan,AddressTerm.value,AddressOp.value,env,eq,send3,n3'] using he 74
  have t102 : t.index 102 = b := (he 102).trans (by
    simpa [Call.HeaderPlan.output,headerPlan,AddressTerm.value,AddressOp.value,env] using (show s₃.index 28 = b from b3))
  have tData (i : ℕ) (h3 : i ≠ 3) (h4 : i ≠ 4) : t.data i = m.data i :=
    (congrFun dT i).trans ((d3 i h3 h4).trans (congrFun (d2.trans (d1.trans (Boot.ops_data saveOps m))) i))
  have codec : V5NativeGridCodec.CodecLayout L t n B :=
    ⟨raw.dataLo, raw.saved 72 (by decide), raw.saved 74 (by decide), raw.saved 76 (by decide),
      raw.saved 78 (by decide), by rw [t74]; have := raw.scaleHi; omega,
      by rw [t74]; have := raw.workEnd; omega, t76, t78⟩
  have ws : V5NativeShortPoint.Workspace L t n B :=
    ⟨codec, t43, t47, raw.scaleLo, raw.scaleHi, raw.saved 70 (by decide), raw.saved 80 (by decide),
      raw.saved 84 (by decide), t70.ge, by rw [t70,t72], by rw [t72,t74]⟩
  have t6 : t.index 6 = m.index 6 := named 6 (by decide) (by simp [frameSlots])
  have hsnap : Snap (V5EllipsoidNativeSearch.horizon D (2*n+2)) k t :=
    ⟨(named V5NativeShortQuery.snapIter (by decide) (by simp [frameSlots,V5NativeShortQuery.snapIter])).trans snap.1,
      (named V5NativeShortQuery.snapStop (by decide) (by simp [frameSlots,V5NativeShortQuery.snapStop])).trans snap.2⟩
  have entry : V5ShortScaleRAM.Entry q t k pow n :=
    ⟨(named 0 (by decide) (by simp [frameSlots])).trans dim,
      (named 86 (by decide) (by simp [frameSlots])).trans active.iter, t80,t76,
      t6.symm ▸ centerHigh, by rw [t6,t82]; exact raw.costs, fun i => by
        rw [t6,tData _ (by omega) (by omega)]; exact center i⟩
  have ok : PointEntry (n := n) q L k B W S m t :=
    ⟨ws, raw.saved 82 (by decide), raw.saved 110 (by decide), raw.saved 112 (by decide),
      t82.symm ▸ raw.costsEnd, entry, trialWidth,
      fun i hi => by simpa only [t82] using raw.held i hi,
      fun i hi => by have h := (raw.held i hi).1; have h' := raw.dataLo; exact tData i (by omega) (by omega), hsnap⟩
  have eqClock : (headerPlan A d).cost env = (headerPlan A d).cost (budgetEnv m b p) := by
    apply header_clock_eq
    · change s₃.index 28 = b
      exact b3
    · change s₃.index 30 = p
      exact p3
    · simpa [env,budgetEnv] using n3'.trans raw.agents.symm
  have blockRun : Block.Eval (Memory.AllData P) (block A d) m _ t := start.seq (rp.seq (re.seq (rc.seq rh)))
  have full := Fragment.Run.ofBlock blockRun
  refine ⟨t, full.mono ?_, ok, t82, (t74.trans (by omega)), t102, frame, fun j hj => blockRun.index_frame (block_footprint A d) hj, tData⟩
  rw [eqClock] at bound
  change 14 + (tP + ((17*D + 9*k + 4*pow + 7) + ((4*n + 4*Nat.clog 2 n + 15) + ticks))) ≤
    50 + 17*D + 9*k + 4*pow + 4*n + 4*Nat.clog 2 n + (headerPlan A d).cost (budgetEnv m b p)
  omega


structure Receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (L : V5NativeCallback.Layout) (A d W T : ℕ) (S : Set ℕ) (k : ℕ)
    (m : Mem) (pointReady : Mem → Prop) : Prop where
  raw : Raw L n D (budget A d n D k) (V5NativeShortQuery.saved m) S
  width : V5NativeShortPoint.integerWidth D k (V5ShortScaleRAM.gridAt D k) n (budget A d n D k) ≤ W
  clock : let b := V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k)
    let p := V5ShortScaleRAM.outputPrec D k (V5ShortScaleRAM.gridAt D k)
    Clock A d n D k (budgetEnv (V5NativeShortQuery.saved m) b p) ≤ T
  ready : ∀ u, Result (n := n) (centre r G R k) L k (budget A d n D k) W S
    (V5NativeShortQuery.saved m) u → pointReady u

theorem prepare_of_active_receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (L : V5NativeCallback.Layout) (A d W T : ℕ) (S : Set ℕ)
    (resident pointReady : Mem → Prop) (hn : 0 < n) (controlWidth : 3+2*n ≤ W)
    (centerHigh : 65 ≤ geo.c)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (2*n+2), ∀ m,
      V5EllipsoidLoopRAM.Active ports (V5EllipsoidNativeSearch.horizon D (2*n+2)) k m →
      Ready r (source G R) geo k m → resident m → Receipt r G R L A d W T S k m pointReady) :
    Prepare r G R geo L A d W T S resident pointReady (fragment A d) := by
  intro k hk m active ready res safe
  let s := V5NativeShortQuery.saved m
  have keep (j : ℕ) (h110 : j ≠ 110) (h112 : j ≠ 112) : s.index j = m.index j := by
    simp [s,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop,h110,h112]
  have safeS : CodecSafe W s := safe
  have activeS : V5EllipsoidLoopRAM.Active ports (V5EllipsoidNativeSearch.horizon D (2*n+2)) k s :=
    ⟨(keep 86 (by decide) (by decide)).trans active.iter,
      (keep 87 (by decide) (by decide)).trans active.stop,
      (keep 88 (by decide) (by decide)).trans active.zero⟩
  have snap : Snap (V5EllipsoidNativeSearch.horizon D (2*n+2)) k s := by
    simpa [s,Snap,V5NativeShortQuery.saved,V5NativeShortQuery.snapIter,V5NativeShortQuery.snapStop] using
      And.intro active.iter active.stop
  have dim : s.index 0 = D := (keep 0 (by decide) (by decide)).trans ready.1.1
  have grid : s.index 41 = V5EllipsoidSqrtBounds.gridExponent D k :=
    (keep 41 (by decide) (by decide)).trans ready.1.2.2.2.2.2.2.2.2.1
  have atC : s.index 6 = geo.c := (keep 6 (by decide) (by decide)).trans ready.1.2.2.2.2.1
  have center (i : Fin D) : s.data (s.index 6+i.val) = centre r G R k i := by
    rw [atC]
    exact congrFun ready.2.2 i
  have h := provide k hk m active ready res
  obtain ⟨t, run, result⟩ := prepare_step (centre r G R k) L S s hn h.raw safeS activeS snap dim grid
    (atC.symm ▸ centerHigh) center controlWidth h.width
  have p := result.point
  exact ⟨t,run.mono h.clock,⟨p.workspace,p.saveCosts,p.saveIter,p.saveStop,p.costRoom,p.scale,p.wide,
    p.hold,p.scalarFrame,p.controls⟩,h.ready t result⟩

theorem prepare_of_receipt {n D : ℕ} (r : Fin D → ℚ) (G : System n D) (R : Roster n D)
    (geo : V5EllipsoidNativeSearch.Layout) (L : V5NativeCallback.Layout) (A d W T : ℕ) (S : Set ℕ)
    (resident pointReady : Mem → Prop) (hn : 0 < n) (controlWidth : 3+2*n ≤ W)
    (centerHigh : 65 ≤ geo.c)
    (provide : ∀ k < V5EllipsoidNativeSearch.horizon D (2*n+2), ∀ m,
      resident m → Receipt r G R L A d W T S k m pointReady) :
    Prepare r G R geo L A d W T S resident pointReady (fragment A d) :=
  prepare_of_active_receipt r G R geo L A d W T S resident pointReady hn controlWidth centerHigh
    (fun k hk m _ _ h => provide k hk m h)


noncomputable def clockPolynomial (A d : ℕ) : Polynomial ℕ :=
  Polynomial.C 50 + 38*Polynomial.X + (headerPlan A d).budget

theorem clock_le (A d n D k N : ℕ) (u : Mem)
    (hn : n ≤ N) (hD : D ≤ N) (hk : k ≤ N)
    (hg : V5ShortScaleRAM.gridAt D k ≤ N)
    (hb : V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k) ≤ N)
    (hp : V5ShortScaleRAM.outputPrec D k (V5ShortScaleRAM.gridAt D k) ≤ N) (nReg : u.index 76 = n) :
      let b := V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k)
      let p := V5ShortScaleRAM.outputPrec D k (V5ShortScaleRAM.gridAt D k)
      Clock A d n D k (budgetEnv u b p) ≤ (clockPolynomial A d).eval N := by
  let b := V5ShortScaleRAM.bias n D k (V5ShortScaleRAM.gridAt D k)
  let p := V5ShortScaleRAM.outputPrec D k (V5ShortScaleRAM.gridAt D k)
  let small : Env := fun i => if i.val=28 then b else if i.val=30 then p else if i.val=76 then n else 0
  have eq : (headerPlan A d).cost (budgetEnv u b p) = (headerPlan A d).cost small := by
    apply header_clock_eq
    · rfl
    · rfl
    · simpa [small,budgetEnv] using nReg
  have inputs (i : Fin 350) : small i ≤ N := by
    dsimp [small]
    split <;> try omega
    split <;> try omega
    split <;> omega
  have clock := Call.HeaderPlan.cost_le (headerPlan A d) small N inputs
  have log : Nat.clog 2 n ≤ N := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hn
  dsimp only [Clock]
  change 50+17*D+9*k+4*V5ShortScaleRAM.gridAt D k+4*n+4*Nat.clog 2 n+
    (headerPlan A d).cost (budgetEnv u b p) ≤ (clockPolynomial A d).eval N
  simp only [clockPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_ofNat]
  rw [eq]
  omega

end EF1FPO.StronglyPolynomial.TrialPreparation
