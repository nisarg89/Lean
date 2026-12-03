import EF1FPO.StronglyPolynomial.EllipsoidStepRAM
import EF1FPO.StronglyPolynomial.EllipsoidLoopRAM
import EF1FPO.StronglyPolynomial.ExactSearch
import OAI.Optimization.LinearProgramming.RAM.CallableScopedRun
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Native ellipsoid search using one short-trial call per iteration. The address
and scalar banks have separate bounds, which preserve the valuation pointers.
After a failed trial, the loop updates the ellipsoid and advances the precision.
The search returns at the first successful trial. -/

open scoped Matrix
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
namespace EF1FPO.V5EllipsoidNativeSearch

abbrev Mem := Memory ℚ
abbrev Layout := V5EllipsoidMatrix.Layout
abbrev Safe := V5EllipsoidLoopRAM.Safe

def ports : V5EllipsoidLoopRAM.Ports := ⟨86,87,88,89,85⟩
def indexCap : ℕ := 44
def horizon (D M : ℕ) := V5SignSearch.queryBudget D M
def limit (D M : ℕ) := V5EllipsoidSqrtBounds.stepLimit D M
def widthCap (D M : ℕ) := V5EllipsoidStepRAM.width D M (limit D M)
def stepCap (D M : ℕ) := V5EllipsoidStepRAM.cost D M (limit D M)
def cost (D M T : ℕ) := V5EllipsoidLoopRAM.seedCost D + horizon D M*(T+(stepCap D M+2)+5)+4

open Polynomial in
noncomputable def horizonPolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := X
  let h := 3*x+1
  4*(x+1)*((5+x+h*h+h*(h+2*(x+1)+1)+(x+1))*x+1)

noncomputable def gridPolynomial : Polynomial ℕ := 2*horizonPolynomial+3*Polynomial.X+9
noncomputable def statePolynomial : Polynomial ℕ := 60+6*horizonPolynomial+14*Polynomial.X
noncomputable def formPolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  x*(x*(statePolynomial+x+1)+x+1)
noncomputable def rootPolynomial : Polynomial ℕ := formPolynomial+2*gridPolynomial+1
noncomputable def scalarPolynomial : Polynomial ℕ :=
  (3+2*(statePolynomial+Polynomial.X))+(3+2*(formPolynomial+2*gridPolynomial))+
    (3+2*(2*rootPolynomial+1))+(3+2*(rootPolynomial+gridPolynomial))
noncomputable def matrixPolynomial : Polynomial ℕ :=
  64*(scalarPolynomial+(2*Polynomial.X+4)+Polynomial.X+gridPolynomial+1)
noncomputable def rawPolynomial : Polynomial ℕ :=
  2*(Polynomial.X*(2*matrixPolynomial+1))+3*matrixPolynomial+1
noncomputable def bracketPolynomial : Polynomial ℕ := rawPolynomial+gridPolynomial+1
noncomputable def widthPolynomial : Polynomial ℕ := 10*(rawPolynomial+bracketPolynomial+gridPolynomial+1)

noncomputable def stepPolynomial : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let b := bracketPolynomial
  8+(4*gridPolynomial+4)+(x*(9*x+12)+4)+(9*x+8)+(14*rootPolynomial+13)+
    (4*x+4)+(4*b+4*(2*x+4)+7)+13+(x*(7*(b+1)+19)+5)+
    (x*(x*(7*(b+1)+28)+7)+5)+(9*(x*x)+4)+(9*x+4)

noncomputable def totalPolynomial (callback : Polynomial ℕ) : Polynomial ℕ :=
  let x : Polynomial ℕ := Polynomial.X
  let seed := 2+((5*(x*x)+3)+((5*x+3)+(x*(4*x+8)+3)))
  seed+horizonPolynomial*(callback+(stepPolynomial+2)+5)+5

def shadow (cap : ℕ) (m : Mem) : Mem :=
  ⟨fun i => if i ≤ cap then m.data i else 0, fun i => if i ≤ indexCap then m.index i else 0⟩
def merge (cap : ℕ) (outer live : Mem) : Mem :=
  ⟨fun i => if i ≤ cap then live.data i else outer.data i,
    fun i => if i ≤ indexCap then live.index i else outer.index i⟩

def bump : Fragment := Fragment.ofBlock (Block.straight [.incr 41 41,.incr 41 41])
def advance : Fragment := V5EllipsoidStepRAM.step.seq bump
def fragment (trial : Fragment) : Fragment :=
  V5EllipsoidLoopRAM.search ports V5EllipsoidLoopRAM.seed trial advance

def SlotStable (i : ℕ) : Prop :=
  (i=0 ∨ (3 ≤ i ∧ i ≤ 8) ∨ 40 ≤ i) ∧ i≠41 ∧ i≠86 ∧ i≠87 ∧ i≠88

structure Work (D M : ℕ) (L : Layout) (base cap : ℕ) (S I : Set ℕ) : Prop where
  layout : L.Valid D
  low : 40 ≤ L.A
  highest : L.S+D*D ≤ cap
  room : max V5EllipsoidStepRAM.step.localBudget base + stepCap D M ≤ cap
  scalarFrame : ∀ i∈S, cap < i
  indexFrame : ∀ i∈I, SlotStable i

def query {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (src : V5ExactSearch.Source ι D K M C) :=
  V5ExactSearch.query r src

def signedAsk {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (src : V5ExactSearch.Source ι D K M C) (k : ℕ) :=
  (query r src (V5SignSearch.searchState (query r src) k).2).map id Neg.neg

def Ready {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (src : V5ExactSearch.Source ι D K M C)
    (L : Layout) (k : ℕ) (m : Mem) : Prop :=
  V5EllipsoidStepRAM.Addresses D M k L m ∧
  V5EllipsoidStepRAM.matrix D L m=(V5SignSearch.searchState (query r src) k).1 ∧
  V5EllipsoidStepRAM.center D L m=(V5SignSearch.searchState (query r src) k).2

def Cut {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (src : V5ExactSearch.Source ι D K M C)
    (L : Layout) (base cap k : ℕ) (a : Fin D → ℤ) (m : Mem) : Prop :=
  Ready r src L k m ∧ (∀ i, V5EllipsoidStepRAM.normal D L m i = (a i : ℚ)) ∧
  (∀ i ≤ indexCap, m.index i ≤ base) ∧ (∀ i ≤ cap, ratBits (m.data i) ≤ V5EllipsoidStepRAM.width D M k)

structure Geometry {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) : Prop where
  horizon_le : horizon D M ≤ limit D M
  failure : ∀ k a m, signedAsk r src k = .inr a → Ready r src L k m →
    (∀ i, V5EllipsoidStepRAM.normal D L m i = (a i : ℚ)) →
    0 < V5EllipsoidStepRAM.quadratic D L m ∧
    (∀ i, V5EllipsoidStepRAM.nextCenter D k L m i=(V5SignSearch.searchState (query r src) (k+1)).2 i) ∧
    ∀ i j, V5EllipsoidStepRAM.nextShape D k L m i j=(V5SignSearch.searchState (query r src) (k+1)).1 i j

structure ShortTrial {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T W : ℕ) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop) (trial : Fragment) : Prop where
  call : ∀ k < horizon D M, ∀ m, V5EllipsoidLoopRAM.Active ports (horizon D M) k m →
    Ready r src L k m → V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L m) → Safe W m →
    ∃ t, trial.Run (fun x : ℚ => ratBits x ≤ W) m T t ∧
      V5EllipsoidLoopRAM.Active ports (horizon D M) k t ∧ V5EllipsoidLoopRAM.Frame S I m t ∧
      V5EllipsoidLoopRAM.Reply ports (Cut r src L base cap) Hit k (signedAsk r src k) t

def FollowsFrame (S I : Set ℕ) (resident : Mem → Prop) : Prop :=
  ∀ {m t}, V5EllipsoidLoopRAM.Frame S I m t → resident m → resident t

/-- A trial callback may read immutable instance data carried by the scan. -/
structure ResidentShortTrial {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T W : ℕ) (resident : Mem → Prop) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (trial : Fragment) : Prop where
  call : ∀ k < horizon D M, ∀ m, V5EllipsoidLoopRAM.Active ports (horizon D M) k m →
    Ready r src L k m → V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L m) →
    resident m → Safe W m → ∃ t, trial.Run (fun q => ratBits q ≤ W) m T t ∧
      V5EllipsoidLoopRAM.Active ports (horizon D M) k t ∧
      V5EllipsoidLoopRAM.Frame S I m t ∧
      V5EllipsoidLoopRAM.Reply ports (Cut r src L base cap) Hit k (signedAsk r src k) t

def Result {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (src : V5ExactSearch.Source ι D K M C)
    (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop) (m : Mem) : Prop :=
  ∃ k < horizon D M, ∃ y : V5ExactSearch.Trial ι D K M C,
    let q := (V5SignSearch.searchState (query r src) k).2
    m.index ports.iter=k ∧ Hit y m ∧ query r src q = .inl y ∧
    (∀ j < k, ∃ a, query r src (V5SignSearch.searchState (query r src) j).2 = .inr a) ∧
    ∃ hq : V5ExactSearch.ShortCenter M q, y=(src q hq).1 ∧ y.Formulas q ∧
      V5ExactSearch.Pass r q y.comparisons


/- Scalar accesses may reach a dynamic array, but the step never indirectly accesses
   the address bank. Its low address cells can therefore be isolated independently. -/
private def indexGood : Instr → Bool
  | .load _ i | .store i _ | .addrConst i _ => decide (i ≤ indexCap)
  | .addrCopy i j | .incr i j | .decr i j | .branchAddrLT i j _ _ =>
    decide (i ≤ indexCap ∧ j ≤ indexCap)
  | .addrLoad _ _ | .addrStore _ _ => false
  | _ => true

private def indexWords : Block → List Bool
  | .skip => []
  | .op i => [indexGood i]
  | .seq a b => indexWords a ++ indexWords b
  | .branch c a b => indexGood (c.instr 0 0) :: (indexWords a ++ true :: indexWords b)
  | .loop c a => indexGood (c.instr 0 0) :: (indexWords a ++ [true])

private theorem index_cond (c : Cond) (a b : ℕ) :
    indexGood (c.instr a b)=indexGood (c.instr 0 0) := by cases c <;> rfl

private theorem index_compile (b : Block) (pc : ℕ) : (b.compile pc).map indexGood=indexWords b := by
  induction b generalizing pc <;>
    simp [Block.compile,indexWords,index_cond,List.map_append, *] <;> rfl

private theorem index_step (pc : ℕ) (op : Instr) (h : op∈V5EllipsoidStepRAM.step.emit pc) :
    indexGood op=true := by
  have hh : indexGood op ∈ (V5EllipsoidStepRAM.step.emit pc).map indexGood := List.mem_map.mpr ⟨op,h,rfl⟩
  have eq : (V5EllipsoidStepRAM.step.emit pc).map indexGood=(V5EllipsoidStepRAM.step.emit 0).map indexGood := by
    simp only [V5EllipsoidStepRAM.step,V5EllipsoidSqrt.fragment,Fragment.seq,Fragment.ofBlock,
      List.map_append,index_compile]
  rw [eq] at hh
  exact List.all_eq_true.mp (show ((V5EllipsoidStepRAM.step.emit 0).map indexGood).all id=true by decide) _ hh

private def restrictInstr (B : ℕ) (op : Instr) : Instr :=
  if op.accessBudget ≤ B ∧ indexGood op=true then op else .halt 0

private def restrict (B : ℕ) (p : Program) : Program := p.map (restrictInstr B)

private theorem restrict_width {B : ℕ} {p : Program} {op : Instr} (h : op∈restrict B p) :
    op.accessBudget ≤ B ∧ indexGood op=true := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  unfold restrictInstr
  split
  · assumption
  · exact ⟨Nat.zero_le _,rfl⟩

private theorem restrict_code {B pc : ℕ} {p : Program} {f : Fragment}
    (hs : f.Scoped B) (hg : ∀ pos i, i∈f.emit pos → indexGood i=true)
    (h : CodeAt p pc (f.emit pc)) : CodeAt (restrict B p) pc (f.emit pc) := by
  have keep : (f.emit pc).map (restrictInstr B)=f.emit pc := by
    calc
      _ = (f.emit pc).map id := List.map_congr_left fun i hi => by simp [restrictInstr,hs pc i hi,hg pc i hi]
      _ = _ := List.map_id _
  obtain ⟨pre,post,hpre,rfl⟩ := h
  exact ⟨pre.map (restrictInstr B),post.map (restrictInstr B),by simpa using hpre,by simp [restrict,keep]⟩

private theorem restore_control {B : ℕ} {p : Program} {s t : State ℚ} {k : ℕ} {P : State ℚ → Prop}
    (h : Execution (restrict B p) P s k t) (hout : t.output=none) : Execution p P s k t := by
  induction h with
  | done _ h => exact .done _ h
  | @next s t z k hs he tail ih =>
    have live : t.output=none := by
      cases tail with
      | done => exact hout
      | next _ he' _ =>
        cases ht : t.output with
        | none => rfl
        | some j => simp [step,ht] at he'
    have e : step p s=some t := by
      cases ho : s.output with
      | some j => simp [step,ho] at he
      | none =>
        cases hp : p[s.pc]? with
        | none => simp [step,ho,restrict,hp] at he
        | some op =>
          have hsrc : execInstr (restrictInstr B op) s=some t := by
            simpa [step,ho,restrict,hp] using he
          by_cases hg : op.accessBudget ≤ B ∧ indexGood op=true
          · simpa [step,ho,hp,restrictInstr,hg] using hsrc
          · simp [restrictInstr,hg,execInstr] at hsrc
            subst t
            contradiction
    exact .next hs e (ih hout)

private def mergedState (cap : ℕ) (outer : Mem) (s : State ℚ) : State ℚ :=
  let m := merge cap outer s.memory
  {s with data := m.data, index := m.index}

private theorem readData (cap : ℕ) (outer : Mem) (s : State ℚ) {i : ℕ} (hi : i ≤ cap) :
    (mergedState cap outer s).data i=s.data i := by simp [mergedState,merge,State.memory,hi]

private theorem readIndex (cap : ℕ) (outer : Mem) (s : State ℚ) {i : ℕ} (hi : i ≤ indexCap) :
    (mergedState cap outer s).index i=s.index i := by simp [mergedState,merge,State.memory,hi]

private theorem write_fuse {α : Type*} {cap dst : ℕ} (outer live : ℕ → α) (x : α) (h : dst ≤ cap) :
    (fun j => if j ≤ cap then Function.update live dst x j else outer j) =
      Function.update (fun j => if j ≤ cap then live j else outer j) dst x := by
  funext i
  by_cases hi : i=dst
  · subst i; simp [h]
  · simp [hi,Function.update_of_ne]

private theorem merge_write_data (cap : ℕ) (outer : Mem) (s : State ℚ) (q : ℚ) {i : ℕ} (hi : i ≤ cap) :
    mergedState cap outer (s.putData i q)=(mergedState cap outer s).putData i q :=
  congrArg (fun bank => State.mk (s.pc+1) bank (mergedState cap outer s).index s.output)
    (write_fuse outer.data s.data q hi)

private theorem merge_write_index (cap : ℕ) (outer : Mem) (s : State ℚ) (q : ℕ) {i : ℕ} (hi : i ≤ indexCap) :
    mergedState cap outer (s.putIndex i q)=(mergedState cap outer s).putIndex i q :=
  congrArg (fun bank => State.mk (s.pc+1) (mergedState cap outer s).data bank s.output)
    (write_fuse outer.index s.index q hi)

private theorem merge_jump (cap : ℕ) (outer : Mem) (s : State ℚ) (pc : ℕ) :
    mergedState cap outer {s with pc := pc}={mergedState cap outer s with pc := pc} := rfl

private theorem merge_halt (cap : ℕ) (outer : Mem) (s : State ℚ) (tag : ℕ) :
    mergedState cap outer {s with output := some tag}={mergedState cap outer s with output := some tag} := rfl

private theorem merge_instruction (cap : ℕ) (outer : Mem) (s : State ℚ) (op : Instr)
    (scope : op.accessBudget ≤ cap) (regs : indexGood op=true) (values : ∀ i,s.index i ≤ cap) :
    execInstr op (mergedState cap outer s)=(execInstr op s).map (mergedState cap outer) := by
  cases op <;> simp only [Instr.accessBudget,Instr.addressBudget,indexGood,decide_eq_true_eq] at scope regs
  all_goals try contradiction
  all_goals
    simp (disch := first | apply values | omega) only [execInstr,readData,readIndex,
      merge_write_data,merge_write_index,merge_jump,merge_halt,Option.map_some,Option.map_none,
      apply_ite (Option.map (mergedState cap outer))]

private theorem merge_trace {p : Program} {s : State ℚ} {k B cap : ℕ} {tr : Fin (k+1) → State ℚ}
    (outer : Mem) (h : Trace (restrict B p) s k tr) (start : ∀ j,s.index j ≤ B) (room : B+k ≤ cap) :
    Trace (restrict B p) (mergedState cap outer s) k (fun i => mergedState cap outer (tr i)) := by
  have bnd : ∀ i∈restrict B p, i.accessBudget ≤ B := fun _ h => (restrict_width h).1
  refine ⟨congrArg _ h.1,?_⟩
  intro i
  let x := tr i.castSucc
  have hx : ∀ j,x.index j ≤ cap := fun j =>
    (trace_access_indexBound bnd start h i.castSucc j).trans (by simp only [Fin.val_castSucc]; omega)
  have go : step (restrict B p) x=some (tr i.succ) := h.2 i
  cases ho : x.output with
  | some tag => simp [step,ho] at go
  | none =>
    cases hp : (restrict B p)[x.pc]? with
    | none => simp [step,ho,hp] at go
    | some op =>
      have good := restrict_width (List.mem_of_getElem? hp)
      have edge : execInstr op x=some (tr i.succ) := by simpa [step,ho,hp] using go
      change step (restrict B p) (mergedState cap outer x)=some (mergedState cap outer (tr i.succ))
      simpa [step,mergedState,ho,hp,Option.map_some] using
        (merge_instruction cap outer x op (good.1.trans (by omega)) good.2 hx).trans
          (congrArg (Option.map (mergedState cap outer)) edge)

private theorem wide_run {f : Fragment} {s t outer : Mem} {small W B cap U : ℕ}
    (run : f.Run (fun q : ℚ => ratBits q ≤ small) s U t)
    (hs : f.Scoped B) (hg : ∀ pc op, op∈f.emit pc → indexGood op=true)
    (idx : ∀ j,s.index j ≤ B) (room : B+U ≤ cap) (wide : small ≤ W) (other : Safe W outer) :
    f.Run (fun q : ℚ => ratBits q ≤ W) (merge cap outer s) U (merge cap outer t) := by
  intro p pc code
  obtain ⟨k,hk,run⟩ := run (restrict B p) pc (restrict_code hs hg code)
  obtain ⟨tr,trace,last,all⟩ := run.to_trace
  have window := merge_trace outer trace idx (by omega : B+k ≤ cap)
  have hs (i : Fin (k+1)) (j : ℕ) : ratBits ((mergedState cap outer (tr i)).data j) ≤ W := by
    change ratBits (if j ≤ cap then (tr i).data j else outer.data j) ≤ W
    split_ifs
    · exact (all i j).trans wide
    · exact other j
  have ex := Execution.of_trace (safe := fun s => ∀ j, ratBits (s.data j) ≤ W) window hs
  change Execution (restrict B p) _ _ k (mergedState cap outer (tr (Fin.last k))) at ex
  rw [last] at ex
  exact ⟨k,hk,restore_control ex rfl⟩

private theorem width_at_le (D M k : ℕ) (hk : k ≤ limit D M) :
    V5EllipsoidStepRAM.width D M k ≤ widthCap D M := by
  unfold widthCap V5EllipsoidStepRAM.width V5EllipsoidMatrix.width V5EllipsoidSqrtBounds.gridExponent
  omega

private theorem cost_at_le (D M k : ℕ) (hk : k ≤ limit D M) :
    V5EllipsoidStepRAM.cost D M k ≤ stepCap D M := by
  unfold stepCap V5EllipsoidStepRAM.cost V5EllipsoidSqrtBounds.gridExponent
  omega

private theorem width_three (D M k : ℕ) : 3 ≤ V5EllipsoidStepRAM.width D M k := by
  unfold V5EllipsoidStepRAM.width V5EllipsoidMatrix.width
  omega

local macro "eval_poly" : tactic => `(tactic| simp only [Polynomial.eval_add, Polynomial.eval_mul,
  Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat])

set_option maxHeartbeats 800000 in
theorem dimension_bounds (D M X T : ℕ) (callback : Polynomial ℕ)
    (hD : D ≤ X) (hM : M ≤ X) (hT : T ≤ callback.eval X) (hk : horizon D M ≤ limit D M) :
    cost D M T+1 ≤ (totalPolynomial callback).eval X ∧ widthCap D M ≤ widthPolynomial.eval X := by
  have hLimit : limit D M ≤ horizonPolynomial.eval X := by
    unfold limit V5EllipsoidSqrtBounds.stepLimit V5EllipsoidSqrtBounds.budgetExponent horizonPolynomial
    dsimp only
    eval_poly
    gcongr
  have hGrid : V5EllipsoidStepRAM.capGrid D M ≤ gridPolynomial.eval X := by
    unfold V5EllipsoidStepRAM.capGrid V5EllipsoidSqrtBounds.gridExponent gridPolynomial
    eval_poly
    gcongr
    exact hLimit
  have hState : V5EllipsoidSqrtBounds.stateWidth D (limit D M) ≤ statePolynomial.eval X := by
    unfold V5EllipsoidSqrtBounds.stateWidth statePolynomial
    eval_poly
    gcongr
  have hForm : V5EllipsoidSqrtBounds.formHeight D M ≤ formPolynomial.eval X := by
    unfold V5EllipsoidSqrtBounds.formHeight formPolynomial
    dsimp only
    eval_poly
    gcongr
    exact hState
  have hRoot : V5EllipsoidSqrtBounds.rootExponent D M ≤ rootPolynomial.eval X := by
    unfold V5EllipsoidSqrtBounds.rootExponent rootPolynomial
    eval_poly
    gcongr
    exact hGrid
  have hScalar : V5EllipsoidSqrtBounds.scalarBudget D M ≤ scalarPolynomial.eval X := by
    let b := V5EllipsoidSqrtBounds.rootExponent D M
    let e := V5EllipsoidStepRAM.capGrid D M
    let f := V5EllipsoidSqrtBounds.formHeight D M
    let s := V5EllipsoidSqrtBounds.stateWidth D (limit D M)
    have hs : 3+2*(s+M) ≤ 3+2*(statePolynomial.eval X+X) := by gcongr
    have hf : 3+2*(f+2*e) ≤ 3+2*(formPolynomial.eval X+2*gridPolynomial.eval X) := by gcongr
    have hb : 3+2*(2*b+1) ≤ 3+2*(2*rootPolynomial.eval X+1) := by gcongr
    have he : 3+2*(b+e) ≤ 3+2*(rootPolynomial.eval X+gridPolynomial.eval X) := by gcongr
    change max (3+2*(s+M)) (max (3+2*(f+2*e)) (max (3+2*(2*b+1)) (3+2*(b+e)))) ≤ _
    unfold scalarPolynomial
    eval_poly
    simp only [max_le_iff]
    omega
  have hMatrix : V5EllipsoidStepRAM.matrixHeight D M ≤ matrixPolynomial.eval X := by
    unfold V5EllipsoidStepRAM.matrixHeight V5EllipsoidStepRAM.accuracyExp matrixPolynomial
    eval_poly
    gcongr
  have hRaw : V5EllipsoidMatrix.rawHeight D (V5EllipsoidStepRAM.matrixHeight D M) ≤ rawPolynomial.eval X := by
    unfold V5EllipsoidMatrix.rawHeight V5EllipsoidMatrix.formHeight rawPolynomial
    eval_poly
    gcongr
  have hBracket : V5EllipsoidStepRAM.bracketExp D M ≤ bracketPolynomial.eval X := by
    unfold V5EllipsoidStepRAM.bracketExp bracketPolynomial
    eval_poly
    gcongr
  have hStep : stepCap D M ≤ stepPolynomial.eval X := by
    unfold stepCap V5EllipsoidStepRAM.cost V5EllipsoidStepRAM.accuracyExp
      V5EllipsoidMatrix.matVecCost V5EllipsoidMatrix.centerCost V5EllipsoidMatrix.shapeCost stepPolynomial
    dsimp only
    eval_poly
    gcongr
    exact hGrid
  constructor
  · unfold cost V5EllipsoidLoopRAM.seedCost totalPolynomial
    dsimp only
    eval_poly
    rw [Nat.add_assoc _ 4 1]
    gcongr <;> first | exact hk.trans hLimit | decide
  · unfold widthCap V5EllipsoidStepRAM.width V5EllipsoidMatrix.width widthPolynomial
    eval_poly
    gcongr
    exact hGrid

private theorem flat_lt {D i j : ℕ} (hi : i < D) (hj : j < D) : i*D+j < D*D := by
  have h := Nat.mul_le_mul_right D (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

private theorem addresses_transfer {D M k l : ℕ} {L : Layout} {m t : Mem}
    (hm : V5EllipsoidStepRAM.Addresses D M k L m)
    (h : ∀ i, (i=0 ∨ (3 ≤ i ∧ i ≤ 8) ∨ (40 ≤ i ∧ i ≤ 44)) → i≠41 → t.index i=m.index i)
    (grid : t.index 41=V5EllipsoidSqrtBounds.gridExponent D l) :
    V5EllipsoidStepRAM.Addresses D M l L t := by
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,h40,_,h42,h43,h44⟩ := hm
  exact ⟨(h 0 (by decide) (by decide)).trans h0,(h 3 (by decide) (by decide)).trans h3,
    (h 4 (by decide) (by decide)).trans h4,(h 5 (by decide) (by decide)).trans h5,
    (h 6 (by decide) (by decide)).trans h6,(h 7 (by decide) (by decide)).trans h7,
    (h 8 (by decide) (by decide)).trans h8,(h 40 (by decide) (by decide)).trans h40,grid,
    (h 42 (by decide) (by decide)).trans h42,(h 43 (by decide) (by decide)).trans h43,
    (h 44 (by decide) (by decide)).trans h44⟩

private theorem view_agree {D cap : ℕ} {L : Layout} {m t : Mem} (valid : L.Valid D)
    (capS : L.S+D*D ≤ cap) (same : ∀ j ≤ cap, t.data j=m.data j) :
    V5EllipsoidStepRAM.matrix D L t=V5EllipsoidStepRAM.matrix D L m ∧
    V5EllipsoidStepRAM.center D L t=V5EllipsoidStepRAM.center D L m ∧
    V5EllipsoidStepRAM.normal D L t=V5EllipsoidStepRAM.normal D L m := by
  obtain ⟨lo,va,vu,vc,vC,vS⟩ := valid
  refine ⟨?_,?_,?_⟩
  · funext i j
    have h := flat_lt i.isLt j.isLt
    exact same _ (by omega)
  · funext i
    have h := i.isLt
    exact same _ (by omega)
  · funext i
    have h := i.isLt
    exact same _ (by omega)

private theorem merge_shadow (cap : ℕ) (m : Mem) : merge cap m (shadow cap m)=m := by
  cases m
  simp only [merge,shadow,Memory.mk.injEq]
  constructor <;> funext i <;> split <;> simp_all

theorem signed_inr {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) {k : ℕ} {a : Fin D → ℤ}
    (hk : signedAsk r src k = .inr a) :
    ∃ b, query r src (V5SignSearch.searchState (query r src) k).2 = .inr b ∧ a = -b := by
  cases h : query r src (V5SignSearch.searchState (query r src) k).2 with
  | inl y => simp [signedAsk,h] at hk
  | inr b => exact ⟨b,rfl,(by simpa [signedAsk,h] using hk : -b=a).symm⟩

private theorem signed_inl {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) {k : ℕ} {y : V5ExactSearch.Trial ι D K M C} :
    signedAsk r src k = .inl y ↔ query r src (V5SignSearch.searchState (query r src) k).2 = .inl y := by
  unfold signedAsk
  cases query r src (V5SignSearch.searchState (query r src) k).2 <;> simp

private theorem bump_correct (m : Mem) (W : ℕ) (hs : Safe W m) :
    bump.Run (fun q : ℚ => ratBits q ≤ W) m 2 (m.putIndex 41 (m.index 41+2)) := by
  let s := m.putIndex 41 (m.index 41+1)
  let P := fun u : Mem => ∀ j, ratBits (u.data j) ≤ W
  have e₁ : Block.Eval P (.op (.incr 41 41)) m 1 s := Block.Eval.op_incr m 41 41 hs hs
  have e₂ : Block.Eval P (.op (.incr 41 41)) s 1 (m.putIndex 41 (m.index 41+2)) := by
    have eq : s.putIndex 41 (s.index 41+1)=m.putIndex 41 (m.index 41+2) := by
      simp [s,Memory.putIndex,Function.update_idem,Nat.add_assoc]
    rw [← eq]
    exact Block.Eval.op_incr s 41 41 hs hs
  exact Fragment.Run.ofBlock (e₁.seq (e₂.seq (.skip hs)))

set_option maxHeartbeats 1400000 in
theorem native_advance {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (W : ℕ) (dim : 2 ≤ D) (geo : Geometry r src L) (work : Work D M L base cap S I)
    (hr : ∀ i, 0 < r i) (wide : widthCap D M ≤ W) (k : ℕ) (hk : k < horizon D M)
    (a : Fin D → ℤ) (m : Mem) (ask : signedAsk r src k = .inr a)
    (active : V5EllipsoidLoopRAM.Active ports (horizon D M) k m)
    (cut : Cut r src L base cap k a m) (safe : Safe W m) :
    ∃ t, advance.Run (fun x : ℚ => ratBits x ≤ W) m (stepCap D M+2) t ∧
      V5EllipsoidLoopRAM.Active ports (horizon D M) k t ∧ V5EllipsoidLoopRAM.Frame S I m t ∧
      Ready r src L (k+1) (t.putIndex ports.iter (k+1)) := by
  obtain ⟨ready,wire,idx,localWidth⟩ := cut
  obtain ⟨pos,cNext,ANext⟩ := geo.failure k a m ask ready wire
  obtain ⟨entry,hA,hC⟩ := ready
  have grid : m.index 41=V5EllipsoidSqrtBounds.gridExponent D k := entry.2.2.2.2.2.2.2.2.1
  obtain ⟨b,hReply,ab⟩ := signed_inr r src ask
  have legal (q : Fin D → ℚ) (w : Fin D → ℤ) (hh : query r src q=.inr w) :
      V5SignSearch.Failed r M q w := V5ExactSearch.query_sound r hr src q w hh
  have hBound := (legal _ b hReply).1
  have ha (i : Fin D) : (a i).natAbs ≤ M := by
    rw [ab]
    have h := Finset.single_le_sum (f := fun j : Fin D => (b j).natAbs)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa using h.trans hBound
  have hk' : k ≤ limit D M := hk.le.trans geo.horizon_le
  let s := shadow cap m
  have sIdx : ∀ j,s.index j ≤ max V5EllipsoidStepRAM.step.localBudget base := by
    intro j
    change (if j ≤ indexCap then m.index j else 0) ≤ _
    split_ifs with h
    · exact (idx j h).trans (le_max_right _ _)
    · exact Nat.zero_le _
  have sa : V5EllipsoidStepRAM.Addresses D M k L s := by
    apply addresses_transfer entry
    · intro i hi _
      have h : i ≤ indexCap := by unfold indexCap; omega
      simp [s,shadow,h]
    · simpa [s,shadow,indexCap] using grid
  have shSafe : Safe (V5EllipsoidStepRAM.width D M k) s := by
    intro j
    change ratBits (if j ≤ cap then m.data j else 0) ≤ _
    split_ifs with h
    · exact localWidth j h
    · exact (show ratBits (0 : ℚ) = 3 by decide).le.trans (width_three D M k)
  obtain ⟨shadowA,shadowC,shadowN⟩ := view_agree work.layout work.highest
    (m:=m) (t:=s) (by intro j hj; simp [s,shadow,hj])
  obtain ⟨asz,csz⟩ := V5SignSearch.searchState_encoding_size dim r (query r src) legal k
  have ashort (i j : Fin D) : (V5EllipsoidStepRAM.matrix D L s i j).num.natAbs.size +
      (V5EllipsoidStepRAM.matrix D L s i j).den.size ≤ V5EllipsoidSqrtBounds.stateWidth D k := by
    rw [shadowA,hA]
    exact (Lax109476Proofs.EncodingSize.rational_size_bounds _).2.trans (asz i j)
  have cshort (i : Fin D) : (V5EllipsoidStepRAM.center D L s i).num.natAbs.size +
      (V5EllipsoidStepRAM.center D L s i).den.size ≤ V5EllipsoidSqrtBounds.stateWidth D k := by
    rw [shadowC,hC]
    exact (Lax109476Proofs.EncodingSize.rational_size_bounds _).2.trans (csz i)
  have d_eq : V5EllipsoidStepRAM.direction D L s = V5EllipsoidStepRAM.direction D L m := by
    unfold V5EllipsoidStepRAM.direction
    rw [shadowA,shadowN]
  have q_eq : V5EllipsoidStepRAM.quadratic D L s = V5EllipsoidStepRAM.quadratic D L m := by
    unfold V5EllipsoidStepRAM.quadratic
    rw [shadowN,d_eq]
  obtain ⟨z,rz,iz,_,_,zc,zA⟩ := V5EllipsoidStepRAM.step_correct D M k L s a dim work.layout work.low
    sa shSafe hk' ha (by rw [shadowN]; exact wire) ashort cshort (by rwa [q_eq])
  let y := merge cap m z
  have rWide : V5EllipsoidStepRAM.step.Run (fun q : ℚ => ratBits q ≤ W) m (stepCap D M) y := by
    have rr := wide_run (rz.mono (cost_at_le D M k hk'))
      ((Fragment.scoped_localBudget _).mono (le_max_left _ _)) index_step sIdx work.room
      ((width_at_le D M k hk').trans wide) safe
    simpa [s,y,merge_shadow] using rr
  have fix (i : ℕ) (hi : i=0 ∨ (3 ≤ i ∧ i ≤ 8) ∨ 40 ≤ i) : y.index i=m.index i := by
    by_cases h : i ≤ indexCap
    · exact (show y.index i=z.index i by simp [y,merge,h]).trans ((iz i hi).trans (by simp [s,shadow,h]))
    · simp [y,merge,h]
  let t := y.putIndex 41 (y.index 41+2)
  have rb := bump_correct y W rWide.safe_end
  have yA : V5EllipsoidStepRAM.matrix D L y=V5EllipsoidStepRAM.matrix D L z :=
    (view_agree work.layout work.highest (m:=z) (t:=y) (by intro j hj; simp [y,merge,hj])).1
  have yC : V5EllipsoidStepRAM.center D L y=V5EllipsoidStepRAM.center D L z :=
    (view_agree work.layout work.highest (m:=z) (t:=y) (by intro j hj; simp [y,merge,hj])).2.1
  have gnext : t.index 41=V5EllipsoidSqrtBounds.gridExponent D (k+1) := by
    rw [show t.index 41=y.index 41+2 by simp [t],fix 41 (by decide),grid]
    unfold V5EllipsoidSqrtBounds.gridExponent
    omega
  have ts : ∀ i, (i=0 ∨ (3 ≤ i ∧ i ≤ 8) ∨ 40 ≤ i) → i≠41 → t.index i=m.index i := by
    intro i hi hneq
    exact (Memory.putIndex_ne _ hneq _).trans (fix i hi)
  refine ⟨t,rWide.seq rb,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · exact (ts ports.iter (by decide) (by decide)).trans active.iter
  · exact (ts ports.stop (by decide) (by decide)).trans active.stop
  · exact (ts ports.zero (by decide) (by decide)).trans active.zero
  · intro i hi
    change y.data i=m.data i
    simp [y,merge,not_le.mpr (work.scalarFrame i hi)]
  · intro i hi
    exact ts i (work.indexFrame i hi).1 (work.indexFrame i hi).2.1
  · apply addresses_transfer entry
    · intro i hi hj
      have hn : i≠ports.iter := by change i ≠ 86; omega
      exact (Memory.putIndex_ne t hn _).trans (ts i (by omega) hj)
    · simpa [ports] using gnext
  · funext i j
    change V5EllipsoidStepRAM.matrix D L y i j = _
    rw [yA,(zA i j).1,V5EllipsoidStepRAM.nextShape,shadowA,d_eq,q_eq]
    exact ANext i j
  · funext i
    change V5EllipsoidStepRAM.center D L y i = _
    rw [yC,(zc i).1,V5EllipsoidStepRAM.nextCenter,shadowC,q_eq,d_eq]
    exact cNext i

private theorem loopFree {D M : ℕ} {L : Layout} {base cap : ℕ} {S I : Set ℕ}
    (work : Work D M L base cap S I) : V5EllipsoidLoopRAM.Free ports I := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro i hi
  exact (work.indexFrame i hi).2.2

instance search_fixedAccess (trial : Fragment) [trial.FixedAccess] : (fragment trial).FixedAccess := by
  letI := V5EllipsoidLoopRAM.seed_fixedAccess
  haveI : bump.FixedAccess := by unfold bump; infer_instance
  haveI : advance.FixedAccess := by unfold advance; infer_instance
  exact V5EllipsoidLoopRAM.search_fixedAccess ports _ trial _

private theorem seed_ready {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (W : ℕ) (dim : 2 ≤ D) (work : Work D M L base cap S I) (wide : widthCap D M ≤ W)
    (m : Mem) (safe : Safe W m) (entry : V5EllipsoidStepRAM.Addresses D M 0 L m)
    (quota : m.index ports.quota=horizon D M) :
    ∃ s, V5EllipsoidLoopRAM.seed.Run (fun q : ℚ => ratBits q ≤ W) m (V5EllipsoidLoopRAM.seedCost D) s ∧
      V5EllipsoidLoopRAM.Frame S I m s ∧ s.index ports.quota=horizon D M ∧
      Ready r src L 0 (V5EllipsoidLoopRAM.initialized ports s) := by
  obtain ⟨h0,h3,h4,h5,h6,h7,h8,h40,h41,h42,h43,h44⟩ := id entry
  obtain ⟨vA,va,vu,vc,vC,vS⟩ := work.layout
  have w3 : 3 ≤ W := (width_three D M (limit D M)).trans wide
  obtain ⟨s,rs,sA,sC,ds,ix⟩ := V5EllipsoidLoopRAM.seed_correct D L.A L.c W m safe w3
    (by omega) (by have := work.low; omega) (by omega) h0 h3 h6 h42
  refine ⟨s,rs,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    have tail := work.scalarFrame i hi
    have end_ := work.highest
    have lo := work.low
    exact ds i (by omega) (by omega) (.inr (by omega)) (.inr (by omega))
  · intro i hi
    have hs := (work.indexFrame i hi).1
    exact ix i (by omega) (by omega) (by omega)
  · exact (ix ports.quota (by decide) (by decide) (by decide)).trans quota
  · apply addresses_transfer entry
    · intro i hi hj
      have ha : i≠21 := by omega
      have hb : i≠22 := by omega
      have hc : i≠23 := by omega
      have hv : i≠86 ∧ i≠87 ∧ i≠88 := by omega
      simpa [V5EllipsoidLoopRAM.initialized,ports,hv.1,hv.2.1,hv.2.2] using ix i ha hb hc
    · have h := (ix 41 (by decide) (by decide) (by decide)).trans h41
      simpa [V5EllipsoidLoopRAM.initialized,ports] using h
  · funext i j
    change s.data (L.A+i.val*D+j.val)=(1 : Matrix (Fin D) (Fin D) ℚ) i j
    have h : i.val=j.val ↔ i=j := ⟨Fin.ext,congrArg Fin.val⟩
    rw [sA i.val j.val i.isLt j.isLt]
    simp [Matrix.one_apply,h]
  · funext i
    exact sC _ i.isLt

private theorem result_of_hit {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (dim : 2 ≤ D) (hr : ∀ i, 0 < r i)
    (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop) (m t : Mem) (S I : Set ℕ)
    (outcome : V5EllipsoidLoopRAM.Outcome ports S I (horizon D M) (signedAsk r src) Hit m t) :
    Result r src Hit t := by
  obtain ⟨k,hk,y,hy,iter,hit,prior⟩ := outcome.firstHit
  let q := (V5SignSearch.searchState (query r src) k).2
  have hq : V5ExactSearch.ShortCenter M q := V5ExactSearch.trajectory_short dim r hr src k hk.le
  have hRaw := (signed_inl r src).mp hy
  change V5ExactSearch.query r src q=.inl y at hRaw
  have accepted : V5ExactSearch.atCenter src q = y ∧ V5ExactSearch.Pass r q y.comparisons := by
    cases hc : V5ExactSearch.firstCut r q (V5ExactSearch.atCenter src q).comparisons with
    | some a => simp [V5ExactSearch.query,hc] at hRaw
    | none =>
      have he : V5ExactSearch.atCenter src q = y := by simpa [V5ExactSearch.query,hc] using hRaw
      exact ⟨he,by simpa only [he] using (V5ExactSearch.firstCut_none r q _).mp hc⟩
  have source : y=(src q hq).1 := by simpa [V5ExactSearch.atCenter,hq] using accepted.1.symm
  refine ⟨k,hk,y,iter,hit,hRaw,?_,hq,source,?_,accepted.2⟩
  · intro j hj
    obtain ⟨a,ha⟩ := prior j hj
    obtain ⟨b,hb,_⟩ := signed_inr r src ha
    exact ⟨b,hb⟩
  · rw [source]
    exact (src q hq).2

theorem search_correct_with_resident {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T W : ℕ) (resident : Mem → Prop) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (trial : Fragment) [trial.FixedAccess]
    (contract : ResidentShortTrial r src L base cap S I T W resident Hit trial)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (hr : ∀ i, 0 < r i) (geo : Geometry r src L)
    (work : Work D M L base cap S I) (wide : widthCap D M ≤ W)
    (m : Mem) (safe : Safe W m) (present : resident m) (stable : FollowsFrame S I resident)
    (entry : V5EllipsoidStepRAM.Addresses D M 0 L m) (quota : m.index ports.quota=horizon D M) :
    ∃ t, (fragment trial).Run (fun q => ratBits q ≤ W) m (cost D M T) t ∧
      V5EllipsoidLoopRAM.Frame S I m t ∧ resident t ∧ Result r src Hit t := by
  let N := horizon D M
  let U := stepCap D M+2
  let ready (k : ℕ) (s : Mem) := Ready r src L k s ∧ resident s
  let cut (k : ℕ) (a : Fin D → ℤ) (s : Mem) := Cut r src L base cap k a s ∧ resident s
  have free := loopFree work
  have protocol : V5EllipsoidLoopRAM.Protocol ports S I N T U W (signedAsk r src) ready cut Hit trial advance := by
    constructor
    · intro k hk s act rr hs
      have short : V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L s) := by
        rw [rr.1.2.2]
        exact V5ExactSearch.trajectory_short dim r hr src k hk.le
      obtain ⟨t, run, control, frame, reply⟩ := contract.call k hk s act rr.1 short rr.2 hs
      refine ⟨t, run, control, frame, ?_⟩
      cases answer : signedAsk r src k with
      | inl y => simpa only [V5EllipsoidLoopRAM.Reply, answer] using reply
      | inr a =>
        simp only [V5EllipsoidLoopRAM.Reply, answer] at reply ⊢
        exact ⟨reply.1, reply.2.1, reply.2.2, stable frame rr.2⟩
    · intro k hk a s ha _ act hc hs
      obtain ⟨t, run, control, frame, next⟩ := native_advance r src L base cap S I W dim geo work hr wide
        k hk a s ha act hc.1 hs
      have increment : V5EllipsoidLoopRAM.Frame S I t (t.putIndex ports.iter (k+1)) :=
        ⟨fun _ _ => rfl, fun j hj => Memory.putIndex_ne _ (free.outside j hj).1 _⟩
      exact ⟨t, run, control, frame, next, stable increment (stable frame hc.2)⟩
  obtain ⟨s, boot, frame, sq, init⟩ := seed_ready r src L base cap S I W dim work wide m safe entry quota
  have initialized := (V5EllipsoidLoopRAM.controlInit_correct ports S I N W s free boot.safe_end sq).2.2
  have start := stable initialized (stable frame present)
  obtain ⟨j,hj,y,hy⟩ := V5SignSearch.adaptive_search (α:=V5ExactSearch.Trial ι D K M C)
    dim nonempty r hr (query r src) (V5ExactSearch.query_sound r hr src)
  have hit : ∃ k < N, ∃ y, signedAsk r src k=.inl y := ⟨j,hj,y,(signed_inl r src).mpr hy⟩
  obtain ⟨t, run, outcome⟩ := V5EllipsoidLoopRAM.search_correct ports S I N T U W
    (V5EllipsoidLoopRAM.seedCost D) (signedAsk r src) ready cut Hit V5EllipsoidLoopRAM.seed trial advance
    protocol free m ⟨s, boot, frame, sq, init, start⟩ hit
  exact ⟨t, run, outcome.frame, stable outcome.frame present,
    result_of_hit r src dim hr Hit m t S I outcome⟩

theorem search_correct {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T W : ℕ) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (trial : Fragment) [trial.FixedAccess] (contract : ShortTrial r src L base cap S I T W Hit trial)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (hr : ∀ i, 0 < r i) (geo : Geometry r src L)
    (work : Work D M L base cap S I) (wide : widthCap D M ≤ W) (m : Mem) (safe : Safe W m)
    (entry : V5EllipsoidStepRAM.Addresses D M 0 L m) (quota : m.index ports.quota=horizon D M) :
    ∃ t, (fragment trial).Run (fun x : ℚ => ratBits x ≤ W) m (cost D M T) t ∧
      V5EllipsoidLoopRAM.Frame S I m t ∧ Result r src Hit t := by
  let N := horizon D M
  let U := stepCap D M+2
  have protocol : V5EllipsoidLoopRAM.Protocol ports S I N T U W (signedAsk r src) (Ready r src L)
      (Cut r src L base cap) Hit trial advance := by
    constructor
    · intro k hk s act rr hs
      have short : V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L s) := by
        rw [rr.2.2]
        exact V5ExactSearch.trajectory_short dim r hr src k hk.le
      exact contract.call k hk s act rr short hs
    · intro k hk a s ha _ act cut hs
      exact native_advance r src L base cap S I W dim geo work hr wide k hk a s ha act cut hs
  obtain ⟨j,hj,y,hy⟩ := V5SignSearch.adaptive_search (α:=V5ExactSearch.Trial ι D K M C)
    dim nonempty r hr (query r src) (V5ExactSearch.query_sound r hr src)
  have hit : ∃ k < N, ∃ y, signedAsk r src k=.inl y := ⟨j,hj,y,(signed_inl r src).mpr hy⟩
  obtain ⟨t,run,out⟩ := V5EllipsoidLoopRAM.search_correct ports S I N T U W (V5EllipsoidLoopRAM.seedCost D)
    (signedAsk r src) (Ready r src L) (Cut r src L base cap) Hit V5EllipsoidLoopRAM.seed trial advance
    protocol (loopFree work) m (seed_ready r src L base cap S I W dim work wide m safe entry quota) hit
  exact ⟨t,run,out.frame,result_of_hit r src dim hr Hit m t S I out⟩

theorem search_trace {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T W : ℕ) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (trial : Fragment) [trial.FixedAccess] (contract : ShortTrial r src L base cap S I T W Hit trial)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (hr : ∀ i, 0 < r i) (geo : Geometry r src L)
    (work : Work D M L base cap S I) (wide : widthCap D M ≤ W) (m : Mem) (safe : Safe W m)
    (entry : V5EllipsoidStepRAM.Addresses D M 0 L m) (quota : m.index ports.quota=horizon D M) :
    ∃ l ≤ cost D M T+1, ∃ tr : Fin (l+1) → State ℚ,
      Trace ((fragment trial).program 0) (m.atPC 0) l tr ∧
      (tr (Fin.last l)).output=some 0 ∧ (∀ i, scalarBound W (tr i)) ∧
      V5EllipsoidLoopRAM.Frame S I m (tr (Fin.last l)).memory ∧ Result r src Hit (tr (Fin.last l)).memory := by
  obtain ⟨t,run,frame,result⟩ := search_correct r src L base cap S I T W Hit trial contract dim
    nonempty hr geo work wide m safe entry quota
  obtain ⟨l,hl,tr,ht,halt,last,hs⟩ := Fragment.run_halt run 0
  exact ⟨l,hl,tr,ht,halt,hs,by rwa [last],by rwa [last]⟩

/-- The recorder can change during a short trial. The geometric seed and
advance use wider frames than the trial, so they preserve its current state. -/
theorem search_indexed {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ)
    (S I SG IG : Set ℕ) (T W : ℕ) (trial : Fragment) [trial.FixedAccess]
    (before after : ℕ → Mem → Prop) (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (hr : ∀ i, 0 < r i) (geo : Geometry r src L)
    (work : Work D M L base cap SG IG) (scalarSubset : S ⊆ SG) (indexSubset : I ⊆ IG)
    (wide : widthCap D M ≤ W) (m : Mem) (safe : Safe W m)
    (entry : V5EllipsoidStepRAM.Addresses D M 0 L m)
    (quota : m.index ports.quota=horizon D M)
    (first : ∀ s, V5EllipsoidLoopRAM.Frame SG IG m s → before 0 s)
    (retain : ∀ k s t, before k s → V5EllipsoidLoopRAM.Frame SG IG s t → before k t)
    (advanceState : ∀ k s, after k s → before (k+1) s)
    (calls : ∀ k < horizon D M, ∀ s, V5EllipsoidLoopRAM.Active ports (horizon D M) k s → Ready r src L k s →
      V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L s) → before k s → Safe W s →
      ∃ t, trial.Run (fun q : ℚ => ratBits q ≤ W) s T t ∧ V5EllipsoidLoopRAM.Active ports (horizon D M) k t ∧
        V5EllipsoidLoopRAM.Frame S I s t ∧
        V5EllipsoidLoopRAM.Reply ports (fun j a u => Cut r src L base cap j a u ∧ after j u)
          Hit k (signedAsk r src k) t) :
    ∃ t, (fragment trial).Run (fun q => ratBits q ≤ W) m (cost D M T) t ∧
      V5EllipsoidLoopRAM.Frame S I m t ∧ Result r src Hit t := by
  let N := horizon D M
  let U := stepCap D M+2
  let ready (k : ℕ) (s : Mem) := Ready r src L k s ∧ before k s
  let cut (k : ℕ) (a : Fin D → ℤ) (s : Mem) := Cut r src L base cap k a s ∧ after k s
  have shrink {s t : Mem} (h : V5EllipsoidLoopRAM.Frame SG IG s t) :
      V5EllipsoidLoopRAM.Frame S I s t :=
    ⟨fun j hj => h.scalar j (scalarSubset hj),fun j hj => h.index j (indexSubset hj)⟩
  have wideFree := loopFree work
  have free : V5EllipsoidLoopRAM.Free ports I :=
    ⟨wideFree.iter_stop,wideFree.iter_zero,wideFree.stop_zero,wideFree.quota_iter,wideFree.reply_zero,
      fun j hj => wideFree.outside j (indexSubset hj)⟩
  have protocol : V5EllipsoidLoopRAM.Protocol ports S I N T U W (signedAsk r src) ready cut Hit trial advance := by
    constructor
    · intro k hk s act rr hs
      have short : V5ExactSearch.ShortCenter M (V5EllipsoidStepRAM.center D L s) := by
        rw [rr.1.2.2]
        exact V5ExactSearch.trajectory_short dim r hr src k hk.le
      exact calls k hk s act rr.1 short rr.2 hs
    · intro k hk a s ha _ act hc hs
      obtain ⟨t, run, control, frame, next⟩ :=
        native_advance r src L base cap SG IG W dim geo work hr wide k hk a s ha act hc.1 hs
      have increment : V5EllipsoidLoopRAM.Frame SG IG t (t.putIndex ports.iter (k+1)) :=
        ⟨fun _ _ => rfl,fun j hj => Memory.putIndex_ne _ (wideFree.outside j hj).1 _⟩
      exact ⟨t,run,control,shrink frame,next,retain _ _ _ (retain _ _ _ (advanceState k s hc.2) frame) increment⟩
  obtain ⟨s,boot,frame,sq,init⟩ := seed_ready r src L base cap SG IG W dim work wide m safe entry quota
  have initialized := (V5EllipsoidLoopRAM.controlInit_correct ports SG IG N W s wideFree boot.safe_end sq).2.2
  have start := retain 0 _ _ (first s frame) initialized
  obtain ⟨j,hj,y,hy⟩ := V5SignSearch.adaptive_search (α:=V5ExactSearch.Trial ι D K M C)
    dim nonempty r hr (query r src) (V5ExactSearch.query_sound r hr src)
  have hit : ∃ k < N, ∃ y, signedAsk r src k=.inl y := ⟨j,hj,y,(signed_inl r src).mpr hy⟩
  obtain ⟨t,run,outcome⟩ := V5EllipsoidLoopRAM.search_correct ports S I N T U W
    (V5EllipsoidLoopRAM.seedCost D) (signedAsk r src) ready cut Hit V5EllipsoidLoopRAM.seed trial advance
    protocol free m ⟨s,boot,shrink frame,sq,init,start⟩ hit
  exact ⟨t,run,outcome.frame,result_of_hit r src dim hr Hit m t S I outcome⟩

end EF1FPO.V5EllipsoidNativeSearch
