import EF1FPO.StronglyPolynomial.EndpointService
import EF1FPO.StronglyPolynomial.StrictCallFrame
import EF1FPO.StronglyPolynomial.CeilingTerminalRAM
import EF1FPO.StronglyPolynomial.ParametricBudgetRAM

/-! Assemble the ordinary solver, the public ordinal budget, and the endpoint
and center tapes used by the ceiling pass. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.EndpointPass

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate (Invariant Mask Pair working)
open V5Parametric (Tree)
open V5ParametricBracket (Ordinary)
open V5ParametricBracketRAM (Safe Scratch)
open V5CeilingPassRAM (EndpointSpec Stable staysIndex)

abbrev Mem := Memory ℚ

def bracket : V5ParametricBracketRAM.Layout := StrictCallFrame.bracket
def root : V5EndpointRAM.Layout := ⟨bracket, 246, 8, 46, 244⟩
def terminal : V5CeilingTerminalRAM.Layout := ⟨13, 46, 45, 8, 248, 20⟩
def stride : V5CeilingTerminalRAM.Strides := ⟨1, 1, 1⟩
def budgetPorts : V5ParametricBudgetRAM.Ports 512 := ⟨8, 6, 502⟩

def backupHeader : Block := .seq (.op (.addrCopy StrictCallFrame.backupPointer 46))
  (.forRange 488 8 (.op (.incr StrictCallFrame.backupPointer StrictCallFrame.backupPointer)))

structure BackupAt (n : ℕ) (s t : Mem) : Prop where
  place : t.index StrictCallFrame.backupPointer = s.index 46 + n
  data : t.data = s.data
  frame : ∀ j, j ≠ StrictCallFrame.backupPointer → j ≠ 488 → t.index j = s.index j

def finish (oracle : Fragment) : Fragment :=
  (V5EndpointRAM.fragment root oracle).seq (V5CeilingTerminalRAM.fragment terminal stride)

def fragment (oracle : Fragment) (C e : ℕ) : Fragment :=
  (Fragment.ofBlock backupHeader).seq
    ((V5ParametricBudgetRAM.fragment budgetPorts C e).seq (finish oracle))

noncomputable def time (C e : ℕ) : Polynomial ℕ :=
  let D := V5ParametricBudgetRAM.ordinalPoly C e
  V5ParametricBudgetRAM.setupPoly budgetPorts C e + Polynomial.C 11 +
    Polynomial.X * (D * (Polynomial.C 2 * D + Polynomial.C 40) + Polynomial.C 29)

structure Placement (J : Instance) (S : Scratch) (D A : Set ℕ) (m : Mem) : Prop where
  bracket : V5EndpointRAM.Placement root S J.n m
  rhoHigh : 24 ≤ m.index 13
  rhoBeforeWeight : m.index 13 + J.n ≤ m.index 45
  rootAfterWeight : m.index 46 = m.index 45 + J.n
  maskBeforeWeight : m.index 11 + J.n * J.m ≤ m.index 45
  maskHigh : 24 ≤ m.index 11
  terminalData : ∀ j ∈ D, 24 ≤ j ∧ j < m.index 45
  terminalIndex : ∀ j, staysIndex A j → V5CeilingTerminalRAM.indexFree terminal j
  readRho : ∀ i : J.Agent, ¬ V5EndpointRAM.DataWrite root S J.n m (m.index 13+i.val)
  readMask : ∀ p : Pair J, ¬ V5EndpointRAM.DataWrite root S J.n m (V5MaskRAM.cell J m p)
  readData : ∀ j ∈ D, ¬ V5EndpointRAM.DataWrite root S J.n m j
  readIndex : ∀ j, staysIndex A j → ¬ V5EndpointRAM.IndexWrite root S j
  preserveBase : ¬ V5EndpointRAM.IndexWrite root S 45
  preservePhi : ¬ V5EndpointRAM.DataWrite root S J.n m 6
  preserveZero : ¬ V5EndpointRAM.DataWrite root S J.n m 7

variable {I : Instance} {mode : Bool}

/-- The exact decision is the remaining callback. This contract requires only
its existing per-agent chronology and ordinary memory execution specification. -/
structure Supply (P : Preparation I mode) (s : Mask P.prepared) (m : Mem) (D A : Set ℕ)
    (W C : ℕ) (oracle : Fragment) (endpoints : V5CeilingStep.Endpoints) where
  scratch : Scratch
  H : ℕ
  ordinary : Fin P.prepared.n → Ordinary
  tree : Fin P.prepared.n → Tree
  place : Placement (working P.prepared s) scratch D A m
  width : 4*H+7 ≤ W
  service : let J := working P.prepared s
    V5EndpointRAM.Service root scratch J.n W H C C oracle m
      (fun i => (endpoints J (V5ForestBuild.factors J) i : ℝ)) ordinary tree
  products : let J := working P.prepared s
    ∀ i : J.Agent, ratBits (V5CeilingPassRAM.center endpoints J i) ≤ W

def Supplier (P : Preparation I mode) (D A : Set ℕ) (R : Mem → Prop)
    (W C e : ℕ) (oracle : Fragment) (endpoints : V5CeilingStep.Endpoints) : Prop :=
  (∀ j, staysIndex A j → j < 512 ∧ j ≠ 502 ∧ j ≠ StrictCallFrame.backupPointer ∧ j ≠ 488) ∧
  ∀ s w m u t, Invariant P s w → R m → Safe W m → m.data 7 = 0 →
    let J := working P.prepared s
    let f := V5ForestBuild.factors J
    V5ImbalanceRAM.Input f m → m.data 6 = f.phi →
    BackupAt J.n m u → V5ParametricBudgetRAM.Ready budgetPorts C e J.n J.m u t →
    Nonempty (Supply P s t D A W (V5ParametricBudgetRAM.D0 C e J.n J.m) oracle endpoints)

instance finish_fixedAccess (oracle : Fragment) [oracle.FixedAccess] : (finish oracle).FixedAccess := by
  unfold finish
  infer_instance

instance fragment_fixedAccess (oracle : Fragment) [oracle.FixedAccess] (C e : ℕ) :
    (fragment oracle C e).FixedAccess := by
  unfold fragment
  letI := V5ParametricBudgetRAM.fixedAccess budgetPorts C e
  infer_instance

theorem backup_run (n W : ℕ) (s : Mem) (hs : Safe W s) (rows : s.index 8 = n) :
    ∃ t, Block.Eval (Safe W) backupHeader s (4*n+3) t ∧ BackupAt n s t := by
  let p := StrictCallFrame.backupPointer
  let u := s.putIndex p (s.index 46)
  have hu : Safe W u := hs.putIndex _ _
  have cp := Block.Eval.op_addrCopy (safe := Safe W) s p 46 hs hu
  let Inv (i : ℕ) (m : Mem) := BackupAt i s m ∧ m.index 488 = i
  have start : Inv 0 (u.putIndex 488 0) := by
    refine ⟨⟨?_,rfl,?_⟩, by simp⟩
    · simp [u,p,StrictCallFrame.backupPointer]
    · intro j hj hp
      simp [u,hj,hp,p]
  obtain ⟨t,run,ready⟩ := Block.Eval.forRange_invariant_exact (safe := Safe W)
    (body := .op (.incr p p)) 488 8 n 1 Inv u hu start (by
      intro i m hm
      exact ⟨by rw [Safe,Memory.AllData,hm.1.data]; exact hs,hm.2,
        (hm.1.frame 8 (by decide) (by decide)).trans rows⟩) (by
      intro i hi m hm
      have hmSafe : Safe W m := by
        intro a
        rw [hm.1.data]
        exact hs a
      let q := m.putIndex p (m.index p+1)
      have hq : Safe W q := hmSafe.putIndex _ _
      refine ⟨q,Block.Eval.op_incr m _ _ hmSafe hq,⟨?_,hm.1.data,?_⟩,?_⟩
      · have eq : m.index 484 = s.index 46 + i := hm.1.place
        simp [q,p,StrictCallFrame.backupPointer,eq,Nat.add_assoc]
      · intro j hj hp
        simpa [q,hj,hp,p] using hm.1.frame j hj hp
      · simp [q,p,StrictCallFrame.backupPointer,hm.2])
  refine ⟨t,?_,ready.1⟩
  have hc : 1+(n*(1+3)+2) = 4*n+3 := by omega
  simpa [backupHeader,p,hc] using cp.seq run

private theorem terminal_index_point {J : Instance} {S : Scratch} {D A : Set ℕ} {s t : Mem}
    (place : Placement J S D A s) (h : V5EndpointRAM.Frame root S J.n s t) :
    t.index 13 = s.index 13 ∧ t.index 45 = s.index 45 ∧ t.index 46 = s.index 46 ∧ t.index 11 = s.index 11 :=
  ⟨h.index_eq _ (place.readIndex _ (by simp [staysIndex])),
    h.index_eq _ place.preserveBase, h.index_eq _ place.bracket.rootBase,
    h.index_eq _ (place.readIndex _ (by simp [staysIndex]))⟩

private theorem before_weights {s : Mem} {J : Instance} {j : ℕ}
    (hlo : j ≠ 20 ∧ j ≠ 21) (hhi : j < s.index 45) :
    V5CeilingTerminalRAM.dataFree terminal stride s J.n j := by
  exact ⟨hlo, fun i eq => by
    change j = s.index 45 + 1 * i.val at eq
    omega⟩

private theorem terminal_placement {J : Instance} {S : Scratch} {D A : Set ℕ} {s t : Mem}
    (place : Placement J S D A s) (h : V5EndpointRAM.Frame root S J.n s t) (rows : s.index 8 = J.n) :
    V5CeilingTerminalRAM.Aligned terminal stride t J.n := by
  obtain ⟨h13,h45,h46,_⟩ := terminal_index_point place h
  have count := (h.index_eq 8 (place.readIndex _ (by simp [staysIndex]))).trans rows
  refine ⟨by unfold V5CeilingTerminalRAM.indexFree; decide,
    by unfold V5CeilingTerminalRAM.indexFree; decide,
    by unfold V5CeilingTerminalRAM.indexFree; decide,
    by unfold V5CeilingTerminalRAM.indexFree; decide,count,?_,?_,?_,?_⟩
  · intro i
    apply before_weights
    · change t.index 13 + 1 * i.val ≠ 20 ∧ t.index 13 + 1 * i.val ≠ 21
      have lower := place.rhoHigh
      omega
    · change t.index 13 + 1 * i.val < t.index 45
      have high := place.rhoBeforeWeight
      omega
  · intro i
    simp only [V5CeilingTerminalRAM.dataFree,V5CeilingTerminalRAM.scratchFree,
      V5CeilingTerminalRAM.rootCell,V5CeilingTerminalRAM.weightCell,V5CeilingTerminalRAM.tmp,terminal,stride,one_mul,h45,h46]
    have lower := place.rhoHigh
    have high := place.rhoBeforeWeight
    have shift := place.rootAfterWeight
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro a
    have := a.isLt
    omega
  · intro i
    change t.index 45 + 1 * i.val ≠ 20 ∧ t.index 45 + 1 * i.val ≠ 21
    have lower := place.rhoHigh
    have high := place.rhoBeforeWeight
    omega
  · intro i j eq
    apply Fin.ext
    change t.index 45 + 1 * i.val = t.index 45 + 1 * j.val at eq
    omega

theorem centers_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (s : Mask P.prepared) (w : I.Weights) (inv : Invariant P s w) (m : Mem) (D A : Set ℕ)
    (W C : ℕ) (oracle : Fragment) (endpoints : V5CeilingStep.Endpoints)
    (supply : Supply P s m D A W C oracle endpoints) (safe : Safe W m)
    (limit : m.index bracket.limit = C) :
    let J := working P.prepared s
    V5ImbalanceRAM.Input (V5ForestBuild.factors J) m →
    ∃ t, (finish oracle).Run (fun q => ratBits q ≤ W) m
        (V5EndpointRAM.cost J.n C C + V5CeilingTerminalRAM.cost stride J.n) t ∧
      Stable J D A m t ∧ t.data 6 = m.data 6 ∧
      ∀ i : J.Agent, t.data (m.index 45+i.val) = V5CeilingPassRAM.center endpoints J i := by
  dsimp only
  intro input
  let J := working P.prepared s
  let f := V5ForestBuild.factors J
  let T := endpoints J f
  have place : Placement J supply.scratch D A m := supply.place
  obtain ⟨u, run, hframe, _, rootOut⟩ := V5EndpointRAM.endpoint_run root supply.scratch J.n W supply.H C C oracle
    m (fun i => (T i : ℝ)) supply.ordinary supply.tree place.bracket supply.service safe input.rows limit supply.width
  obtain ⟨h13,h45,h46,h11⟩ := terminal_index_point place hframe
  have rhos (i : J.Agent) : u.data (V5CeilingTerminalRAM.rhoCell terminal stride u i.val) = f.rho i := by
    obtain ⟨g, val, _⟩ := V5CeilingStep.privateGoods P hP inv i
    have pos : 0 < J.v i g := by rw [val]; norm_num
    change u.data (u.index 13+1*i.val) = f.rho i
    rw [one_mul, h13, hframe.data_eq _ (place.readRho i)]
    exact input.rho i g pos
  have roots (i : J.Agent) : u.data (V5CeilingTerminalRAM.rootCell terminal stride u i.val) = T i := by
    have e := rootOut i
    change (u.data (m.index 46+i.val) : ℝ) = (T i : ℝ) at e
    change u.data (u.index 46+1*i.val) = T i
    rw [one_mul,h46]
    exact_mod_cast e
  obtain ⟨t, finishRun, read⟩ := V5CeilingTerminalRAM.zip_run terminal stride u (fun q => ratBits q ≤ W)
    (terminal_placement place hframe input.rows) run.safe_end f.rho T rhos roots supply.products
  have index (j : ℕ) (hj : staysIndex A j) : t.index j = m.index j :=
    (read.indexFrame _ (place.terminalIndex j hj)).trans (hframe.index_eq _ (place.readIndex j hj))
  have data (j : ℕ) (hlo : j ≠ 20 ∧ j ≠ 21) (hhi : j < m.index 45)
      (hf : ¬ V5EndpointRAM.DataWrite root supply.scratch J.n m j) : t.data j = m.data j :=
    (read.dataFrame _ (before_weights hlo (h45.symm ▸ hhi))).trans (hframe.data_eq _ hf)
  have base : t.index 11 = m.index 11 := index _ (by simp [staysIndex])
  have weightHigh : 24 ≤ m.index 45 := by
    have h₁ := place.rhoHigh
    have h₂ := place.rhoBeforeWeight
    omega
  refine ⟨t, run.seq finishRun, ⟨?_,index,?_,data 7 (by decide) (by omega) place.preserveZero⟩,
    data 6 (by decide) (by omega) place.preservePhi,?_⟩
  · rintro ⟨i,g⟩
    change t.data (t.index 11+i.val*J.m+g.val) = m.data (m.index 11+i.val*J.m+g.val)
    rw [base]
    have gLt : g.val < J.m := g.isLt
    have high := place.maskHigh
    have bound := place.maskBeforeWeight
    have entry : i.val * J.m + g.val < J.n * J.m := by
      calc
        i.val * J.m + g.val < (i.val + 1) * J.m := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ J.n * J.m := Nat.mul_le_mul_right _ i.isLt
    exact data _ (by omega) (by omega) (place.readMask (i,g))
  · intro j hj
    obtain ⟨hlo,hhi⟩ := place.terminalData j hj
    exact data _ (by omega) hhi (place.readData j hj)
  · intro i
    simpa [V5CeilingTerminalRAM.weightCell,terminal,stride,h45,V5CeilingPassRAM.center,f,T] using read.weights i

private theorem budget (C e n m : ℕ) :
    (4*n+3) + ((V5ParametricBudgetRAM.setupPoly budgetPorts C e).eval (n+m) +
      (V5EndpointRAM.cost n (V5ParametricBudgetRAM.D0 C e n m) (V5ParametricBudgetRAM.D0 C e n m) +
        V5CeilingTerminalRAM.cost stride n)) ≤ (time C e).eval (n+m) := by
  let d := V5ParametricBudgetRAM.D0 C e n m
  let c := (V5ParametricBudgetRAM.setupPoly budgetPorts C e).eval (n+m)
  calc
    _ = c + 11 + n * (d * (2*d+40)+29) := by
      change (4*n+3) + (c + (V5EndpointRAM.cost n d d + V5CeilingTerminalRAM.cost stride n)) = _
      simp [V5EndpointRAM.cost,V5ParametricBracketRAM.cost,V5CeilingTerminalRAM.cost,stride]
      ring
    _ ≤ c + 11 + (n+m) * (d * (2*d+40)+29) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    _ = _ := by
      simp [time,c,d,V5ParametricBudgetRAM.ordinalPoly,V5ParametricBudgetRAM.D0,RAM.polyBound]

theorem input_frame {J : Instance} {f : V5Forest.Factors J} {m t : Mem}
    (data : t.data = m.data) (at6 : t.index 6 = m.index 6) (at8 : t.index 8 = m.index 8)
    (at10 : t.index 10 = m.index 10) (at11 : t.index 11 = m.index 11) (at13 : t.index 13 = m.index 13)
    (input : V5ImbalanceRAM.Input f m) : V5ImbalanceRAM.Input f t :=
  ⟨at6.trans input.cols,at8.trans input.rows,at11.symm ▸ input.valHigh,at13.symm ▸ input.rhoHigh,
    at10.symm ▸ input.kappaHigh,
    fun i g => by simpa only [data,at11] using input.vals i g,
    fun i g h => by simpa only [data,at13] using input.rho i g h,
    fun i g h => by simpa only [data,at10] using input.kappa i g h⟩


theorem endpoint_spec (P : Preparation I mode) (hP : P.IsPreparation) (D A : Set ℕ)
    (R : Mem → Prop) (W C e : ℕ) (oracle : Fragment)
    (endpoints : V5CeilingStep.Endpoints) (weight : ℕ → ℕ)
    (weightBase : ∀ m, R m → ∀ i : P.prepared.Agent, weight i.val = m.index 45+i.val)
    (protectedBase : 45 ∈ A)
    (supplier : Supplier P D A R W C e oracle endpoints) :
    EndpointSpec P weight D A R (fun q => ratBits q ≤ W) ((time C e).eval (P.prepared.n+P.prepared.m))
      endpoints (fragment oracle C e) := by
  constructor
  intro s w m inv hr hs hz
  dsimp only
  intro input phi
  let J := working P.prepared s
  obtain ⟨b,reserve,backup⟩ := backup_run J.n W m hs input.rows
  have bInput := input_frame backup.data (backup.frame 6 (by decide) (by decide))
    (backup.frame 8 (by decide) (by decide)) (backup.frame 10 (by decide) (by decide))
    (backup.frame 11 (by decide) (by decide)) (backup.frame 13 (by decide) (by decide)) input
  obtain ⟨u, setup, ready⟩ := V5ParametricBudgetRAM.run_setup budgetPorts C e J.n J.m
    ⟨by decide,by decide,by decide⟩ b (fun q => ratBits q ≤ W) reserve.safe_end bInput.rows bInput.cols
  obtain ⟨supp⟩ := supplier.2 s w m b u inv hr hs hz input phi backup ready
  have uInput := input_frame ready.data (ready.lowFrame 6 (by decide)) (ready.lowFrame 8 (by decide))
    (ready.lowFrame 10 (by decide)) (ready.lowFrame 11 (by decide)) (ready.lowFrame 13 (by decide)) bInput
  obtain ⟨t, main, stable, endPhi, values⟩ := centers_correct P hP s w inv u D A W
    (V5ParametricBudgetRAM.D0 C e J.n J.m) oracle endpoints supp setup.safe_end ready.ordinal uInput
  have keep (j : ℕ) (hj : staysIndex A j) : u.index j = m.index j := by
    obtain ⟨small, diff, ptr, cur⟩ := supplier.1 j hj
    exact (ready.lowFrame ⟨j,small⟩ (fun e => diff (congrArg Fin.val e))).trans (backup.frame _ ptr cur)
  have mask : u.index 11 = m.index 11 := keep _ (by simp [staysIndex])
  have sameData : u.data = m.data := ready.data.trans backup.data
  refine ⟨t, ((Fragment.Run.ofBlock reserve).seq (setup.seq main)).mono (budget C e J.n J.m),
    ⟨?_,?_,?_,?_⟩, ?_, ?_⟩
  · intro p
    simpa only [V5MaskRAM.cell,mask,sameData] using stable.table p
  · intro j hj
    exact (stable.index j hj).trans (keep j hj)
  · intro j hj
    simpa only [sameData] using stable.data j hj
  · simpa only [sameData] using stable.zero
  · exact endPhi.trans (by simpa only [sameData] using phi)
  · intro i
    rw [weightBase m hr i, ← keep 45 (.inl protectedBase)]
    exact values i

end EF1FPO.StronglyPolynomial.EndpointPass
