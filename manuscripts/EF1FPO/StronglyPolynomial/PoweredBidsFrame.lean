import EF1FPO.StronglyPolynomial.PoweredDeleteRAM

/-! Save the two retained outer headers used as powered-bid cursors. The
existing builder, readout window, and scan semantics are reused. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PoweredBidsFrame
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate
abbrev Mem := Memory ℚ

def saved : List Boot.AddressOp := [.copy 740 38,.copy 742 41]
def restored : List Boot.AddressOp := [.copy 38 740,.copy 41 742]
def build : Fragment := (Fragment.ofBlock (Boot.program saved)).seq
  (V5PoweredBidsRAM.fragment.seq (.ofBlock (Boot.program restored)))

instance : build.FixedAccess := by unfold build; infer_instance

def reduced (A : Set ℕ) : Set ℕ := {j | j ∈ A ∧ j≠38 ∧ j≠41}

theorem build_correct {I : Instance} {Φ : ℚ} {W : I.Agent → ℚ} {D A : Set ℕ} {m : Mem}
    (P : ℚ → Prop) (safe : m.AllData P) (input : V5PoweredBidsRAM.Input I Φ W m)
    (arith : V5PoweredBidsRAM.Arithmetic P I Φ W)
    (kept : V5PoweredDeleteRAM.Keep I D (reduced A) m) (h740 : 740 ∉ A) (h742 : 742 ∉ A) :
    ∃ t, build.Run P m (V5PoweredBidsRAM.cost I+4) t ∧ V5CeilingPassRAM.Stable I D A m t ∧
      V5DeleteScanRAM.Window I Φ W (t.putIndex 29 (t.index 11)) ∧
      (∀ p, P (Φ*V5DeleteScanRAM.poweredBid I W p)) := by
  let a := Boot.applyOps saved m
  let A' : Set ℕ := reduced A ∪ {740,742}
  have es : (Fragment.ofBlock (Boot.program saved)).Run P m 2 a :=
    Fragment.Run.ofBlock (Boot.ops_spec P saved m safe)
  have ad : a.data=m.data := Boot.ops_data saved m
  have ai (j : ℕ) (h740 : j ≠ 740) (h742 : j ≠ 742) : a.index j=m.index j := by
    simp [a,saved,Boot.applyOps,Boot.AddressOp.apply,h740,h742]
  have aIn : V5PoweredBidsRAM.Input I Φ W a := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,input.nonnegative⟩
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.cols
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.rows
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.size
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.stop
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.high
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.valBeforeW
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.wBeforeBid
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.bidBeforeCol
    · simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.colBeforeMax
    · simpa only [ad] using input.zeroReg
    · simpa only [ad] using input.phiReg
    · intro p
      simpa [ad,a,saved,Boot.applyOps,Boot.AddressOp.apply,V5MaskRAM.cell] using input.values p
    · intro i
      simpa [ad,a,saved,Boot.applyOps,Boot.AddressOp.apply] using input.weights i
  have aKept : V5PoweredDeleteRAM.Keep I D A' a := by
    constructor
    · intro j hj
      rcases hj with hj | hj
      · exact kept.index j hj
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
        rcases hj with rfl|rfl <;>
          simp [V5PoweredDeleteRAM.keptIndex,V5PoweredBidsRAM.protectedIndex,V5DeleteScanRAM.protectedIndex]
    · intro j hj
      simpa [a,saved,Boot.applyOps,Boot.AddressOp.apply] using kept.data j hj
  obtain ⟨b,buildRun,frame,window,products⟩ := V5PoweredDeleteRAM.builder_run P es.safe_end aIn arith aKept
  let t := Boot.applyOps restored b
  have er : (Fragment.ofBlock (Boot.program restored)).Run P b 2 t :=
    Fragment.Run.ofBlock (Boot.ops_spec P restored b buildRun.safe_end)
  have td : t.data=b.data := Boot.ops_data restored b
  have ti (j : ℕ) (h38 : j ≠ 38) (h41 : j ≠ 41) : t.index j=b.index j := by
    simp [t,restored,Boot.applyOps,Boot.AddressOp.apply,h38,h41]
  have holdIndex (j : ℕ) (hj : V5CeilingPassRAM.staysIndex A j) : t.index j=m.index j := by
    by_cases h38 : j=38
    · subst j
      have stay : V5CeilingPassRAM.staysIndex A' 740 := .inl (.inr (by simp))
      simpa [t,restored,Boot.applyOps,Boot.AddressOp.apply,frame.index 740 stay,a,saved] 
    by_cases h41 : j=41
    · subst j
      have stay : V5CeilingPassRAM.staysIndex A' 742 := .inl (.inr (by simp))
      simpa [t,restored,Boot.applyOps,Boot.AddressOp.apply,frame.index 742 stay,a,saved]
    have hj' : V5CeilingPassRAM.staysIndex A' j := by
      rcases hj with ha | ha
      · exact .inl (.inl ⟨ha,h38,h41⟩)
      · exact .inr ha
    have hj0 : j ≠ 740 ∧ j ≠ 742 := by
      rcases hj with ha|ha
      · exact ⟨fun h => h740 (h ▸ ha),fun h => h742 (h ▸ ha)⟩
      · simp at ha
        omega
    exact (ti j h38 h41).trans ((frame.index j hj').trans (ai j hj0.1 hj0.2))
  have table (p : Pair I) : t.data (V5MaskRAM.cell I t p)=m.data (V5MaskRAM.cell I m p) := by
    simpa [V5MaskRAM.cell,td,ad,ti 11 (by decide) (by decide),ai 11 (by decide) (by decide)] using frame.table p
  let u := t.putIndex 29 (t.index 11)
  let v := b.putIndex 29 (b.index 11)
  have uv : u.data=v.data := td
  have ix (j : ℕ) (h38 : j ≠ 38) (h41 : j ≠ 41) (h29 : j ≠ 29) : u.index j=v.index j := by
    simpa only [u,v,Memory.putIndex_ne _ h29] using ti j h38 h41
  have routed : V5DeleteScanRAM.Window I Φ W u := by
    have a11 := ix 11 (by decide) (by decide) (by decide)
    have a30 := ix 30 (by decide) (by decide) (by decide)
    have a31 := ix 31 (by decide) (by decide) (by decide)
    refine ⟨?_,?_,by simp [u],?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [ix 24 (by decide) (by decide) (by decide)] using window.stop
    · simpa only [ix 28 (by decide) (by decide) (by decide)] using window.size
    · simpa only [a11] using window.valHigh
    · simpa only [a30] using window.bidHigh
    · simpa only [a31] using window.maxHigh
    · simpa only [uv] using window.zeroReg
    · simpa only [uv] using window.phiReg
    · intro p
      simpa only [uv,V5MaskRAM.cell,a11] using window.valuation p
    · intro p
      simpa only [uv,a30] using window.bids p
    · intro p
      simpa only [uv,a31] using window.maxima p
  have run : build.Run P m (V5PoweredBidsRAM.cost I+4) t := by
    have out := es.seq (buildRun.seq er)
    change build.Run P m (2+(V5PoweredBidsRAM.cost I+2)) t at out
    rwa [show 2+(V5PoweredBidsRAM.cost I+2)=V5PoweredBidsRAM.cost I+4 by omega] at out
  exact ⟨t,run,⟨table,holdIndex,fun j hj => (congrFun td j).trans ((frame.data j hj).trans (congrFun ad j)),
    (congrFun td 7).trans (frame.zero.trans (congrFun ad 7))⟩,routed,products⟩

structure Solved {I : Instance} {mode : Bool} (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ)
    (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ) (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (solver : Fragment) : Prop where
  run : ∀ s w m, Invariant P s w → R m → m.AllData safe → m.data 7=0 →
    V5MaskRAM.Rep P.prepared s m → m.index 24=0 →
    let J := working P.prepared s
    let Φ := (V5ForestBuild.factors J).phi
    let W := grid J (V5CeilingPassRAM.center endpoints J) Φ
    1 < Φ → m.data 6=Φ → (∀ i : J.Agent, m.data (weight i.val)=V5CeilingPassRAM.center endpoints J i) →
    ∃ t, solver.Run safe m C t ∧ V5CeilingPassRAM.Stable J D A m t ∧
      V5PoweredBidsRAM.Input J Φ W t ∧ V5PoweredBidsRAM.Arithmetic safe J Φ W ∧
      V5PoweredDeleteRAM.Keep J D (reduced A) t

theorem grid_spec {I : Instance} {mode : Bool} (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ)
    (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ) (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (solver : Fragment) (solved : Solved P weight D A R safe C endpoints grid solver)
    (h740 : 740 ∉ A) (h742 : 742 ∉ A) :
    V5CeilingPassRAM.GridSpec P weight D A R safe (C+(V5PoweredBidsRAM.cost P.prepared+4)) endpoints grid
      (solver.seq build) := by
  constructor
  intro s w m hw ready hs hz represented stopAt
  dsimp only
  intro high phi weights
  obtain ⟨t,setup,stable,input,arith,keep⟩ := solved.run s w m hw ready hs hz represented stopAt high phi weights
  obtain ⟨out,run,frame,window,products⟩ := build_correct safe setup.safe_end input arith keep h740 h742
  refine ⟨out,setup.seq run,?_,window,products⟩
  exact ⟨fun p => (frame.table p).trans (stable.table p),
    fun j hj => (frame.index j hj).trans (stable.index j hj),
    fun j hj => (frame.data j hj).trans (stable.data j hj),frame.zero.trans stable.zero⟩

end EF1FPO.StronglyPolynomial.PoweredBidsFrame
