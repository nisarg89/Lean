import EF1FPO.StronglyPolynomial.CeilingPassRAM
import EF1FPO.StronglyPolynomial.PoweredBidsRAM
import EF1FPO.StronglyPolynomial.CeilingSize

/-! Post-grid integration contract. Reuse `build_correct` and `scan_correct`
for the actual native kernels, `candidate_correct` to rule out no-match at
`1 < Φ`, and the audited `Scalars` height fields. `GridSpec` consumes only
builder output: the existing pass already routes and scans. The separate
branch executes the supplied native solver and returns its deletion pointer;
there is no solver implementation or mask mutation in this module. -/

set_option autoImplicit false
namespace EF1FPO.V5PoweredDeleteRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Eliminate
abbrev Mem := Memory ℚ

def keptIndex (j : ℕ) : Prop :=
  V5PoweredBidsRAM.protectedIndex j ∧ V5DeleteScanRAM.protectedIndex j

structure Keep (I : Instance) (D A : Set ℕ) (m : Mem) : Prop where
  index : ∀ j ∈ A, keptIndex j
  data : ∀ j ∈ D, 3 ≤ j ∧ V5PoweredBidsRAM.outside (m.index 30) (I.n * I.m) j ∧
    V5PoweredBidsRAM.outside (m.index 33) I.m j ∧
    V5PoweredBidsRAM.outside (m.index 31) (I.n * I.m) j

def fragment : Fragment := .seq V5PoweredBidsRAM.fragment
  (.seq V5CeilingPassRAM.route V5DeleteScanRAM.fragment)

def branch (solver : Fragment) : Fragment :=
  .branch (.scalarLT 0 6) (.seq solver fragment) V5CeilingPassRAM.stop

def cost (I : Instance) : ℕ := V5PoweredBidsRAM.cost I + (1 + V5DeleteScanRAM.cost I)
def branchCost (I : Instance) (C : ℕ) : ℕ := 1 + (C + cost I) + 1

variable {I : Instance} {mode : Bool}

structure SolvedGrid (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ)
    (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ) (endpoints : V5CeilingStep.Endpoints)
    (grid : V5CeilingStep.PoweredGrid) (solver : Fragment) : Prop where
  run : ∀ s w m, Invariant P s w → R m → m.AllData safe → m.data 7 = 0 →
    let J := working P.prepared s
    let Φ := (V5ForestBuild.factors J).phi
    let W := grid J (V5CeilingPassRAM.center endpoints J) Φ
    1 < Φ → m.data 6 = Φ → (∀ i : J.Agent, m.data (weight i.val) = V5CeilingPassRAM.center endpoints J i) →
    ∃ t, solver.Run safe m C t ∧ V5CeilingPassRAM.Stable J D A m t ∧
      V5PoweredBidsRAM.Input J Φ W t ∧ V5PoweredBidsRAM.Arithmetic safe J Φ W ∧ Keep J D A t

instance fragment_fixedAccess : fragment.FixedAccess := by
  unfold fragment V5CeilingPassRAM.route
  infer_instance

instance branch_fixedAccess (solver : Fragment) [solver.FixedAccess] : (branch solver).FixedAccess := by
  unfold branch V5CeilingPassRAM.stop
  infer_instance

theorem cost_bound (I : Instance) : cost I ≤ RAM.polyBound 100 3 (I.n + I.m) := by
  let d := I.n + I.m + 1
  have hd : 0 < d := by omega
  have h2 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by decide)
  have h3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have hm : I.n * I.m ≤ d ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hb : V5PoweredBidsRAM.cost I ≤ 64 * d ^ 3 := V5PoweredBidsRAM.cost_bound I
  have hs : V5DeleteScanRAM.cost I ≤ d ^ 2 * 17 + 3 := by
    unfold V5DeleteScanRAM.cost
    exact Nat.add_le_add_right (Nat.mul_le_mul_right 17 hm) 3
  change cost I ≤ 100 * d ^ 3
  unfold cost
  omega

private theorem protected_stays {I : Instance} {D A : Set ℕ} {m : Mem} (keep : Keep I D A m)
    (j : ℕ) (hj : V5CeilingPassRAM.staysIndex A j) : keptIndex j := by
  rcases hj with h | h
  · exact keep.index j h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [keptIndex, V5PoweredBidsRAM.protectedIndex, V5DeleteScanRAM.protectedIndex]

private theorem stable_trans {I : Instance} {D A : Set ℕ} {m t u : Mem}
    (f : V5CeilingPassRAM.Stable I D A m t) (g : V5CeilingPassRAM.Stable I D A t u) :
    V5CeilingPassRAM.Stable I D A m u :=
  ⟨fun p => (g.table p).trans (f.table p), fun j hj => (g.index j hj).trans (f.index j hj),
    fun j hj => (g.data j hj).trans (f.data j hj), g.zero.trans f.zero⟩

private theorem rank_lt (I : Instance) (p : Pair I) : p.1.val * I.m + p.2.val < I.n * I.m := by
  calc
    _ < p.1.val * I.m + I.m := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val + 1) * I.m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ p.1.isLt

theorem builder_run {Φ : ℚ} {W : I.Agent → ℚ} {D A : Set ℕ} {m : Mem}
    (safe : ℚ → Prop) (hs : m.AllData safe) (input : V5PoweredBidsRAM.Input I Φ W m)
    (arith : V5PoweredBidsRAM.Arithmetic safe I Φ W) (keep : Keep I D A m) :
    ∃ t, V5PoweredBidsRAM.fragment.Run safe m (V5PoweredBidsRAM.cost I) t ∧
      V5CeilingPassRAM.Stable I D A m t ∧
      V5DeleteScanRAM.Window I Φ W (t.putIndex 29 (t.index 11)) ∧
      ∀ p, safe (Φ * V5DeleteScanRAM.poweredBid I W p) := by
  obtain ⟨t, _, run, window, products, fd, fi⟩ := V5PoweredBidsRAM.build_correct safe hs input arith
  have hhigh := input.high
  have hv := input.valBeforeW
  have hw := input.wBeforeBid
  have hb := input.bidBeforeCol
  have hc := input.colBeforeMax
  have hi := fi 11 (by simp [V5PoweredBidsRAM.protectedIndex])
  refine ⟨t, run, ⟨?_, fun j hj => fi j (protected_stays keep j hj).1, ?_, ?_⟩, window, products⟩
  · intro p
    have he : V5MaskRAM.cell I t p = V5MaskRAM.cell I m p := by simp [V5MaskRAM.cell, hi]
    rw [he]
    have hcell : V5MaskRAM.cell I m p < m.index 32 := by
      unfold V5MaskRAM.cell
      have hr := rank_lt I p
      omega
    have h3 : 3 ≤ V5MaskRAM.cell I m p := by unfold V5MaskRAM.cell; omega
    exact fd _ h3 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · intro j hj
    obtain ⟨h3, b, c, m⟩ := keep.data j hj
    exact fd j h3 b c m
  · exact fd _ (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

theorem scan_run {Φ : ℚ} {W : I.Agent → ℚ} {D A : Set ℕ} {m : Mem}
    (safe : ℚ → Prop) (hs : m.AllData safe) (input : V5PoweredBidsRAM.Input I Φ W m)
    (arith : V5PoweredBidsRAM.Arithmetic safe I Φ W) (keep : Keep I D A m) :
    ∃ out, fragment.Run safe m (cost I) out ∧ V5CeilingPassRAM.Stable I D A m out ∧
      V5DeleteScanRAM.Selected I out (V5Forest.poweredScan I Φ W) := by
  obtain ⟨t, built, bt, window, products⟩ := builder_run safe hs input arith keep
  let u := t.putIndex 29 (t.index 11)
  have ts : t.AllData safe := built.safe_end
  have route : V5CeilingPassRAM.route.Run safe t 1 u := Fragment.Run.ofBlock
    (Block.Eval.op_addrCopy t 29 11 ts (ts.putIndex 29 _))
  have stRoute : V5CeilingPassRAM.Stable I D A t u := by
    refine ⟨?_, ?_, fun _ _ => rfl, rfl⟩
    · intro r
      simp [V5MaskRAM.cell, u]
    · intro j hj
      exact Memory.putIndex_ne t (protected_stays keep j hj).2.2.2.2.1 (t.index 11)
  obtain ⟨_, _, out, _, scan, selected, fd, fi⟩ := V5DeleteScanRAM.scan_correct safe route.safe_end window products
  have stScan : V5CeilingPassRAM.Stable I D A u out := by
    refine ⟨?_, fun j hj => fi j (protected_stays keep j hj).2,
      fun j hj => fd j (keep.data j hj).1, fd 7 (by decide)⟩
    intro p
    have h11 := fi 11 (by simp [V5DeleteScanRAM.protectedIndex])
    have he : V5MaskRAM.cell I out p = V5MaskRAM.cell I u p := by simp [V5MaskRAM.cell, h11]
    rw [he]
    have high : 3 ≤ u.index 11 := window.valHigh
    exact fd _ (by unfold V5MaskRAM.cell; omega)
  exact ⟨out, built.seq (route.seq scan), stable_trans (stable_trans bt stRoute) stScan, selected⟩

theorem gridSpec (P : Preparation I mode) (weight : ℕ → ℕ) (D A : Set ℕ) (R : Mem → Prop)
    (safe : ℚ → Prop) (C : ℕ) (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (solver : Fragment) (solved : SolvedGrid P weight D A R safe C endpoints grid solver) :
    V5CeilingPassRAM.GridSpec P weight D A R safe (C + V5PoweredBidsRAM.cost P.prepared)
      endpoints grid (.seq solver V5PoweredBidsRAM.fragment) := by
  constructor
  intro s w m hw ready hs zeroReg _ _
  dsimp only
  intro high phi weights
  obtain ⟨t, pre, frame, input, arith, keep⟩ := solved.run s w m hw ready hs zeroReg high phi weights
  obtain ⟨out, run, st, window, products⟩ := builder_run safe pre.safe_end input arith keep
  exact ⟨out, pre.seq run, stable_trans frame st, window, products⟩

theorem branch_run (P : Preparation I mode) (hp : P.IsPreparation) (weight : ℕ → ℕ)
    (D A : Set ℕ) (R : Mem → Prop) (safe : ℚ → Prop) (C : ℕ)
    (endpoints : V5CeilingStep.Endpoints) (grid : V5CeilingStep.PoweredGrid)
    (he : V5CeilingStep.EndpointSound endpoints) (hg : V5CeilingStep.GridSound grid)
    (solver : Fragment) (solved : SolvedGrid P weight D A R safe C endpoints grid solver)
    (s : Mask P.prepared) (w : I.Weights) (m : Mem) (hw : Invariant P s w)
    (ready : R m) (hs : m.AllData safe) (zeroReg : m.data 7 = 0) (pivot : m.data 0 = 1) :
    let J := working P.prepared s
    let Φ := (V5ForestBuild.factors J).phi
    1 < Φ → m.data 6 = Φ → (∀ i : J.Agent, m.data (weight i.val) = V5CeilingPassRAM.center endpoints J i) →
    ∃ out p, (branch solver).Run safe m (branchCost P.prepared C) out ∧
      V5CeilingPassRAM.Stable J D A m out ∧ V5MaskRAM.Rep P.prepared s out ∧
      V5CeilingStep.step P.prepared endpoints grid s = .inr p ∧ p ∈ s ∧
      J.bid w p.1 p.2 < J.price w p.2 ∧ (V5CeilingLoopRAM.guard (V5CeilingPassRAM.ports weight)).test out = true ∧
      out.index 26 = V5MaskRAM.cell P.prepared out p ∧ out.data 7 = 0 := by
  dsimp only
  intro high phi weights
  let J := working P.prepared s
  let Φ := (V5ForestBuild.factors J).phi
  let W := grid J (V5CeilingPassRAM.center endpoints J) Φ
  have hhigh : 1 < Φ := high
  obtain ⟨t, pre, frame, input, arith, keep⟩ := solved.run s w m hw ready hs zeroReg high phi weights
  obtain ⟨out, run, post, selected⟩ := scan_run safe pre.safe_end input arith keep
  have sel : V5DeleteScanRAM.Selected J out (V5Forest.poweredScan J Φ W) := selected
  have test : (Cond.scalarLT 0 6).test m = true := by
    simp [Cond.test, pivot, phi, high]
  have native : (branch solver).Run safe m (branchCost P.prepared C) out :=
    Fragment.Run.branchTrue (c := Cond.scalarLT 0 6) test (pre.seq run) V5CeilingPassRAM.stop
  have candidate : V5CeilingStep.candidate P.prepared endpoints grid s =
      (V5Forest.poweredScan J Φ W).map Sum.inr := by
    change (if Φ = 1 then some (.inl (V5CeilingPassRAM.center endpoints J)) else
      (V5Forest.poweredScan J Φ W).map Sum.inr) = _
    exact ite_eq_right (ne_of_gt hhigh)
  obtain ⟨r, hr, _⟩ := V5CeilingStep.candidate_correct P hp endpoints grid he hg s w hw
  cases hscan : V5Forest.poweredScan J Φ W with
  | none => simp [candidate, hscan] at hr
  | some p =>
      have choice : V5CeilingStep.step P.prepared endpoints grid s = .inr p := by
        rw [V5CeilingStep.step, candidate, hscan] <;> rfl
      have hSound : p ∈ s ∧ J.bid w p.1 p.2 < J.price w p.2 := by
        have h := V5CeilingStep.step_sound P hp endpoints grid he hg s w hw
        rw [choice] at h
        exact h
      have rep : V5MaskRAM.Rep P.prepared s out := fun p => (post.table p).trans (input.values p)
      have anchor : out.index 24 = 0 := (post.index 24 (by simp [V5CeilingPassRAM.staysIndex])).trans input.stop
      have flag : out.index 25 = 1 := by
        have hf := sel.1
        change out.index 25 = (if (V5Forest.poweredScan J Φ W).isSome then 1 else 0) at hf
        simpa [hscan] using hf
      refine ⟨out, p, native, stable_trans frame post, rep, choice, hSound.1, hSound.2, ?_,
        sel.2 p hscan, post.zero.trans input.zeroReg⟩
      simp [V5CeilingLoopRAM.guard, V5CeilingPassRAM.ports, Cond.test, anchor, flag]

theorem ceiling_run {f : V5Forest.Factors I} {T X W : I.Agent → ℚ} {B : ℕ} {m : Mem} {D A : Set ℕ}
    (sizes : V5CeilingSize.Scalars B f T X W) (hs : ∀ j, RAM.ratBits (m.data j) ≤ B)
    (input : V5PoweredBidsRAM.Input I f.phi W m) (keep : Keep I D A m) :
    ∃ out, fragment.Run (fun q => RAM.ratBits q ≤ V5PoweredBidsRAM.bits I.n B) m
        (RAM.polyBound 100 3 (I.n + I.m)) out ∧
      V5CeilingPassRAM.Stable I D A m out ∧ V5DeleteScanRAM.Selected I out (V5Forest.poweredScan I f.phi W) := by
  let safe := fun q => RAM.ratBits q ≤ V5PoweredBidsRAM.bits I.n B
  have hB : B ≤ V5PoweredBidsRAM.bits I.n B := by
    have h := Nat.mul_le_mul_left B (show 1 ≤ I.n + 3 by omega)
    simp only [Nat.mul_one] at h
    unfold V5PoweredBidsRAM.bits
    omega
  have arith := V5PoweredBidsRAM.arithmetic_of_heights
    (fun i g => V5RamSize.height_of_ratBits (sizes.values i g))
    (fun i => V5RamSize.height_of_ratBits (sizes.gridReadout i)) (V5RamSize.height_of_ratBits sizes.phi)
  have safeOps : V5PoweredBidsRAM.Arithmetic safe I f.phi W :=
    ⟨arith.partials, fun p => (sizes.scanBids p.1 p.2).trans hB⟩
  obtain ⟨out, run, st, selected⟩ := scan_run safe (fun j => (hs j).trans hB) input safeOps keep
  exact ⟨out, run.mono (cost_bound I), st, selected⟩

end EF1FPO.V5PoweredDeleteRAM
