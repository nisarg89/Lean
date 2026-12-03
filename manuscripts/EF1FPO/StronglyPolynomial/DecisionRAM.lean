import EF1FPO.StronglyPolynomial.DecisionAlgorithm
import EF1FPO.StronglyPolynomial.ParametricProbe

/-! Native readout for one coordinate of a fixed-t exact solve. The exact solver
is a caller-supplied fixed-access fragment; the threshold is loaded once by its caller. -/

set_option autoImplicit false

namespace EF1FPO.V5DecisionRAM

open OAI.Optimization.LinearProgramming.RAM
open OAI.Optimization.LinearProgramming.RAM.Callable
open V5ParametricProbe

abbrev Mem := Memory ℚ

structure Layout where
  probe : V5ParametricProbe.Layout

def Layout.thresh (L : Layout) : ℕ := L.probe.base + 4
def Layout.tmp (L : Layout) : ℕ := L.probe.base + 5
def Layout.cursor (L : Layout) : ℕ := L.probe.base + 5
def Layout.products (L : Layout) : ℕ := L.probe.base + 6
def Layout.cell (L : Layout) (j : ℕ) : ℕ := L.products + j

def scratch (L : Layout) (n : ℕ) (extra : Scratch) : Scratch where
  data a := a = L.tmp ∨ (L.products ≤ a ∧ a < L.cell n) ∨ extra.data a
  index a := a = L.cursor ∨ extra.index a

structure Placement (L : Layout) (extra : Scratch) : Prop where
  away : extra.Away L.probe
  threshold : ¬extra.data L.thresh

theorem scratch_away (L : Layout) (n : ℕ) (extra : Scratch) (h : Placement L extra) :
    (scratch L n extra).Away L.probe := by
  have below (a : ℕ) (ha : a < L.tmp) (hx : ¬extra.data a) : ¬(scratch L n extra).data a := by
    intro hw
    rcases hw with he | harray | hx'
    · exact ha.ne he
    · have hlt : L.tmp < L.products := by unfold Layout.tmp Layout.products; omega
      exact (not_le_of_gt (ha.trans hlt)) harray.1
    · exact hx hx'
  refine ⟨below _ ?_ h.away.1, below _ ?_ h.away.2.1, below _ ?_ h.away.2.2⟩
  all_goals
    simp only [Layout.tmp, V5ParametricProbe.Layout.best, V5ParametricProbe.Layout.root,
      V5ParametricProbe.Layout.zeroReg]
    omega

private theorem threshold_kept (L : Layout) (n : ℕ) (extra : Scratch) (h : Placement L extra) :
    ¬(scratch L n extra).data L.thresh := by
  simp only [scratch, h.threshold, or_false]
  unfold Layout.thresh Layout.tmp Layout.products
  omega

/-- A replay step may replace the root and the best-so-far cell, but never the
preloaded threshold, so later probes can use the same value. -/
theorem threshold_preserved (L : Layout) (n : ℕ) (extra : Scratch) (h : Placement L extra)
    {m u : Mem} (hf : Frame (fun a => a = L.probe.root ∨ (scratch L n extra).probeWrites L.probe a)
      (scratch L n extra).index m u) : u.data L.thresh = m.data L.thresh := by
  apply hf.data_eq
  have hroot : L.thresh ≠ L.probe.root := by
    unfold Layout.thresh V5ParametricProbe.Layout.root; omega
  have hbest : L.thresh ≠ L.probe.best := by
    unfold Layout.thresh V5ParametricProbe.Layout.best; omega
  have hverdict : L.thresh ≠ L.probe.verdict := by
    unfold Layout.thresh V5ParametricProbe.Layout.verdict; omega
  simp [Scratch.probeWrites, Scratch.decisionWrites, hroot, hbest, hverdict, threshold_kept L n extra h]

/-- The dedicated array and the staged cursor are bounded by the same caller-relative
window; additional solver scratch is accounted for in the solver's own footprint. -/
theorem cell_bound (L : Layout) {n : ℕ} (i : Fin n) :
    L.products ≤ L.cell i.val ∧ L.cell i.val < L.cell n := by
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

/-- Protect a low-register prefix (including ceiling ports when the caller places
this entire window above them). Other live arrays use the full frame directly. -/
theorem frame_below (L : Layout) (n : ℕ) (extra : Scratch) {m u : Mem}
    (hf : Frame ((scratch L n extra).decisionWrites L.probe) (scratch L n extra).index m u)
    (a : ℕ) (ha : a < L.probe.base) (hd : ¬extra.data a) (hi : ¬extra.index a) :
    u.data a = m.data a ∧ u.index a = m.index a := by
  constructor
  · apply hf.data_eq
    simp only [Scratch.decisionWrites, scratch, hd, or_false]
    unfold V5ParametricProbe.Layout.verdict Layout.tmp Layout.products
    omega
  · apply hf.index_eq
    simp only [scratch, hi, or_false]
    unfold Layout.cursor
    omega

def reject (L : Layout) : Block := .op (.const L.probe.verdict 0)

def readoutBlock (L : Layout) (j : ℕ) : Block :=
  .seq (.op (.addrConst L.cursor (L.cell j)))
    (.seq (.op (.load L.tmp L.cursor))
      (.branch (.scalarLT L.tmp L.thresh) (reject L) (.op (.const L.probe.verdict 1))))

def fragment (L : Layout) (j : ℕ) (solver : Fragment) : Fragment :=
  .branch (.scalarLT L.probe.zeroReg L.probe.root)
    (.seq solver (.ofBlock (readoutBlock L j))) (.ofBlock (reject L))

instance fragment_fixedAccess (L : Layout) (j : ℕ) (solver : Fragment) [solver.FixedAccess] :
    (fragment L j solver).FixedAccess := by
  unfold fragment
  infer_instance

theorem readout_scoped (L : Layout) {n : ℕ} (i : Fin n) :
    (Fragment.ofBlock (readoutBlock L i.val)).Scoped (12 * (L.probe.base + n + 6)) := by
  apply (Fragment.scoped_localBudget _).mono
  change (((readoutBlock L i.val).compile 0).map Instr.accessBudget).sum ≤ _
  rw [Block.compile_accessWords]
  have hi := i.isLt
  simp [readoutBlock, reject, Block.accessWords, Instr.accessBudget, Instr.addressBudget,
    Cond.accessBudget, Layout.cursor, Layout.cell, Layout.products, Layout.tmp, Layout.thresh,
    V5ParametricProbe.Layout.verdict]
  omega

private def Safe (P : ℚ → Prop) (m : Mem) : Prop := ∀ a, P (m.data a)

private theorem safe_put {P : ℚ → Prop} {m : Mem} (h : Safe P m)
    (a : ℕ) {x : ℚ} (hx : P x) : Safe P (m.putData a x) := by
  intro j
  by_cases hj : j = a
  · subst j; simpa using hx
  · rw [Memory.putData_ne _ hj]; exact h j

/-- Equality with the preloaded threshold accepts; all transient values are old
scalars or the Boolean literals. -/
theorem readout_run (L : Layout) (j : ℕ) (P : ℚ → Prop) (m : Mem)
    (hm : ∀ a, P (m.data a)) (h0 : P 0) (h1 : P 1) :
    ∃ u, (Fragment.ofBlock (readoutBlock L j)).Run P m 5 u ∧
      u.data L.probe.verdict = verdictScalar (decide (m.data L.thresh ≤ m.data (L.cell j))) ∧
      Frame (fun a => a = L.probe.verdict ∨ a = L.tmp) (fun a => a = L.cursor) m u := by
  let s := m.putIndex L.cursor (L.cell j)
  let p := m.data (L.cell j)
  let v := s.putData L.tmp p
  have hs : Safe P s := hm
  have hp : s.data (s.index L.cursor) = p := by simp [s, p]
  have he : Block.Eval (Safe P) (.op (.addrConst L.cursor (L.cell j))) m 1 s :=
    Block.Eval.op_addrConst m _ _ hm hs
  have hv : Safe P v := safe_put hs _ (hm _)
  have hl : Block.Eval (Safe P) (.op (.load L.tmp L.cursor)) s 1 v := by
    simpa only [hp] using Block.Eval.op_load s L.tmp L.cursor hs (hp.symm ▸ hv)
  have hne : L.thresh ≠ L.tmp := by unfold Layout.thresh Layout.tmp; omega
  have hthr : v.data L.thresh = m.data L.thresh := by
    rw [show v.data L.thresh = s.data L.thresh from Memory.putData_ne _ hne _]; rfl
  have hval : v.data L.tmp = p := by simp [v]
  have frame (q : ℚ) :
      Frame (fun a => a = L.probe.verdict ∨ a = L.tmp) (fun a => a = L.cursor)
        m (v.putData L.probe.verdict q) := by
    constructor
    · intro a ha
      have h1' : a ≠ L.probe.verdict := fun h => ha (Or.inl h)
      have h2' : a ≠ L.tmp := fun h => ha (Or.inr h)
      simp [v, s, Memory.putData_ne _ h1', Memory.putData_ne _ h2']
    · intro a ha
      simp [v, s, Memory.putIndex_ne _ ha]
  by_cases h : p < m.data L.thresh
  · have htest : (Cond.scalarLT L.tmp L.thresh).test v = true := by
      simp [Cond.test, hthr, hval, h]
    have hwrite := Block.Eval.op_const v L.probe.verdict 0 hv (safe_put hv _ h0)
    refine ⟨_, Fragment.Run.ofBlock (he.seq (hl.seq (.branchTrue htest hwrite))), ?_, frame 0⟩
    simp [verdictScalar, show ¬ m.data L.thresh ≤ m.data (L.cell j) from h.not_ge]
  · have htest : (Cond.scalarLT L.tmp L.thresh).test v = false := by
      simp [Cond.test, hthr, hval, h]
    have hwrite := Block.Eval.op_const v L.probe.verdict 1 hv (safe_put hv _ h1)
    refine ⟨_, (Fragment.Run.ofBlock (he.seq (hl.seq (.branchFalse htest hwrite)))).mono (by decide),
      ?_, frame 1⟩
    simp [verdictScalar, show m.data L.thresh ≤ m.data (L.cell j) from le_of_not_gt h]

/-- The nonpositive-root branch returns false without entering the solver. -/
theorem guard_reject (L : Layout) (j : ℕ) (solver : Fragment) (P : ℚ → Prop) (m : Mem)
    (hm : ∀ a, P (m.data a)) (h0 : P 0) (hroot : m.data L.probe.root ≤ m.data L.probe.zeroReg) :
    (fragment L j solver).Run P m 2 (m.putData L.probe.verdict 0) := by
  have htest : (Cond.scalarLT L.probe.zeroReg L.probe.root).test m = false := by
    simp [Cond.test, not_lt_of_ge hroot]
  exact Fragment.Run.branchFalse htest _
    (.ofBlock (Block.Eval.op_const m L.probe.verdict 0 hm (safe_put hm _ h0)))

variable {I : Instance}

/-- Physical boundary for the yet-separate exact solver. It fills the rational
product table for the supplied positive trial and returns with its declared frame. -/
structure SolverSpec (L : Layout) (extra : Scratch) (P : ℚ → Prop) (Pre : Mem → Prop)
    (solve : V5DecisionAlgorithm.Solver I) (d : V5DecisionAlgorithm.Input I)
    (solver : Fragment) (C : ℕ) : Prop where
  run : ∀ m r, Ready L.probe m r → Pre m → (∀ a, P (m.data a)) →
    ∃ u out, solver.Run P m C u ∧ V5DecisionAlgorithm.solveAt solve d r = some out ∧
      (∀ j : I.Agent, u.data (L.cell j.val) = out.products.get j) ∧
      Frame (scratch L I.n extra).data (scratch L I.n extra).index m u

/-- Directly consumable by `V5ParametricProbe.probe_correct` and
`probeFromSum_correct`. The protected threshold never depends on the trial root. -/
theorem decisionSpec (L : Layout) (extra : Scratch) (P : ℚ → Prop) (Pre : Mem → Prop)
    (solve : V5DecisionAlgorithm.Solver I) (d : V5DecisionAlgorithm.Input I)
    (i : I.Agent) (solver : Fragment) [solver.FixedAccess] (C : ℕ)
    (place : Placement L extra) (hs : SolverSpec L extra P Pre solve d solver C)
    (h0 : P 0) (h1 : P 1) :
    DecisionSpec L.probe (scratch L I.n extra) P
      (fun m => Pre m ∧ m.data L.thresh = V5DecisionAlgorithm.threshold d)
      (V5DecisionAlgorithm.decideRoot solve d i) (fragment L i.val solver) (C + 7) := by
  constructor
  intro m r hr hpre hm
  obtain ⟨v, out, hv, hout, hp, hf⟩ := hs.run m r hr hpre.1 hm
  have hth := (hf.data_eq L.thresh (threshold_kept L I.n extra place)).trans hpre.2
  obtain ⟨u, hu, hval, hframe⟩ := readout_run L i.val P v hv.safe_end h0 h1
  have hguard : (Cond.scalarLT L.probe.zeroReg L.probe.root).test m = true := by
    simp [Cond.test, hr.2.1, hr.2.2, hr.1]
  refine ⟨u, (Fragment.Run.branchTrue hguard (hv.seq hu) _).mono (by omega), ?_, ⟨?_, ?_⟩⟩
  · simpa [hth, hp i, V5DecisionAlgorithm.decideRoot, V5DecisionAlgorithm.readout, hout] using hval
  · intro a ha
    exact (hframe.data_eq a fun hw => ha (hw.imp id (fun h => Or.inl h))).trans
      (hf.data_eq a fun hw => ha (Or.inr hw))
  · intro a ha
    exact (hframe.index_eq a fun hw => ha (Or.inl hw)).trans (hf.index_eq a ha)

/-- Exact semantic interpretation of the probe's Boolean ABI, separate from the
native solver's access and scalar-safety contract. -/
theorem decision_predicate {solve : V5DecisionAlgorithm.Solver I}
    {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    (h : d.Matches f) (hs : V5DecisionAlgorithm.SolverSound solve d f)
    (i : I.Agent) (r : ℚ) (hr : 0 < r) :
    verdictScalar (V5DecisionAlgorithm.decideRoot solve d i r) = 1 ↔ V5Localize.Decision f i (r : ℝ) :=
  V5DecisionAlgorithm.verdict_correct h hs i r hr

end EF1FPO.V5DecisionRAM
