import EF1FPO.StronglyPolynomial.ForestRAM
import EF1FPO.StronglyPolynomial.RamSize
import OAI.Optimization.LinearProgramming.RAM.CallableControl

/-! Root/repetition driver for the verified retained-forest RAM pass. -/

set_option autoImplicit false

namespace EF1FPO.V5ForestDriverRAM
open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Forest V5ForestRAM

/-- Driver control registers: 6/8/15 = column/row/vertex counts;
11/12/13 = valuation/flag/factor bases; 9/10 = good flag/factor bases.
14/16 walk the agent flag/factor pairs; 17/18 count roots/passes.
19–22 are clearing cursors. Dynamic cell addresses must avoid 0–23. -/
structure Layout (I : Instance) (a : Cells I) (m : Mem) : Prop where
  cols : m.index 6 = I.m
  rows : m.index 8 = I.n
  vertices : m.index 15 = I.n + I.m
  flags_high : 24 ≤ m.index 12
  factors_high : 24 ≤ m.index 13
  agent_flags : ∀ i : I.Agent, a.flag (.inl i) = m.index 12 + i.val
  agent_factors : ∀ i : I.Agent, a.weight (.inl i) = m.index 13 + i.val
  good_flags : ∀ g : I.Good, a.flag (.inr g) = m.index 12 + I.n + g.val
  good_factors : ∀ g : I.Good, a.weight (.inr g) = m.index 13 + I.n + g.val

def clearSetup : Block := .straight [.const 0 0, .addrConst 22 0, .addrCopy 19 12, .addrCopy 20 13]
def clearBody : Block := .straight [.store 19 0, .store 20 0, .addrStore 19 22,
  .incr 19 19, .incr 20 20]
def clearBlock : Block := .seq clearSetup (.forRange 21 15 clearBody)

def clearSetupState (m : Mem) : Mem :=
  (((m.putData 0 0).putIndex 22 0).putIndex 19 (m.index 12)).putIndex 20 (m.index 13)
def clearWrite (m : Mem) : Mem :=
  ((m.putData (m.index 19) 0).putData (m.index 20) 0).putIndex (m.index 19) 0
def clearEnd (m : Mem) : Mem :=
  ((clearWrite m).putIndex 19 (m.index 19+1)).putIndex 20 (m.index 20+1)
def clearState (m : Mem) : ℕ → Mem
  | 0 => (clearSetupState m).putIndex 21 0
  | j+1 => let t := clearEnd (clearState m j); t.putIndex 21 (t.index 21+1)
def clearCost (d : ℕ) : ℕ := 4 + (d * (5+3) + 2)

def resetTable : Block := .straight [.addrCopy 0 11, .addrCopy 1 12, .addrCopy 3 13]
def resetTableState (m : Mem) : Mem :=
  ((m.putIndex 0 (m.index 11)).putIndex 1 (m.index 12)).putIndex 3 (m.index 13)
def repeatBody : Fragment := .seq (.ofBlock resetTable) (tableFragment 1)
def repeatFragment : Fragment := Fragment.forRange 18 15 repeatBody

def repeatEnd (n cols : ℕ) (m : Mem) : Mem := tableState 1 cols (resetTableState m) n
def repeatState (n cols : ℕ) (m : Mem) : ℕ → Mem
  | 0 => m.putIndex 18 0
  | j+1 => let t := repeatEnd n cols (repeatState n cols m j); t.putIndex 18 (t.index 18+1)
def repeatCost (n cols : ℕ) : ℕ := (n+cols) * (3 + tableCost 1 n cols + 3) + 2

def rootsSetup : Block := .straight [.addrCopy 14 12, .addrCopy 16 13]
def rootsSetupState (m : Mem) : Mem := (m.putIndex 14 (m.index 12)).putIndex 16 (m.index 13)
def rootTest : Block := .straight [.const 0 0, .load 1 14]
def rootFlag (m : Mem) : ℚ := m.data (m.index 14)
def rootTestState (m : Mem) : Mem := (m.putData 0 0).putData 1 (rootFlag m)
def seedCode : Block := .straight [.const 2 1, .store 14 2, .store 16 2]
def seedState (m : Mem) : Mem := ((m.putData 2 1).putData (m.index 14) 1).putData (m.index 16) 1
def rootAdvance : Block := .straight [.incr 14 14, .incr 16 16]
def rootAdvanceState (m : Mem) : Mem := (m.putIndex 14 (m.index 14+1)).putIndex 16 (m.index 16+1)
def rootBody : Fragment := .seq (.ofBlock rootTest) (.seq
  (.branch (.scalarLT 0 1) (.ofBlock .skip) (.seq (.ofBlock seedCode) repeatFragment))
  (.ofBlock rootAdvance))
def rootsFragment : Fragment := .seq (.ofBlock rootsSetup) (Fragment.forRange 17 8 rootBody)
def fragment : Fragment := .seq (.ofBlock clearBlock) rootsFragment

def rootWork (n cols : ℕ) (m : Mem) : Mem := if 0 < rootFlag m then rootTestState m else
  repeatState n cols (seedState (rootTestState m)) (n+cols)
def rootsState (n cols : ℕ) (m : Mem) : ℕ → Mem
  | 0 => (rootsSetupState m).putIndex 17 0
  | j+1 =>
    let t := rootAdvanceState (rootWork n cols (rootsState n cols m j))
    t.putIndex 17 (t.index 17+1)
def driverState (I : Instance) (m : Mem) (j : ℕ) : Mem :=
  rootsState I.n I.m (clearState m (I.n+I.m)) j
def result (I : Instance) (m : Mem) : Mem := driverState I m I.n

def driverCost (n cols : ℕ) : ℕ := clearCost (n+cols) + (2 + (n*(repeatCost n cols+8+3)+2))

def passStart (I : Instance) (m : Mem) (j k : ℕ) : Mem :=
  resetTableState (repeatState I.n I.m (seedState (rootTestState (driverState I m j))) k)
def entryPoint (I : Instance) (m : Mem) (r g : ℕ) : Mem :=
  rowState 1 (resetGoodState (tableState 1 I.m m r)) g

structure PassSite (I : Instance) (a : Cells I) (m : Mem) : Prop where
  rows : m.index 8 = I.n
  addresses : ∀ j < I.n, let t := resetGoodState (tableState 1 I.m m j)
    Ready t ∧ 24 ≤ t.index 1 ∧ 24 ≤ t.index 2 ∧ t.index 6 = I.m
  entries : ∀ (i : I.Agent) (g : I.Good), EntryAt a (entryPoint I m i.val g.val) i g

def Sites (I : Instance) (a : Cells I) (m : Mem) : Prop :=
  ∀ j < I.n, ¬0 < rootFlag (driverState I m j) → ∀ k < I.n+I.m, PassSite I a (passStart I m j k)

def Arithmetic (P : ℚ → Prop) (I : Instance) (m : Mem) : Prop :=
  ∀ j < I.n, ¬0 < rootFlag (driverState I m j) → ∀ k < I.n+I.m,
    ∀ i < I.n, ∀ g < I.m, EntrySafety P (entryPoint I (passStart I m j k) i g)

/-- Read the factor of an isolated, unvisited good as one. -/
def decodedFactor {I : Instance} (a : Cells I) (m : Mem) (x : Vertex I) : ℚ :=
  if 0 < m.data (a.flag x) then m.data (a.weight x) else 1

def heightBudget (I : Instance) (initial valuation : ℕ) : ℕ :=
  initial + I.n * ((I.n+I.m) * (I.n * (I.m * valuation)))
open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5Forest V5ForestRAM

private structure Cleared (m : Mem) (j : ℕ) (t : Mem) : Prop where
  flagsPtr : t.index 19 = m.index 12+j
  factorsPtr : t.index 20 = m.index 13+j
  count : t.index 21 = j
  zero : t.data 0 = 0
  none : t.index 22 = 0
  controls : ∀ r < 19, t.index r = m.index r
  flags : ∀ l < j, t.data (m.index 12+l) = 0
  factors : ∀ l < j, t.data (m.index 13+l) = 0
  parents : ∀ l < j, t.index (m.index 12+l) = 0

private theorem clear_view {m : Mem} (ha : 24 ≤ m.index 12) (hb : 24 ≤ m.index 13) (j : ℕ) :
    Cleared m j (clearState m j) := by
  induction j with
  | zero =>
    refine ⟨by simp [clearState, clearSetupState], by simp [clearState, clearSetupState], by simp [clearState],
      by simp [clearState, clearSetupState], by simp [clearState, clearSetupState], ?_, ?_, ?_, ?_⟩
    · intro r hr
      simp [clearState, clearSetupState, Memory.putIndex_ne _ (by omega : r ≠ 19),
        Memory.putIndex_ne _ (by omega : r ≠ 20), Memory.putIndex_ne _ (by omega : r ≠ 21),
        Memory.putIndex_ne _ (by omega : r ≠ 22)]
    all_goals intro l hl; omega
  | succ j ih =>
    let t := clearState m j
    have hA : 24 ≤ t.index 19 := by rw [ih.flagsPtr]; omega
    have hB : 24 ≤ t.index 20 := by rw [ih.factorsPtr]; omega
    have hf {z : ℕ} (hz : t.data z = 0) : (clearState m (j+1)).data z = 0 := by
      change (((t.putData (t.index 19) 0).putData (t.index 20) 0).data z) = 0
      by_cases e2 : z = t.index 20
      · rw [e2, Memory.putData_same]
      · rw [Memory.putData_ne _ e2]
        by_cases e1 : z = t.index 19
        · rw [e1, Memory.putData_same]
        · rwa [Memory.putData_ne _ e1]
    have dataNew (q : Bool) : (clearState m (j+1)).data (if q then t.index 19 else t.index 20) = 0 := by
      cases q
      · simp [clearState, clearEnd, clearWrite, t]
      · change (((t.putData (t.index 19) 0).putData (t.index 20) 0).data (t.index 19)) = 0
        by_cases he : t.index 19 = t.index 20 <;> simp [he]
    refine ⟨?_, ?_, ?_, hf ih.zero, ?_, ?_, ?_, ?_, ?_⟩
    · simp [clearState, clearEnd, ih.flagsPtr, Nat.add_assoc]
    · simp [clearState, clearEnd, ih.factorsPtr, Nat.add_assoc]
    · simp [clearState, clearEnd, clearWrite, ih.count, t,
        Memory.putIndex_ne _ (by omega : 21 ≠ t.index 19)]
    · change ((clearEnd t).putIndex 21 _).index 22 = 0
      simpa [clearEnd, clearWrite, Memory.putIndex_ne _ (by omega : 22 ≠ t.index 19), t] using ih.none
    · intro r hr
      change ((clearEnd t).putIndex 21 _).index r = _
      simpa [clearEnd, clearWrite, Memory.putIndex_ne _ (by omega : r ≠ 19),
        Memory.putIndex_ne _ (by omega : r ≠ 20), Memory.putIndex_ne _ (by omega : r ≠ 21),
        Memory.putIndex_ne _ (by omega : r ≠ t.index 19)] using ih.controls r hr
    · intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl | rfl
      · exact hf (ih.flags l hl)
      · simpa [t, ih.flagsPtr] using dataNew true
    · intro l hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl | rfl
      · exact hf (ih.factors l hl)
      · simpa [t, ih.factorsPtr] using dataNew false
    · intro l hl
      have H : 24 ≤ m.index 12+l := by omega
      change ((clearEnd t).putIndex 21 _).index (m.index 12+l) = 0
      simp only [clearEnd, clearWrite, Memory.putIndex_ne _ (by omega : m.index 12+l ≠ 21),
        Memory.putIndex_ne _ (by omega : m.index 12+l ≠ 20), Memory.putIndex_ne _ (by omega : m.index 12+l ≠ 19)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl | rfl
      · have hn : m.index 12+l ≠ t.index 19 := by rw [ih.flagsPtr]; omega
        simpa only [Memory.putIndex_ne _ hn, Memory.putData_index, t] using ih.parents l hl
      · rw [← ih.flagsPtr, Memory.putIndex_same]

private theorem clear_setup_eval {P : ℚ → Prop} {m : Mem} (hs : m.AllData P) (hz : P 0) :
    Block.Eval (Memory.AllData P) clearSetup m 4 (clearSetupState m) := by
  let a := m.putData 0 0
  let b := a.putIndex 22 0
  let c := b.putIndex 19 (m.index 12)
  let d := c.putIndex 20 (m.index 13)
  have ha : a.AllData P := hs.putData 0 hz
  have hb : b.AllData P := ha
  have hc : c.AllData P := hb
  have hd : d.AllData P := hc
  exact (op_const m 0 0 hs ha).seq ((op_addrConst a 22 0 ha hb).seq
    ((op_addrCopy b 19 12 hb hc).seq ((op_addrCopy c 20 13 hc hd).seq (.skip hd))))

private theorem clear_body_eval {P : ℚ → Prop} (t : Mem) (hs : t.AllData P) (hp : P 0)
    (hz : t.data 0 = 0) (hn : t.index 22 = 0)
    (ha : 24 ≤ t.index 19) : Block.Eval (Memory.AllData P) clearBody t 5 (clearEnd t) := by
  let a := t.putData (t.index 19) 0
  let b := a.putData (t.index 20) 0
  let c := b.putIndex (t.index 19) 0
  let d := c.putIndex 19 (t.index 19+1)
  let e := d.putIndex 20 (t.index 20+1)
  have ha' : a.AllData P := hs.putData _ hp
  have hb : b.AllData P := ha'.putData _ hp
  have hc : c.AllData P := hb
  have hd : d.AllData P := hc
  have he : e.AllData P := hd
  have a0 : a.data 0 = 0 := by simpa [a, Memory.putData_ne _ (by omega : 0 ≠ t.index 19)] using hz
  have e₁ : Block.Eval (Memory.AllData P) (.op (.store 19 0)) t 1 a := by
    simpa only [hz] using op_store t 19 0 hs (by simpa only [hz] using ha')
  have e₂ : Block.Eval (Memory.AllData P) (.op (.store 20 0)) a 1 b := by
    have he : a.putData (a.index 20) (a.data 0) = b := by simp [a0, a, b]
    rw [← he]
    exact op_store a 20 0 ha' (he.symm ▸ hb)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.addrStore 19 22)) b 1 c := by
    have h : b.index 22 = 0 := hn
    have he : b.putIndex (b.index 19) (b.index 22) = c := by simp [h, c, b, a]
    rw [← he]
    exact op_addrStore b 19 22 hb (he.symm ▸ hc)
  have c19 : c.index 19 = t.index 19 := by simp [c, b, a, Memory.putIndex_ne _ (by omega : 19 ≠ t.index 19)]
  have d20 : d.index 20 = t.index 20 := by simp [d, c, b, a, Memory.putIndex_ne _ (by omega : 20 ≠ t.index 19)]
  have e₄ : Block.Eval (Memory.AllData P) (.op (.incr 19 19)) c 1 d := by
    simpa only [c19] using op_incr c 19 19 hc (by simpa only [c19] using hd)
  have e₅ : Block.Eval (Memory.AllData P) (.op (.incr 20 20)) d 1 e := by
    simpa only [d20] using op_incr d 20 20 hd (by simpa only [d20] using he)
  exact e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (.skip he)))))

private theorem clear_rep {I : Instance} {a : Cells I} {m : Mem} (layout : Layout I a m) :
    Rep a (clearState m (I.n+I.m)) (V5ForestBuild.initial I) := by
  have h := clear_view layout.flags_high layout.factors_high (I.n+I.m)
  refine ⟨?_, fun _ _ e => by simp [V5ForestBuild.initial] at e, ?_⟩
  · intro x
    cases x with
    | inl i => simpa [V5ForestBuild.initial, layout.agent_flags] using h.flags i.val (by omega)
    | inr g => simpa [V5ForestBuild.initial, layout.good_flags, Nat.add_assoc] using
        h.flags (I.n+g.val) (by omega)
  · intro x
    cases x with
    | inl i => simpa [V5ForestBuild.initial, layout.agent_flags] using h.parents i.val (by omega)
    | inr g => simpa [V5ForestBuild.initial, layout.good_flags, Nat.add_assoc] using
        h.parents (I.n+g.val) (by omega)

theorem clear_correct {I : Instance} {a : Cells I} {m : Mem} {P : ℚ → Prop}
    (layout : Layout I a m) (safe : m.AllData P) (zero : P 0) :
    Block.Eval (Memory.AllData P) clearBlock m (clearCost (I.n+I.m)) (clearState m (I.n+I.m)) ∧
    Rep a (clearState m (I.n+I.m)) (V5ForestBuild.initial I) := by
  let Inv := fun j (t : Mem) => t = clearState m j ∧ t.AllData P
  have setup := clear_setup_eval safe zero
  obtain ⟨t, run, eq, -⟩ := Block.Eval.forRange_invariant_exact (safe := Memory.AllData P)
      (body := clearBody) 21 15 (I.n+I.m) 5 Inv (clearSetupState m) setup.safe_end
      ⟨rfl, setup.safe_end.putIndex 21 0⟩ (by
        intro j t ht
        obtain ⟨rfl, ht⟩ := ht
        have H := clear_view layout.flags_high layout.factors_high j
        exact ⟨ht, H.count, (H.controls 15 (by decide)).trans layout.vertices⟩) (by
        intro j _ t ht
        obtain ⟨rfl, ht⟩ := ht
        have H := clear_view layout.flags_high layout.factors_high j
        have hh := layout.flags_high
        have ha : 24 ≤ (clearState m j).index 19 := by rw [H.flagsPtr]; omega
        have ex := clear_body_eval _ ht zero H.zero H.none ha
        exact ⟨_, ex, rfl, ex.safe_end.putIndex _ _⟩)
  subst t
  exact ⟨setup.seq run, clear_rep layout⟩

open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5ForestRAM

private theorem high_entry {m : Mem} {r : ℕ} (hr : r < 24)
    (ha : 24 ≤ m.index 1) (hg : 24 ≤ m.index 2) : (entryEffect m).index r = m.index r := by
  have G (d : Bool) : (growEffect d m).index r = m.index r := by
    cases d <;> simp [growEffect, output, child, Memory.putIndex_ne _ (by omega : r ≠ m.index 1),
      Memory.putIndex_ne _ (by omega : r ≠ m.index 2)]
  unfold entryEffect
  repeat' split
  all_goals first | exact G _ | rfl

private theorem high_row {m : Mem} {r : ℕ} (hlo : 8 ≤ r) (hhi : r < 24)
    (h : Ready m) (ha : 24 ≤ m.index 1) (hg : 24 ≤ m.index 2) (j : ℕ) :
    (rowState 1 m j).index r = m.index r := by
  induction j with
  | zero => simp [rowState, Memory.putIndex_ne _ (by omega : r ≠ 5)]
  | succ j ih =>
    have a : 24 ≤ (rowState 1 m j).index 1 := by
      simpa [show (rowState 1 m j).index 1 = m.index 1 from by
        simpa using row_indices (stride := 1) (j := j) (r := 1) h (by decide)] using ha
    have g : 24 ≤ (rowState 1 m j).index 2 := by
      rw [row_indices (stride := 1) (j := j) (r := 2) h (by decide)]
      simpa using hg.trans (Nat.le_add_right (m.index 2) j)
    rw [rowState]
    simpa [rowStep, advanceState, Memory.putIndex_ne _ (by omega : r ≠ 0),
      Memory.putIndex_ne _ (by omega : r ≠ 2), Memory.putIndex_ne _ (by omega : r ≠ 4),
      Memory.putIndex_ne _ (by omega : r ≠ 5), high_entry hhi a g] using ih

private theorem high_table {I : Instance} {a : Cells I} {m : Mem} (h : PassSite I a m)
    {r : ℕ} (hlo : 8 ≤ r) (hhi : r < 24) {j : ℕ} (hj : j ≤ I.n) :
    (tableState 1 I.m m j).index r = m.index r := by
  induction j with
  | zero => simp [tableState, Memory.putIndex_ne _ (by omega : r ≠ 7)]
  | succ j ih =>
    have hlt : j < I.n := by omega
    obtain ⟨hr, ha, hg, _⟩ := h.addresses j hlt
    have hr' := high_row hlo hhi hr ha hg I.m
    rw [tableState, Memory.putIndex_ne _ (by omega : r ≠ 7), tableRowEnd]
    simp only [advanceState, Memory.putIndex_ne _ (by omega : r ≠ 1),
      Memory.putIndex_ne _ (by omega : r ≠ 3)]
    rw [hr']
    simp only [resetGoodState, Memory.putIndex_ne _ (by omega : r ≠ 2),
      Memory.putIndex_ne _ (by omega : r ≠ 4)]
    exact ih (by omega)

private theorem repeat_view {I : Instance} {a : Cells I} {m : Mem}
    (sites : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m j)))
    {j : ℕ} (hj : j ≤ I.n+I.m) : (repeatState I.n I.m m j).index 18 = j ∧
      ∀ r, 8 ≤ r → r < 24 → r ≠ 18 → (repeatState I.n I.m m j).index r = m.index r := by
  induction j with
  | zero =>
    refine ⟨by simp [repeatState], fun r _ _ hn => ?_⟩
    simp [repeatState, Memory.putIndex_ne _ hn]
  | succ j ih =>
    have hs := sites j (by omega)
    have hframe (r : ℕ) (hlo : 8 ≤ r) (hhi : r < 24) :
        (repeatEnd I.n I.m (repeatState I.n I.m m j)).index r = (repeatState I.n I.m m j).index r := by
      rw [repeatEnd, high_table hs hlo hhi le_rfl]
      simp [resetTableState, Memory.putIndex_ne _ (by omega : r ≠ 0),
        Memory.putIndex_ne _ (by omega : r ≠ 1), Memory.putIndex_ne _ (by omega : r ≠ 3)]
    obtain ⟨h18, hi⟩ := ih (by omega)
    refine ⟨by simp [repeatState, hframe 18 (by decide) (by decide), h18], fun r hlo hhi hn => ?_⟩
    rw [repeatState, Memory.putIndex_ne _ hn, hframe r hlo hhi]
    exact hi r hlo hhi hn

private theorem work_frame {I : Instance} {a : Cells I} {m : Mem}
    (sites : Sites I a m) {j r : ℕ} (hj : j < I.n) (hlo : 8 ≤ r) (hhi : r < 24) (hr : r ≠ 18) :
    (rootWork I.n I.m (driverState I m j)).index r = (driverState I m j).index r := by
  unfold rootWork
  split
  · rfl
  · rename_i hn
    exact (repeat_view (sites j hj hn) le_rfl).2 r hlo hhi hr

private structure RootInfo {I : Instance} (m : Mem) (j : ℕ) (t : Mem) : Prop where
  ptrFlag : t.index 14 = m.index 12+j
  ptrFactor : t.index 16 = m.index 13+j
  count : t.index 17 = j
  size : t.index 8 = I.n
  span : t.index 15 = I.n+I.m

private theorem root_view {I : Instance} {a : Cells I} {m : Mem} (layout : Layout I a m)
    (sites : Sites I a m) {j : ℕ} (hj : j ≤ I.n) : RootInfo (I := I) m j (driverState I m j) := by
  induction j with
  | zero =>
    have hc := clear_view layout.flags_high layout.factors_high (I.n+I.m)
    refine ⟨?_, ?_, by simp [driverState, rootsState], ?_, ?_⟩
    · simpa [driverState, rootsState, rootsSetupState] using hc.controls 12 (by decide)
    · simpa [driverState, rootsState, rootsSetupState] using hc.controls 13 (by decide)
    · simpa [driverState, rootsState, rootsSetupState, layout.rows] using hc.controls 8 (by decide)
    · simpa [driverState, rootsState, rootsSetupState, layout.vertices] using hc.controls 15 (by decide)
  | succ j ih =>
    have hlt : j < I.n := by omega
    have H := ih hlt.le
    have h14 := work_frame sites hlt (r := 14) (by decide) (by decide) (by decide)
    have h16 := work_frame sites hlt (r := 16) (by decide) (by decide) (by decide)
    have h17 := work_frame sites hlt (r := 17) (by decide) (by decide) (by decide)
    have h8 := work_frame sites hlt (r := 8) (by decide) (by decide) (by decide)
    have h15 := work_frame sites hlt (r := 15) (by decide) (by decide) (by decide)
    change RootInfo m (j+1) ((rootAdvanceState (rootWork I.n I.m (driverState I m j))).putIndex 17
      ((rootAdvanceState (rootWork I.n I.m (driverState I m j))).index 17+1))
    exact ⟨by simp [rootAdvanceState, h14, H.ptrFlag, Nat.add_assoc],
      by simp [rootAdvanceState, h16, H.ptrFactor, Nat.add_assoc],
      by simp [rootAdvanceState, h17, H.count], by simp [rootAdvanceState, h8, H.size],
      by simp [rootAdvanceState, h15, H.span]⟩

private theorem reset_table_eval {m : Mem} {P : ℚ → Prop} (safe : m.AllData P) :
    Block.Eval (Memory.AllData P) resetTable m 3 (resetTableState m) := by
  let a := m.putIndex 0 (m.index 11)
  let b := a.putIndex 1 (m.index 12)
  let c := b.putIndex 3 (m.index 13)
  have ha : a.AllData P := safe
  have hb : b.AllData P := safe
  have hc : c.AllData P := safe
  exact (op_addrCopy m 0 11 safe ha).seq ((op_addrCopy a 1 12 ha hb).seq
    ((op_addrCopy b 3 13 hb hc).seq (.skip hc)))

private theorem repeat_run {I : Instance} {a : Cells I} {m : Mem} {P : ℚ → Prop}
    (span : m.index 15 = I.n+I.m) (safe : m.AllData P)
    (sites : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m j)))
    (arith : ∀ j < I.n+I.m, ∀ i < I.n, ∀ g < I.m,
      EntrySafety P (entryPoint I (resetTableState (repeatState I.n I.m m j)) i g)) :
    repeatFragment.Run P m (repeatCost I.n I.m) (repeatState I.n I.m m (I.n+I.m)) := by
  let Inv := fun j (t : Mem) => t = repeatState I.n I.m m j ∧ t.AllData P ∧ j ≤ I.n+I.m
  obtain ⟨t, exec, he, _, _⟩ := Fragment.Run.forRange_invariant 18 15 (I.n+I.m)
      (3 + tableCost 1 I.n I.m) repeatBody Inv m safe ⟨rfl, safe.putIndex 18 0, Nat.zero_le _⟩
      (by
        intro j t H
        obtain ⟨rfl, H, hJ⟩ := H
        have h := repeat_view sites hJ
        exact ⟨H, h.1, (h.2 15 (by decide) (by decide) (by decide)).trans span⟩) (by
        intro j hj t H
        obtain ⟨rfl, H, _⟩ := H
        let t := repeatState I.n I.m m j
        let u := resetTableState t
        have ht := sites j hj
        have hsafe : TableSafety P 1 I.n I.m u := ⟨by
          intro i hi
          obtain ⟨a,b,c,d⟩ := ht.addresses i hi
          exact ⟨a, (show 11 ≤ 24 by decide).trans b, (show 11 ≤ 24 by decide).trans c, d⟩, arith j hj⟩
        have rst := reset_table_eval H
        obtain ⟨k,hk,rr⟩ := table_correct ht.rows rst.safe_end hsafe
        refine ⟨_, (Fragment.Run.seq (Fragment.Run.ofBlock rst) rr).mono (Nat.add_le_add_left hk _),
          rfl, rr.safe_end, hj⟩)
  subst t
  exact exec

open OAI.Optimization.LinearProgramming RAM RAM.Callable Block.Eval
open V5ForestRAM

private theorem roots_setup_eval {m : Mem} {P : ℚ → Prop} (h : m.AllData P) :
    Block.Eval (Memory.AllData P) rootsSetup m 2 (rootsSetupState m) := by
  let a := m.putIndex 14 (m.index 12)
  let b := a.putIndex 16 (m.index 13)
  have ha : a.AllData P := h
  have hb : b.AllData P := h
  exact (op_addrCopy m 14 12 h ha).seq ((op_addrCopy a 16 13 ha hb).seq (.skip hb))

private theorem root_test_eval {m : Mem} {P : ℚ → Prop} (h : m.AllData P) (hz : P 0)
    (hh : 24 ≤ m.index 14) : Block.Eval (Memory.AllData P) rootTest m 2 (rootTestState m) := by
  let a := m.putData 0 0
  let b := a.putData 1 (rootFlag m)
  have ha : a.AllData P := h.putData _ hz
  have hb : b.AllData P := ha.putData _ (h _)
  have he : a.data (a.index 14) = rootFlag m := by
    simp [a, rootFlag, Memory.putData_ne _ (by omega : m.index 14 ≠ 0)]
  have E : Block.Eval (Memory.AllData P) (.op (.load 1 14)) a 1 b := by
    simpa only [he] using op_load a 1 14 ha (by simpa only [he] using hb)
  exact (op_const m 0 0 h ha).seq (E.seq (.skip hb))

private theorem seed_eval {m : Mem} {P : ℚ → Prop} (h : m.AllData P) (ho : P 1)
    (hh : 24 ≤ m.index 14) : Block.Eval (Memory.AllData P) seedCode m 3 (seedState m) := by
  let a := m.putData 2 1
  let b := a.putData (m.index 14) 1
  let c := b.putData (m.index 16) 1
  have ha : a.AllData P := h.putData _ ho
  have hb : b.AllData P := ha.putData _ ho
  have hc : c.AllData P := hb.putData _ ho
  have b2 : b.data 2 = 1 := by simp [b, a, Memory.putData_ne _ (by omega : 2 ≠ m.index 14)]
  have E₂ : Block.Eval (Memory.AllData P) (.op (.store 14 2)) a 1 b := op_store a 14 2 ha hb
  have E₃ : Block.Eval (Memory.AllData P) (.op (.store 16 2)) b 1 c := by
    have he : b.putData (b.index 16) (b.data 2) = c := by simp [b2, c, b, a]
    rw [← he]
    exact op_store b 16 2 hb (he.symm ▸ hc)
  exact (op_const m 2 1 h ha).seq (E₂.seq (E₃.seq (.skip hc)))

private theorem root_advance_eval {m : Mem} {P : ℚ → Prop} (h : m.AllData P) :
    Block.Eval (Memory.AllData P) rootAdvance m 2 (rootAdvanceState m) := by
  let a := m.putIndex 14 (m.index 14+1)
  let b := a.putIndex 16 (m.index 16+1)
  have ha : a.AllData P := h
  have hb : b.AllData P := h
  exact (op_incr m 14 14 h ha).seq ((op_incr a 16 16 ha hb).seq (.skip hb))

private theorem root_run {I : Instance} {a : Cells I} {m : Mem} {P : ℚ → Prop}
    (hh : 24 ≤ m.index 14) (span : m.index 15 = I.n+I.m) (safe : m.AllData P) (hz : P 0) (ho : P 1)
    (sites : ¬0 < rootFlag m → ∀ k < I.n+I.m, PassSite I a
      (resetTableState (repeatState I.n I.m (seedState (rootTestState m)) k)))
    (arith : ¬0 < rootFlag m → ∀ k < I.n+I.m, ∀ i < I.n, ∀ g < I.m, EntrySafety P
      (entryPoint I (resetTableState (repeatState I.n I.m (seedState (rootTestState m)) k)) i g)) :
    rootBody.Run P m (repeatCost I.n I.m+8) (rootAdvanceState (rootWork I.n I.m m)) := by
  have et := root_test_eval safe hz hh
  have hp := et.safe_end
  by_cases h : 0 < rootFlag m
  · rw [rootWork, ite_eq_left h]
    have hc : (Cond.scalarLT 0 1).test (rootTestState m) = true := by simp [Cond.test, rootTestState, h]
    have step := Fragment.Run.branchTrue hc (Fragment.Run.ofBlock (Block.Eval.skip hp))
      (.seq (.ofBlock seedCode) repeatFragment)
    have run := (Fragment.Run.ofBlock et).seq (step.seq (Fragment.Run.ofBlock (root_advance_eval hp)))
    exact run.mono (by omega)
  · rw [rootWork, ite_eq_right h]
    have hc : (Cond.scalarLT 0 1).test (rootTestState m) = false := by simp [Cond.test, rootTestState, h]
    have es := seed_eval hp ho hh
    have er := repeat_run (m := seedState (rootTestState m)) span es.safe_end (sites h) (arith h)
    have e := Fragment.Run.branchFalse hc (.ofBlock .skip) ((Fragment.Run.ofBlock es).seq er)
    have run := (Fragment.Run.ofBlock et).seq (e.seq (Fragment.Run.ofBlock (root_advance_eval er.safe_end)))
    exact run.mono (by omega)

theorem driver_correct {I : Instance} {a : Cells I} {m : Mem} {P : ℚ → Prop}
    (layout : Layout I a m) (sites : Sites I a m) (safe : m.AllData P)
    (zero : P 0) (one : P 1) (arith : Arithmetic P I m) :
    fragment.Run P m (driverCost I.n I.m) (result I m) := by
  obtain ⟨ec, _⟩ := clear_correct layout safe zero
  have es := roots_setup_eval ec.safe_end
  let Inv := fun j (t : Mem) => t = driverState I m j ∧ t.AllData P ∧ j ≤ I.n
  obtain ⟨t, er, he, _, _⟩ := Fragment.Run.forRange_invariant 17 8 I.n
      (repeatCost I.n I.m+8) rootBody Inv (rootsSetupState (clearState m (I.n+I.m))) es.safe_end
      ⟨rfl, es.safe_end.putIndex _ _, Nat.zero_le _⟩ (by
        intro j t ht
        obtain ⟨rfl, hh, hj⟩ := ht
        have h := root_view layout sites hj
        exact ⟨hh, h.count, h.size⟩) (by
        intro j hj t ht
        obtain ⟨rfl, hs, _⟩ := ht
        have h := root_view layout sites hj.le
        have hi := layout.flags_high
        have ptr : 24 ≤ (driverState I m j).index 14 := by rw [h.ptrFlag]; omega
        have run := root_run ptr h.span hs zero one (sites j hj) (arith j hj)
        exact ⟨_, run, rfl, run.safe_end, hj⟩)
  subst t
  exact (Fragment.Run.ofBlock ec).seq ((Fragment.Run.ofBlock es).seq er)

instance : Fragment.FixedAccess fragment := by
  unfold fragment rootsFragment rootBody repeatFragment repeatBody
  infer_instance

open OAI.Optimization.LinearProgramming RAM
open V5Forest V5ForestRAM

private theorem flag_high {I : Instance} {a : Cells I} {m : Mem} (h : Layout I a m) :
    ∀ x, 24 ≤ a.flag x := by
  intro x
  have hbase := h.flags_high
  cases x with
  | inl i => rw [h.agent_flags]; omega
  | inr g => rw [h.good_flags]; omega

private theorem rep_index {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (H : ∀ x, 24 ≤ a.flag x) (h : Rep a m s) {r : ℕ} (hr : r < 24) (v : ℕ) :
    Rep a (m.putIndex r v) s := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  have hx := H x
  simpa [Memory.putIndex_ne _ (by omega : a.flag x ≠ r)] using h.2.2 x

private theorem rep_scalar {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (h : Rep a m s) {r : ℕ} (hr : r < 8) (v : ℚ) : Rep a (m.putData r v) s := by
  refine ⟨fun x => ?_, fun x q hx => ?_, h.2.2⟩
  · have hh := a.flag_high x
    simpa [Memory.putData_ne _ (by omega : a.flag x ≠ r)] using h.1 x
  · have hh := a.weight_high x
    simpa [Memory.putData_ne _ (by omega : a.weight x ≠ r)] using h.2.1 x q hx

private theorem seed_rep {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (h : Rep a m s) (i : I.Agent) (hF : m.index 14 = a.flag (.inl i))
    (hW : m.index 16 = a.weight (.inl i)) : Rep a (seedState m) (V5ForestBuild.seed s i) := by
  let t := m.putData 2 1
  have ht : Rep a t s := rep_scalar h (by decide : 2 < 8) 1
  let x : Vertex I := .inl i
  change Rep a ((t.putData (m.index 14) 1).putData (m.index 16) 1) (V5ForestBuild.seed s i)
  rw [hF, hW]
  change Rep a ((t.putData (a.flag x) 1).putData (a.weight x) 1) _
  refine ⟨?_, ?_, h.2.2⟩
  · intro z
    change ((t.putData (a.flag x) 1).putData (a.weight x) 1).data (a.flag z) =
      (if (Function.update s.scale x (some 1) z).isSome then 1 else 0)
    rw [Memory.putData_ne _ (a.disjoint z x)]
    by_cases he : z = x
    · subst z; simp
    · have hn := fun (h : a.flag z = a.flag x) => he (a.flag_inj h)
      rw [Memory.putData_ne _ hn, Function.update_of_ne he]
      exact ht.1 z
  · intro z q hz
    change Function.update s.scale x (some 1) z = some q at hz
    by_cases he : z = x
    · subst z
      have hq : (1 : ℚ) = q := by simpa using hz
      simp [hq]
    · rw [Function.update_of_ne he] at hz
      have hn := fun (h : a.weight z = a.weight x) => he (a.weight_inj h)
      rw [Memory.putData_ne _ hn, Memory.putData_ne _ (Ne.symm (a.disjoint x z))]
      exact ht.2.1 z q hz

private theorem passes_last {I : Instance} (j : ℕ) (s : V5ForestBuild.State I) :
    V5ForestBuild.passes (j+1) s = V5ForestBuild.pass (V5ForestBuild.passes j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => exact ih (V5ForestBuild.pass s)

private theorem repeat_rep {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (H : ∀ x, 24 ≤ a.flag x) (h : Rep a m s)
    (sites : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m j)))
    {j : ℕ} (hj : j ≤ I.n+I.m) : Rep a (repeatState I.n I.m m j) (V5ForestBuild.passes j s) := by
  induction j with
  | zero => exact rep_index H h (by decide : 18 < 24) _
  | succ j ih =>
    have hlt : j < I.n+I.m := by omega
    have ht := ih hlt.le
    have hr : Rep a (resetTableState (repeatState I.n I.m m j)) (V5ForestBuild.passes j s) :=
      rep_index H (rep_index H (rep_index H ht (by decide : 0 < 24) _)
        (by decide : 1 < 24) _) (by decide : 3 < 24) _
    have hp := table_rep hr (sites j hlt).entries
    rw [passes_last]
    exact rep_index H hp (by decide : 18 < 24) _

private def rootPrefix {I : Instance} (s : V5ForestBuild.State I) : ℕ → V5ForestBuild.State I
  | 0 => s
  | j+1 => if hj : j < I.n then V5ForestBuild.root (rootPrefix s j) ⟨j,hj⟩ else rootPrefix s j

private theorem rootPrefix_eq {I : Instance} (s : V5ForestBuild.State I) {j : ℕ} (hj : j ≤ I.n) :
    rootPrefix s j = ((List.finRange I.n).take j).foldl V5ForestBuild.root s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < I.n := by omega
    have hget : j < (List.finRange I.n).length := by simpa using hj'
    rw [rootPrefix, dite_eq_left hj', List.take_succ_eq_append_getElem hget, List.foldl_append,
      ih (by omega)]
    simp

private theorem rootWork_rep {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (H : ∀ x, 24 ≤ a.flag x) (h : Rep a m s) (i : I.Agent) (hF : m.index 14 = a.flag (.inl i))
    (hW : m.index 16 = a.weight (.inl i))
    (sites : ¬0 < rootFlag m → ∀ k < I.n+I.m, PassSite I a
      (resetTableState (repeatState I.n I.m (seedState (rootTestState m)) k))) :
    Rep a (rootWork I.n I.m m) (V5ForestBuild.root s i) := by
  have ht : Rep a (rootTestState m) s :=
    rep_scalar (rep_scalar h (by decide : 0 < 8) _) (by decide : 1 < 8) _
  have hb : 0 < rootFlag m ↔ (s.scale (.inl i)).isSome = true := by
    rw [rootFlag, hF, h.1]
    cases s.scale (.inl i) <;> simp
  by_cases hp : 0 < rootFlag m
  · simpa [rootWork, hp, V5ForestBuild.root, hb.1 hp] using ht
  · have hn : ¬ (s.scale (.inl i)).isSome = true := fun h => hp (hb.2 h)
    have hs := seed_rep ht i hF hW
    have H' := repeat_rep H hs (sites hp) le_rfl
    simpa [rootWork, hp, V5ForestBuild.root, hn] using H'

theorem driver_rep {I : Instance} {a : Cells I} {m : Mem}
    (layout : Layout I a m) (sites : Sites I a m) :
    Rep a (result I m) (V5ForestBuild.build I) := by
  have H := flag_high layout
  have aux (j : ℕ) (hj : j ≤ I.n) :
      Rep a (driverState I m j) (rootPrefix (V5ForestBuild.initial I) j) := by
    induction j with
    | zero =>
      exact rep_index H (rep_index H (rep_index H (clear_rep layout) (by decide : 14 < 24) _)
        (by decide : 16 < 24) _) (by decide : 17 < 24) _
    | succ j ih =>
      have hlt : j < I.n := by omega
      let i : I.Agent := ⟨j,hlt⟩
      have h := root_view layout sites hlt.le
      have hF : (driverState I m j).index 14 = a.flag (.inl i) := h.ptrFlag.trans (layout.agent_flags i).symm
      have hW : (driverState I m j).index 16 = a.weight (.inl i) := h.ptrFactor.trans (layout.agent_factors i).symm
      have hr := rootWork_rep H (ih hlt.le) i hF hW (sites j hlt)
      let w := rootWork I.n I.m (driverState I m j)
      let z := rootAdvanceState w
      have hz : Rep a z (V5ForestBuild.root (rootPrefix (V5ForestBuild.initial I) j) i) :=
        rep_index H (rep_index H hr (by decide : 14 < 24) (w.index 14+1))
          (by decide : 16 < 24) (w.index 16+1)
      have ht := rep_index H hz (by decide : 17 < 24) (z.index 17+1)
      simpa only [z, w, i, driverState, rootsState, rootPrefix, dite_eq_left hlt] using ht
  have h := aux I.n le_rfl
  simpa [result, rootPrefix_eq _ le_rfl, List.take_of_length_le, V5ForestBuild.build] using h

theorem factor_readout {I : Instance} {a : Cells I} {m : Mem} {s : V5ForestBuild.State I}
    (h : Rep a m s) (x : Vertex I) : decodedFactor a m x = s.value x := by
  cases e : s.scale x with
  | none => simp [decodedFactor, e, h.1, V5ForestBuild.State.value]
  | some q => simp [decodedFactor, e, h.1, h.2.1 x q e, V5ForestBuild.State.value]

open OAI.Optimization.LinearProgramming RAM
open V5ForestRAM V5RamSize

private theorem hzero (A : ℕ) : Height A 0 := (show Height 0 0 by unfold Height; decide).mono (Nat.zero_le _)
private theorem hone (A : ℕ) : Height A 1 := (show Height 0 1 by unfold Height; decide).mono (Nat.zero_le _)

private theorem prep_height {A : ℕ} {m : Mem} (hm : m.AllData (Height A)) :
    (prepare m).AllData (Height A) :=
  (((hm.putData 0 (hzero A)).putData 1 (hm _)).putData 2 (hm _)).putData 3 (hm _)

private theorem factor_height {A L : ℕ} {m : Mem} (hm : m.AllData (Height A))
    (hv : Height L (val m)) (b : Bool) : Height (A+L) (factor b m) := by
  cases b with
  | false => exact (hm _).mul hv
  | true => exact (hm _).div hv

private theorem entry_growth {A L : ℕ} {m : Mem} (hm : m.AllData (Height A)) (hv : Height L (val m)) :
    (entryEffect m).AllData (Height (A+L)) := by
  have hbase : (prepare m).AllData (Height (A+L)) :=
    fun r => (prep_height hm r).mono (Nat.le_add_right _ _)
  have grow (b : Bool) : (growEffect b m).AllData (Height (A+L)) := by
    have hf := factor_height hm hv b
    exact ((((hbase.putData 4 hf).putData _ hf).putIndex _ _).putData 5 (hone _)).putData _ (hone _)
  unfold entryEffect
  repeat' split
  all_goals first | exact grow _ | exact hbase

private theorem height_entry_safe {A L B : ℕ} {m : Mem} (hm : m.AllData (Height A))
    (hv : Height L (val m)) (hB : A+L ≤ B) : EntrySafety (fun q => RAM.ratBits q ≤ 3+2*B) m :=
  ⟨(hzero B).ratBits, (hone B).ratBits,
    fun _ _ _ => ((factor_height hm hv false).mono hB).ratBits,
    fun _ _ _ => ((factor_height hm hv true).mono hB).ratBits⟩

private theorem row_growth {m : Mem} {A L cols : ℕ} (hm : m.AllData (Height A))
    (hv : ∀ j < cols, Height L (val (rowState 1 m j))) {j : ℕ} (hj : j ≤ cols) :
    (rowState 1 m j).AllData (Height (A+j*L)) := by
  induction j with
  | zero => simpa [Memory.AllData, rowState] using hm
  | succ j ih =>
    have h := entry_growth (ih (by omega)) (hv j (by omega))
    simpa [Memory.AllData, rowState, rowStep, advanceState, Nat.succ_mul, Nat.add_assoc] using h

private theorem site_height {I : Instance} {a : Cells I} {m : Mem} {L : ℕ} (h : PassSite I a m)
    (hv : ∀ i g, Height L (I.v i g)) {i g : ℕ} (hi : i < I.n) (hg : g < I.m) :
    Height L (val (entryPoint I m i g)) := by
  rw [(h.entries ⟨i,hi⟩ ⟨g,hg⟩).valuation]
  exact hv _ _

private theorem table_growth {I : Instance} {a : Cells I} {m : Mem} {A L : ℕ}
    (h : PassSite I a m) (hm : m.AllData (Height A)) (hv : ∀ i g, Height L (I.v i g))
    {j : ℕ} (hj : j ≤ I.n) : (tableState 1 I.m m j).AllData (Height (A+j*(I.m*L))) := by
  induction j with
  | zero => simpa [Memory.AllData, tableState] using hm
  | succ j ih =>
    have hlt : j < I.n := by omega
    let t := resetGoodState (tableState 1 I.m m j)
    have init : t.AllData (Height (A+j*(I.m*L))) := ih hlt.le
    have H := row_growth init (fun g hg => site_height h hv hlt hg) (j := I.m) le_rfl
    simpa [Memory.AllData, tableState, tableRowEnd, advanceState, t, Nat.succ_mul, Nat.add_assoc] using H

private theorem repeat_growth {I : Instance} {a : Cells I} {m : Mem} {A L : ℕ}
    (hm : m.AllData (Height A)) (hv : ∀ i g, Height L (I.v i g))
    (sites : ∀ k < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m k)))
    {k : ℕ} (hk : k ≤ I.n+I.m) :
    (repeatState I.n I.m m k).AllData (Height (A+k*(I.n*(I.m*L)))) := by
  induction k with
  | zero => simpa [Memory.AllData, repeatState] using hm
  | succ k ih =>
    have hlt : k < I.n+I.m := by omega
    let t := resetTableState (repeatState I.n I.m m k)
    have init : t.AllData (Height (A+k*(I.n*(I.m*L)))) := ih hlt.le
    have H := table_growth (sites k hlt) init hv (j := I.n) le_rfl
    simpa [Memory.AllData, repeatState, repeatEnd, t, Nat.succ_mul, Nat.add_assoc] using H

private theorem test_height {A : ℕ} {m : Mem} (hm : m.AllData (Height A)) :
    (rootTestState m).AllData (Height A) := (hm.putData 0 (hzero A)).putData 1 (hm _)

private theorem seed_height {A : ℕ} {m : Mem} (hm : m.AllData (Height A)) :
    (seedState m).AllData (Height A) :=
  ((hm.putData 2 (hone A)).putData _ (hone A)).putData _ (hone A)

private theorem roots_growth {I : Instance} {a : Cells I} {m : Mem} {A L : ℕ}
    (hm : m.AllData (Height A)) (layout : Layout I a m) (sites : Sites I a m)
    (hv : ∀ i g, Height L (I.v i g)) {j : ℕ} (hj : j ≤ I.n) :
    (driverState I m j).AllData (Height (A+j*((I.n+I.m)*(I.n*(I.m*L))))) := by
  induction j with
  | zero =>
    have H := (clear_correct layout hm (hzero A)).1.safe_end
    simpa [Memory.AllData, driverState, rootsState, rootsSetupState] using H
  | succ j ih =>
    have hlt : j < I.n := by omega
    have ht := test_height (ih hlt.le)
    change (rootWork I.n I.m (driverState I m j)).AllData _
    by_cases h : 0 < rootFlag (driverState I m j)
    · rw [rootWork, ite_eq_left h]
      exact fun r => (ht r).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ j)) _)
    · rw [rootWork, ite_eq_right h]
      have H := repeat_growth (seed_height ht) hv (sites j hlt h) (k := I.n+I.m) le_rfl
      simpa [Nat.succ_mul, Nat.add_assoc] using H

private theorem height_position {I : Instance} {A L j k i g : ℕ}
    (hj : j < I.n) (hk : k < I.n+I.m) (hi : i < I.n) (hg : g < I.m) :
    A+j*((I.n+I.m)*(I.n*(I.m*L)))+k*(I.n*(I.m*L))+i*(I.m*L)+g*L+L ≤ heightBudget I A L := by
  let T := I.m*L
  let S := I.n*T
  let R := (I.n+I.m)*S
  have hg' : g*L+L ≤ T := by
    simpa [T, Nat.succ_mul] using Nat.mul_le_mul_right L (Nat.succ_le_of_lt hg)
  have hi' : i*T+(g*L+L) ≤ S :=
    (Nat.add_le_add_left hg' _).trans (by
      simpa [S, Nat.succ_mul] using Nat.mul_le_mul_right T (Nat.succ_le_of_lt hi))
  have hk' : k*S+(i*T+(g*L+L)) ≤ R :=
    (Nat.add_le_add_left hi' _).trans (by
      simpa [R, Nat.succ_mul] using Nat.mul_le_mul_right S (Nat.succ_le_of_lt hk))
  have hj' : j*R+(k*S+(i*T+(g*L+L))) ≤ I.n*R :=
    (Nat.add_le_add_left hk' _).trans (by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right R (Nat.succ_le_of_lt hj))
  simpa [T, S, R, heightBudget, Nat.add_assoc] using Nat.add_le_add_left hj' A

theorem driver_height {I : Instance} {a : Cells I} {m : Mem} {A L : ℕ}
    (layout : Layout I a m) (sites : Sites I a m) (initial : m.AllData (V5RamSize.Height A))
    (valuations : ∀ i g, V5RamSize.Height L (I.v i g)) :
    fragment.Run (fun q => RAM.ratBits q ≤ 3 + 2 * heightBudget I A L) m (driverCost I.n I.m) (result I m) := by
  have hs : m.AllData (fun q => RAM.ratBits q ≤ 3 + 2 * heightBudget I A L) :=
    fun r => ((initial r).mono (Nat.le_add_right _ _)).ratBits
  apply driver_correct layout sites hs (hzero _).ratBits (hone _).ratBits
  intro j hj hskip k hk i hi g hg
  have hr := roots_growth initial layout sites valuations hj.le
  have hp := repeat_growth (seed_height (test_height hr)) valuations (sites j hj hskip) hk.le
  have hsite := sites j hj hskip k hk
  have hb := table_growth hsite hp valuations hi.le
  let t := resetGoodState (tableState 1 I.m (passStart I m j k) i)
  have ht : t.AllData (Height (A+j*((I.n+I.m)*(I.n*(I.m*L)))+k*(I.n*(I.m*L))+i*(I.m*L))) := hb
  have hgrowth := row_growth ht (fun u hu => site_height hsite valuations hi hu) hg.le
  exact height_entry_safe hgrowth (site_height hsite valuations hi hg)
    (height_position (A := A) (L := L) hj hk hi hg)

open OAI.Optimization.LinearProgramming RAM
open V5ForestRAM

theorem driver_polyCost (n cols : ℕ) : driverCost n cols ≤ RAM.polyBound 70 4 (n+cols) := by
  let t := n+cols+1
  have ht : 0 < t := by dsimp [t]; omega
  have h0 : 1 ≤ t^4 := by simpa using (Nat.pow_le_pow_right ht (by decide : 0 ≤ 4))
  have h1 : t ≤ t^4 := by simpa using (Nat.pow_le_pow_right ht (by decide : 1 ≤ 4))
  have h2 : t^2 ≤ t^4 := Nat.pow_le_pow_right ht (by decide)
  have h3 : t^3 ≤ t^4 := Nat.pow_le_pow_right ht (by decide)
  calc
    driverCost n cols = 8*(n+cols)+10 + n*((n+cols)*(n*(22*cols+9)+8)+13) := by
      unfold driverCost clearCost repeatCost tableCost rowCost
      ring
    _ ≤ 8*t+10 + t*(t*(t*(22*t+9)+8)+13) := by
      gcongr <;> dsimp [t] <;> omega
    _ ≤ 70*t^4 := by nlinarith

theorem driver_factors {I : Instance} {a : Cells I} {m : Mem}
    (layout : Layout I a m) (sites : Sites I a m) :
    (∀ i, decodedFactor a (result I m) (.inl i) = (V5ForestBuild.factors I).rho i) ∧
    (∀ g, decodedFactor a (result I m) (.inr g) = (V5ForestBuild.factors I).kappa g) :=
  ⟨fun i => factor_readout (driver_rep layout sites) (.inl i),
   fun g => factor_readout (driver_rep layout sites) (.inr g)⟩

open OAI.Optimization.LinearProgramming RAM
open V5Forest V5ForestRAM

theorem driver_header_frame {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    (layout : Layout I a m) (sites : Sites I a m) (lo : 8 ≤ r) (hi : r < 19)
    (ha : r ≠ 14) (hb : r ≠ 16) (hc : r ≠ 17) (hd : r ≠ 18) :
    (result I m).index r = m.index r := by
  have H (j : ℕ) (hj : j ≤ I.n) : (driverState I m j).index r = m.index r := by
    induction j with
    | zero =>
      have e := (clear_view layout.flags_high layout.factors_high (I.n+I.m)).controls r hi
      simpa [driverState, rootsState, rootsSetupState, ha, hb, hc] using e
    | succ j ih =>
      have hlt : j < I.n := by omega
      have hframe := work_frame sites hlt lo (by omega : r < 24) hd
      change ((rootAdvanceState (rootWork I.n I.m (driverState I m j))).putIndex 17 _).index r = _
      rw [Memory.putIndex_ne _ hc]
      simp only [rootAdvanceState, Memory.putIndex_ne _ ha, Memory.putIndex_ne _ hb]
      exact hframe.trans (ih hlt.le)
  exact H _ le_rfl

private theorem clear_cell {I : Instance} {a : Cells I} {m : Mem} (h : Layout I a m)
    {j : ℕ} (hj : j < I.n+I.m) : ∃ x, a.flag x = m.index 12+j ∧ a.weight x = m.index 13+j := by
  by_cases hi : j < I.n
  · exact ⟨.inl ⟨j,hi⟩, h.agent_flags _, h.agent_factors _⟩
  · let g : I.Good := ⟨j-I.n, by omega⟩
    refine ⟨.inr g, ?_, ?_⟩
    · rw [h.good_flags]; dsimp [g]; omega
    · rw [h.good_factors]; dsimp [g]; omega

private theorem clear_preserves {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    (h : Layout I a m) (high : 24 ≤ r) (hd : ∀ x, r ≠ a.flag x ∧ r ≠ a.weight x)
    {j : ℕ} (hj : j ≤ I.n+I.m) : (clearState m j).data r = m.data r := by
  induction j with
  | zero => simp [clearState, clearSetupState, Memory.putData_ne _ (by omega : r ≠ 0)]
  | succ j ih =>
    obtain ⟨x, hflag, hweight⟩ := clear_cell h (by omega : j < I.n+I.m)
    have v := clear_view h.flags_high h.factors_high j
    have hf : r ≠ (clearState m j).index 19 := by rw [v.flagsPtr, ← hflag]; exact (hd x).1
    have hw : r ≠ (clearState m j).index 20 := by rw [v.factorsPtr, ← hweight]; exact (hd x).2
    simpa [clearState, clearEnd, clearWrite, Memory.putData_ne _ hf, Memory.putData_ne _ hw] using ih (by omega)

private theorem entry_preserves {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    {i : I.Agent} {g : I.Good} (h : EntryAt a m i g) (hr : 24 ≤ r)
    (hd : ∀ x, r ≠ a.flag x ∧ r ≠ a.weight x) : (entryEffect m).data r = m.data r := by
  have h1 : r ≠ m.index 1 := by rw [h.agent_flag]; exact (hd (.inl i)).1
  have h2 : r ≠ m.index 2 := by rw [h.good_flag]; exact (hd (.inr g)).1
  have h3 : r ≠ m.index 3 := by rw [h.agent_weight]; exact (hd (.inl i)).2
  have h4 : r ≠ m.index 4 := by rw [h.good_weight]; exact (hd (.inr g)).2
  have hp : (prepare m).data r = m.data r := by
    simp [prepare, Memory.putData_ne _ (by omega : r ≠ 0), Memory.putData_ne _ (by omega : r ≠ 1),
      Memory.putData_ne _ (by omega : r ≠ 2), Memory.putData_ne _ (by omega : r ≠ 3)]
  have hg (b : Bool) : (growEffect b m).data r = m.data r := by
    cases b <;> simp [growEffect, output, dst, child, father, h1, h2, h3, h4,
      Memory.putData_ne _ (by omega : r ≠ 4), Memory.putData_ne _ (by omega : r ≠ 5), hp]
  unfold entryEffect
  repeat' split
  all_goals first | exact hp | exact hg _

private theorem table_preserves {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    (h : PassSite I a m) (high : 24 ≤ r) (hd : ∀ x, r ≠ a.flag x ∧ r ≠ a.weight x)
    {j : ℕ} (hj : j ≤ I.n) : (tableState 1 I.m m j).data r = m.data r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt : j < I.n := by omega
    let t := resetGoodState (tableState 1 I.m m j)
    have aux (k : ℕ) (hk : k ≤ I.m) : (rowState 1 t k).data r = t.data r := by
      induction k with
      | zero => rfl
      | succ k ik =>
        have hlt' : k < I.m := by omega
        have atEntry : EntryAt a (rowState 1 t k) ⟨j,hlt⟩ ⟨k,hlt'⟩ := by
          simpa [entryPoint, t] using h.entries ⟨j,hlt⟩ ⟨k,hlt'⟩
        change (entryEffect (rowState 1 t k)).data r = t.data r
        exact (entry_preserves atEntry high hd).trans (ik hlt'.le)
    change (rowState 1 t I.m).data r = m.data r
    exact (aux _ le_rfl).trans (ih hlt.le)

private theorem repeat_preserves {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    (sites : ∀ k < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m k)))
    (high : 24 ≤ r) (hd : ∀ x, r ≠ a.flag x ∧ r ≠ a.weight x) {k : ℕ} (hk : k ≤ I.n+I.m) :
    (repeatState I.n I.m m k).data r = m.data r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < I.n+I.m := by omega
    exact (table_preserves (sites k hlt) high hd le_rfl).trans (ih hlt.le)

theorem driver_data_frame {I : Instance} {a : Cells I} {m : Mem} {r : ℕ}
    (layout : Layout I a m) (sites : Sites I a m) (high : 24 ≤ r)
    (disjoint : ∀ x, r ≠ a.flag x ∧ r ≠ a.weight x) : (result I m).data r = m.data r := by
  have H (j : ℕ) (hj : j ≤ I.n) : (driverState I m j).data r = m.data r := by
    induction j with
    | zero => exact clear_preserves layout high disjoint le_rfl
    | succ j ih =>
      have hlt : j < I.n := by omega
      let v := driverState I m j
      have test : (rootTestState v).data r = v.data r := by
        simp [rootTestState, Memory.putData_ne _ (by omega : r ≠ 0), Memory.putData_ne _ (by omega : r ≠ 1)]
      change (rootWork I.n I.m v).data r = m.data r
      by_cases h : 0 < rootFlag v
      · rw [rootWork, ite_eq_left h, test]
        exact ih hlt.le
      · let i : I.Agent := ⟨j,hlt⟩
        have info := root_view layout sites hlt.le
        have hf : r ≠ v.index 14 := by
          rw [show v.index 14 = a.flag (.inl i) from info.ptrFlag.trans (layout.agent_flags i).symm]
          exact (disjoint (.inl i)).1
        have hw : r ≠ v.index 16 := by
          rw [show v.index 16 = a.weight (.inl i) from info.ptrFactor.trans (layout.agent_factors i).symm]
          exact (disjoint (.inl i)).2
        have seed : (seedState (rootTestState v)).data r = v.data r := by
          simp [seedState, rootTestState, Memory.putData_ne _ hf, Memory.putData_ne _ hw,
            Memory.putData_ne _ (by omega : r ≠ 0), Memory.putData_ne _ (by omega : r ≠ 1),
            Memory.putData_ne _ (by omega : r ≠ 2)]
        rw [rootWork, ite_eq_right h, repeat_preserves (sites j hlt h) high disjoint le_rfl, seed]
        exact ih hlt.le
  exact H _ le_rfl


private def liveHeaders : List ℕ := [6, 8, 9, 10, 11, 12, 13, 15]

private def StableHeaders (s t : Mem) : Prop := ∀ r ∈ liveHeaders, t.index r = s.index r

private def MaskValues (I : Instance) (s t : Mem) : Prop :=
  ∀ (i : I.Agent) (g : I.Good), t.data (s.index 11 + i.val * I.m + g.val) = I.v i g

private structure TableView (I : Instance) (s : Mem) (j : ℕ) (t : Mem) : Prop where
  header : StableHeaders s t
  data : MaskValues I s t
  vals : t.index 0 = s.index 11 + j * I.m
  flags : t.index 1 = s.index 12 + j
  factors : t.index 3 = s.index 13 + j

private theorem live_r {r : ℕ} (h : r ∈ liveHeaders) : r = 6 ∨ 8 ≤ r ∧ r < 19 := by
  simp only [liveHeaders, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

private theorem table_starts {I : Instance} {s z : Mem} (h : StableHeaders s z)
    (hv : MaskValues I s z) : TableView I s 0 (resetTableState z) := by
  refine ⟨?_, hv, ?_, ?_, ?_⟩
  · intro r hr
    have h' := live_r hr
    simpa [resetTableState, Memory.putIndex_ne _ (by omega : r ≠ 0),
      Memory.putIndex_ne _ (by omega : r ≠ 1), Memory.putIndex_ne _ (by omega : r ≠ 3)] using h r hr
  · simp [resetTableState, h 11 (by decide : 11 ∈ liveHeaders)]
  · simp [resetTableState, h 12 (by decide : 12 ∈ liveHeaders)]
  · simp [resetTableState, h 13 (by decide : 13 ∈ liveHeaders)]

private theorem table_entry_sites {I : Instance} {a : Cells I} {s z : Mem}
    (L : Layout I a s) (vhigh : 24 ≤ s.index 11)
    (fg : s.index 9 = s.index 12 + I.n) (wg : s.index 10 = s.index 13 + I.n)
    (away : ∀ (i : I.Agent) (g : I.Good) x,
      s.index 11 + i.val * I.m + g.val ≠ a.flag x ∧ s.index 11 + i.val * I.m + g.val ≠ a.weight x)
    (init : TableView I s 0 z) : PassSite I a z ∧
      ∀ j ≤ I.n, TableView I s j (tableState 1 I.m z j) := by
  have row {j : ℕ} (hj : j < I.n) (view : TableView I s j (tableState 1 I.m z j)) :
      let v := resetGoodState (tableState 1 I.m z j)
      Ready v ∧ 24 ≤ v.index 1 ∧ 24 ≤ v.index 2 ∧ v.index 6 = I.m ∧
      (∀ g : I.Good, EntryAt a (rowState 1 v g.val) ⟨j,hj⟩ g) ∧
      TableView I s (j+1) (tableState 1 I.m z (j+1)) := by
    let t := tableState 1 I.m z j
    let v := resetGoodState t
    have v0 : v.index 0 = s.index 11 + j * I.m := by simpa [v, resetGoodState] using view.vals
    have v1 : v.index 1 = s.index 12 + j := by simpa [v, resetGoodState] using view.flags
    have v2 : v.index 2 = s.index 12 + I.n := by simpa [v, resetGoodState, fg] using view.header 9 (by decide)
    have v3 : v.index 3 = s.index 13 + j := by simpa [v, resetGoodState] using view.factors
    have v4 : v.index 4 = s.index 13 + I.n := by simpa [v, resetGoodState, wg] using view.header 10 (by decide)
    have high1 : 24 ≤ v.index 1 := by rw [v1]; have := L.flags_high; omega
    have high2 : 24 ≤ v.index 2 := by rw [v2]; have := L.flags_high; omega
    have hv : Ready v := by
      intro r hr
      interval_cases r
      · rw [v0]; omega
      · omega
      · omega
      · rw [v3]; have := L.factors_high; omega
      · rw [v4]; have := L.factors_high; omega
    have frame : StableHeaders s v := by
      intro r hr
      have hr' := live_r hr
      simpa [v, resetGoodState, Memory.putIndex_ne _ (by omega : r ≠ 2),
        Memory.putIndex_ne _ (by omega : r ≠ 4)] using view.header r hr
    have idx0 (k : ℕ) : (rowState 1 v k).index 0 = s.index 11 + j * I.m + k := by
      simpa [v0] using (row_indices (stride := 1) (j := k) (r := 0) hv (by decide))
    have idx1 (k : ℕ) : (rowState 1 v k).index 1 = s.index 12 + j := by
      simpa [v1] using (row_indices (stride := 1) (j := k) (r := 1) hv (by decide))
    have idx2 (k : ℕ) : (rowState 1 v k).index 2 = s.index 12 + I.n + k := by
      simpa [v2] using (row_indices (stride := 1) (j := k) (r := 2) hv (by decide))
    have idx3 (k : ℕ) : (rowState 1 v k).index 3 = s.index 13 + j := by
      simpa [v3] using (row_indices (stride := 1) (j := k) (r := 3) hv (by decide))
    have idx4 (k : ℕ) : (rowState 1 v k).index 4 = s.index 13 + I.n + k := by
      simpa [v4] using (row_indices (stride := 1) (j := k) (r := 4) hv (by decide))
    have site (g : I.Good) (hvals : MaskValues I s (rowState 1 v g.val)) :
        EntryAt a (rowState 1 v g.val) ⟨j,hj⟩ g := by
      refine ⟨?_, ?_, (idx1 _).trans (L.agent_flags ⟨j,hj⟩).symm,
        (idx2 _).trans (L.good_flags g).symm, (idx3 _).trans (L.agent_factors ⟨j,hj⟩).symm,
        (idx4 _).trans (L.good_factors g).symm⟩
      · unfold val
        rw [idx0]
        exact hvals ⟨j,hj⟩ g
      · rw [idx0]; omega
    have data (k : ℕ) (hk : k ≤ I.m) : MaskValues I s (rowState 1 v k) := by
      induction k with
      | zero => exact view.data
      | succ k ih =>
        have hlt : k < I.m := by omega
        have hprev := ih hlt.le
        have current := site ⟨k,hlt⟩ hprev
        intro i g
        let x := s.index 11 + i.val * I.m + g.val
        change (entryEffect (rowState 1 v k)).data x = I.v i g
        exact (entry_preserves current (by omega) (away i g)).trans (hprev i g)
    have roll : TableView I s (j+1) (tableState 1 I.m z (j+1)) := by
      refine ⟨?_, data _ le_rfl, ?_, ?_, ?_⟩
      · intro r hr
        have hr' := live_r hr
        have he : (rowState 1 v I.m).index r = v.index r := by
          rcases hr' with rfl | ⟨lo,hi⟩
          · simpa using (row_indices (stride := 1) (j := I.m) (r := 6) hv (by decide))
          · exact high_row lo (by omega) hv high1 high2 _
        change ((advanceState (advanceState (rowState 1 v I.m) 1 1) 3 1).putIndex 7 _).index r = _
        simpa only [advanceState, Memory.putIndex_ne _ (by omega : r ≠ 7),
          Memory.putIndex_ne _ (by omega : r ≠ 3), Memory.putIndex_ne _ (by omega : r ≠ 1), he] using frame r hr
      · change ((advanceState (advanceState (rowState 1 v I.m) 1 1) 3 1).putIndex 7 _).index 0 = _
        simp [advanceState, idx0, Nat.succ_mul, Nat.add_assoc]
      · change ((advanceState (advanceState (rowState 1 v I.m) 1 1) 3 1).putIndex 7 _).index 1 = _
        simp [advanceState, idx1, Nat.add_assoc]
      · change ((advanceState (advanceState (rowState 1 v I.m) 1 1) 3 1).putIndex 7 _).index 3 = _
        simp [advanceState, idx3, Nat.add_assoc]
    exact ⟨hv, high1, high2, (frame 6 (by decide)).trans L.cols, fun g =>
      site g (data g.val g.isLt.le), roll⟩
  have states (j : ℕ) (hj : j ≤ I.n) : TableView I s j (tableState 1 I.m z j) := by
    induction j with
    | zero =>
      refine ⟨?_, init.data, ?_, ?_, ?_⟩
      · intro r hr
        have hd := live_r hr
        simpa [tableState, Memory.putIndex_ne _ (by omega : r ≠ 7)] using init.header r hr
      · simpa [tableState] using init.vals
      · simpa [tableState] using init.flags
      · simpa [tableState] using init.factors
    | succ j ih => exact (row (by omega) (ih (by omega))).2.2.2.2.2
  refine ⟨⟨(init.header 8 (by decide)).trans L.rows, ?_, ?_⟩, states⟩
  · intro j hj
    have h := row hj (states j hj.le)
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro i g
    exact (row i.isLt (states i.val i.isLt.le)).2.2.2.2.1 g

private structure DriverView (I : Instance) (s : Mem) (j : ℕ) (t : Mem) : Prop where
  header : StableHeaders s t
  data : MaskValues I s t
  flag : t.index 14 = s.index 12 + j
  weight : t.index 16 = s.index 13 + j

theorem driver_sites {I : Instance} {a : Cells I} {s : Mem} (layout : Layout I a s)
    (valHigh : 24 ≤ s.index 11) (goodFlags : s.index 9 = s.index 12 + I.n)
    (goodFactors : s.index 10 = s.index 13 + I.n)
    (values : ∀ (i : I.Agent) (g : I.Good), s.data (s.index 11 + i.val * I.m + g.val) = I.v i g)
    (away : ∀ (i : I.Agent) (g : I.Good) x,
      s.index 11 + i.val * I.m + g.val ≠ a.flag x ∧ s.index 11 + i.val * I.m + g.val ≠ a.weight x) :
    Sites I a s := by
  have spans (z : Mem) (hidx : StableHeaders s z) (hdata : MaskValues I s z) (k : ℕ) :
      StableHeaders s (repeatState I.n I.m z k) ∧ MaskValues I s (repeatState I.n I.m z k) := by
    induction k with
    | zero =>
      refine ⟨?_, hdata⟩
      intro r hr
      have h18 : r ≠ 18 := by intro he; subst r; exact (by decide : 18 ∉ liveHeaders) hr
      simpa [repeatState, Memory.putIndex_ne _ h18] using hidx r hr
    | succ k ih =>
      obtain ⟨_, h⟩ := table_entry_sites layout valHigh goodFlags goodFactors away (table_starts ih.1 ih.2)
      have done := h I.n le_rfl
      refine ⟨?_, done.data⟩
      intro r hr
      have h18 : r ≠ 18 := by intro he; subst r; exact (by decide : 18 ∉ liveHeaders) hr
      simpa [repeatState, repeatEnd, Memory.putIndex_ne _ h18] using done.header r hr
  have rootStep {j : ℕ} (jlt : j < I.n) (v : Mem) (h : DriverView I s j v) :
      let z := seedState (rootTestState v)
      (∀ k < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m z k))) ∧
      DriverView I s (j+1) ((rootAdvanceState (rootWork I.n I.m v)).putIndex 17
        ((rootAdvanceState (rootWork I.n I.m v)).index 17+1)) := by
    let z := seedState (rootTestState v)
    have testData : MaskValues I s (rootTestState v) := by
      intro i g
      have h0 : s.index 11 + i.val * I.m + g.val ≠ 0 := by omega
      have h1 : s.index 11 + i.val * I.m + g.val ≠ 1 := by omega
      simpa [rootTestState, Memory.putData_ne _ h0, Memory.putData_ne _ h1] using h.data i g
    have seedData : MaskValues I s z := by
      intro i g
      let c := s.index 11 + i.val * I.m + g.val
      have h0 : c ≠ 2 := by dsimp [c]; omega
      have h1 : c ≠ v.index 14 := by rw [h.flag, ← layout.agent_flags ⟨j,jlt⟩]; exact (away i g _).1
      have h2 : c ≠ v.index 16 := by rw [h.weight, ← layout.agent_factors ⟨j,jlt⟩]; exact (away i g _).2
      change z.data c = I.v i g
      have h14 : c ≠ (rootTestState v).index 14 := h1
      have h16 : c ≠ (rootTestState v).index 16 := h2
      simp only [z, seedState, Memory.putData_ne _ h0, Memory.putData_ne _ h14, Memory.putData_ne _ h16]
      exact testData i g
    have zs : ∀ k < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m z k)) := by
      intro k hk
      obtain ⟨hh, hd⟩ := spans z h.header seedData k
      exact (table_entry_sites layout valHigh goodFlags goodFactors away (table_starts hh hd)).1
    have st : StableHeaders s (rootWork I.n I.m v) ∧ MaskValues I s (rootWork I.n I.m v) ∧
        (rootWork I.n I.m v).index 14 = v.index 14 ∧ (rootWork I.n I.m v).index 16 = v.index 16 := by
      unfold rootWork
      split
      · exact ⟨h.header, testData, rfl, rfl⟩
      · have fr := (repeat_view zs le_rfl).2
        obtain ⟨hh, hd⟩ := spans z h.header seedData (I.n+I.m)
        exact ⟨hh, hd, fr 14 (by decide) (by decide) (by decide), fr 16 (by decide) (by decide) (by decide)⟩
    refine ⟨zs, ?_, st.2.1, ?_, ?_⟩
    · intro r hr
      have hb := live_r hr
      have h14 : r ≠ 14 := by intro he; subst r; exact (by decide : 14 ∉ liveHeaders) hr
      have h16 : r ≠ 16 := by intro he; subst r; exact (by decide : 16 ∉ liveHeaders) hr
      have h17 : r ≠ 17 := by intro he; subst r; exact (by decide : 17 ∉ liveHeaders) hr
      simpa [rootAdvanceState, Memory.putIndex_ne _ h14, Memory.putIndex_ne _ h16,
        Memory.putIndex_ne _ h17] using st.1 r hr
    · simp [rootAdvanceState, st.2.2.1, h.flag, Nat.add_assoc]
    · simp [rootAdvanceState, st.2.2.2, h.weight, Nat.add_assoc]
  have view (j : ℕ) (hj : j ≤ I.n) : DriverView I s j (driverState I s j) := by
    induction j with
    | zero =>
      have hc := clear_view layout.flags_high layout.factors_high (I.n+I.m)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        have h' := live_r hr
        have h14 : r ≠ 14 := by intro he; subst r; exact (by decide : 14 ∉ liveHeaders) hr
        have h16 : r ≠ 16 := by intro he; subst r; exact (by decide : 16 ∉ liveHeaders) hr
        have h17 : r ≠ 17 := by intro he; subst r; exact (by decide : 17 ∉ liveHeaders) hr
        simpa [driverState, rootsState, rootsSetupState, Memory.putIndex_ne _ h14,
          Memory.putIndex_ne _ h16, Memory.putIndex_ne _ h17] using hc.controls r (by omega)
      · intro i g
        exact (clear_preserves layout (by omega) (away i g) le_rfl).trans (values i g)
      · simpa [driverState, rootsState, rootsSetupState] using hc.controls 12 (by decide)
      · simpa [driverState, rootsState, rootsSetupState] using hc.controls 13 (by decide)
    | succ j ih =>
      have hj' : j < I.n := by omega
      exact (rootStep hj' _ (ih hj'.le)).2
  intro j hj _ k hk
  exact (rootStep hj _ (view j hj.le)).1 k hk

private theorem clear_index_frame {I : Instance} {a : Cells I} {s : Mem} (L : Layout I a s)
    {r : ℕ} (hr : 24 ≤ r) (hf : ∀ x, r ≠ a.flag x) (j : ℕ) (hj : j ≤ I.n+I.m) :
    (clearState s j).index r = s.index r := by
  induction j with
  | zero => simp [clearState, clearSetupState, Memory.putIndex_ne _ (by omega : r ≠ 19),
      Memory.putIndex_ne _ (by omega : r ≠ 20), Memory.putIndex_ne _ (by omega : r ≠ 21),
      Memory.putIndex_ne _ (by omega : r ≠ 22)]
  | succ j ih =>
    obtain ⟨x, eq, _⟩ := clear_cell L (by omega : j < I.n+I.m)
    have hptr := (clear_view L.flags_high L.factors_high j).flagsPtr
    have hflag : r ≠ (clearState s j).index 19 := by rw [hptr, ← eq]; exact hf x
    simpa [clearState, clearEnd, clearWrite, Memory.putIndex_ne _ hflag,
      Memory.putIndex_ne _ (by omega : r ≠ 19), Memory.putIndex_ne _ (by omega : r ≠ 20),
      Memory.putIndex_ne _ (by omega : r ≠ 21)] using ih (by omega)

private theorem entry_index_frame {I : Instance} {a : Cells I} {s : Mem} {i : I.Agent} {g : I.Good}
    (h : EntryAt a s i g) {r : ℕ} (hf : ∀ x, r ≠ a.flag x) :
    (entryEffect s).index r = s.index r := by
  have h1 : r ≠ s.index 1 := by rw [h.agent_flag]; exact hf _
  have h2 : r ≠ s.index 2 := by rw [h.good_flag]; exact hf _
  have go (side : Bool) : (growEffect side s).index r = s.index r := by
    cases side <;> simp [growEffect, output, child, h1, h2]
  unfold entryEffect
  repeat' split
  all_goals first | exact go _ | rfl

private theorem table_index_frame {I : Instance} {a : Cells I} {s : Mem} (h : PassSite I a s)
    {r : ℕ} (hr : 24 ≤ r) (hf : ∀ x, r ≠ a.flag x) (j : ℕ) (hj : j ≤ I.n) :
    (tableState 1 I.m s j).index r = s.index r := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  have h2 : r ≠ 2 := by omega
  have h3 : r ≠ 3 := by omega
  have h4 : r ≠ 4 := by omega
  have h5 : r ≠ 5 := by omega
  have h7 : r ≠ 7 := by omega
  induction j with
  | zero => simp [tableState, Memory.putIndex_ne _ h7]
  | succ j ih =>
    let t := resetGoodState (tableState 1 I.m s j)
    have row (k : ℕ) (hk : k ≤ I.m) : (rowState 1 t k).index r = t.index r := by
      induction k with
      | zero => simp [rowState, Memory.putIndex_ne _ h5]
      | succ k ik =>
        have jlt : j < I.n := by omega
        have klt : k < I.m := by omega
        have atEntry : EntryAt a (rowState 1 t k) ⟨j,jlt⟩ ⟨k,klt⟩ := h.entries ⟨j,jlt⟩ ⟨k,klt⟩
        simpa [rowState, rowStep, advanceState, Memory.putIndex_ne _ h0, Memory.putIndex_ne _ h2,
          Memory.putIndex_ne _ h4, Memory.putIndex_ne _ h5, entry_index_frame atEntry hf] using ik (by omega)
    change ((advanceState (advanceState (rowState 1 t I.m) 1 1) 3 1).putIndex 7 _).index r = _
    rw [Memory.putIndex_ne _ h7]
    simp only [advanceState, Memory.putIndex_ne _ h1, Memory.putIndex_ne _ h3]
    rw [row I.m le_rfl]
    simpa [t, resetGoodState, Memory.putIndex_ne _ h2, Memory.putIndex_ne _ h4] using ih (by omega)

private theorem repeat_index_frame {I : Instance} {a : Cells I} {s : Mem}
    (sites : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m s j)))
    {r : ℕ} (hr : 24 ≤ r) (hf : ∀ x, r ≠ a.flag x) (j : ℕ) (hj : j ≤ I.n+I.m) :
    (repeatState I.n I.m s j).index r = s.index r := by
  have h18 : r ≠ 18 := by omega
  induction j with
  | zero => simp [repeatState, Memory.putIndex_ne _ h18]
  | succ j ih =>
    have hs := table_index_frame (sites j (by omega)) hr hf I.n le_rfl
    rw [repeatState, Memory.putIndex_ne _ h18, repeatEnd, hs]
    simpa [resetTableState, Memory.putIndex_ne _ (by omega : r ≠ 0), Memory.putIndex_ne _ (by omega : r ≠ 1),
      Memory.putIndex_ne _ (by omega : r ≠ 3)] using ih (by omega)

theorem driver_high_frame {I : Instance} {a : Cells I} {s : Mem} (layout : Layout I a s)
    (sites : Sites I a s) {r : ℕ} (hr : 24 ≤ r) (hf : ∀ x, r ≠ a.flag x) :
    (result I s).index r = s.index r := by
  have h14 : r ≠ 14 := by omega
  have h16 : r ≠ 16 := by omega
  have h17 : r ≠ 17 := by omega
  have go (j : ℕ) (hj : j ≤ I.n) : (driverState I s j).index r = s.index r := by
    induction j with
    | zero =>
      simpa [driverState, rootsState, rootsSetupState, Memory.putIndex_ne _ h14,
        Memory.putIndex_ne _ h16, Memory.putIndex_ne _ h17] using clear_index_frame layout hr hf _ le_rfl
    | succ j ih =>
      let t := driverState I s j
      have work : (rootWork I.n I.m t).index r = t.index r := by
        unfold rootWork
        split
        · rfl
        · rename_i hskip
          exact repeat_index_frame (sites j (by omega) hskip) hr hf _ le_rfl
      change ((rootAdvanceState (rootWork I.n I.m t)).putIndex 17 _).index r = _
      simpa [rootAdvanceState, Memory.putIndex_ne _ h14, Memory.putIndex_ne _ h16,
        Memory.putIndex_ne _ h17, work] using ih (by omega)
  exact go _ le_rfl

/-- The working factor bank is the only recurrence carrying earlier arithmetic. -/
private def FactorHeight {I : Instance} (a : Cells I) (B : ℕ) (m : Mem) : Prop :=
  ∀ x, Height B (m.data (a.weight x))

private theorem FactorHeight.mono {I : Instance} {a : Cells I} {B C : ℕ} {m : Mem}
    (h : FactorHeight a B m) (hle : B ≤ C) : FactorHeight a C m := fun x => (h x).mono hle

private theorem computed_factor_height {I : Instance} {a : Cells I} {m : Mem} {i : I.Agent} {g : I.Good}
    {H L : ℕ} (atCell : EntryAt a m i g) (h : FactorHeight a H m) (valBound : Height L (I.v i g))
    (b : Bool) : Height (H+L) (factor b m) := by
  cases b
  · simpa [factor, src, atCell.agent_weight, atCell.valuation] using (h (.inl i)).mul valBound
  · simpa [factor, src, atCell.good_weight, atCell.valuation] using (h (.inr g)).div valBound

private theorem factor_step {I : Instance} {a : Cells I} {m : Mem} {i : I.Agent} {g : I.Good}
    {H L : ℕ} (atCell : EntryAt a m i g) (h : FactorHeight a H m) (valBound : Height L (I.v i g)) :
    FactorHeight a (H+L) (entryEffect m) := by
  have hp (x : Vertex I) : (prepare m).data (a.weight x) = m.data (a.weight x) := by
    have high := a.weight_high x
    simp [prepare, Memory.putData_ne _ (by omega : a.weight x ≠ 0),
      Memory.putData_ne _ (by omega : a.weight x ≠ 1), Memory.putData_ne _ (by omega : a.weight x ≠ 2),
      Memory.putData_ne _ (by omega : a.weight x ≠ 3)]
  have grow (b : Bool) : FactorHeight a (H+L) (growEffect b m) := by
    let y : Vertex I := if b then .inl i else .inr g
    have wt : m.index (dst b) = a.weight y := by
      cases b
      · exact atCell.good_weight
      · exact atCell.agent_weight
    have fl : m.index (child b) = a.flag y := by
      cases b
      · exact atCell.good_flag
      · exact atCell.agent_flag
    intro x
    have high := a.weight_high x
    simp only [growEffect, output, wt, fl, Memory.putIndex_data,
      Memory.putData_ne _ (Ne.symm (a.disjoint y x)), Memory.putData_ne _ (by omega : a.weight x ≠ 5)]
    by_cases he : a.weight x = a.weight y
    · rw [he, Memory.putData_same]
      exact computed_factor_height atCell h valBound b
    · rw [Memory.putData_ne _ he, Memory.putData_ne _ (by omega : a.weight x ≠ 4), hp]
      exact (h x).mono (Nat.le_add_right _ _)
  unfold entryEffect
  repeat' split
  all_goals first | exact grow _ | exact fun x => hp x ▸ (h x).mono (Nat.le_add_right _ _)

private theorem factors_row {I : Instance} {a : Cells I} {m : Mem} {i : I.Agent} {H L : ℕ}
    (site : ∀ g : I.Good, EntryAt a (rowState 1 m g.val) i g)
    (vals : ∀ g, Height L (I.v i g)) (h : FactorHeight a H m)
    (k : ℕ) (hk : k ≤ I.m) : FactorHeight a (H+k*L) (rowState 1 m k) := by
  induction k with
  | zero => simpa only [FactorHeight, rowState, tableState, repeatState, Memory.putIndex_data,
      Nat.zero_mul, Nat.add_zero] using h
  | succ k ih =>
    have hlt : k < I.m := by omega
    have hf := factor_step (site ⟨k,hlt⟩) (ih hlt.le) (vals ⟨k,hlt⟩)
    simpa only [FactorHeight, rowState, rowStep, advanceState, Memory.putIndex_data,
      Nat.succ_mul, Nat.add_assoc] using hf

private theorem factors_table {I : Instance} {a : Cells I} {m : Mem} {H L : ℕ}
    (site : PassSite I a m) (vals : ∀ i g, Height L (I.v i g)) (h : FactorHeight a H m)
    (j : ℕ) (hj : j ≤ I.n) : FactorHeight a (H+j*(I.m*L)) (tableState 1 I.m m j) := by
  induction j with
  | zero => simpa only [FactorHeight, rowState, tableState, repeatState, Memory.putIndex_data,
      Nat.zero_mul, Nat.add_zero] using h
  | succ j ih =>
    have hj' : j < I.n := by omega
    let t := resetGoodState (tableState 1 I.m m j)
    have hr (g : I.Good) : EntryAt a (rowState 1 t g.val) ⟨j,hj'⟩ g :=
      site.entries ⟨j,hj'⟩ g
    have hh : FactorHeight a (H+j*(I.m*L)) t := ih hj'.le
    have hf := factors_row hr (vals ⟨j,hj'⟩) hh I.m le_rfl
    simpa only [FactorHeight, tableState, tableRowEnd, advanceState, Memory.putIndex_data,
      Nat.succ_mul, Nat.add_assoc] using hf

private theorem factors_repeat {I : Instance} {a : Cells I} {m : Mem} {H L : ℕ}
    (site : ∀ j < I.n+I.m, PassSite I a (resetTableState (repeatState I.n I.m m j)))
    (vals : ∀ i g, Height L (I.v i g)) (h : FactorHeight a H m)
    (j : ℕ) (hj : j ≤ I.n+I.m) : FactorHeight a (H+j*(I.n*(I.m*L))) (repeatState I.n I.m m j) := by
  induction j with
  | zero => simpa only [FactorHeight, rowState, tableState, repeatState, Memory.putIndex_data,
      Nat.zero_mul, Nat.add_zero] using h
  | succ j ih =>
    have hj' : j < I.n+I.m := by omega
    have hprev : FactorHeight a (H+j*(I.n*(I.m*L)))
        (resetTableState (repeatState I.n I.m m j)) := ih hj'.le
    have ht := factors_table (site j hj') vals hprev I.n le_rfl
    simpa only [FactorHeight, repeatState, repeatEnd, Memory.putIndex_data,
      Nat.succ_mul, Nat.add_assoc] using ht

private theorem seed_factors {I : Instance} {a : Cells I} {s v : Mem} {j H : ℕ}
    (layout : Layout I a s) (jlt : j < I.n) (h14 : v.index 14 = s.index 12+j)
    (h16 : v.index 16 = s.index 13+j) (h : FactorHeight a H v) :
    FactorHeight a H (seedState (rootTestState v)) := by
  let i : I.Agent := ⟨j,jlt⟩
  have hf : (rootTestState v).index 14 = a.flag (.inl i) := h14.trans (layout.agent_flags i).symm
  have hw : (rootTestState v).index 16 = a.weight (.inl i) := h16.trans (layout.agent_factors i).symm
  intro x
  have hi := a.weight_high x
  simp only [seedState, hf, hw]
  by_cases he : a.weight x = a.weight (.inl i)
  · rw [he, Memory.putData_same]
    exact hone H
  · rw [Memory.putData_ne _ he, Memory.putData_ne _ (Ne.symm (a.disjoint (.inl i) x)),
      Memory.putData_ne _ (by omega : a.weight x ≠ 2)]
    simpa [rootTestState, Memory.putData_ne _ (by omega : a.weight x ≠ 0),
      Memory.putData_ne _ (by omega : a.weight x ≠ 1)] using h x

private theorem factors_roots {I : Instance} {a : Cells I} {s : Mem} {L : ℕ}
    (layout : Layout I a s) (sites : Sites I a s) (vals : ∀ i g, Height L (I.v i g))
    (j : ℕ) (hj : j ≤ I.n) : FactorHeight a (j*((I.n+I.m)*(I.n*(I.m*L)))) (driverState I s j) := by
  induction j with
  | zero =>
    intro x
    have hc := clear_view layout.flags_high layout.factors_high (I.n+I.m)
    cases x with
    | inl i =>
      change Height _ ((clearState s (I.n+I.m)).data (a.weight (.inl i)))
      rw [layout.agent_factors i, hc.factors i.val (by have := i.isLt; omega)]
      exact hzero _
    | inr g =>
      change Height _ ((clearState s (I.n+I.m)).data (a.weight (.inr g)))
      rw [layout.good_factors g, Nat.add_assoc, hc.factors (I.n+g.val) (by have := g.isLt; omega)]
      exact hzero _
  | succ j ih =>
    have jlt : j < I.n := by omega
    let v := driverState I s j
    have hv : FactorHeight a _ v := ih jlt.le
    change FactorHeight a _ (rootWork I.n I.m v)
    unfold rootWork
    split
    · have ht : FactorHeight a (j*((I.n+I.m)*(I.n*(I.m*L)))) (rootTestState v) := by
        intro x
        have hx := a.weight_high x
        simpa [rootTestState, Memory.putData_ne _ (by omega : a.weight x ≠ 0),
          Memory.putData_ne _ (by omega : a.weight x ≠ 1)] using hv x
      exact ht.mono (Nat.mul_le_mul_right _ (Nat.le_succ j))
    · rename_i hskip
      have hs := root_view layout sites jlt.le
      have seed := seed_factors layout jlt hs.ptrFlag hs.ptrFactor hv
      have dr := factors_repeat (sites j jlt hskip) vals seed (I.n+I.m) le_rfl
      simpa only [Nat.succ_mul, Nat.add_assoc] using dr

theorem driver_arithmetic {I : Instance} {a : Cells I} {s : Mem} {L : ℕ} (layout : Layout I a s)
    (sites : Sites I a s) (valuation : ∀ i g, Height L (I.v i g)) :
    Arithmetic (fun q => ratBits q ≤ 3 + 2 * heightBudget I 0 L) I s := by
  intro j hj hskip k hk i hi g hg
  have hroots := factors_roots layout sites valuation j hj.le
  have hs := root_view layout sites hj.le
  have seed := seed_factors layout hj hs.ptrFlag hs.ptrFactor hroots
  have hrep := factors_repeat (sites j hj hskip) valuation seed k hk.le
  let t := resetGoodState (tableState 1 I.m (passStart I s j k) i)
  have ht := factors_table (sites j hj hskip k hk) valuation hrep i hi.le
  have hf (g' : I.Good) : EntryAt a (rowState 1 t g'.val) ⟨i,hi⟩ g' :=
    (sites j hj hskip k hk).entries ⟨i,hi⟩ g'
  have hg' := factors_row hf (valuation ⟨i,hi⟩) ht g hg.le
  have room := height_position (A := 0) (L := L) hj hk hi hg
  refine ⟨(hzero _).ratBits, (hone _).ratBits, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · exact ((computed_factor_height (hf ⟨g,hg⟩) hg' (valuation ⟨i,hi⟩ ⟨g,hg⟩) false).mono (by simpa only [Nat.zero_add] using room)).ratBits
  · exact ((computed_factor_height (hf ⟨g,hg⟩) hg' (valuation ⟨i,hi⟩ ⟨g,hg⟩) true).mono (by simpa only [Nat.zero_add] using room)).ratBits

theorem driver_factor_height {I : Instance} {a : Cells I} {s : Mem} {L : ℕ} (layout : Layout I a s)
    (sites : Sites I a s) (valuation : ∀ i g, Height L (I.v i g)) :
    ∀ x, Height (heightBudget I 0 L) (decodedFactor a (result I s) x) := by
  intro x
  have h := factors_roots layout sites valuation I.n le_rfl
  unfold decodedFactor
  split
  · simpa only [heightBudget, Nat.zero_add, result] using h x
  · exact hone _

end EF1FPO.V5ForestDriverRAM
