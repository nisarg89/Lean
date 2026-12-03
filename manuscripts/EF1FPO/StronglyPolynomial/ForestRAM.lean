import EF1FPO.StronglyPolynomial.ForestBuild
import EF1FPO.StronglyPolynomial.RamBridge
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Fixed scalar-RAM forest-entry and strided-row kernels. -/

set_option autoImplicit false

namespace EF1FPO.V5ForestRAM
open OAI.Optimization.LinearProgramming RAM

abbrev Mem := Memory ℚ

/-- Index slots 0..4 carry value, agent flag, good flag, agent factor and good
factor cell addresses. A parent is stored on the index tape at the child's flag
address; zero means no parent. Scalar scratch is in slots 0..5. -/
def Ready (m : Mem) : Prop := ∀ r < 5, 8 ≤ m.index r

def val (m : Mem) : ℚ := m.data (m.index 0)
def af (m : Mem) : ℚ := m.data (m.index 1)
def gf (m : Mem) : ℚ := m.data (m.index 2)

def src (agent : Bool) : ℕ := if agent then 4 else 3
def dst (agent : Bool) : ℕ := if agent then 3 else 4
def child (agent : Bool) : ℕ := if agent then 1 else 2
def father (agent : Bool) : ℕ := if agent then 2 else 1

def factor (agent : Bool) (m : Mem) : ℚ :=
  if agent then m.data (m.index (src agent)) / val m
  else m.data (m.index (src agent)) * val m

def prepare (m : Mem) : Mem :=
  (((m.putData 0 0).putData 1 (val m)).putData 2 (af m)).putData 3 (gf m)

def output (agent : Bool) (m p : Mem) : Mem :=
  (((p.putData (m.index (dst agent)) (factor agent m)).putIndex
    (m.index (child agent)) (m.index (father agent))).putData 5 1).putData (m.index (child agent)) 1

def growEffect (agent : Bool) (m : Mem) : Mem :=
  output agent m ((prepare m).putData 4 (factor agent m))

def entryEffect (m : Mem) : Mem :=
  if 0 < val m then
    if 0 < af m then
      if 0 < gf m then prepare m else growEffect false m
    else if 0 < gf m then growEffect true m else prepare m
  else prepare m

/-- For the bridge instantiate `P q := RAM.ratBits q ≤ B`. Input memory is
separately all-data bounded. This contract covers constants and each arithmetic
result actually executed, without assuming that the scalar bound is closed
under multiplication or division. Division additionally requires a positive
valuation guard; its safety proof does not follow from `P`. -/
structure EntrySafety (P : ℚ → Prop) (m : Mem) : Prop where
  zero : P 0
  one : P 1
  good : 0 < val m → 0 < af m → ¬0 < gf m → P (factor false m)
  agent : 0 < val m → ¬0 < af m → 0 < gf m → P (factor true m)

def prepareCode : Block := .straight [.const 0 0, .load 1 0, .load 2 1, .load 3 2]

def growCode (agent : Bool) : Block := .straight
  [.load 4 (src agent), if agent then .div 4 4 1 else .mul 4 4 1,
    .store (dst agent) 4, .addrStore (child agent) (father agent), .const 5 1,
    .store (child agent) 5]

def dispatch : Block := .branch (.scalarLT 0 1)
  (.branch (.scalarLT 0 2) (.branch (.scalarLT 0 3) .skip (growCode false))
    (.branch (.scalarLT 0 3) (growCode true) .skip)) .skip

def entry : Block := .seq prepareCode dispatch

def entryFragment : Callable.Fragment := .ofBlock entry

def advance (p stride : ℕ) : Block := .straight (List.replicate stride (.incr p p))

def advanceState (m : Mem) (p stride : ℕ) : Mem := m.putIndex p (m.index p + stride)

def rowBody (stride : ℕ) : Block :=
  .seq entry (.seq (advance 0 stride) (.seq (advance 2 stride) (advance 4 stride)))

def row : ℕ → Block := fun stride => .forRange 5 6 (rowBody stride)

def rowFragment (stride : ℕ) : Callable.Fragment := .ofBlock (row stride)

def rowStep (stride : ℕ) (m : Mem) : Mem :=
  let p := advanceState (advanceState (advanceState (entryEffect m) 0 stride) 2 stride) 4 stride
  p.putIndex 5 (p.index 5 + 1)

def rowState (stride : ℕ) (m : Mem) : ℕ → Mem
  | 0 => m.putIndex 5 0
  | j+1 => rowStep stride (rowState stride m j)

def rowCost (stride n : ℕ) : ℕ := n * (16 + 3 * stride + 3) + 2

open V5Forest in
structure Cells (I : Instance) where
  flag : Vertex I → ℕ
  weight : Vertex I → ℕ
  flag_inj : Function.Injective flag
  weight_inj : Function.Injective weight
  disjoint : ∀ x y, flag x ≠ weight y
  flag_high : ∀ x, 8 ≤ flag x
  weight_high : ∀ x, 8 ≤ weight x

open V5Forest in
def Rep {I : Instance} (a : Cells I) (m : Mem) (s : V5ForestBuild.State I) : Prop :=
  (∀ x, m.data (a.flag x) = if (s.scale x).isSome then 1 else 0) ∧
  (∀ x q, s.scale x = some q → m.data (a.weight x) = q) ∧
  (∀ x, m.index (a.flag x) = ((s.parent x).map a.flag).getD 0)

structure EntryAt {I : Instance} (a : Cells I) (m : Mem) (i : I.Agent) (g : I.Good) : Prop where
  valuation : val m = I.v i g
  valuation_high : 8 ≤ m.index 0
  agent_flag : m.index 1 = a.flag (.inl i)
  good_flag : m.index 2 = a.flag (.inr g)
  agent_weight : m.index 3 = a.weight (.inl i)
  good_weight : m.index 4 = a.weight (.inr g)

def rowVisit {I : Instance} (s : V5ForestBuild.State I) (i : I.Agent) : ℕ → V5ForestBuild.State I
  | 0 => s
  | j+1 => if hj : j < I.m then V5ForestBuild.visit (rowVisit s i j) (i, ⟨j, hj⟩)
    else rowVisit s i j

open OAI.Optimization.LinearProgramming RAM

/-- The outer row counter and bound are 7 and 8; registers 9 and 10 keep the
initial good-flag and good-factor bases. The valuation cursor is row-major. -/
def resetGood : Block := .straight [.addrCopy 2 9, .addrCopy 4 10]

def resetGoodState (m : Mem) : Mem := (m.putIndex 2 (m.index 9)).putIndex 4 (m.index 10)

def tableBody (stride : ℕ) : Block :=
  .seq resetGood (.seq (row stride) (.seq (advance 1 stride) (advance 3 stride)))

def tablePass (stride : ℕ) : Block := .forRange 7 8 (tableBody stride)

def tableFragment (stride : ℕ) : Callable.Fragment := .ofBlock (tablePass stride)

def tableRowEnd (stride cols : ℕ) (m : Mem) : Mem :=
  let t := rowState stride (resetGoodState m) cols
  advanceState (advanceState t 1 stride) 3 stride

def tableState (stride cols : ℕ) (m : Mem) : ℕ → Mem
  | 0 => m.putIndex 7 0
  | j+1 =>
    let t := tableRowEnd stride cols (tableState stride cols m j)
    t.putIndex 7 (t.index 7 + 1)

def tableCost (stride rows cols : ℕ) : ℕ := rows * (2 + rowCost stride cols + 2 * stride + 3) + 2

structure TableSafety (P : ℚ → Prop) (stride rows cols : ℕ) (m : Mem) : Prop where
  addresses : ∀ j < rows,
    let t := resetGoodState (tableState stride cols m j)
    Ready t ∧ 11 ≤ t.index 1 ∧ 11 ≤ t.index 2 ∧ t.index 6 = cols
  arithmetic : ∀ j < rows, ∀ g < cols,
    EntrySafety P (rowState stride (resetGoodState (tableState stride cols m j)) g)

def tableVisit {I : Instance} (s : V5ForestBuild.State I) : ℕ → V5ForestBuild.State I
  | 0 => s
  | j+1 => if hj : j < I.n then rowVisit (tableVisit s j) ⟨j,hj⟩ I.m else tableVisit s j

open OAI.Optimization.LinearProgramming RAM Block.Eval

variable {P : ℚ → Prop} {m : Mem}

@[simp] private theorem prepare_index (m : Mem) : (prepare m).index = m.index := rfl

private theorem prepare_frame (m : Mem) {z : ℕ} (hz : 8 ≤ z) :
    (prepare m).data z = m.data z := by
  simp [prepare, Memory.putData_ne _ (by omega : z ≠ 0), Memory.putData_ne _ (by omega : z ≠ 1),
    Memory.putData_ne _ (by omega : z ≠ 2), Memory.putData_ne _ (by omega : z ≠ 3)]

private theorem prepare_eval (ready : Ready m) (safe : m.AllData P) (hz : P 0) :
    Block.Eval (Memory.AllData P) prepareCode m 4 (prepare m) := by
  let a := m.putData 0 0
  let b := a.putData 1 (val m)
  let c := b.putData 2 (af m)
  let d := c.putData 3 (gf m)
  have h0 := ready 0 (by decide)
  have h1 := ready 1 (by decide)
  have h2 := ready 2 (by decide)
  have ha : a.AllData P := safe.putData 0 hz
  have hb : b.AllData P := ha.putData 1 (safe _)
  have hc : c.AllData P := hb.putData 2 (safe _)
  have hd : d.AllData P := hc.putData 3 (safe _)
  have he : a.data (a.index 0) = val m := by
    simp [a, val, Memory.putData_ne _ (by omega : m.index 0 ≠ 0)]
  have hf : b.data (b.index 1) = af m := by
    simp [b, a, af, Memory.putData_ne _ (by omega : m.index 1 ≠ 0),
      Memory.putData_ne _ (by omega : m.index 1 ≠ 1)]
  have hg : c.data (c.index 2) = gf m := by
    simp [c, b, a, gf, Memory.putData_ne _ (by omega : m.index 2 ≠ 0),
      Memory.putData_ne _ (by omega : m.index 2 ≠ 1), Memory.putData_ne _ (by omega : m.index 2 ≠ 2)]
  have e₁ := op_const m 0 0 safe ha
  have e₂ : Block.Eval (Memory.AllData P) (.op (.load 1 0)) a 1 b := by
    simpa only [he] using op_load a 1 0 ha (by simpa only [he] using hb)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.load 2 1)) b 1 c := by
    simpa only [hf] using op_load b 2 1 hb (by simpa only [hf] using hc)
  have e₄ : Block.Eval (Memory.AllData P) (.op (.load 3 2)) c 1 d := by
    simpa only [hg] using op_load c 3 2 hc (by simpa only [hg] using hd)
  exact e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip hd))))

private theorem src_bound (a : Bool) : src a < 5 := by cases a <;> decide
private theorem dst_bound (a : Bool) : dst a < 5 := by cases a <;> decide
private theorem child_bound (a : Bool) : child a < 5 := by cases a <;> decide

private theorem grow_eval (agent : Bool) (hr : Ready m) (hs : (prepare m).AllData P)
    (hv : 0 < val m) (hq : P (factor agent m)) (hOne : P 1) :
    Block.Eval (Memory.AllData P) (growCode agent) (prepare m) 6 (growEffect agent m) := by
  let p := prepare m
  let u := p.putData 4 (m.data (m.index (src agent)))
  let w := p.putData 4 (factor agent m)
  let z := w.putData (m.index (dst agent)) (factor agent m)
  let h := z.putIndex (m.index (child agent)) (m.index (father agent))
  let j := h.putData 5 1
  let f := j.putData (m.index (child agent)) 1
  have hu : u.AllData P := hs.putData 4 (by
    have H := hs (m.index (src agent))
    rwa [prepare_frame _ (hr _ (src_bound _))] at H)
  have hw : w.AllData P := hs.putData 4 hq
  have hz : z.AllData P := hw.putData _ hq
  have hh : h.AllData P := hz.putIndex _ _
  have hj : j.AllData P := hh.putData 5 hOne
  have hf : f.AllData P := hj.putData _ hOne
  have e₁ : Block.Eval (Memory.AllData P) (.op (.load 4 (src agent))) p 1 u := by
    have he : p.data (p.index (src agent)) = m.data (m.index (src agent)) :=
      prepare_frame _ (hr _ (src_bound _))
    simpa only [he] using op_load p 4 (src agent) hs (by simpa only [he] using hu)
  have hu4 : u.data 4 = m.data (m.index (src agent)) := by simp [u]
  have hu1 : u.data 1 = val m := by simp [u, p, prepare]
  have e₂ : Block.Eval (Memory.AllData P) (.op (if agent then .div 4 4 1 else .mul 4 4 1)) u 1 w := by
    cases agent with
    | false =>
      have he : u.putData 4 (u.data 4 * u.data 1) = w := by
        rw [hu4, hu1]
        simp [u, w, factor, Memory.putData, Function.update_idem]
      rw [← he]
      exact op_mul u 4 4 1 hu (he.symm ▸ hw)
    | true =>
      have he : u.putData 4 (u.data 4 / u.data 1) = w := by
        rw [hu4, hu1]
        simp [u, w, factor, Memory.putData, Function.update_idem]
      rw [← he]
      exact op_div u 4 4 1 (hu1.symm ▸ hv.ne') hu (he.symm ▸ hw)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.store (dst agent) 4)) w 1 z := by
    have he : w.putData (w.index (dst agent)) (w.data 4) = z := by simp [w, z, p]
    simpa only [he] using op_store w (dst agent) 4 hw (by simpa only [he] using hz)
  have e₄ : Block.Eval (Memory.AllData P) (.op (.addrStore (child agent) (father agent))) z 1 h :=
    op_addrStore z (child agent) (father agent) hz hh
  have e₅ : Block.Eval (Memory.AllData P) (.op (.const 5 1)) h 1 j := op_const h 5 1 hh hj
  have e₆ : Block.Eval (Memory.AllData P) (.op (.store (child agent) 5)) j 1 f := by
    have he : j.putData (j.index (child agent)) (j.data 5) = f := by
      have hr' := hr (child agent) (child_bound agent)
      have hc := child_bound agent
      simp [j, h, f, z, w, p, Memory.putIndex_ne _ (by omega : child agent ≠ m.index (child agent))]
    simpa only [he] using op_store j (child agent) 5 hj (by simpa only [he] using hf)
  exact e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (.skip hf))))))

@[simp] private theorem prep_val (m : Mem) : (Cond.scalarLT 0 1).test (prepare m) = decide (0 < val m) := by
  simp [Cond.test, prepare]
@[simp] private theorem prep_af (m : Mem) : (Cond.scalarLT 0 2).test (prepare m) = decide (0 < af m) := by
  simp [Cond.test, prepare]
@[simp] private theorem prep_gf (m : Mem) : (Cond.scalarLT 0 3).test (prepare m) = decide (0 < gf m) := by
  simp [Cond.test, prepare]

theorem entry_correct (ready : Ready m) (safe : m.AllData P) (h : EntrySafety P m) :
    ∃ k ≤ 16, Block.Eval (Memory.AllData P) entry m k (entryEffect m) := by
  have ep := prepare_eval ready safe h.zero
  have hs := ep.safe_end
  by_cases hv : 0 < val m
  · have b₁ : (Cond.scalarLT 0 1).test (prepare m) = true := by simp [hv]
    by_cases ha : 0 < af m
    · have b₂ : (Cond.scalarLT 0 2).test (prepare m) = true := by simp [ha]
      by_cases hg : 0 < gf m
      · have b₃ : (Cond.scalarLT 0 3).test (prepare m) = true := by simp [hg]
        rw [entryEffect, ite_eq_left hv, ite_eq_left ha, ite_eq_left hg]
        exact ⟨10, by decide, ep.seq (.branchTrue b₁ (.branchTrue b₂ (.branchTrue b₃ (.skip hs))))⟩
      · have b₃ : (Cond.scalarLT 0 3).test (prepare m) = false := by simp [hg]
        rw [entryEffect, ite_eq_left hv, ite_eq_left ha, ite_eq_right hg]
        exact ⟨15, by decide, ep.seq (.branchTrue b₁ (.branchTrue b₂ (.branchFalse b₃
          (grow_eval false ready hs hv (h.good hv ha hg) h.one))))⟩
    · have b₂ : (Cond.scalarLT 0 2).test (prepare m) = false := by simp [ha]
      by_cases hg : 0 < gf m
      · have b₃ : (Cond.scalarLT 0 3).test (prepare m) = true := by simp [hg]
        rw [entryEffect, ite_eq_left hv, ite_eq_right ha, ite_eq_left hg]
        exact ⟨15, by decide, ep.seq (.branchTrue b₁ (.branchFalse b₂ (.branchTrue b₃
          (grow_eval true ready hs hv (h.agent hv ha hg) h.one))))⟩
      · have b₃ : (Cond.scalarLT 0 3).test (prepare m) = false := by simp [hg]
        rw [entryEffect, ite_eq_left hv, ite_eq_right ha, ite_eq_right hg]
        exact ⟨8, by decide, ep.seq (.branchTrue b₁ (.branchFalse b₂ (.branchFalse b₃ (.skip hs))))⟩
  · have b₁ : (Cond.scalarLT 0 1).test (prepare m) = false := by simp [hv]
    rw [entryEffect, ite_eq_right hv]
    exact ⟨5, by decide, ep.seq (.branchFalse b₁ (.skip hs))⟩

open OAI.Optimization.LinearProgramming RAM Block.Eval

variable {P : ℚ → Prop} {m : Mem}

private theorem entry_low (hm : Ready m) {r : ℕ} (hr : r < 8) :
    (entryEffect m).index r = m.index r := by
  have grow (a : Bool) : (growEffect a m).index r = m.index r := by
    have h := hm _ (child_bound a)
    simp [growEffect, output, Memory.putIndex_ne _ (by omega : r ≠ m.index (child a))]
  unfold entryEffect
  repeat' split
  all_goals first | exact grow _ | rfl

private theorem advance_run (p stride : ℕ) (t : Mem) (ht : t.AllData P) :
    Block.Eval (Memory.AllData P) (advance p stride) t stride (advanceState t p stride) := by
  induction stride generalizing t with
  | zero =>
    have he : advanceState t p 0 = t := by
      cases t
      simp [advanceState, Memory.putIndex, Function.update_eq_self]
    rw [he]; exact .skip ht
  | succ j ih =>
    let u := t.putIndex p (t.index p+1)
    have eu := op_incr t p p ht (ht.putIndex p _)
    have er := ih u (ht.putIndex p _)
    have he : advanceState u p j = advanceState t p (j+1) := by
      simp [u, advanceState, Memory.putIndex, Function.update_idem, Nat.add_assoc,
        Nat.add_comm]
    rw [he] at er
    simpa only [advance, List.replicate_succ, Block.straight, Nat.one_add] using eu.seq er

private theorem step_low (hm : Ready m) {r : ℕ} (hr : r < 8) (stride : ℕ) :
    (rowStep stride m).index r =
      m.index r + (if r = 5 then 1 else if r = 0 ∨ r = 2 ∨ r = 4 then stride else 0) := by
  interval_cases r <;> simp [rowStep, advanceState, entry_low hm hr]

private theorem all_cursors {stride : ℕ} (hm : Ready m) (j : ℕ) :
    Ready (rowState stride m j) ∧ ∀ r < 8, (rowState stride m j).index r =
        if r = 5 then j else m.index r + (if r = 0 ∨ r = 2 ∨ r = 4 then stride*j else 0) := by
  induction j with
  | zero =>
    constructor
    · intro r hr
      simpa [rowState, Memory.putIndex_ne _ (by omega : r ≠ 5)] using hm r hr
    · intro r hr
      by_cases h5 : r = 5
      · subst r; simp [rowState]
      · simp [rowState, h5]
  | succ j ih =>
    have hi (r : ℕ) (hr : r < 8) : (rowState stride m (j+1)).index r =
        if r = 5 then j+1 else m.index r + (if r = 0 ∨ r = 2 ∨ r = 4 then stride*(j+1) else 0) := by
      rw [rowState, step_low ih.1 hr, ih.2 r hr]
      by_cases h5 : r = 5
      · simp [h5]
      · by_cases hc : r = 0 ∨ r = 2 ∨ r = 4
        · simp [h5, hc, Nat.mul_succ, Nat.add_assoc]
        · simp [h5, hc]
    refine ⟨fun r hr => ?_, hi⟩
    rw [hi r (by omega), ite_eq_right (by omega : r ≠ 5)]
    exact (hm r hr).trans (Nat.le_add_right _ _)

theorem row_indices {stride j r : ℕ} (ready : Ready m) (hr : r < 8) :
    (rowState stride m j).index r =
      if r = 5 then j else m.index r + (if r = 0 ∨ r = 2 ∨ r = 4 then stride*j else 0) :=
  (all_cursors ready j).2 r hr

theorem row_correct {stride n : ℕ} (limit : m.index 6 = n) (ready : Ready m)
    (safe : m.AllData P) (h : ∀ j < n, EntrySafety P (rowState stride m j)) :
    ∃ k ≤ rowCost stride n, Block.Eval (Memory.AllData P) (row stride) m k (rowState stride m n) := by
  let Inv := fun j (t : Mem) => t = rowState stride m j ∧ t.AllData P
  obtain ⟨t, k, hk, ev, he, -⟩ := forRange_invariant (safe := Memory.AllData P)
      (body := rowBody stride) 5 6 n (16 + 3 * stride) Inv m safe
      ⟨rfl, safe.putIndex 5 0⟩ (by
        intro j t ht
        rcases ht with ⟨rfl, hp⟩
        refine ⟨hp, ?_, ?_⟩
        · simpa using row_indices (stride := stride) (j := j) (r := 5) ready (by decide)
        · simpa [limit] using row_indices (stride := stride) (j := j) (r := 6) ready (by decide)) (by
        intro j hj t ht
        rcases ht with ⟨rfl, hp⟩
        let t := rowState stride m j
        have ht := (all_cursors (stride := stride) ready j).1
        obtain ⟨c, hc, e⟩ := entry_correct ht hp (h j hj)
        let u := entryEffect t
        let v := advanceState u 0 stride
        let w := advanceState v 2 stride
        let z := advanceState w 4 stride
        have eu := e.safe_end
        have e₀ := advance_run 0 stride u eu
        have e₂ := advance_run 2 stride v e₀.safe_end
        have e₄ := advance_run 4 stride w e₂.safe_end
        refine ⟨z, c + (stride + (stride + stride)), by omega, e.seq (e₀.seq (e₂.seq e₄)), ?_⟩
        exact ⟨rfl, e₄.safe_end.putIndex 5 _⟩)
  subst t
  exact ⟨k, hk, ev⟩

theorem row_fragment_correct {stride n : ℕ} (limit : m.index 6 = n) (ready : Ready m)
    (safe : m.AllData P) (h : ∀ j < n, EntrySafety P (rowState stride m j)) :
    ∃ k ≤ rowCost stride n, (rowFragment stride).Run P m k (rowState stride m n) := by
  obtain ⟨k,hk,hE⟩ := row_correct limit ready safe h
  exact ⟨k,hk,Callable.Fragment.Run.ofBlock hE⟩

instance (stride : ℕ) : Callable.Fragment.FixedAccess (rowFragment stride) := inferInstanceAs
  (Callable.Fragment.FixedAccess (Callable.Fragment.ofBlock (row stride)))

open OAI.Optimization.LinearProgramming RAM
open V5Forest

variable {m : Mem} {I : Instance} {a : Cells I} {s : V5ForestBuild.State I}

private theorem prep_rep (hs : Rep a m s) : Rep a (prepare m) s := by
  exact ⟨fun x => (prepare_frame m (a.flag_high x)).trans (hs.1 x),
    fun x q hx => (prepare_frame m (a.weight_high x)).trans (hs.2.1 x q hx), hs.2.2⟩

private theorem grow_high {r : ℕ} (hr : 8 ≤ r) (d : Bool) :
    (growEffect d m).data r = if r = m.index (child d) then 1
      else if r = m.index (dst d) then factor d m else m.data r := by
  by_cases hc : r = m.index (child d)
  · rw [ite_eq_left hc, hc]; simp [growEffect, output]
  · by_cases hd : r = m.index (dst d)
    · rw [ite_eq_right hc, ite_eq_left hd]
      simp only [growEffect, output, Memory.putData_ne _ hc, Memory.putIndex_data,
        Memory.putData_ne _ (by omega : r ≠ 5)]
      rw [hd, Memory.putData_same]
    · simp [growEffect, output, hc, hd, Memory.putData_ne _ (by omega : r ≠ 5),
        Memory.putData_ne _ (by omega : r ≠ 4), prepare_frame _ hr]

private theorem grow_rep (hs : Rep a m s) (d : Bool) (x y : Vertex I) (e : V5ForestBuild.Entry I)
    (hc : m.index (child d) = a.flag x) (hf : m.index (father d) = a.flag y)
    (hw : m.index (dst d) = a.weight x) :
    Rep a (growEffect d m)
      ⟨insert e s.tree, Function.update s.scale x (some (factor d m)),
        Function.update s.parent x (some y)⟩ := by
  constructor
  · intro z
    change (growEffect d m).data (a.flag z) =
      (if (Function.update s.scale x (some (factor d m)) z).isSome then 1 else 0)
    rw [grow_high (a.flag_high z), hc, hw]
    by_cases he : z = x
    · subst z; simp
    · have hn : a.flag z ≠ a.flag x := fun h => he (a.flag_inj h)
      simpa [hn, a.disjoint z x, Function.update_of_ne he] using hs.1 z
  · constructor
    · intro z q hz
      change Function.update s.scale x (some (factor d m)) z = some q at hz
      rw [grow_high (a.weight_high z), hc, hw]
      by_cases he : z = x
      · subst z
        have hq : factor d m = q := by simpa using hz
        simp [Ne.symm (a.disjoint x x), hq]
      · have hn : a.weight z ≠ a.weight x := fun h => he (a.weight_inj h)
        rw [Function.update_of_ne he] at hz
        simpa [hn, Ne.symm (a.disjoint x z)] using hs.2.1 z q hz
    · intro z
      change Function.update m.index (m.index (child d)) (m.index (father d)) (a.flag z) =
        (((Function.update s.parent x (some y) z).map a.flag).getD 0)
      rw [hc, hf]
      by_cases he : z = x
      · subst z; simp
      · have hn : a.flag z ≠ a.flag x := fun h => he (a.flag_inj h)
        simpa [Function.update_of_ne he, Function.update_of_ne hn] using hs.2.2 z

theorem entry_rep {i : I.Agent} {g : I.Good} (atEntry : EntryAt a m i g) (hs : Rep a m s) :
    Rep a (entryEffect m) (V5ForestBuild.visit s (i,g)) := by
  have hv := atEntry.valuation
  have ha : af m = if (s.scale (.inl i)).isSome then 1 else 0 :=
    by rw [af, atEntry.agent_flag]; exact hs.1 _
  have hg : gf m = if (s.scale (.inr g)).isSome then 1 else 0 :=
    by rw [gf, atEntry.good_flag]; exact hs.1 _
  by_cases hpos : 0 < I.v i g
  · cases hi : s.scale (.inl i) with
    | none =>
      cases hk : s.scale (.inr g) with
      | none => simpa [entryEffect, V5ForestBuild.visit, hv, ha, hg, hpos, hi, hk] using prep_rep hs
      | some b =>
        have he : factor true m = b / I.v i g := by
          simp [factor, src, hv, atEntry.good_weight, hs.2.1 _ _ hk]
        have H := grow_rep hs true (.inl i) (.inr g) (i,g)
          atEntry.agent_flag atEntry.good_flag atEntry.agent_weight
        simpa [entryEffect, V5ForestBuild.visit, V5ForestBuild.attach, hv, ha, hg, hpos, hi, hk, ← he] using H
    | some b =>
      cases hk : s.scale (.inr g) with
      | none =>
        have he : factor false m = b * I.v i g := by
          simp [factor, src, hv, atEntry.agent_weight, hs.2.1 _ _ hi]
        have H := grow_rep hs false (.inr g) (.inl i) (i,g)
          atEntry.good_flag atEntry.agent_flag atEntry.good_weight
        simpa [entryEffect, V5ForestBuild.visit, V5ForestBuild.attach, hv, ha, hg, hpos, hi, hk, ← he] using H
      | some c => simpa [entryEffect, V5ForestBuild.visit, hv, ha, hg, hpos, hi, hk] using prep_rep hs
  · simpa [entryEffect, V5ForestBuild.visit, hv, hpos] using prep_rep hs

private theorem rep_putIndex (hs : Rep a m s) {r : ℕ} (hr : r < 8) (n : ℕ) :
    Rep a (m.putIndex r n) s := by
  refine ⟨hs.1, hs.2.1, fun x => ?_⟩
  have hx := a.flag_high x
  simpa [Memory.putIndex_ne _ (by omega : a.flag x ≠ r)] using hs.2.2 x

private theorem step_rep {stride : ℕ} (hs : Rep a (entryEffect m) s) : Rep a (rowStep stride m) s :=
  rep_putIndex (rep_putIndex (rep_putIndex (rep_putIndex hs (by decide : 0 < 8) _)
    (by decide : 2 < 8) _) (by decide : 4 < 8) _) (by decide : 5 < 8) _

theorem row_rep {i : I.Agent} {stride j : ℕ} (hs : Rep a m s)
    (atEntries : ∀ g : I.Good, EntryAt a (rowState stride m g.val) i g) (hj : j ≤ I.m) :
    Rep a (rowState stride m j) (rowVisit s i j) := by
  induction j with
  | zero => exact rep_putIndex hs (by decide : 5 < 8) _
  | succ j ih =>
    have hlt : j < I.m := by omega
    have H := entry_rep (atEntries ⟨j,hlt⟩) (ih (by omega))
    simpa only [rowState, rowVisit, dite_eq_left hlt] using step_rep (stride := stride) H

open OAI.Optimization.LinearProgramming RAM Block.Eval

variable {P : ℚ → Prop} {m : Mem}

private theorem entry_protected {r : ℕ} (hr : r < 11)
    (ha : 11 ≤ m.index 1) (hg : 11 ≤ m.index 2) : (entryEffect m).index r = m.index r := by
  have H (d : Bool) : (growEffect d m).index r = m.index r := by
    cases d <;> simp [growEffect, output, child, Memory.putIndex_ne _ (by omega : r ≠ m.index 1),
      Memory.putIndex_ne _ (by omega : r ≠ m.index 2)]
  unfold entryEffect
  repeat' split
  all_goals first | exact H _ | rfl

private theorem row_protected {stride j r : ℕ} (ready : Ready m) (hr₁ : 7 ≤ r) (hr₂ : r < 11)
    (ha : 11 ≤ m.index 1) (hg : 11 ≤ m.index 2) :
    (rowState stride m j).index r = m.index r := by
  induction j with
  | zero => simp [rowState, Memory.putIndex_ne _ (by omega : r ≠ 5)]
  | succ j ih =>
    let t := rowState stride m j
    have a : 11 ≤ t.index 1 := by
      have he := row_indices (stride := stride) (j := j) (r := 1) ready (by decide)
      simpa [t, he] using ha
    have g : 11 ≤ t.index 2 := by
      have he := row_indices (stride := stride) (j := j) (r := 2) ready (by decide)
      simp at he
      change 11 ≤ (rowState stride m j).index 2
      rw [he]
      exact hg.trans (Nat.le_add_right _ _)
    change (rowStep stride t).index r = m.index r
    simpa [rowStep, advanceState, Memory.putIndex_ne _ (by omega : r ≠ 0),
      Memory.putIndex_ne _ (by omega : r ≠ 2), Memory.putIndex_ne _ (by omega : r ≠ 4),
      Memory.putIndex_ne _ (by omega : r ≠ 5), entry_protected hr₂ a g] using ih

private theorem reset_run (safe : m.AllData P) :
    Block.Eval (Memory.AllData P) resetGood m 2 (resetGoodState m) := by
  let a := m.putIndex 2 (m.index 9)
  let b := a.putIndex 4 (m.index 10)
  have ha : a.AllData P := safe.putIndex _ _
  have hb : b.AllData P := ha.putIndex _ _
  have e₁ := op_addrCopy m 2 9 safe ha
  have e₂ : Block.Eval (Memory.AllData P) (.op (.addrCopy 4 10)) a 1 b := op_addrCopy a 4 10 ha hb
  exact e₁.seq (e₂.seq (.skip hb))

theorem table_correct {stride rows cols : ℕ} (limit : m.index 8 = rows)
    (safe : m.AllData P) (h : TableSafety P stride rows cols m) :
    ∃ k ≤ tableCost stride rows cols, (tableFragment stride).Run P m k (tableState stride cols m rows) := by
  let Inv := fun j (t : Mem) => t = tableState stride cols m j ∧ t.AllData P ∧
    t.index 7 = j ∧ t.index 8 = rows
  obtain ⟨t, k, hk, ev, he, -, -, -⟩ := forRange_invariant (safe := Memory.AllData P)
      (body := tableBody stride) 7 8 rows (2 + rowCost stride cols + 2 * stride) Inv m safe
      ⟨rfl, safe.putIndex 7 0, by simp, by simpa using limit⟩
      (fun _ _ ht => ⟨ht.2.1, ht.2.2.1, ht.2.2.2⟩) (by
        intro j hj t ht
        rcases ht with ⟨rfl, hs, h7, h8⟩
        let t := tableState stride cols m j
        let a := resetGoodState t
        let b := rowState stride a cols
        let c := advanceState b 1 stride
        let d := advanceState c 3 stride
        obtain ⟨hr, ha, hg, hl⟩ := h.addresses j hj
        have e₁ := reset_run hs
        obtain ⟨k, hk, e₂⟩ := row_correct hl hr e₁.safe_end (h.arithmetic j hj)
        have e₃ := advance_run 1 stride b e₂.safe_end
        have e₄ := advance_run 3 stride c e₃.safe_end
        have c7 : d.index 7 = j := by
          have he := row_protected (stride := stride) (j := cols) (r := 7) hr (by decide) (by decide) ha hg
          change (rowState stride a cols).index 7 = j
          rw [he]
          simpa [a, resetGoodState, t] using h7
        have c8 : d.index 8 = rows := by
          have he := row_protected (stride := stride) (j := cols) (r := 8) hr (by decide) (by decide) ha hg
          change (rowState stride a cols).index 8 = rows
          rw [he]
          simpa [a, resetGoodState, t] using h8
        refine ⟨d, 2 + (k + (stride + stride)), by omega, e₁.seq (e₂.seq (e₃.seq e₄)),
          rfl, e₄.safe_end.putIndex 7 _, by simp [c7], by simp [c8]⟩)
  subst t
  exact ⟨k, hk, Callable.Fragment.Run.ofBlock ev⟩

instance (stride : ℕ) : Callable.Fragment.FixedAccess (tableFragment stride) := inferInstanceAs
  (Callable.Fragment.FixedAccess (Callable.Fragment.ofBlock (tablePass stride)))

private theorem rowVisit_prefix {I : Instance} (s : V5ForestBuild.State I) (i : I.Agent) (j : ℕ)
    (hj : j ≤ I.m) : rowVisit s i j = ((List.finRange I.m).take j).foldl
      (fun t g => V5ForestBuild.visit t (i,g)) s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < I.m := by omega
    have hget : j < (List.finRange I.m).length := by simpa using hj'
    rw [rowVisit, dite_eq_left hj', List.take_succ_eq_append_getElem hget, List.foldl_append,
      ih (by omega)]
    simp

private theorem tableVisit_prefix {I : Instance} (s : V5ForestBuild.State I) (j : ℕ)
    (hj : j ≤ I.n) : tableVisit s j = ((List.finRange I.n).take j).foldl
      (fun t i => rowVisit t i I.m) s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j < I.n := by omega
    have hget : j < (List.finRange I.n).length := by simpa using hj'
    rw [tableVisit, dite_eq_left hj', List.take_succ_eq_append_getElem hget, List.foldl_append,
      ih (by omega)]
    simp

private theorem tableVisit_pass {I : Instance} (s : V5ForestBuild.State I) :
    tableVisit s I.n = V5ForestBuild.pass s := by
  rw [tableVisit_prefix s I.n le_rfl, V5ForestBuild.pass, V5Forest.scanEntries, List.foldl_flatMap]
  simp [rowVisit_prefix, List.foldl_map, List.take_of_length_le]

private theorem reset_rep {I : Instance} {a : Cells I} {s : V5ForestBuild.State I} (hs : Rep a m s) :
    Rep a (resetGoodState m) s :=
  rep_putIndex (rep_putIndex hs (by decide : 2 < 8) _) (by decide : 4 < 8) _

private theorem rowEnd_rep {I : Instance} {a : Cells I} {s : V5ForestBuild.State I} {stride cols : ℕ}
    (hs : Rep a (rowState stride (resetGoodState m) cols) s) : Rep a (tableRowEnd stride cols m) s :=
  rep_putIndex (rep_putIndex hs (by decide : 1 < 8) _) (by decide : 3 < 8) _

theorem table_rep {I : Instance} {a : Cells I} {s : V5ForestBuild.State I} {stride : ℕ}
    (hs : Rep a m s)
    (atEntries : ∀ (i : I.Agent) (g : I.Good),
      EntryAt a (rowState stride (resetGoodState (tableState stride I.m m i.val)) g.val) i g) :
    Rep a (tableState stride I.m m I.n) (V5ForestBuild.pass s) := by
  rw [← tableVisit_pass s]
  suffices H : ∀ j ≤ I.n, Rep a (tableState stride I.m m j) (tableVisit s j) by exact H _ le_rfl
  intro j hj
  induction j with
  | zero => exact rep_putIndex hs (by decide : 7 < 8) _
  | succ j ih =>
    have hj' : j < I.n := by omega
    have hrow := row_rep (reset_rep (ih (by omega))) (atEntries ⟨j,hj'⟩) le_rfl
    simpa only [tableState, tableVisit, dite_eq_left hj'] using
      rep_putIndex (rowEnd_rep hrow) (by decide : 7 < 8) _

end EF1FPO.V5ForestRAM
