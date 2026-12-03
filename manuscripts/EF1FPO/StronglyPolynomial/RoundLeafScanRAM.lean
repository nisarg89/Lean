import EF1FPO.Core.RoundKernel
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.ArrayFill
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess

/-! Read-only leaf selection for the audited roster. Reuse `RoundKernel.goodLeaves`,
`agentLeaves`, `bidders`, and `neighbors` directly. The mark address below is the same row-major formula as
`V5RoundPriceRAM.markAddr`.
The new obligations are native degree counting and first-match refinement using
pinned `forRange_invariant`, `seekBlock_correct`, and scalar-load semantics.
No ownership update, spending test, or repair runs here. -/

set_option autoImplicit false
namespace EF1FPO.V5RoundLeafScanRAM
open OAI.Optimization.LinearProgramming RAM
open EF1FPO.RoundData RoundKernel
open EF1FPO.PreparationMatrixWire (readCell)
abbrev Mem := Memory ℚ

def flag (b : Bool) : ℚ := if b then 1 else 0

/-- Same packet address as `V5RoundPriceRAM.markAddr`. -/
def markAddr (d : Packed) (i g : ℕ) : ℕ := 4 + d.agents*d.goods + d.agents + d.goods + i*d.goods + g

def protectedIndex (j : ℕ) : Prop := j < 16 ∨ 30 ≤ j

def protectedData (j : ℕ) : Prop := j = 0 ∨ 4 ≤ j

structure Input (d : Packed) (s : Roster) (m : Mem) : Prop where
  rows : m.index 8 = d.agents
  cols : m.index 9 = d.goods
  markBase : m.index 13 = markAddr d 0 0
  sentinel : m.data 0 = (d.agents : ℚ)
  activeHigh : 4 ≤ m.index 52
  ownerHigh : 4 ≤ m.index 54
  active : ∀ i < d.agents, m.data (m.index 52 + i) = flag (readCell false s.1 i)
  owners : ∀ g < d.goods, m.data (m.index 54 + g) = (owner d s.2 g : ℚ)
  marks : ∀ i < d.agents, ∀ g < d.goods,
    m.data (markAddr d i g) = flag (marked d i g)

def orient (good : Bool) (c k : ℕ) : ℕ × ℕ := if good then (k,c) else (c,k)
def neighbor (good : Bool) (d : Packed) (s : Roster) (c : ℕ) : List ℕ :=
  if good then bidders d s.1 c else neighbors d s c

def candidates (good : Bool) (d : Packed) : ℕ := if good then d.goods else d.agents

def degreeLimit (good : Bool) (d : Packed) : ℕ := if good then d.agents else d.goods

def expected (good : Bool) (d : Packed) (s : Roster) : Option (ℕ × ℕ) :=
  (if good then goodLeaves d s else agentLeaves d s).head?.map
    (fun c => orient good c ((neighbor good d s c).headD 0))

def tag (good : Bool) : ℕ := if good then 1 else 2

def Output (good : Bool) (m : Mem) (p : Option (ℕ × ℕ)) : Prop :=
  m.index 25 = (if p.isSome then tag good else 0) ∧
    ∀ e, p = some e → m.index 26 = e.1 ∧ m.index 27 = e.2

def outerSize (good : Bool) : ℕ := if good then 9 else 8
def innerSize (good : Bool) : ℕ := if good then 8 else 9
def outerBase (good : Bool) : ℕ := if good then 54 else 52
def innerBase (good : Bool) : ℕ := if good then 52 else 54

def jump (strided : Bool) (p : ℕ) : Block :=
  if strided then seekBlock p p 18 9 else .op (.incr p p)
def gate (active : Bool) (yes : Block) : Block :=
  if active then .branch (.scalarLT 3 2) yes .skip else .branch (.scalarLT 2 0) .skip yes
def addNeighbor : Block := .seq (.op (.addrCopy 24 17)) (.op (.incr 23 23))
def countBody (good : Bool) : Block := .seq (.straight [.load 1 22, .load 2 20])
  (.seq (.branch (.scalarLT 3 1) (gate good addNeighbor) .skip)
    (.seq (.op (.incr 20 20)) (jump good 22)))
def hit (good : Bool) : Block := .straight [.addrConst 25 (tag good),
  .addrCopy 26 (if good then 24 else 16), .addrCopy 27 (if good then 16 else 24)]
def choose (good : Bool) : Block := .seq (.op (.load 2 19))
  (.branch (.addrLT 28 25) .skip (.branch (.addrLT 23 29)
    (.branch (.addrLT 28 23) (gate (!good) (hit good)) .skip) .skip))
def outerBody (good : Bool) : Block := .seq (.straight [.addrCopy 20 (innerBase good),
    .addrCopy 22 21, .addrConst 23 0])
  (.seq (.forRange 17 (innerSize good) (countBody good))
    (.seq (choose good) (.seq (.op (.incr 19 19)) (jump (!good) 21))))
def block (good : Bool) : Block := .seq (.straight [.const 3 0,
    .addrConst 28 0, .addrConst 29 2, .addrConst 25 0, .addrCopy 19 (outerBase good), .addrCopy 21 13])
  (.forRange 16 (outerSize good) (outerBody good))
def fragment (good : Bool) : Callable.Fragment := .ofBlock (block good)

def cost (good : Bool) (d : Packed) : ℕ :=
  candidates good d * (degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 27) + 8

instance fragment_fixedAccess (good : Bool) : (fragment good).FixedAccess := by
  unfold fragment
  infer_instance

theorem cost_bound (good : Bool) (d : Packed) :
    cost good d ≤ RAM.polyBound 100 3 (d.agents + d.goods) := by
  let D := d.agents + d.goods + 1
  have hd : 1 ≤ D := by omega
  have hm : d.goods ≤ D := by omega
  have hc : candidates good d ≤ D := by cases good <;> simp [candidates, D] <;> omega
  have hi : degreeLimit good d ≤ D := by cases good <;> simp [degreeLimit, D] <;> omega
  have hmul := Nat.mul_le_mul hi (show 4 * d.goods + 15 ≤ 4 * D + 15 by omega)
  have hsub : degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 27 ≤
      D * (4 * D + 15) + 4 * D + 27 := by omega
  have h := Nat.mul_le_mul hc hsub
  have h2 : D ≤ D ^ 2 := by simpa using Nat.pow_le_pow_right (show 0 < D by omega) (show 1 ≤ 2 by decide)
  have h3 : D ^ 2 ≤ D ^ 3 := Nat.pow_le_pow_right (show 0 < D by omega) (by decide)
  change cost good d ≤ 100 * D ^ 3
  unfold cost
  calc
    _ ≤ D * (D * (4 * D + 15) + 4 * D + 27) + 8 := Nat.add_le_add_right h _
    _ ≤ _ := by nlinarith

private def eligible (good : Bool) (d : Packed) (s : Roster) (c : ℕ) : Bool :=
  if good then pending d s c else readCell false s.1 c

private def adjacent (good : Bool) (d : Packed) (s : Roster) (c k : ℕ) : Bool :=
  eligible (!good) d s k && marked d (orient good c k).1 (orient good c k).2

private def counted (good : Bool) (d : Packed) (s : Roster) (c k : ℕ) : List ℕ :=
  (List.range k).filter (adjacent good d s c)

private theorem counted_full (good : Bool) (d : Packed) (s : Roster) (c : ℕ) :
    counted good d s c (degreeLimit good d) = neighbor good d s c := by
  cases good <;> rfl

private def leaf (good : Bool) (d : Packed) (s : Roster) (c : ℕ) : Bool :=
  eligible good d s c && decide ((neighbor good d s c).length = 1)

private def firstIn (good : Bool) (d : Packed) (s : Roster) (j : ℕ) : Option (ℕ × ℕ) :=
  (((List.range j).filter (leaf good d s)).head?).map (fun c => orient good c ((neighbor good d s c).headD 0))

private theorem first_full (good : Bool) (d : Packed) (s : Roster) :
    firstIn good d s (candidates good d) = expected good d s := by
  cases good <;> rfl

private def markSite (good : Bool) (d : Packed) (c k : ℕ) : ℕ :=
  markAddr d (orient good c k).1 (orient good c k).2

private def delta (b : Bool) (d : Packed) : ℕ := if b then d.goods else 1

private theorem mark_inner (good : Bool) (d : Packed) (c k : ℕ) :
    markSite good d c k + delta good d = markSite good d c (k + 1) := by
  cases good <;> simp [markSite, orient, delta, markAddr, Nat.add_mul, Nat.add_assoc] <;> omega

private theorem mark_outer (good : Bool) (d : Packed) (c : ℕ) :
    markSite good d c 0 + delta (!good) d = markSite good d (c + 1) 0 := by
  cases good <;> simp [markSite, orient, delta, markAddr, Nat.add_mul, Nat.add_assoc] <;> omega

private theorem mark_high (good : Bool) (d : Packed) (c k : ℕ) : 4 ≤ markSite good d c k := by
  unfold markSite markAddr
  omega

private theorem jump_eval (strided : Bool) (p : ℕ) (d : Packed) (P : ℚ → Prop) (m : Mem)
    (hs : m.AllData P) (cols : m.index 9 = d.goods) (h18 : p ≠ 18) (h9 : p ≠ 9) :
    ∃ t k, k ≤ 4 * d.goods + 3 ∧ Block.Eval (Memory.AllData P) (jump strided p) m k t ∧
      t.data = m.data ∧ t.index p = m.index p + delta strided d ∧
      ∀ j, j ≠ p → j ≠ 18 → t.index j = m.index j := by
  cases strided with
  | false =>
    let t := m.putIndex p (m.index p + 1)
    have ht := hs.putIndex p (m.index p + 1)
    exact ⟨t, 1, by omega, Block.Eval.op_incr m p p hs ht, rfl, by simp [t, delta],
      fun j hj _ => by simp [t, hj]⟩
  | true =>
    obtain ⟨t, ev, hd, _, hp, hi⟩ := seekBlock_correct P m p p 18 9 d.goods h18 h9
      (by decide) cols hs
    exact ⟨t, _, le_rfl, ev, hd, hp, fun j hj he => hi j he hj⟩

private theorem onTrue {P : ℚ → Prop} {m t : Mem} {b : Block} {k : ℕ} (c : Cond)
    (run : Block.Eval (Memory.AllData P) b m k t) :
    ∃ n ≤ k + 2, Block.Eval (Memory.AllData P) (.branch c b .skip) m n
      (if c.test m then t else m) := by
  cases h : c.test m with
  | false => exact ⟨1, by omega, by simpa [h] using Block.Eval.branchFalse h (.skip run.safe_start)⟩
  | true => exact ⟨1+k+1, by omega, by simpa [h] using Block.Eval.branchTrue h run⟩

private theorem onFalse {P : ℚ → Prop} {m t : Mem} {b : Block} {k : ℕ} (c : Cond)
    (run : Block.Eval (Memory.AllData P) b m k t) :
    ∃ n ≤ k + 2, Block.Eval (Memory.AllData P) (.branch c .skip b) m n
      (if !c.test m then t else m) := by
  cases h : c.test m with
  | false => exact ⟨1+k, by omega, by simpa [h] using Block.Eval.branchFalse h run⟩
  | true => exact ⟨2, by omega, by simpa [h] using Block.Eval.branchTrue h (.skip run.safe_start)⟩

private def testRole (active : Bool) (m : Mem) : Bool :=
  if active then (Cond.scalarLT 3 2).test m else !(Cond.scalarLT 2 0).test m

private theorem gate_eval {P : ℚ → Prop} {m t : Mem} {b : Block} {k : ℕ} (active : Bool)
    (run : Block.Eval (Memory.AllData P) b m k t) :
    ∃ n ≤ k + 2, Block.Eval (Memory.AllData P) (gate active b) m n
      (if testRole active m then t else m) := by
  cases active
  · exact onFalse (.scalarLT 2 0) run
  · exact onTrue (.scalarLT 3 2) run

private theorem read_flag (x : Bool) : decide ((0 : ℚ) < flag x) = x := by
  cases x <;> decide

private theorem read_pending (d : Packed) (s : Roster) (g : ℕ) :
    Bool.not (decide ((owner d s.2 g : ℚ) < (d.agents : ℚ))) = pending d s g := by
  have he : ((owner d s.2 g : ℚ) < (d.agents : ℚ)) ↔ owner d s.2 g < d.agents := by exact_mod_cast Iff.rfl
  by_cases hh : owner d s.2 g < d.agents
  · simp [pending, he, hh, not_le_of_gt hh]
  · simp [pending, he, hh, le_of_not_gt hh]

private theorem read_role (active : Bool) (d : Packed) (s : Roster) (c : ℕ) (m : Mem)
    (h0 : m.data 0 = (d.agents : ℚ)) (h3 : m.data 3 = 0)
    (h2 : m.data 2 = if active then flag (readCell false s.1 c) else (owner d s.2 c : ℚ)) :
    testRole active m = eligible (!active) d s c := by
  cases active
  · simpa [testRole, Cond.test, h2, h0, eligible] using read_pending d s c
  · simpa [testRole, Cond.test, h2, h3, eligible] using read_flag (readCell false s.1 c)

private def countEffect (m : Mem) : Mem :=
  (m.putIndex 24 (m.index 17)).putIndex 23 (m.index 23 + 1)

private theorem add_eval (P : ℚ → Prop) (m : Mem) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) addNeighbor m 2 (countEffect m) := by
  let t := m.putIndex 24 (m.index 17)
  have ht := hs.putIndex 24 (m.index 17)
  have hm := ht.putIndex 23 (t.index 23 + 1)
  have e1 := Block.Eval.op_addrCopy m 24 17 hs ht
  have e2 := Block.Eval.op_incr t 23 23 ht hm
  simpa [addNeighbor, countEffect, t] using e1.seq e2

private structure CountPost (good : Bool) (d : Packed) (found : Bool) (m out : Mem) : Prop where
  degree : out.index 23 = m.index 23 + if found then 1 else 0
  last : out.index 24 = if found then m.index 17 else m.index 24
  roster : out.index 20 = m.index 20 + 1
  mark : out.index 22 = m.index 22 + delta good d
  dataFrame : ∀ j, j ≠ 1 → j ≠ 2 → out.data j = m.data j
  indexFrame : ∀ j, j ≠ 18 → j ≠ 20 → j ≠ 22 → j ≠ 23 → j ≠ 24 → out.index j = m.index j

private theorem count_eval (good : Bool) (d : Packed) (s : Roster) (c k : ℕ)
    (P : ℚ → Prop) (m : Mem) (hs : m.AllData P) (cols : m.index 9 = d.goods)
    (h0 : m.data 0 = (d.agents : ℚ)) (h3 : m.data 3 = 0) (hr : 4 ≤ m.index 20)
    (bit : m.data (m.index 22) = flag (marked d (orient good c k).1 (orient good c k).2))
    (role : m.data (m.index 20) = if good then flag (readCell false s.1 k) else (owner d s.2 k : ℚ)) :
    ∃ out n, n ≤ 4 * d.goods + 12 ∧ Block.Eval (Memory.AllData P) (countBody good) m n out ∧
      CountPost good d (adjacent good d s c k) m out := by
  let a := m.putData 1 (m.data (m.index 22))
  let b := a.putData 2 (m.data (m.index 20))
  have sa : a.AllData P := hs.putData _ (hs _)
  have sb : b.AllData P := sa.putData _ (hs _)
  have ea := Block.Eval.op_load m 1 22 hs sa
  have read : a.data (a.index 20) = m.data (m.index 20) := by
    simp [a, show m.index 20 ≠ 1 by omega]
  have eb : Block.Eval (Memory.AllData P) (.op (.load 2 20)) a 1 b := by
    simpa only [read] using Block.Eval.op_load a 2 20 sa (by simpa only [read] using sb)
  have loads : Block.Eval (Memory.AllData P) (.straight [.load 1 22, .load 2 20]) m 2 b :=
    ea.seq (eb.seq (.skip sb))
  have bm : (Cond.scalarLT 3 1).test b = marked d (orient good c k).1 (orient good c k).2 := by
    simpa [Cond.test, b, a, bit, h3] using read_flag (marked d (orient good c k).1 (orient good c k).2)
  have br : testRole good b = eligible (!good) d s k :=
    read_role good d s k b (by simp [b, a, h0]) (by simp [b, a, h3]) (by simp [b, role])
  obtain ⟨i, hi, ei⟩ := gate_eval good (add_eval P b sb)
  obtain ⟨j, hj, ej⟩ := onTrue (.scalarLT 3 1) ei
  let v := if adjacent good d s c k then countEffect b else b
  have ev : Block.Eval (Memory.AllData P) (.branch (.scalarLT 3 1) (gate good addNeighbor) .skip) b j v := by
    rw [bm, br] at ej
    unfold v adjacent
    cases hm : marked d (orient good c k).1 (orient good c k).2 <;>
      cases hn : eligible (!good) d s k <;> simpa [hm, hn] using ej
  let w := v.putIndex 20 (v.index 20 + 1)
  have ew := Block.Eval.op_incr v 20 20 ev.safe_end (ev.safe_end.putIndex 20 _)
  have old (r : ℕ) (h23 : r ≠ 23) (h24 : r ≠ 24) : v.index r = m.index r := by
    dsimp only [v]
    split <;> simp [countEffect, b, a, h23, h24]
  have data : v.data = b.data := by dsimp only [v]; split <;> rfl
  obtain ⟨out, l, hl, eo, od, op, oi⟩ := jump_eval good 22 d P w ew.safe_end
    ((old 9 (by decide) (by decide)).trans cols) (by decide) (by decide)
  refine ⟨out, 2+(j+(1+l)), by omega, loads.seq (ev.seq (ew.seq eo)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [oi 23 (by decide) (by decide)]
    dsimp [w, v]
    split <;> simp [countEffect, b, a]
  · rw [oi 24 (by decide) (by decide)]
    dsimp [w, v]
    split <;> simp [countEffect, b, a]
  · simpa [w, old 20 (by decide) (by decide)] using oi 20 (by decide) (by decide)
  · simpa [w, old 22 (by decide) (by decide)] using op
  · intro r n1 n2
    simp [od, w, data, b, a, n1, n2]
  · intro r n18 n20 n22 n23 n24
    exact (oi r n22 n18).trans (by simpa [w, n20] using old r n23 n24)

private def hitEffect (good : Bool) (m : Mem) : Mem :=
  ((m.putIndex 25 (tag good)).putIndex 26 (if good then m.index 24 else m.index 16)).putIndex 27
    (if good then m.index 16 else m.index 24)

private theorem hit_eval (good : Bool) (P : ℚ → Prop) (m : Mem) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) (hit good) m 3 (hitEffect good m) := by
  cases good <;> simp only [hit, hitEffect, Bool.false_eq_true, ↓reduceIte, Block.straight]
  · let a := m.putIndex 25 (tag false)
    let b := a.putIndex 26 (a.index 16)
    exact (Block.Eval.op_addrConst m 25 (tag false) hs hs).seq
      ((Block.Eval.op_addrCopy a 26 16 hs hs).seq ((Block.Eval.op_addrCopy b 27 24 hs hs).seq (.skip hs)))
  · let a := m.putIndex 25 (tag true)
    let b := a.putIndex 26 (a.index 24)
    exact (Block.Eval.op_addrConst m 25 (tag true) hs hs).seq
      ((Block.Eval.op_addrCopy a 26 24 hs hs).seq ((Block.Eval.op_addrCopy b 27 16 hs hs).seq (.skip hs)))

private theorem choose_eval (good : Bool) (d : Packed) (s : Roster) (c : ℕ) (P : ℚ → Prop)
    (m : Mem) (safe : m.AllData P) (h28 : m.index 28 = 0) (h29 : m.index 29 = 2)
    (h0 : m.data 0 = (d.agents : ℚ)) (h3 : m.data 3 = 0)
    (role : m.data (m.index 19) = if good then (owner d s.2 c : ℚ) else flag (readCell false s.1 c)) :
    ∃ k ≤ 12, Block.Eval (Memory.AllData P) (choose good) m k
      (let a := m.putData 2 (m.data (m.index 19));
       if m.index 25 = 0 ∧ m.index 23 = 1 ∧ eligible good d s c = true then hitEffect good a else a) := by
  let a := m.putData 2 (m.data (m.index 19))
  have ha : a.AllData P := safe.putData _ (safe _)
  have ea := Block.Eval.op_load m 2 19 safe ha
  have rd : testRole (!good) a = eligible good d s c := by
    have r : a.data 2 = if !good then flag (readCell false s.1 c) else (owner d s.2 c : ℚ) := by
      cases good <;> simpa [a] using role
    simpa using read_role (!good) d s c a (by simp [a, h0]) (by simp [a, h3]) r
  obtain ⟨i, hi, ei⟩ := gate_eval (!good) (hit_eval good P a ha)
  obtain ⟨j, hj, ej⟩ := onTrue (.addrLT 28 23) ei
  obtain ⟨l, hl, el⟩ := onTrue (.addrLT 23 29) ej
  obtain ⟨q, hq, eq⟩ := onFalse (.addrLT 28 25) el
  have e1 : (Cond.addrLT 28 23).test a = decide (0 < m.index 23) := by simp [a, Cond.test, h28]
  have e2 : (Cond.addrLT 23 29).test a = decide (m.index 23 < 2) := by simp [a, Cond.test, h29]
  have e3 : Bool.not ((Cond.addrLT 28 25).test a) = decide (m.index 25 = 0) := by
    by_cases hh : m.index 25 = 0
    · simp [a, Cond.test, h28, hh]
    · have hp : 0 < m.index 25 := Nat.pos_of_ne_zero hh
      simp [a, Cond.test, h28, hh, hp]
  rw [rd, e1, e2, e3] at eq
  refine ⟨1+q, by omega, ?_⟩
  apply ea.seq
  by_cases h25' : m.index 25 = 0
  · by_cases h23' : m.index 23 = 1
    · have hlt : m.index 23 < 2 := by omega
      have hgt : 0 < m.index 23 := by omega
      simpa [h25', h23', hlt, hgt] using eq
    · by_cases hz : m.index 23 = 0
      · simpa [h25', h23', hz] using eq
      · have hge : ¬ m.index 23 < 2 := by omega
        simpa [h25', h23', hge] using eq
  · simpa [h25'] using eq

private structure Stable (m t : Mem) : Prop where
  data : ∀ j, protectedData j → t.data j = m.data j
  index : ∀ j, protectedIndex j → t.index j = m.index j
  zeroReg : t.data 3 = 0
  zeroIndex : t.index 28 = 0
  twoIndex : t.index 29 = 2

private def innerKept (j : ℕ) : Prop := j ≠ 17 ∧ j ≠ 18 ∧ j ≠ 20 ∧ j ≠ 22 ∧ j ≠ 23 ∧ j ≠ 24

private structure Counter (good : Bool) (d : Packed) (s : Roster) (P : ℚ → Prop)
    (m start : Mem) (c k : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  stable : Stable m t
  ctrl : t.index 17 = k
  roster : t.index 20 = m.index (innerBase good) + k
  mark : t.index 22 = markSite good d c k
  degree : t.index 23 = (counted good d s c k).length
  unique : (counted good d s c k).length = 1 → t.index 24 = (counted good d s c k).headD 0
  kept : ∀ j, innerKept j → t.index j = start.index j

private theorem nb_high {d : Packed} {s : Roster} {m : Mem} (input : Input d s m) (good : Bool) : 4 ≤ m.index (innerBase good) := by
  cases good <;> first | exact input.ownerHigh | exact input.activeHigh

private theorem cand_high {d : Packed} {s : Roster} {m : Mem} (input : Input d s m) (good : Bool) : 4 ≤ m.index (outerBase good) := by
  cases good <;> first | exact input.ownerHigh | exact input.activeHigh

private theorem read_nb {d : Packed} {s : Roster} {m : Mem} (input : Input d s m)
    (good : Bool) (k : ℕ) (hk : k < degreeLimit good d) :
    m.data (m.index (innerBase good) + k) =
      if good then flag (readCell false s.1 k) else (owner d s.2 k : ℚ) := by
  cases good
  · exact input.owners k hk
  · exact input.active k hk

private theorem read_cand {d : Packed} {s : Roster} {m : Mem} (input : Input d s m)
    (good : Bool) (c : ℕ) (hc : c < candidates good d) :
    m.data (m.index (outerBase good) + c) =
      if good then (owner d s.2 c : ℚ) else flag (readCell false s.1 c) := by
  cases good
  · exact input.active c hc
  · exact input.owners c hc

private theorem inner_eval {d : Packed} {s : Roster} {m a : Mem} (good : Bool) (c : ℕ)
    (P : ℚ → Prop) (input : Input d s m) (hc : c < candidates good d) (safe : a.AllData P)
    (stable : Stable m a) (na : a.index 20 = m.index (innerBase good))
    (ma : a.index 22 = markSite good d c 0) (count : a.index 23 = 0) :
    ∃ out k, k ≤ degreeLimit good d * (4 * d.goods + 15) + 2 ∧
      Block.Eval (Memory.AllData P) (.forRange 17 (innerSize good) (countBody good)) a k out ∧
      Counter good d s P m a c (degreeLimit good d) out := by
  let C := Counter good d s P m a c
  have hi : C 0 (a.putIndex 17 0) := by
    refine ⟨safe.putIndex _ _, ⟨stable.data, ?_, stable.zeroReg, by simp [stable.zeroIndex],
      by simp [stable.twoIndex]⟩, by simp, by simp [na], by simp [ma], by simp [count, counted],
      by simp [counted], ?_⟩
    · intro j hj
      have hn : j ≠ 17 := by unfold protectedIndex at hj; omega
      simpa [hn] using stable.index j hj
    · intro j hj; simp [hj.1]
  have innerSz : m.index (innerSize good) = degreeLimit good d := by
    cases good
    · exact input.cols
    · exact input.rows
  have goodSz : protectedIndex (innerSize good) := by cases good <;> simp [innerSize, protectedIndex]
  apply Block.Eval.forRange_invariant 17 (innerSize good) (degreeLimit good d) (4*d.goods+12) C a safe hi
    (fun _ _ h => ⟨h.safe, h.ctrl, (h.stable.index _ goodSz).trans innerSz⟩)
  intro k hk t ht
  have np : 4 ≤ t.index 20 := by rw [ht.roster]; have := nb_high input good; omega
  have role : t.data (t.index 20) = if good then flag (readCell false s.1 k) else (owner d s.2 k : ℚ) :=
    (ht.stable.data _ (Or.inr np)).trans (by rw [ht.roster]; exact read_nb input good k hk)
  have markedRead : t.data (t.index 22) = flag (marked d (orient good c k).1 (orient good c k).2) := by
    rw [ht.stable.data _ (Or.inr (by rw [ht.mark]; exact mark_high good d c k)), ht.mark]
    apply input.marks
    · cases good <;> first | exact hk | exact hc
    · cases good <;> first | exact hk | exact hc
  obtain ⟨u, n, hn, run, hp⟩ := count_eval good d s c k P t ht.safe
    ((ht.stable.index 9 (by simp [protectedIndex])).trans input.cols)
    ((ht.stable.data 0 (Or.inl rfl)).trans input.sentinel) ht.stable.zeroReg np markedRead role
  let v := u.putIndex 17 (u.index 17 + 1)
  have hold (r : ℕ) (h : innerKept r) : v.index r = t.index r := by
    rcases h with ⟨h17,h18,h20,h22,h23,h24⟩
    simpa [v, h17] using hp.indexFrame r h18 h20 h22 h23 h24
  have stat : Stable m v := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have h : j ≠ 1 ∧ j ≠ 2 := by unfold protectedData at hj; omega
      exact (hp.dataFrame j h.1 h.2).trans (ht.stable.data j hj)
    · intro j hj
      have h : innerKept j := by unfold protectedIndex at hj; unfold innerKept; omega
      exact (hold j h).trans (ht.stable.index j hj)
    · exact (hp.dataFrame 3 (by decide) (by decide)).trans ht.stable.zeroReg
    · exact (hold 28 (by simp [innerKept])).trans ht.stable.zeroIndex
    · exact (hold 29 (by simp [innerKept])).trans ht.stable.twoIndex
  have next : counted good d s c (k+1) = counted good d s c k ++
      (if adjacent good d s c k then [k] else []) := by
    by_cases h : adjacent good d s c k = true <;>
      simp [counted, List.range_succ, List.filter_append, List.filter_cons, h]
  refine ⟨u, n, hn, run, ⟨run.safe_end.putIndex _ _, stat, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [hp.indexFrame 17 (by decide) (by decide) (by decide) (by decide) (by decide), ht.ctrl]
  · simp [hp.roster, ht.roster, Nat.add_assoc]
  · simp [hp.mark, ht.mark, mark_inner]
  · simp [hp.degree, ht.degree, next]; split <;> simp
  · intro h1
    cases hc' : adjacent good d s c k with
    | false =>
      have hh : (counted good d s c k).length = 1 := by simpa [next, hc'] using h1
      have u24 := ht.unique hh
      simpa [v, hp.last, hc', next] using u24
    | true =>
      have hh : counted good d s c k = [] := List.length_eq_zero_iff.mp (by simpa [next, hc'] using h1)
      simp [hp.last, ht.ctrl, next, hc', hh]
  · intro r hr; exact (hold r hr).trans (ht.kept r hr)

private structure Outer (good : Bool) (d : Packed) (s : Roster) (P : ℚ → Prop)
    (m : Mem) (c : ℕ) (t : Mem) : Prop where
  safe : t.AllData P
  stable : Stable m t
  ctrl : t.index 16 = c
  roster : t.index 19 = m.index (outerBase good) + c
  mark : t.index 21 = markSite good d c 0
  result : Output good t (firstIn good d s c)

private theorem outer_eval {d : Packed} {s : Roster} {m t : Mem} (good : Bool) (c : ℕ)
    (P : ℚ → Prop) (input : Input d s m) (hc : c < candidates good d) (ht : Outer good d s P m c t) :
    ∃ out k, k ≤ degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 24 ∧
      Block.Eval (Memory.AllData P) (outerBody good) t k out ∧
      Outer good d s P m (c + 1) (out.putIndex 16 (out.index 16 + 1)) := by
  let a := t.putIndex 20 (t.index (innerBase good))
  let b := a.putIndex 22 (a.index 21)
  let start := b.putIndex 23 0
  have sa : a.AllData P := ht.safe.putIndex _ _
  have sb : b.AllData P := sa.putIndex _ _
  have ss : start.AllData P := sb.putIndex _ _
  have e1 := Block.Eval.op_addrCopy t 20 (innerBase good) ht.safe sa
  have e2 := Block.Eval.op_addrCopy a 22 21 sa sb
  have e3 := Block.Eval.op_addrConst b 23 0 sb ss
  have setup : Block.Eval (Memory.AllData P)
      (.straight [.addrCopy 20 (innerBase good), .addrCopy 22 21, .addrConst 23 0]) t 3 start :=
    e1.seq (e2.seq (e3.seq (.skip ss)))
  have unchanged (r : ℕ) (n20 : r ≠ 20) (n22 : r ≠ 22) (n23 : r ≠ 23) : start.index r = t.index r := by
    simp [a,b,start,n20,n22,n23]
  have stat : Stable m start := by
    refine ⟨ht.stable.data, ?_, ht.stable.zeroReg, ?_, ?_⟩
    · intro r hr
      have hn : r ≠ 20 ∧ r ≠ 22 ∧ r ≠ 23 := by unfold protectedIndex at hr; omega
      exact (unchanged r hn.1 hn.2.1 hn.2.2).trans (ht.stable.index r hr)
    · exact (unchanged 28 (by decide) (by decide) (by decide)).trans ht.stable.zeroIndex
    · exact (unchanged 29 (by decide) (by decide) (by decide)).trans ht.stable.twoIndex
  have bGood : protectedIndex (innerBase good) := by cases good <;> simp [innerBase, protectedIndex]
  have na : start.index 20 = m.index (innerBase good) := by
    simp [a,b,start,ht.stable.index _ bGood]
  have ma : start.index 22 = markSite good d c 0 := by simp [a,b,start,ht.mark]
  obtain ⟨y, ky, hy, ey, inv⟩ := inner_eval good c P input hc ss stat na ma (by simp [start])
  have hold (r : ℕ) (h : innerKept r) : y.index r = t.index r :=
    (inv.kept r h).trans (unchanged r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)
  have y19 : y.index 19 = m.index (outerBase good) + c :=
    (hold 19 (by simp [innerKept])).trans ht.roster
  have y21 : y.index 21 = markSite good d c 0 := (hold 21 (by simp [innerKept])).trans ht.mark
  have y16 : y.index 16 = c := (hold 16 (by simp [innerKept])).trans ht.ctrl
  have y25 := hold 25 (by simp [innerKept])
  have y26 := hold 26 (by simp [innerKept])
  have y27 := hold 27 (by simp [innerKept])
  have role : y.data (y.index 19) = if good then (owner d s.2 c : ℚ) else flag (readCell false s.1 c) := by
    have hh : 4 ≤ y.index 19 := by rw [y19]; have := cand_high input good; omega
    exact (inv.stable.data _ (Or.inr hh)).trans (by rw [y19]; exact read_cand input good c hc)
  let a' := y.putData 2 (y.data (y.index 19))
  let v := if y.index 25 = 0 ∧ y.index 23 = 1 ∧ eligible good d s c = true then hitEffect good a' else a'
  obtain ⟨kv, hv, ev⟩ := choose_eval good d s c P y inv.safe inv.stable.zeroIndex inv.stable.twoIndex
    ((inv.stable.data 0 (Or.inl rfl)).trans input.sentinel) inv.stable.zeroReg role
  have ev' : Block.Eval (Memory.AllData P) (choose good) y kv v := ev
  have vIdx (r : ℕ) (h25' : r ≠ 25) (h26' : r ≠ 26) (h27' : r ≠ 27) : v.index r = y.index r := by
    dsimp only [v]
    split <;> simp [hitEffect,a',h25',h26',h27']
  have vDat : v.data = a'.data := by dsimp only [v]; split <;> rfl
  let w := v.putIndex 19 (v.index 19 + 1)
  have ew := Block.Eval.op_incr v 19 19 ev'.safe_end (ev'.safe_end.putIndex 19 _)
  have cols : w.index 9 = d.goods :=
    (vIdx 9 (by decide) (by decide) (by decide)).trans
      ((inv.stable.index 9 (by simp [protectedIndex])).trans input.cols)
  obtain ⟨out, k, hk, er, od, op, oi⟩ := jump_eval (!good) 21 d P w ew.safe_end cols (by decide) (by decide)
  let z := out.putIndex 16 (out.index 16 + 1)
  have toV (r : ℕ) (h16 : r ≠ 16) (h18 : r ≠ 18) (h19 : r ≠ 19) (h21 : r ≠ 21) :
      z.index r = v.index r := by
    simp [z, oi r h21 h18, w, h19, h16]
  have toY (r : ℕ) (h16 : r ≠ 16) (h18 : r ≠ 18) (h19 : r ≠ 19) (h21 : r ≠ 21)
      (h25' : r ≠ 25) (h26' : r ≠ 26) (h27' : r ≠ 27) : z.index r = y.index r :=
    (toV r h16 h18 h19 h21).trans (vIdx r h25' h26' h27')
  have z25 := toV 25 (by decide) (by decide) (by decide) (by decide)
  have z26 := toV 26 (by decide) (by decide) (by decide) (by decide)
  have z27 := toV 27 (by decide) (by decide) (by decide) (by decide)
  have zData (r : ℕ) (h : r ≠ 2) : z.data r = y.data r := by
    simp [z, od, w, vDat, a', h]
  have zStat : Stable m z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have h : r ≠ 2 := by unfold protectedData at hr; omega
      exact (zData r h).trans (inv.stable.data r hr)
    · intro r hr
      have h : r ≠ 16 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 21 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 := by
        unfold protectedIndex at hr; omega
      exact (toY _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).trans
        (inv.stable.index r hr)
    · exact (zData 3 (by decide)).trans inv.stable.zeroReg
    · exact (toY 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        inv.stable.zeroIndex
    · exact (toY 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        inv.stable.twoIndex
  have dl : y.index 23 = (neighbor good d s c).length := inv.degree.trans (congrArg List.length (counted_full ..))
  have ul (h : y.index 23 = 1) : y.index 24 = (neighbor good d s c).headD 0 := by
    apply (inv.unique (inv.degree.symm.trans h)).trans
    rw [counted_full]
  have eligible_iff : (y.index 23 = 1 ∧ eligible good d s c = true) ↔ leaf good d s c = true := by
    simp [dl, leaf, and_comm]
  let pick := orient good c ((neighbor good d s c).headD 0)
  have next : firstIn good d s (c+1) =
      (firstIn good d s c).or (if leaf good d s c then some pick else none) := by
    by_cases hf : leaf good d s c = true
    · simp [pick, firstIn, List.range_succ, List.filter_append, List.head?_append, hf]
    · simp [firstIn, List.range_succ, List.filter_append, hf]
  have hOut : Output good z (firstIn good d s (c+1)) := by
    cases prev : firstIn good d s c with
    | none =>
      have zf : y.index 25 = 0 := y25.trans (by simpa [prev] using ht.result.1)
      by_cases hl : leaf good d s c = true
      · have ready : y.index 25 = 0 ∧ y.index 23 = 1 ∧ eligible good d s c = true :=
          ⟨zf, eligible_iff.mpr hl⟩
        have ve : v = hitEffect good a' := ite_eq_left ready
        have rs : firstIn good d s (c+1) = some pick := by simp [next, prev, hl]
        refine ⟨by simp [rs, z25, ve, hitEffect], fun p hp => ?_⟩
        have hp' : pick = p := Option.some.inj (rs.symm.trans hp)
        subst p
        rw [z26, z27, ve]
        cases good <;> simp [hitEffect, a', pick, orient, y16, ul ready.2.1]
      · have nready : ¬ (y.index 25 = 0 ∧ y.index 23 = 1 ∧ eligible good d s c = true) :=
          fun h => hl (eligible_iff.mp h.2)
        have ve : v = a' := ite_eq_right nready
        have rs : firstIn good d s (c+1) = none := by simp [next, prev, hl]
        exact ⟨by simpa [rs,z25,ve,a'] using zf, by simp [rs]⟩
    | some p =>
      have zf : y.index 25 = tag good := y25.trans (by simpa [prev] using ht.result.1)
      have nz : tag good ≠ 0 := by cases good <;> decide
      have nready : ¬ (y.index 25 = 0 ∧ y.index 23 = 1 ∧ eligible good d s c = true) :=
        fun h => nz (zf.symm.trans h.1)
      have ve : v = a' := ite_eq_right nready
      have rs : firstIn good d s (c+1) = some p := by simp [next, prev, Option.or]
      refine ⟨by simpa [rs,z25,ve,a'] using zf, fun q hq => ?_⟩
      have hp : p = q := Option.some.inj (rs.symm.trans hq)
      subst q
      obtain ⟨i,g⟩ := ht.result.2 p prev
      exact ⟨by simpa [z26,ve,a',y26] using i, by simpa [z27,ve,a',y27] using g⟩
  refine ⟨out, 3+(ky+(kv+(1+k))), by omega, setup.seq (ey.seq (ev'.seq (ew.seq er))),
    ⟨er.safe_end.putIndex _ _, zStat, ?_, ?_, ?_, hOut⟩⟩
  · have ih : out.index 16 = y.index 16 := (oi _ (by decide) (by decide)).trans
      (vIdx 16 (by decide) (by decide) (by decide))
    simp [ih, y16]
  · have ih : out.index 19 = y.index 19 + 1 := (oi _ (by decide) (by decide)).trans
      (by simp [w, vIdx 19 (by decide) (by decide) (by decide)])
    simp [ih,y19,Nat.add_assoc]
  · have ih : out.index 21 = y.index 21 + delta (!good) d := op.trans
      (congrArg (· + delta (!good) d) (vIdx 21 (by decide) (by decide) (by decide)))
    simp [ih,y21,mark_outer]

theorem scan_correct {d : Packed} {s : Roster} {m : Mem} (good : Bool) (P : ℚ → Prop)
    (safe : m.AllData P) (hZero : P 0) (input : Input d s m) :
    ∃ k ≤ cost good d, ∃ out, Block.Eval (Memory.AllData P) (block good) m k out ∧
      (fragment good).Run P m (cost good d) out ∧ Output good out (expected good d s) ∧
      (∀ j, protectedData j → out.data j = m.data j) ∧
      ∀ j, protectedIndex j → out.index j = m.index j := by
  let a := m.putData 3 0
  let b := a.putIndex 28 0
  let c := b.putIndex 29 2
  let e := c.putIndex 25 0
  let f := e.putIndex 19 (e.index (outerBase good))
  let t := f.putIndex 21 (f.index 13)
  have sa : a.AllData P := safe.putData _ hZero
  have sb : b.AllData P := sa.putIndex _ _
  have sc : c.AllData P := sb.putIndex _ _
  have se : e.AllData P := sc.putIndex _ _
  have sf : f.AllData P := se.putIndex _ _
  have st : t.AllData P := sf.putIndex _ _
  have setup : Block.Eval (Memory.AllData P) (.straight [.const 3 0, .addrConst 28 0,
      .addrConst 29 2, .addrConst 25 0, .addrCopy 19 (outerBase good), .addrCopy 21 13]) m 6 t :=
    (Block.Eval.op_const m 3 0 safe sa).seq ((Block.Eval.op_addrConst a 28 0 sa sb).seq
      ((Block.Eval.op_addrConst b 29 2 sb sc).seq ((Block.Eval.op_addrConst c 25 0 sc se).seq
        ((Block.Eval.op_addrCopy e 19 (outerBase good) se sf).seq
          ((Block.Eval.op_addrCopy f 21 13 sf st).seq (.skip st))))))
  have init : Outer good d s P m 0 (t.putIndex 16 0) := by
    refine ⟨st.putIndex _ _, ⟨?_, ?_, by simp [t,f,e,c,b,a], by simp [t,f,e,c,b,a],
      by simp [t,f,e,c,b,a]⟩, by simp, ?_, ?_, ?_⟩
    · intro j hp
      have hj : j ≠ 3 := by unfold protectedData at hp; omega
      simp [t,f,e,c,b,a,hj]
    · intro j hp
      have hj : j ≠ 16 ∧ j ≠ 21 ∧ j ≠ 19 ∧ j ≠ 25 ∧ j ≠ 29 ∧ j ≠ 28 := by
        unfold protectedIndex at hp; omega
      rcases hj with ⟨h16,h21,h19,h25,h29,h28⟩
      simp [t,f,e,c,b,a,h16,h21,h19,h25,h29,h28]
    · cases good <;> simp [t,f,e,c,b,a,outerBase]
    · cases good <;> simp [t,f,e,c,b,a,input.markBase,markSite,orient]
    · simp [Output, firstIn, t,f,e,c,b,a]
  have outerSz : m.index (outerSize good) = candidates good d := by
    cases good
    · exact input.rows
    · exact input.cols
  have szProtected : protectedIndex (outerSize good) := by cases good <;> simp [protectedIndex, outerSize]
  obtain ⟨out, k, hk, loop, ho⟩ := Block.Eval.forRange_invariant
    (body := outerBody good) 16 (outerSize good) (candidates good d)
    (degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 24)
    (Outer good d s P m) t st init
    (fun _ _ h => ⟨h.safe, h.ctrl, (h.stable.index _ szProtected).trans outerSz⟩)
    (fun r hr _ h => outer_eval good r P input hr h)
  have run : Block.Eval (Memory.AllData P) (block good) m (6 + k) out := setup.seq loop
  have hclock : 6 + k ≤ cost good d := by
    rw [show degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 24 + 3 =
      degreeLimit good d * (4 * d.goods + 15) + 4 * d.goods + 27 by omega] at hk
    unfold cost
    omega
  exact ⟨_, hclock, out, run, (Callable.Fragment.Run.ofBlock run).mono hclock,
    first_full good d s ▸ ho.result, ho.stable.data, ho.stable.index⟩

end EF1FPO.V5RoundLeafScanRAM
