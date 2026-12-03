import EF1FPO.StronglyPolynomial.RivalLevelsRAMSpec
import EF1FPO.StronglyPolynomial.GridGainsRAM
import OAI.Optimization.LinearProgramming.RAM.CallableScopedAccess
import OAI.Optimization.LinearProgramming.RAM.CallableBootOps

set_option autoImplicit false

namespace EF1FPO.RivalRecords

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5RivalLevelsRAM (Mem)
open V5GridGainsRAM (flatten_lt flatten_eq)

structure Ports where
  scratch : ℕ
  scalar : ℕ
  agent : ℕ
  agents : ℕ
  goods : ℕ
  own : ℕ
  matrix : ℕ
  gains : ℕ
  coordinates : ℕ
  records : ℕ

def ownPtr (R : Ports) : ℕ := R.scratch
def rivalPtr (R : Ports) : ℕ := R.scratch + 2
def gainPtr (R : Ports) : ℕ := R.scratch + 4
def coordPtr (R : Ports) : ℕ := R.scratch + 6
def recordPtr (R : Ports) : ℕ := R.scratch + 8
def rivalRow (R : Ports) : ℕ := R.scratch + 10
def recordRow (R : Ports) : ℕ := R.scratch + 12
def rival (R : Ports) : ℕ := R.scratch + 14
def good (R : Ports) : ℕ := R.scratch + 16
def advanceCounter (R : Ports) : ℕ := R.scratch + 18
def flagPtr (R : Ports) : ℕ := R.scratch + 20

def inc (p n : ℕ) : Block := .straight (List.replicate n (.incr p p))

def eligible (R : Ports) : Block := .branch (.scalarLT R.scalar (R.scalar+1))
  (.branch (.scalarLT R.scalar (R.scalar+2)) (.op (.const R.scalar 1)) .skip) .skip

def selectFlag (R : Ports) : Block := .branch (.addrLT R.agent (rival R)) (eligible R)
  (.branch (.addrLT (rival R) R.agent) (eligible R) .skip)

def prepareCell (R : Ports) : Block :=
  .straight [.addrStore (recordPtr R) (coordPtr R), .load (R.scalar+1) (gainPtr R),
    .store (recordPtr R) (R.scalar+1), .incr (flagPtr R) (recordPtr R),
    .incr (flagPtr R) (flagPtr R), .const R.scalar 0,
    .load (R.scalar+1) (ownPtr R), .load (R.scalar+2) (rivalPtr R)]

def cell (R : Ports) : Block := .seq (prepareCell R)
  (.seq (selectFlag R) (.op (.store (flagPtr R) R.scalar)))

def entry (R : Ports) : Block := .seq (cell R) (.seq
  (.straight [.incr (ownPtr R) (ownPtr R), .incr (rivalPtr R) (rivalPtr R), .incr (gainPtr R) (gainPtr R)])
  (.forRange (advanceCounter R) R.agents (inc (recordPtr R) 6)))

def row (R : Ports) : Block := .seq
  (.straight [.addrCopy (ownPtr R) R.own, .addrCopy (rivalPtr R) (rivalRow R),
    .addrCopy (recordPtr R) (recordRow R)])
  (.seq (.forRange (good R) R.goods (entry R))
    (.seq (.straight [.addrCopy (rivalRow R) (rivalPtr R), .incr (coordPtr R) (coordPtr R)])
      (inc (recordRow R) 6)))

def fragment (R : Ports) : Fragment := .ofBlock (.seq
  (.straight [.addrCopy (rivalRow R) R.matrix, .addrCopy (recordRow R) R.records,
    .addrCopy (gainPtr R) R.gains, .addrCopy (coordPtr R) R.coordinates])
  (.forRange (rival R) R.agents (row R)))

def recordCell (R : Ports) (m : Mem) (n g j : ℕ) : ℕ := m.index R.records + 6*(g*n+j)

def IndexScratch (R : Ports) (i : ℕ) : Prop := ∃ j ≤ 10, i = R.scratch+2*j
def ScalarScratch (R : Ports) (i : ℕ) : Prop := R.scalar ≤ i ∧ i ≤ R.scalar+2

def Out (R : Ports) (m : Mem) (n e : ℕ) (i : ℕ) : Prop :=
  m.index R.records ≤ i ∧ i < m.index R.records + 6*(n*e)

def IndexOut (R : Ports) (m : Mem) (n e i : ℕ) : Prop :=
  ∃ j < n, ∃ g < e, i = recordCell R m n g j

structure Layout (R : Ports) (m : Mem) (n e : ℕ) : Prop where
  size : m.index R.agents = n ∧ m.index R.goods = e
  readHeaders : ∀ i ∈ [R.agent, R.agents, R.goods, R.own, R.matrix, R.gains, R.coordinates, R.records],
    ¬ IndexScratch R i ∧ ¬ Out R m n e i
  recordIndex : ∀ i, Out R m n e i → ¬ IndexScratch R i
  recordScalar : ∀ i, Out R m n e i → ¬ ScalarScratch R i
  own : ∀ g < e, ¬ ScalarScratch R (m.index R.own+g) ∧ ¬ Out R m n e (m.index R.own+g)
  values : ∀ j < n, ∀ g < e, ¬ ScalarScratch R (m.index R.matrix+j*e+g) ∧
    ¬ Out R m n e (m.index R.matrix+j*e+g)
  costs : ∀ j < n, ∀ g < e, ¬ ScalarScratch R (m.index R.gains+j*e+g) ∧
    ¬ Out R m n e (m.index R.gains+j*e+g)

def count (n e : ℕ) : ℕ := 6+n*(e*(32+9*n)+16)

structure Packet (R : Ports) (m t : Mem) (n e : ℕ) : Prop where
  indexFrame : ∀ i, ¬ IndexScratch R i → ¬ IndexOut R m n e i → t.index i = m.index i
  dataFrame : ∀ i, ¬ ScalarScratch R i → ¬ Out R m n e i → t.data i = m.data i
  records : ∀ j < n, ∀ g < e,
    t.index (recordCell R m n g j) = m.index R.coordinates+j ∧
    t.data (recordCell R m n g j) = m.data (m.index R.gains+j*e+g) ∧
    (0 < t.data (recordCell R m n g j+2) ↔ j ≠ m.index R.agent ∧
      0 < m.data (m.index R.own+g) ∧ 0 < m.data (m.index R.matrix+j*e+g))

instance (R : Ports) : (fragment R).FixedAccess := by
  unfold fragment row entry cell prepareCell selectFlag eligible inc
  infer_instance

private theorem iscratch (R : Ports) (j : ℕ) (h : j ≤ 10) :
    IndexScratch R (R.scratch+2*j) := ⟨j, h, rfl⟩

private theorem put_zero {m : Mem} {a : ℕ} (h : m.data a = 0) : m.putData a 0 = m := by
  cases m
  simp_all [Memory.putData, Function.update_eq_self]

private theorem select_correct (R : Ports) (m : Mem) (P : ℚ → Prop) (hs : m.AllData P)
    (hz : m.data R.scalar = 0) (one : P 1) :
    let flag : ℚ := if m.index (rival R) ≠ m.index R.agent ∧
      0 < m.data (R.scalar+1) ∧ 0 < m.data (R.scalar+2) then 1 else 0
    ∃ k ≤ 8, Block.Eval (Memory.AllData P) (selectFlag R) m k (m.putData R.scalar flag) := by
  have eligible_run :
      let flag : ℚ := if 0 < m.data (R.scalar+1) ∧ 0 < m.data (R.scalar+2) then 1 else 0
      ∃ k ≤ 5, Block.Eval (Memory.AllData P) (eligible R) m k (m.putData R.scalar flag) := by
    unfold eligible
    by_cases hx : 0 < m.data (R.scalar+1)
    · have htest : (Cond.scalarLT R.scalar (R.scalar+1)).test m = true := by simp [Cond.test, hz, hx]
      by_cases hy : 0 < m.data (R.scalar+2)
      · have htest' : (Cond.scalarLT R.scalar (R.scalar+2)).test m = true := by simp [Cond.test, hz, hy]
        have constant : Block.Eval (Memory.AllData P) (.op (.const R.scalar 1)) m 1 (m.putData R.scalar 1) :=
          .op_const m R.scalar 1 hs (hs.putData R.scalar one)
        simp only [hx, hy, and_self, ite_true]
        exact ⟨5, le_rfl, .branchTrue htest (.branchTrue htest' constant)⟩
      · have htest' : (Cond.scalarLT R.scalar (R.scalar+2)).test m = false := by simp [Cond.test, hz, hy]
        simp only [hx, hy, and_false, ite_false, put_zero hz]
        exact ⟨3, by decide, .branchTrue htest (.branchFalse htest' (.skip hs))⟩
    · have htest : (Cond.scalarLT R.scalar (R.scalar+1)).test m = false := by simp [Cond.test, hz, hx]
      simp only [hx, false_and, ite_false, put_zero hz]
      exact ⟨1, by decide, .branchFalse htest (.skip hs)⟩
  obtain ⟨k, hk, eligible_eval⟩ := eligible_run
  unfold selectFlag
  dsimp only
  have same (hne : m.index (rival R) ≠ m.index R.agent) :
      (if m.index (rival R) ≠ m.index R.agent ∧ 0 < m.data (R.scalar+1) ∧ 0 < m.data (R.scalar+2)
       then (1 : ℚ) else 0) =
      (if 0 < m.data (R.scalar+1) ∧ 0 < m.data (R.scalar+2) then 1 else 0) :=
    ite_cond_congr (propext (and_iff_right hne))
  rcases lt_trichotomy (m.index R.agent) (m.index (rival R)) with h | h | h
  · have htest : (Cond.addrLT R.agent (rival R)).test m = true := by simp [Cond.test, h]
    refine ⟨1+k+1, by omega, ?_⟩
    rw [same (ne_of_gt h)]
    exact .branchTrue htest eligible_eval
  · have htest : (Cond.addrLT R.agent (rival R)).test m = false := by simp [Cond.test, h]
    have htest' : (Cond.addrLT (rival R) R.agent).test m = false := by simp [Cond.test, h]
    simp only [h, ne_self_iff_false, false_and, ite_false, put_zero hz]
    exact ⟨2, by decide, .branchFalse htest (.branchFalse htest' (.skip hs))⟩
  · have htest : (Cond.addrLT R.agent (rival R)).test m = false := by simp [Cond.test, h.asymm]
    have htest' : (Cond.addrLT (rival R) R.agent).test m = true := by simp [Cond.test, h]
    refine ⟨1+(1+k+1), by omega, ?_⟩
    rw [same (ne_of_lt h)]
    exact .branchFalse htest (.branchTrue htest' eligible_eval)

private structure CellPost (R : Ports) (m t : Mem) : Prop where
  coord : t.index (m.index (recordPtr R)) = m.index (coordPtr R)
  gain : t.data (m.index (recordPtr R)) = m.data (m.index (gainPtr R))
  flag : 0 < t.data (m.index (recordPtr R)+2) ↔ m.index (rival R) ≠ m.index R.agent ∧
    0 < m.data (m.index (ownPtr R)) ∧ 0 < m.data (m.index (rivalPtr R))
  dataFrame : ∀ i, ¬ScalarScratch R i → i ≠ m.index (recordPtr R) → i ≠ m.index (recordPtr R)+2 →
    t.data i = m.data i
  indexFrame : ∀ i, i ≠ flagPtr R → i ≠ m.index (recordPtr R) → t.index i = m.index i

private theorem cell_run (R : Ports) (m : Mem) (P : ℚ → Prop) (hs : m.AllData P) (zero : P 0)
    (one : P 1) (record : ¬IndexScratch R (m.index (recordPtr R)))
    (scalar : ¬ScalarScratch R (m.index (recordPtr R)))
    (agent : R.agent ≠ flagPtr R ∧ R.agent ≠ m.index (recordPtr R))
    (os : ¬ScalarScratch R (m.index (ownPtr R))) (rs : ¬ScalarScratch R (m.index (rivalPtr R)))
    (ov : m.index (ownPtr R) ≠ m.index (recordPtr R)) (rv : m.index (rivalPtr R) ≠ m.index (recordPtr R)) :
    ∃ t k, k ≤ 17 ∧ Block.Eval (Memory.AllData P) (cell R) m k t ∧ CellPost R m t := by
  let p := m.index (recordPtr R)
  change ¬IndexScratch R p at record
  change R.agent ≠ flagPtr R ∧ R.agent ≠ p at agent
  let a := m.putIndex p (m.index (coordPtr R))
  let b := a.putData (R.scalar+1) (m.data (m.index (gainPtr R)))
  let c := b.putData p (b.data (R.scalar+1))
  let d := c.putIndex (flagPtr R) (p+1)
  let e := d.putIndex (flagPtr R) (p+2)
  let f := e.putData R.scalar 0
  let g := f.putData (R.scalar+1) (m.data (m.index (ownPtr R)))
  let u := g.putData (R.scalar+2) (m.data (m.index (rivalPtr R)))
  have rp : recordPtr R ≠ p := fun h => record (h ▸ iscratch R 4 (by decide))
  have gp : gainPtr R ≠ p := fun h => record (h ▸ iscratch R 2 (by decide))
  have op : ownPtr R ≠ p := fun h => record (h ▸ iscratch R 0 (by decide))
  have vp : rivalPtr R ≠ p := fun h => record (h ▸ iscratch R 1 (by decide))
  have jp : rival R ≠ p := fun h => record (h ▸ iscratch R 7 (by decide))
  have fp : flagPtr R ≠ p := fun h => record (h ▸ iscratch R 10 (by decide))
  have rf : recordPtr R ≠ flagPtr R := by unfold recordPtr flagPtr; omega
  have of_ : ownPtr R ≠ flagPtr R := by unfold ownPtr flagPtr; omega
  have vf : rivalPtr R ≠ flagPtr R := by unfold rivalPtr flagPtr; omega
  have jf : rival R ≠ flagPtr R := by unfold rival flagPtr; omega
  have s0 : p ≠ R.scalar := by intro h; exact scalar (by unfold ScalarScratch; omega)
  have s1 : p ≠ R.scalar+1 := by intro h; exact scalar (by unfold ScalarScratch; omega)
  have s2 : p ≠ R.scalar+2 := by intro h; exact scalar (by unfold ScalarScratch; omega)
  have r1 : m.index (rivalPtr R) ≠ R.scalar+1 := by intro h; exact rs (by unfold ScalarScratch; omega)
  have r0 : m.index (rivalPtr R) ≠ R.scalar := by intro h; exact rs (by unfold ScalarScratch; omega)
  have o0 : m.index (ownPtr R) ≠ R.scalar := by intro h; exact os (by unfold ScalarScratch; omega)
  have o1 : m.index (ownPtr R) ≠ R.scalar+1 := by intro h; exact os (by unfold ScalarScratch; omega)
  have sa : a.AllData P := hs
  have sb : b.AllData P := sa.putData _ (hs _)
  have sc : c.AllData P := sb.putData _ (sb _)
  have sd : d.AllData P := sc
  have se : e.AllData P := sd
  have sf : f.AllData P := se.putData _ zero
  have sg : g.AllData P := sf.putData _ (hs _)
  have su : u.AllData P := sg.putData _ (hs _)
  have runA : Block.Eval (Memory.AllData P) (.op (.addrStore (recordPtr R) (coordPtr R))) m 1 a :=
    .op_addrStore _ _ _ hs sa
  have runB : Block.Eval (Memory.AllData P) (.op (.load (R.scalar+1) (gainPtr R))) a 1 b := by
    have load : a.data (a.index (gainPtr R)) = m.data (m.index (gainPtr R)) := by
      rw [show a.index (gainPtr R) = m.index (gainPtr R) from Memory.putIndex_ne _ gp _]
      rfl
    simpa only [b, load] using Block.Eval.op_load a (R.scalar+1) (gainPtr R) sa (sa.putData _ (sa _))
  have runC : Block.Eval (Memory.AllData P) (.op (.store (recordPtr R) (R.scalar+1))) b 1 c := by
    simpa only [c, show b.index (recordPtr R) = p from Memory.putIndex_ne _ rp _] using
      Block.Eval.op_store b (recordPtr R) (R.scalar+1) sb (sb.putData _ (sb _))
  have rix : c.index (recordPtr R) = p := Memory.putIndex_ne _ rp _
  have runD : Block.Eval (Memory.AllData P) (.op (.incr (flagPtr R) (recordPtr R))) c 1 d := by
    simpa only [d, rix] using Block.Eval.op_incr (safe := Memory.AllData P) c (flagPtr R) (recordPtr R) sc sd
  have runE : Block.Eval (Memory.AllData P) (.op (.incr (flagPtr R) (flagPtr R))) d 1 e := by
    simpa [e, d, Nat.add_assoc] using Block.Eval.op_incr (safe := Memory.AllData P) d (flagPtr R) (flagPtr R) sd se
  have runF : Block.Eval (Memory.AllData P) (.op (.const R.scalar 0)) e 1 f := .op_const _ _ _ se sf
  have own : f.data (f.index (ownPtr R)) = m.data (m.index (ownPtr R)) := by
    simp [f, e, d, c, b, a, of_, op, o0, o1, ov, show m.index (ownPtr R) ≠ p from ov, Memory.putData, Memory.putIndex, Function.update_of_ne]
  have runG : Block.Eval (Memory.AllData P) (.op (.load (R.scalar+1) (ownPtr R))) f 1 g := by
    simpa only [g, own] using Block.Eval.op_load f (R.scalar+1) (ownPtr R) sf (sf.putData _ (sf _))
  have riv : g.data (g.index (rivalPtr R)) = m.data (m.index (rivalPtr R)) := by
    simp [g, f, e, d, c, b, a, vf, vp, r1, r0, rv, show m.index (rivalPtr R) ≠ p from rv, Memory.putData, Memory.putIndex, Function.update_of_ne]
  have runU : Block.Eval (Memory.AllData P) (.op (.load (R.scalar+2) (rivalPtr R))) g 1 u := by
    simpa only [u, riv] using Block.Eval.op_load g (R.scalar+2) (rivalPtr R) sg (sg.putData _ (sg _))
  have state : u.data R.scalar = 0 := by simp [u, g, f, Memory.putData_ne _ (show R.scalar ≠ R.scalar+1 by omega),
    Memory.putData_ne _ (show R.scalar ≠ R.scalar+2 by omega)]
  obtain ⟨k, hk, sel⟩ := select_correct R u P su state one
  let q : ℚ := if u.index (rival R) ≠ u.index R.agent ∧ 0 < u.data (R.scalar+1) ∧ 0 < u.data (R.scalar+2)
    then 1 else 0
  let v := u.putData R.scalar q
  let t := v.putData (p+2) q
  have value : v.data R.scalar = q := Memory.putData_same _ _ _
  have flagAddress : v.index (flagPtr R) = p+2 := by simp [v, u, g, f, e]
  have endRun : Block.Eval (Memory.AllData P) (.op (.store (flagPtr R) R.scalar)) v 1 t := by
    have ss : v.AllData P := sel.safe_end
    simpa only [flagAddress, value, t] using Block.Eval.op_store v (flagPtr R) R.scalar ss (ss.putData _ (ss _))
  have prepared : Block.Eval (Memory.AllData P) (prepareCell R) m 8 u :=
    runA.seq (runB.seq (runC.seq (runD.seq (runE.seq (runF.seq (runG.seq (runU.seq (.skip su))))))))
  have payload : p ≠ p+2 := by omega
  refine ⟨t, 8+(k+1), by omega, prepared.seq (sel.seq endRun), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change t.index p = _
    simp [t, v, u, g, f, e, d, c, b, a, fp.symm]
  · change t.data p = _
    simp [t, v, u, g, f, e, d, c, b, a, payload, s0, s1, s2]
  · have eq1 : u.data (R.scalar+1) = m.data (m.index (ownPtr R)) := by
      simp [u, g, Memory.putData_ne _ (show R.scalar+1 ≠ R.scalar+2 by omega)]
    have eq2 : u.data (R.scalar+2) = m.data (m.index (rivalPtr R)) := by simp [u]
    have eq3 : u.index (rival R) = m.index (rival R) := by simp [u, g, f, e, d, c, b, a, jf, jp]
    have eq4 : u.index R.agent = m.index R.agent := by simp [u, g, f, e, d, c, b, a, agent.1, agent.2]
    change 0 < t.data (p+2) ↔ _
    simp only [t, Memory.putData_same, q, eq1, eq2, eq3, eq4]
    split <;> simp_all
  · intro i hi hp hq
    have h0 : i ≠ R.scalar := by intro h; exact hi (by unfold ScalarScratch; omega)
    have h1 : i ≠ R.scalar+1 := by intro h; exact hi (by unfold ScalarScratch; omega)
    have h2 : i ≠ R.scalar+2 := by intro h; exact hi (by unfold ScalarScratch; omega)
    simp [t, v, u, g, f, e, d, c, b, a, show i ≠ p from hp, show i ≠ p+2 from hq, h0, h1, h2]
  · intro i hi hj
    simp [t, v, u, g, f, e, d, c, b, a, hi, show i ≠ p from hj]

private theorem inc_eval (P : ℚ → Prop) (p n : ℕ) (m : Mem) (hs : m.AllData P) :
    Block.Eval (Memory.AllData P) (inc p n) m n (m.putIndex p (m.index p+n)) := by
  induction n generalizing m with
  | zero => simpa [inc, Block.straight, Memory.putIndex] using Block.Eval.skip hs
  | succ n ih =>
    let u := m.putIndex p (m.index p+1)
    have step := Block.Eval.op_incr m p p hs (show u.AllData P from hs)
    simpa [inc, List.replicate_succ, Block.straight, u, Memory.putIndex,
      Function.update_idem, Nat.add_assoc, Nat.add_comm 1 n, Nat.one_add] using step.seq (ih u hs)

private theorem stride_eval (P : ℚ → Prop) (p idx size n : ℕ) (m : Mem) (hs : m.AllData P)
    (hp : p ≠ idx) (hr : p ≠ size) (hi : idx ≠ size) (hn : m.index size = n) :
    ∃ t, Block.Eval (Memory.AllData P) (.forRange idx size (inc p 6)) m (9*n+2) t ∧
      t.data = m.data ∧ t.index p = m.index p+6*n ∧
      (∀ i, i ≠ p → i ≠ idx → t.index i = m.index i) := by
  let Inv (j : ℕ) (t : Mem) := t.data = m.data ∧ t.index idx = j ∧
    t.index p = m.index p+6*j ∧ ∀ i, i ≠ p → i ≠ idx → t.index i = m.index i
  have start : Inv 0 (m.putIndex idx 0) := by
    refine ⟨rfl, by simp, by simp [hp], ?_⟩
    exact fun i _ h => Memory.putIndex_ne _ h _
  obtain ⟨t, exec, hd, _, advanced, frame⟩ := Block.Eval.forRange_invariant_exact
    (body := inc p 6) idx size n 6 Inv m hs start
    (fun _ t h => ⟨fun i => h.1 ▸ hs i, h.2.1, (h.2.2.2 _ hr.symm hi.symm).trans hn⟩) (by
      intro j _ t h
      let u := t.putIndex p (t.index p+6)
      have run := inc_eval P p 6 t (show t.AllData P from fun i => h.1 ▸ hs i)
      refine ⟨u, run, h.1, ?_, ?_, ?_⟩
      · simp [u, hp.symm, h.2.1]
      · simp [u, hp, h.2.2.1, Nat.mul_succ, Nat.add_assoc]
      · intro i h₁ h₂
        simp only [u, Memory.putIndex_ne _ h₂, Memory.putIndex_ne _ h₁, h.2.2.2 i h₁ h₂])
  exact ⟨t, by simpa [Nat.mul_comm] using exec, hd, advanced, frame⟩

private theorem outCell (R : Ports) (m : Mem) {n e j g : ℕ} (hj : j < n) (hg : g < e) :
    Out R m n e (recordCell R m n g j) ∧ Out R m n e (recordCell R m n g j+2) := by
  have h := flatten_lt hg hj
  unfold Out recordCell
  have hb : g*n+j < n*e := by simpa [Nat.mul_comm] using h
  omega

theorem indexOut_out {R : Ports} {m : Mem} {n e i : ℕ} (h : IndexOut R m n e i) :
    Out R m n e i := by
  obtain ⟨j, hj, g, hg, rfl⟩ := h
  exact (outCell R m hj hg).1

private def slot (R : Ports) (m t : Mem) (n e j g : ℕ) : Prop :=
  t.index (recordCell R m n g j) = m.index R.coordinates+j ∧
  t.data (recordCell R m n g j) = m.data (m.index R.gains+j*e+g) ∧
  (0 < t.data (recordCell R m n g j+2) ↔ j ≠ m.index R.agent ∧
    0 < m.data (m.index R.own+g) ∧ 0 < m.data (m.index R.matrix+j*e+g))

private structure Written (R : Ports) (m t : Mem) (n e j g : ℕ) : Prop where
  indexFrame : ∀ i, ¬IndexScratch R i → ¬IndexOut R m n e i → t.index i = m.index i
  dataFrame : ∀ i, ¬ScalarScratch R i → ¬Out R m n e i → t.data i = m.data i
  cells : ∀ a < n, ∀ b < e, a < j ∨ a = j ∧ b < g → slot R m t n e a b

private theorem Written.header {R : Ports} {m t : Mem} {n e j g i : ℕ}
    (h : Written R m t n e j g) (layout : Layout R m n e)
    (hi : i ∈ [R.agent, R.agents, R.goods, R.own, R.matrix, R.gains, R.coordinates, R.records]) :
    t.index i = m.index i :=
  h.indexFrame _ (layout.readHeaders i hi).1 (fun h => (layout.readHeaders i hi).2 (indexOut_out h))

private theorem distinct_record (R : Ports) (m : Mem) {n j j' g g' : ℕ}
    (hj : j < n) (hj' : j' < n) (different : j' ≠ j ∨ g' ≠ g) :
    recordCell R m n g' j' ≠ recordCell R m n g j ∧
    recordCell R m n g' j' ≠ recordCell R m n g j+2 ∧
    recordCell R m n g' j'+2 ≠ recordCell R m n g j ∧
    recordCell R m n g' j'+2 ≠ recordCell R m n g j+2 := by
  have off : g'*n+j' ≠ g*n+j := by
    intro eq
    have e := flatten_eq hj' hj eq
    exact different.elim (fun h => h e.2) (fun h => h e.1)
  unfold recordCell
  omega

private structure AtEntry (R : Ports) (m t : Mem) (n e j g : ℕ) (P : ℚ → Prop) : Prop where
  safe : t.AllData P
  written : Written R m t n e j g
  rival : t.index (rival R) = j
  good : t.index (good R) = g
  own : t.index (ownPtr R) = m.index R.own+g
  theirs : t.index (rivalPtr R) = m.index R.matrix+j*e+g
  gain : t.index (gainPtr R) = m.index R.gains+j*e+g
  coordinate : t.index (coordPtr R) = m.index R.coordinates+j
  record : t.index (recordPtr R) = recordCell R m n g j

private theorem write_cell (R : Ports) (m t : Mem) (n e j g : ℕ) (P : ℚ → Prop)
    (layout : Layout R m n e) (h : AtEntry R m t n e j g P)
    (hj : j < n) (hg : g < e) (zero : P 0) (one : P 1) :
    ∃ u k, k ≤ 17 ∧ Block.Eval (Memory.AllData P) (cell R) t k u ∧
      Written R m u n e j (g+1) ∧
      (∀ i, i ≠ flagPtr R → ¬Out R m n e i → u.index i = t.index i) ∧
      (∀ i, IndexScratch R i → i ≠ flagPtr R → u.index i = t.index i) := by
  obtain ⟨out, out2⟩ := outCell R m hj hg
  have recIndex : ¬ IndexScratch R (t.index (recordPtr R)) := by rw [h.record]; exact layout.recordIndex _ out
  have recS : ¬ ScalarScratch R (t.index (recordPtr R)) := by rw [h.record]; exact layout.recordScalar _ out
  have readOwn := layout.own g hg
  have readRival := layout.values j hj g hg
  have readGain := layout.costs j hj g hg
  have ownS : ¬ ScalarScratch R (t.index (ownPtr R)) := by rw [h.own]; exact readOwn.1
  have rivalS : ¬ ScalarScratch R (t.index (rivalPtr R)) := by rw [h.theirs]; exact readRival.1
  have ownF : t.index (ownPtr R) ≠ t.index (recordPtr R) := by
    rw [h.own,h.record]
    exact fun q => readOwn.2 (q.symm ▸ out)
  have rivalF : t.index (rivalPtr R) ≠ t.index (recordPtr R) := by
    rw [h.theirs,h.record]
    exact fun q => readRival.2 (q.symm ▸ out)
  have agent := layout.readHeaders R.agent (by simp)
  have agentF : R.agent ≠ flagPtr R ∧ R.agent ≠ t.index (recordPtr R) :=
    ⟨fun q => agent.1 (q.symm ▸ iscratch R 10 (by decide)), fun q => agent.2 ((q.trans h.record).symm ▸ out)⟩
  obtain ⟨u, k, time, exec, post⟩ := cell_run R t P h.safe zero one recIndex recS agentF ownS rivalS ownF rivalF
  have eqAgent := h.written.header layout (i := R.agent) (by simp)
  have gain : t.data (t.index (gainPtr R)) = m.data (m.index R.gains+j*e+g) := by
    rw [h.gain]; exact h.written.dataFrame _ readGain.1 readGain.2
  have leftValue : t.data (t.index (ownPtr R)) = m.data (m.index R.own+g) := by
    rw [h.own]; exact h.written.dataFrame _ readOwn.1 readOwn.2
  have rightValue : t.data (t.index (rivalPtr R)) = m.data (m.index R.matrix+j*e+g) := by
    rw [h.theirs]; exact h.written.dataFrame _ readRival.1 readRival.2
  have installed : slot R m u n e j g := by
    refine ⟨by simpa only [h.record,h.coordinate] using post.coord,
      by simpa only [h.record,gain] using post.gain, ?_⟩
    simpa only [h.record,h.rival,eqAgent,leftValue,rightValue] using post.flag
  have index (i : ℕ) (hi : i ≠ flagPtr R) (fo : ¬Out R m n e i) : u.index i = t.index i :=
    post.indexFrame i hi (fun q => fo ((q.trans h.record).symm ▸ out))
  refine ⟨u, k, time, exec, ⟨?_, ?_, ?_⟩, index, ?_⟩
  · intro i hs ho
    have hi : i ≠ flagPtr R := fun q => hs (q.symm ▸ iscratch R 10 (by decide))
    exact (post.indexFrame i hi (fun q => ho ⟨j,hj,g,hg,q.trans h.record⟩)).trans
      (h.written.indexFrame _ hs ho)
  · intro i hs ho
    exact (post.dataFrame i hs (fun q => ho ((q.trans h.record).symm ▸ out))
      (fun q => ho ((by rwa [q, h.record] : Out R m n e i)))).trans (h.written.dataFrame _ hs ho)
  · intro a ha b hb entering
    by_cases ee : a=j ∧ b=g
    · rcases ee with ⟨rfl,rfl⟩
      exact installed
    have other : a ≠ j ∨ b ≠ g := by tauto
    have prior : a < j ∨ a = j ∧ b < g := by
      rcases entering with hlt | ⟨rfl,hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨rfl, by omega⟩
    have hs := h.written.cells a ha b hb prior
    obtain ⟨c₀,c₁,c₂,c₃⟩ := distinct_record R m hj ha other
    obtain ⟨o₀,o₁⟩ := outCell R m ha hb
    have idx := post.indexFrame (recordCell R m n b a)
      (fun q => layout.recordIndex _ o₀ (q.symm ▸ iscratch R 10 (by decide))) (h.record.symm ▸ c₀)
    have dat := post.dataFrame (recordCell R m n b a) (layout.recordScalar _ o₀)
      (h.record.symm ▸ c₀) (h.record.symm ▸ c₁)
    have flg := post.dataFrame (recordCell R m n b a+2) (layout.recordScalar _ o₁)
      (h.record.symm ▸ c₂) (h.record.symm ▸ c₃)
    simpa only [slot,idx,dat,flg] using hs
  · intro i hi free
    exact post.indexFrame i free (fun q => recIndex (q ▸ hi))

private theorem Written.keep {R : Ports} {m t u : Mem} {n e j g : ℕ}
    (h : Written R m t n e j g) (layout : Layout R m n e) (data : u.data = t.data)
    (index : ∀ i, ¬IndexScratch R i → u.index i = t.index i) : Written R m u n e j g := by
  refine ⟨fun i hs ho => (index i hs).trans (h.indexFrame i hs ho),
    fun i hs ho => (congrFun data i).trans (h.dataFrame i hs ho), ?_⟩
  intro a ha b hb prior
  have written := h.cells a ha b hb prior
  have keep := index _ (layout.recordIndex _ (outCell R m ha hb).1)
  simpa only [slot, keep, data] using written

local macro "slots" : tactic =>
  `(tactic| (simp only [ownPtr, rivalPtr, gainPtr, coordPtr, recordPtr, rival, good, advanceCounter, flagPtr,
    rivalRow, recordRow] at *; omega))

private theorem entry_run (R : Ports) (m t : Mem) (n e j g : ℕ) (P : ℚ → Prop)
    (layout : Layout R m n e) (h : AtEntry R m t n e j g P) (hj : j < n) (hg : g < e)
    (zero : P 0) (one : P 1) :
    ∃ u k, k ≤ 22+9*n ∧ Block.Eval (Memory.AllData P) (entry R) t k u ∧
      AtEntry R m (u.putIndex (good R) (u.index (good R)+1)) n e j (g+1) P ∧
      u.index (rivalRow R)=t.index (rivalRow R) ∧ u.index (recordRow R)=t.index (recordRow R) := by
  obtain ⟨s, k, time, exec, wrote, _, ix⟩ := write_cell R m t n e j g P layout h hj hg zero one
  let ops : List Boot.AddressOp := [.incr (ownPtr R) (ownPtr R), .incr (rivalPtr R) (rivalPtr R),
    .incr (gainPtr R) (gainPtr R)]
  let q := Boot.applyOps ops s
  have bump := Boot.ops_spec P ops s exec.safe_end
  have d : q.data = s.data := Boot.ops_data _ _
  have other (i : ℕ) (i₁ : i ≠ ownPtr R) (i₂ : i ≠ rivalPtr R) (i₃ : i ≠ gainPtr R) : q.index i = s.index i := by
    simp [q, ops, Boot.applyOps, Boot.AddressOp.apply, i₁, i₂, i₃]
  have qo : q.index (ownPtr R) = m.index R.own+g+1 := by
    simp [q, ops, Boot.applyOps, Boot.AddressOp.apply, show ownPtr R ≠ rivalPtr R by slots,
      show ownPtr R ≠ gainPtr R by slots, ix (ownPtr R) (iscratch R 0 (by decide)) (by slots), h.own]
  have qr : q.index (rivalPtr R) = m.index R.matrix+j*e+g+1 := by
    simp [q, ops, Boot.applyOps, Boot.AddressOp.apply, show rivalPtr R ≠ ownPtr R by slots,
      show rivalPtr R ≠ gainPtr R by slots, ix (rivalPtr R) (iscratch R 1 (by decide)) (by slots), h.theirs]
  have qg : q.index (gainPtr R) = m.index R.gains+j*e+g+1 := by
    simp [q, ops, Boot.applyOps, Boot.AddressOp.apply, show gainPtr R ≠ ownPtr R by slots,
      show gainPtr R ≠ rivalPtr R by slots, ix (gainPtr R) (iscratch R 2 (by decide)) (by slots), h.gain]
  have all (i : ℕ) (hi : ¬IndexScratch R i) : q.index i = s.index i :=
    other i (fun h => hi (h.symm ▸ iscratch R 0 (by decide)))
      (fun h => hi (h.symm ▸ iscratch R 1 (by decide))) (fun h => hi (h.symm ▸ iscratch R 2 (by decide)))
  have wr := wrote.keep layout d all
  have term := layout.readHeaders R.agents (by simp)
  obtain ⟨u, stride, ud, advance, uf⟩ := stride_eval P (recordPtr R) (advanceCounter R) R.agents n q bump.safe_end
    (by slots) (fun h => term.1 (h ▸ iscratch R 4 (by decide))) (fun h => term.1 (h ▸ iscratch R 9 (by decide)))
    ((wr.header layout (by simp)).trans layout.size.1)
  have wr' := wr.keep layout ud (fun i hi => uf i (fun h => hi (h.symm ▸ iscratch R 4 (by decide)))
    (fun h => hi (h.symm ▸ iscratch R 9 (by decide))))
  have free (i : ℕ) (hs : IndexScratch R i) (h₀ : i ≠ flagPtr R) (h₁ : i ≠ advanceCounter R)
      (h₂ : i ≠ recordPtr R) (h₃ : i ≠ ownPtr R) (h₄ : i ≠ rivalPtr R) (h₅ : i ≠ gainPtr R) :
      u.index i = t.index i :=
    (uf i h₂ h₁).trans ((other i h₃ h₄ h₅).trans (ix i hs h₀))
  have ug := free (good R) (iscratch R 8 (by decide)) (by slots) (by slots) (by slots)
    (by slots) (by slots) (by slots)
  let next := u.putIndex (good R) (u.index (good R)+1)
  have keep (i : ℕ) (hi : ¬IndexScratch R i) : next.index i = u.index i :=
    Memory.putIndex_ne _ (show i ≠ good R from fun h => hi (h.symm ▸ iscratch R 8 (by decide))) _
  have pnext := wr'.keep (u := next) layout rfl keep
  refine ⟨u, k+(3+(9*n+2)), by omega, exec.seq (bump.seq stride),
    ⟨stride.safe_end, pnext, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (Memory.putIndex_ne _ (by slots : rival R ≠ good R) _).trans
      ((free _ (iscratch R 7 (by decide)) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots)).trans h.rival)
  · simp [next, ug, h.good]
  · simp [next, Memory.putIndex_ne _ (by slots : ownPtr R ≠ good R),
      uf _ (by slots : ownPtr R ≠ recordPtr R) (by slots : ownPtr R ≠ advanceCounter R), qo, Nat.add_assoc]
  · simp [next, Memory.putIndex_ne _ (by slots : rivalPtr R ≠ good R),
      uf _ (by slots : rivalPtr R ≠ recordPtr R) (by slots : rivalPtr R ≠ advanceCounter R), qr, Nat.add_assoc]
  · simp [next, Memory.putIndex_ne _ (by slots : gainPtr R ≠ good R),
      uf _ (by slots : gainPtr R ≠ recordPtr R) (by slots : gainPtr R ≠ advanceCounter R), qg, Nat.add_assoc]
  · exact (Memory.putIndex_ne _ (by slots : coordPtr R ≠ good R) _).trans
      ((free _ (iscratch R 3 (by decide)) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots)).trans h.coordinate)
  · rw [Memory.putIndex_ne _ (by slots : recordPtr R ≠ good R), advance,
      other _ (by slots) (by slots) (by slots), ix (recordPtr R) (iscratch R 4 (by decide)) (by slots), h.record]
    simp only [recordCell, Nat.succ_mul, Nat.add_mul]
    omega
  · exact free _ (iscratch R 5 (by decide)) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots)
  · exact free _ (iscratch R 6 (by decide)) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots)

private theorem Written.setIndex {R : Ports} {m t : Mem} {n e j g p a : ℕ}
    (h : Written R m t n e j g) (layout : Layout R m n e) (hp : IndexScratch R p) :
    Written R m (t.putIndex p a) n e j g :=
  h.keep (u := t.putIndex p a) layout rfl
    (fun i hi => Memory.putIndex_ne _ (show i ≠ p from fun q => hi (q.symm ▸ hp)) _)

private structure AtRow (R : Ports) (m t : Mem) (n e j : ℕ) (P : ℚ → Prop) : Prop where
  safe : t.AllData P
  written : Written R m t n e j 0
  rival : t.index (rival R) = j
  values : t.index (rivalRow R) = m.index R.matrix+j*e
  record : t.index (recordRow R) = m.index R.records+6*j
  gain : t.index (gainPtr R) = m.index R.gains+j*e
  coordinate : t.index (coordPtr R) = m.index R.coordinates+j

private theorem row_run (R : Ports) (m t : Mem) (n e j : ℕ) (P : ℚ → Prop)
    (layout : Layout R m n e) (h : AtRow R m t n e j P) (hj : j < n)
    (zero : P 0) (one : P 1) :
    ∃ u k, k ≤ 13+e*(25+9*n) ∧ Block.Eval (Memory.AllData P) (row R) t k u ∧
      AtRow R m (u.putIndex (rival R) (u.index (rival R)+1)) n e (j+1) P := by
  have ownBase := h.written.header layout (i := R.own) (by simp)
  let ops : List Boot.AddressOp := [.copy (ownPtr R) R.own, .copy (rivalPtr R) (rivalRow R),
    .copy (recordPtr R) (recordRow R)]
  let a := Boot.applyOps ops t
  have setup := Boot.ops_spec P ops t h.safe
  have ix (p : ℕ) (p₀ : p ≠ ownPtr R) (p₁ : p ≠ rivalPtr R) (p₂ : p ≠ recordPtr R) :
      a.index p = t.index p := by
    simp [a, ops, Boot.applyOps, Boot.AddressOp.apply, p₀, p₁, p₂]
  have w := h.written.keep layout (Boot.ops_data _ _) (fun p ph =>
    ix p (fun q => ph (q.symm ▸ iscratch R 0 (by decide)))
      (fun q => ph (q.symm ▸ iscratch R 1 (by decide))) (fun q => ph (q.symm ▸ iscratch R 4 (by decide))))
  let Inv (g : ℕ) (s : Mem) := AtEntry R m s n e j g P ∧
    s.index (rivalRow R) = m.index R.matrix+j*e ∧ s.index (recordRow R) = m.index R.records+6*j
  have start : Inv 0 (a.putIndex (good R) 0) := by
    have set (p : ℕ) (hp : p ≠ good R) :
        (a.putIndex (good R) 0).index p = a.index p := Memory.putIndex_ne _ hp _
    refine ⟨⟨setup.safe_end, w.setIndex layout (iscratch R 8 (by decide)), ?_, by simp,
      ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [set _ (by slots), ix _ (by slots) (by slots) (by slots), h.rival]
    · rw [set _ (by slots : ownPtr R ≠ good R)]
      simp [a, ops, Boot.applyOps, Boot.AddressOp.apply,
        show ownPtr R ≠ recordPtr R by slots, show ownPtr R ≠ rivalPtr R by slots, ownBase]
    · rw [set _ (by slots : rivalPtr R ≠ good R)]
      simp [a, ops, Boot.applyOps, Boot.AddressOp.apply,
        show rivalPtr R ≠ recordPtr R by slots, show rivalRow R ≠ ownPtr R by slots, h.values]
    · rw [set _ (by slots), ix _ (by slots) (by slots) (by slots), h.gain, Nat.add_zero]
    · rw [set _ (by slots), ix _ (by slots) (by slots) (by slots), h.coordinate]
    · rw [set _ (by slots : recordPtr R ≠ good R)]
      simp [a, ops, Boot.applyOps, Boot.AddressOp.apply,
        show recordRow R ≠ ownPtr R by slots, show recordRow R ≠ rivalPtr R by slots, h.record, recordCell]
    · rw [set _ (by slots), ix _ (by slots) (by slots) (by slots), h.values]
    · rw [set _ (by slots), ix _ (by slots) (by slots) (by slots), h.record]
  obtain ⟨b, c, cost, loop, final, _, endRecord⟩ := Block.Eval.forRange_invariant
    (body := entry R) (good R) R.goods e (22+9*n) Inv a setup.safe_end start
    (fun g s hs => ⟨hs.1.safe, hs.1.good,
      (hs.1.written.header layout (i := R.goods) (by simp)).trans layout.size.2⟩)
    (by intro g hg s hs
        obtain ⟨u, k, hk, exec, next, xr, yr⟩ := entry_run R m s n e j g P layout hs.1 hj hg zero one
        refine ⟨u,k,hk,exec,next,?_,?_⟩
        · rw [Memory.putIndex_ne _ (by slots : rivalRow R ≠ good R), xr, hs.2.1]
        · rw [Memory.putIndex_ne _ (by slots : recordRow R ≠ good R), yr, hs.2.2])
  let advance : List Boot.AddressOp := [.copy (rivalRow R) (rivalPtr R), .incr (coordPtr R) (coordPtr R)]
  let v := Boot.applyOps advance b
  let u := v.putIndex (recordRow R) (v.index (recordRow R)+6)
  let next := u.putIndex (rival R) (u.index (rival R)+1)
  have advance_run := Boot.ops_spec P advance b final.safe
  have update_run := inc_eval P (recordRow R) 6 v advance_run.safe_end
  have changeIx (p : ℕ) (p₀ : p ≠ rivalRow R) (p₁ : p ≠ coordPtr R) : v.index p = b.index p := by
    simp [v, advance, Boot.applyOps, Boot.AddressOp.apply, p₀, p₁]
  have clean := final.written.keep layout (Boot.ops_data _ _) (fun p ph =>
    changeIx p (fun h => ph (h.symm ▸ iscratch R 5 (by decide)))
      (fun h => ph (h.symm ▸ iscratch R 3 (by decide))))
  have after : Written R m next n e j e :=
    (clean.setIndex (a := v.index (recordRow R)+6) layout (iscratch R 6 (by decide))).setIndex
      (a := u.index (rival R)+1) layout (iscratch R 7 (by decide))
  have shift : Written R m next n e (j+1) 0 := by
    refine ⟨after.indexFrame, after.dataFrame, ?_⟩
    intro p hp g hg prior
    exact after.cells p hp g hg (by omega)
  have unchanged (p : ℕ) (p₀ : p ≠ rival R) (p₁ : p ≠ recordRow R) :
      next.index p = v.index p := by simp [next, u, p₀, p₁]
  have costBound : c ≤ e*(25+9*n)+2 := by
    simpa only [show 22+9*n+3 = 25+9*n by omega] using cost
  refine ⟨u,3+(c+(2+6)),by omega,setup.seq (loop.seq (advance_run.seq update_run)),
    ⟨update_run.safe_end, shift, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change next.index (rival R) = _
    simp [next, u, show rival R ≠ recordRow R by slots, changeIx _ (by slots : rival R ≠ rivalRow R)
      (by slots : rival R ≠ coordPtr R), final.rival]
  · change next.index (rivalRow R) = _
    simp [unchanged _ (by slots : rivalRow R ≠ rival R) (by slots : rivalRow R ≠ recordRow R),
      v, advance, Boot.applyOps, Boot.AddressOp.apply, show rivalRow R ≠ coordPtr R by slots,
      final.theirs, Nat.succ_mul, Nat.add_assoc]
  · change next.index (recordRow R) = _
    simp [next, u, show recordRow R ≠ rival R by slots, changeIx _ (by slots : recordRow R ≠ rivalRow R)
      (by slots : recordRow R ≠ coordPtr R), endRecord, Nat.mul_succ, Nat.add_assoc]
  · change next.index (gainPtr R) = _
    rw [unchanged _ (by slots) (by slots), changeIx _ (by slots) (by slots), final.gain, Nat.succ_mul, Nat.add_assoc]
  · change next.index (coordPtr R) = _
    simp [unchanged _ (by slots : coordPtr R ≠ rival R) (by slots : coordPtr R ≠ recordRow R),
      v, advance, Boot.applyOps, Boot.AddressOp.apply, show coordPtr R ≠ rivalRow R by slots, final.coordinate,
      Nat.add_assoc]

theorem run (R : Ports) (m : Mem) (n e : ℕ) (P : ℚ → Prop) (layout : Layout R m n e)
    (safe : m.AllData P) (zero : P 0) (one : P 1) :
    ∃ t, (fragment R).Run P m (count n e) t ∧ Packet R m t n e := by
  let ops : List Boot.AddressOp := [.copy (rivalRow R) R.matrix, .copy (recordRow R) R.records,
    .copy (gainPtr R) R.gains, .copy (coordPtr R) R.coordinates]
  let a := Boot.applyOps ops m
  let b := a.putIndex (rival R) 0
  have setup := Boot.ops_spec P ops m safe
  have dc : b.data = m.data := Boot.ops_data ops m
  have dw (i : ℕ) (h₀ : i ≠ rivalRow R) (h₁ : i ≠ recordRow R) (h₂ : i ≠ gainPtr R)
      (h₃ : i ≠ coordPtr R) (h₄ : i ≠ rival R) : b.index i = m.index i := by
    simp [b, a, ops, Boot.applyOps, Boot.AddressOp.apply, h₀, h₁, h₂, h₃, h₄]
  have written : Written R m b n e 0 0 := by
    refine ⟨?_, fun i _ _ => congrFun dc i, ?_⟩
    · intro i hi _
      exact dw i (fun q => hi (q.symm ▸ iscratch R 5 (by decide)))
        (fun q => hi (q.symm ▸ iscratch R 6 (by decide))) (fun q => hi (q.symm ▸ iscratch R 2 (by decide)))
        (fun q => hi (q.symm ▸ iscratch R 3 (by decide))) (fun q => hi (q.symm ▸ iscratch R 7 (by decide)))
    · intro j _ g _ h
      omega
  have keep (i : ℕ) (hi : i ∈ [R.agent, R.agents, R.goods, R.own, R.matrix, R.gains, R.coordinates, R.records])
      (p : ℕ) (hp : IndexScratch R p) : i ≠ p :=
    fun q => (layout.readHeaders i hi).1 (q.symm ▸ hp)
  have start : AtRow R m b n e 0 P := by
    refine ⟨setup.safe_end,written, by simp [b], ?_, ?_, ?_, ?_⟩
    · simp [b, a, ops, Boot.applyOps, Boot.AddressOp.apply, show rivalRow R ≠ rival R by slots,
        show rivalRow R ≠ recordRow R by slots, show rivalRow R ≠ gainPtr R by slots,
        show rivalRow R ≠ coordPtr R by slots]
    · simp [b, a, ops, Boot.applyOps, Boot.AddressOp.apply, show recordRow R ≠ rival R by slots,
        show recordRow R ≠ gainPtr R by slots, show recordRow R ≠ coordPtr R by slots,
        keep R.records (by simp) (rivalRow R) (iscratch R 5 (by decide))]
    · simp [b, a, ops, Boot.applyOps, Boot.AddressOp.apply, show gainPtr R ≠ rival R by slots,
        show gainPtr R ≠ coordPtr R by slots, keep R.gains (by simp) (rivalRow R) (iscratch R 5 (by decide)),
        keep R.gains (by simp) (recordRow R) (iscratch R 6 (by decide))]
    · simp [b, a, ops, Boot.applyOps, Boot.AddressOp.apply, show coordPtr R ≠ rival R by slots,
        keep R.coordinates (by simp) (rivalRow R) (iscratch R 5 (by decide)),
        keep R.coordinates (by simp) (recordRow R) (iscratch R 6 (by decide)), keep R.coordinates (by simp) (gainPtr R) (iscratch R 2 (by decide))]
  obtain ⟨t, k, bound, execute, out⟩ := Block.Eval.forRange_invariant
    (body := row R) (rival R) R.agents n (13+e*(25+9*n)) (fun j t => AtRow R m t n e j P)
    a setup.safe_end start (fun j t h => ⟨h.safe,h.rival,
      (h.written.header layout (i := R.agents) (by simp)).trans layout.size.1⟩)
    (fun j hj t h => row_run R m t n e j P layout h hj zero one)
  refine ⟨t, (Fragment.Run.ofBlock (setup.seq execute)).mono ?_, out.written.indexFrame,
    out.written.dataFrame, fun j hj g hg => out.written.cells j hj g hg (Or.inl hj)⟩
  unfold count
  have mul : n*(13+e*(25+9*n)+3) ≤ n*(e*(32+9*n)+16) := by
    apply Nat.mul_le_mul_left
    have h : e*(25+9*n) ≤ e*(32+9*n) := Nat.mul_le_mul_left _ (by omega)
    omega
  change 4+k ≤ _
  omega

end EF1FPO.RivalRecords
