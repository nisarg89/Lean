import EF1FPO.StronglyPolynomial.RivalRecords
import EF1FPO.StronglyPolynomial.GridRowsRAM

/-! Transfer uniform records to the existing strict and grid row semantics.
Reuse the existing semantic packets and Mathlib's finite supremum. -/
set_option autoImplicit false
namespace EF1FPO.RivalReadout

open OAI.Optimization.LinearProgramming RAM
open RivalRecords
open V5RivalLevelsRAM (Key Mem)

structure Input (I : Instance) (R : Ports) (m t : Mem) (i : I.Agent)
    (c : I.Agent → I.Good → ℚ) (x : I.Agent → ℚ) : Prop where
  recordBase : t.index 60 = m.index R.records
  agent : m.index R.agent = i.val
  own : ∀ g : I.Good, m.data (m.index R.own+g.val) = I.v i g
  matrix : ∀ (j : I.Agent) (g : I.Good), m.data (m.index R.matrix+j.val*I.m+g.val) = I.v j g
  gains : ∀ (j : I.Agent) (g : I.Good), m.data (m.index R.gains+j.val*I.m+g.val) = c j g
  point : ∀ j : I.Agent, t.data (m.index R.coordinates+j.val) = x j

theorem recordFields (I : Instance) (R : Ports) (m t : Mem) (i : I.Agent)
    (c : I.Agent → I.Good → ℚ) (x : I.Agent → ℚ)
    (packet : ∀ j < I.n, ∀ g < I.m,
      t.index (recordCell R m I.n g j) = m.index R.coordinates+j ∧
      t.data (recordCell R m I.n g j) = m.data (m.index R.gains+j*I.m+g) ∧
      (0 < t.data (recordCell R m I.n g j+2) ↔ j ≠ m.index R.agent ∧
        0 < m.data (m.index R.own+g) ∧ 0 < m.data (m.index R.matrix+j*I.m+g)))
    (input : Input I R m t i c x) :
    ∀ (g : I.Good) (j : I.Agent),
      (V5RivalLevelsRAM.flag t (g.val*I.n+j.val) ↔ 0 < I.v i g ∧ j ≠ i ∧ 0 < I.v j g) ∧
      V5RivalLevelsRAM.leaf false t (g.val*I.n+j.val) = toLex (x j + c j g, 0) := by
  intro g j
  obtain ⟨ptr, gain, flag⟩ := packet j.val j.isLt g.val g.isLt
  have base : V5RivalLevelsRAM.entry t (g.val*I.n+j.val) = recordCell R m I.n g.val j.val := by
    unfold V5RivalLevelsRAM.entry recordCell
    rw [input.recordBase]
  constructor
  · unfold V5RivalLevelsRAM.flag
    rw [base, flag, input.agent, input.own g, input.matrix j g]
    have val : j.val ≠ i.val ↔ j ≠ i := ⟨fun h eq => h (congrArg Fin.val eq), fun h eq => h (Fin.ext eq)⟩
    rw [val, and_left_comm]
  · unfold V5RivalLevelsRAM.leaf V5RivalLevelsRAM.leafValue
    rw [base, ptr, gain, input.point j, input.gains j g]
    rfl

theorem records (I : Instance) (R : Ports) (m t : Mem) (i : I.Agent)
    (c : I.Agent → I.Good → ℚ) (x : I.Agent → ℚ)
    (packet : Packet R m t I.n I.m) (input : Input I R m t i c x) :
    ∀ (g : I.Good) (j : I.Agent),
      (V5RivalLevelsRAM.flag t (g.val*I.n+j.val) ↔ 0 < I.v i g ∧ j ≠ i ∧ 0 < I.v j g) ∧
      V5RivalLevelsRAM.leaf false t (g.val*I.n+j.val) = toLex (x j + c j g, 0) := by
  exact recordFields I R m t i c x packet.records input

theorem grid_level (I : Instance) (c : V5Grid.Solver.Primitive I → ℚ)
    (x : I.Agent → ℚ) (i : I.Agent) (m : Mem)
    (e : m.index 50 = I.m) (n : m.index 62 = I.n)
    (row : ∀ (g : I.Good) (j : I.Agent),
      (V5RivalLevelsRAM.flag m (g.val*I.n+j.val) ↔ 0 < I.v i g ∧ j ≠ i ∧ 0 < I.v j g) ∧
      V5RivalLevelsRAM.leaf false m (g.val*I.n+j.val) =
        V5GridRowsRAM.key (x j + c (V5Grid.Solver.Primitive.gain I i j g)))
    (g : I.Good) (pos : 0 < I.v i g) :
    V5RivalLevelsRAM.level false m g.val = V5GridRowsRAM.shortLevel I c x i g := by
  have room : g.val < m.index 50 := by rw [e]; exact g.isLt
  unfold V5RivalLevelsRAM.level V5GridRowsRAM.shortLevel
  rw [ite_eq_left room]
  simp only [n]
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    let k : I.Agent := ⟨j, Finset.mem_range.mp hj⟩
    have read : (if V5RivalLevelsRAM.flag m (g.val*I.n+j) then
        (↑(V5RivalLevelsRAM.leaf false m (g.val*I.n+j)) : WithBot Key) else ⊥) =
        if k ≠ i ∧ 0 < I.v k g then
          ↑(V5GridRowsRAM.key (x k + c (V5Grid.Solver.Primitive.gain I i k g))) else ⊥ := by
      change _ = _
      change (if V5RivalLevelsRAM.flag m (g.val*I.n+k.val) then _ else _) = _
      rw [(row g k).2]
      exact ite_cond_congr (propext ((row g k).1.trans (and_iff_right pos)))
    rw [read]
    exact Finset.le_sup (f := fun l : I.Agent =>
      if l ≠ i ∧ 0 < I.v l g then (↑(V5GridRowsRAM.key (x l + c (V5Grid.Solver.Primitive.gain I i l g))) : WithBot Key) else ⊥)
      (Finset.mem_univ k)
  · apply Finset.sup_le
    intro j _
    have read : (if V5RivalLevelsRAM.flag m (g.val*I.n+j.val) then
        (↑(V5RivalLevelsRAM.leaf false m (g.val*I.n+j.val)) : WithBot Key) else ⊥) =
        if j ≠ i ∧ 0 < I.v j g then
          ↑(V5GridRowsRAM.key (x j + c (V5Grid.Solver.Primitive.gain I i j g))) else ⊥ := by
      rw [(row g j).2]
      exact ite_cond_congr (propext ((row g j).1.trans (and_iff_right pos)))
    rw [← read]
    exact Finset.le_sup (f := fun l : ℕ => if V5RivalLevelsRAM.flag m (g.val*I.n+l) then
      (↑(V5RivalLevelsRAM.leaf false m (g.val*I.n+l)) : WithBot Key) else ⊥) (Finset.mem_range.mpr j.isLt)

end EF1FPO.RivalReadout
