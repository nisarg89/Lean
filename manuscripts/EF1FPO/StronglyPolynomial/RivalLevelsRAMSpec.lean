import EF1FPO.StronglyPolynomial.CutoffRAM
import OAI.Optimization.LinearProgramming.RAM.CallableControl

/-! Installed short-cost rival records; original bundle data remains separate. -/

set_option autoImplicit false

namespace EF1FPO.V5RivalLevelsRAM
open OAI.Optimization.LinearProgramming.RAM
open Prod.Lex

abbrev Mem := Memory ℚ
abbrev Key := V5CutoffRAM.Key

def entry (m : Mem) (i : ℕ) : ℕ := m.index 60 + 6*i

def valueCell (m : Mem) (g : ℕ) : ℕ := V5CutoffRAM.cell 2 m 52 g
def markCell (m : Mem) (g : ℕ) : ℕ := V5CutoffRAM.cell 2 m 54 g

def flag (m : Mem) (i : ℕ) : Prop := 0 < m.data (entry m i + 2)
instance (m : Mem) (i : ℕ) : Decidable (flag m i) := by unfold flag; infer_instance

def leafValue (m : Mem) (i : ℕ) : ℚ :=
  m.data (m.index (entry m i)) + m.data (entry m i)

def leaf (marked : Bool) (m : Mem) (i : ℕ) : Key :=
  toLex (leafValue m i, if marked then m.data (entry m i + 4) else 0)

def floor (m : Mem) : Key := toLex (m.data 60, 0)

def bestPrefix (marked : Bool) (m : Mem) (g : ℕ) : ℕ → Key
  | 0 => floor m
  | j+1 =>
    let i := g * m.index 62 + j
    if flag m i then max (bestPrefix marked m g j) (leaf marked m i) else bestPrefix marked m g j

def level (marked : Bool) (m : Mem) (g : ℕ) : WithBot Key :=
  if g < m.index 50 then
    (Finset.range (m.index 62)).sup fun j =>
      let i := g * m.index 62 + j
      if flag m i then ↑(leaf marked m i) else ⊥
  else ⊥

def Protected (m : Mem) (a : ℕ) : Prop := V5CutoffRAM.Kept a ∧
  (∀ g < m.index 50, a ≠ valueCell m g) ∧ (∀ g < m.index 50, a ≠ markCell m g)

def Frame (m t : Mem) : Prop := (∀ a, Protected m a → t.data a = m.data a) ∧
  (∀ a, V5CutoffRAM.Kept a → t.index a = m.index a)

structure Layout (m : Mem) : Prop where
  values : ∀ g < m.index 50, 64 ≤ valueCell m g
  marks : ∀ g < m.index 50, 64 ≤ markCell m g
  disjoint : ∀ g < m.index 50, ∀ h < m.index 50, valueCell m g ≠ markCell m h
  weights : ∀ g < m.index 50, Protected m (V5CutoffRAM.cell 2 m 56 g)
  records : ∀ i < m.index 50 * m.index 62,
    Protected m (entry m i) ∧ Protected m (entry m i + 2) ∧ Protected m (entry m i + 4)
  coordinates : ∀ i < m.index 50 * m.index 62, flag m i → Protected m (m.index (entry m i))

structure Safe (P : ℚ → Prop) (m : Mem) : Prop where
  input : m.AllData P
  zero : P 0
  leaf : ∀ i < m.index 50 * m.index 62, flag m i → P (leafValue m i)

structure Ready (marked : Bool) (m t : Mem) : Prop where
  frame : Frame m t
  levels : ∀ g < m.index 50,
    t.data (valueCell m g) = (ofLex (bestPrefix marked m g (m.index 62))).1 ∧
    t.data (markCell m g) = (ofLex (bestPrefix marked m g (m.index 62))).2

def skipN (p n : ℕ) : Block := .straight (List.replicate n (.incr p p))

def rivalLoad (marked : Bool) : Block :=
  .seq (.straight [.addrLoad 12 4, .load 4 12, .load 6 4, .add 4 4 6])
    (if marked then .seq (.op (.addrCopy 12 4))
      (.seq (skipN 12 4) (.op (.load 10 12))) else .skip)

def rivalStep (marked : Bool) : Block :=
  .seq (.seq (.op (.addrCopy 12 4)) (.seq (skipN 12 2) (.op (.load 8 12))))
    (.seq (.branch (.scalarLT 12 8)
        (.seq (rivalLoad marked) (V5CutoffRAM.lexBranch 0 2 4 10 (V5CutoffRAM.copyKey 0 2 4 10) .skip)) .skip)
      (skipN 4 6))

def goodStep (marked : Bool) : Block :=
  .seq (.straight [.copy 0 60, .const 2 0])
    (.seq (.forRange 2 62 (rivalStep marked))
      (.seq (.straight [.store 14 0, .store 16 2]) (.seq (skipN 14 2) (skipN 16 2))))

def prepare (marked : Bool) : Block :=
  .seq (.straight [.const 10 0, .const 12 0, .addrCopy 4 60, .addrCopy 14 52, .addrCopy 16 54])
    (.forRange 0 50 (goodStep marked))

def prepareCost (n r : ℕ) : ℕ := 7 + n*(13 + 35*r)

def fragment (marked strict : Bool) : Callable.Fragment :=
  .seq (.ofBlock (prepare marked)) (V5CutoffRAM.fragment 2 strict)

def cost (n r e : ℕ) (strict : Bool) : ℕ := prepareCost n r + V5CutoffRAM.cost 2 n e strict

def rowValue (marked strict : Bool) (m : Mem) : V5Cutoff.Extended Key :=
  min (↑(↑(V5CutoffRAM.ReadKey m 56 58) : WithBot Key) : V5Cutoff.Extended Key)
    (max (↑(↑(V5CutoffRAM.ReadKey m 52 54) : WithBot Key) : V5Cutoff.Extended Key)
      (V5Cutoff.search (List.range (m.index 50)) (V5CutoffRAM.bundle 2 strict m) (level marked m)))

/-- Setup installs the descriptors and commit saves the result pair. -/
def batch (marked strict : Bool) (setup commit : Callable.Fragment) : Callable.Fragment :=
  .forRange 80 82 (.seq (.seq setup (fragment marked strict)) commit)

end EF1FPO.V5RivalLevelsRAM
