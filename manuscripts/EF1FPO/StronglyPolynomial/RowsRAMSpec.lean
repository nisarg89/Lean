import EF1FPO.StronglyPolynomial.RowRAMSpec
import OAI.Optimization.LinearProgramming.RAM.CallableControl

/-! Whole-table native row-scaling interface for the booted odd input bank. -/

namespace EF1FPO.V5RowsRAM

open OAI.Optimization.LinearProgramming.RAM
open Callable

abbrev addr (offset cols i j : ℕ) : ℕ := offset + 4 * (i * cols + j)

/-- The immutable scalar source, interpreted with the base registers of row `i`. -/
def sourceView {K : Type*} (initial : Memory K) (cols i : ℕ) : Memory K :=
  ⟨initial.data, fun r => if r = 5 then addr 1 cols i 0
    else if r = 6 then addr 3 cols i 0 else addr 6 cols i 0⟩

/-- The boot contract uses odd dimensions in the index bank. Scalar source cells
    are odd, while results are written to the even cells `addr 6 cols i j`. -/
structure Entry {K : Type*} (t : Memory K) (rows cols : ℕ) : Prop where
  rows_odd : t.index 1 = 2 * rows + 1
  cols_odd : t.index 3 = 2 * cols + 1

structure ScalarSafety {K : Type*} [Field K] (P : K → Prop)
    (initial : Memory K) (rows cols : ℕ) : Prop where
  initial_safe : initial.AllData P
  row : ∀ i < rows, V5RowRAM.ScalarSafety P 4 (sourceView initial cols i) cols

def value {K : Type*} [Field K] (initial : Memory K) (cols i j : ℕ) : K :=
  V5RowRAM.value 4 (sourceView initial cols i) cols j

def OutsideOutput (rows cols q : ℕ) : Prop := ∀ i < rows, ∀ j < cols, q ≠ addr 6 cols i j

structure RowsAt {K : Type*} [Field K] (P : K → Prop)
    (initial : Memory K) (rows cols i : ℕ) (t : Memory K) : Prop where
  safe : t.AllData P
  row_ptr : t.index 8 = 2 * i + 1
  limit : t.index 9 = 2 * rows + 1
  width : t.index 4 = cols
  num_ptr : t.index 5 = addr 1 cols i 0
  den_ptr : t.index 6 = addr 3 cols i 0
  out_ptr : t.index 7 = addr 6 cols i 0
  written : ∀ k < i, ∀ j < cols, t.data (addr 6 cols k j) = value initial cols k j
  frame : ∀ q, V5RowRAM.OutsideScratch q → OutsideOutput i cols q → t.data q = initial.data q

def widthBody : Block := Block.straight [.incr 4 4, .incr 10 10, .incr 10 10]

def widthSetup : Block := .seq (.op (.addrConst 4 0)) (.seq (.op (.addrConst 10 1))
  (.loop (.addrLT 10 3) widthBody))

def header : Block := Block.straight
  [.addrCopy 9 1, .addrConst 8 1, .addrConst 5 1, .addrConst 6 3, .addrConst 7 6]

def setup : Block := .seq widthSetup header

def finishRow : Block := Block.straight
  [.addrCopy 5 2, .addrCopy 6 1, .addrCopy 7 3, .incr 8 8, .incr 8 8]

def body : Fragment := .seq (V5RowRAM.fragment 4) (.ofBlock finishRow)

def fragment : Fragment := .seq (.ofBlock setup) (.loop (.addrLT 8 9) body)

def cost (rows cols : ℕ) : ℕ := 9 + 5 * cols + rows * (16 + 29 * cols)

end EF1FPO.V5RowsRAM
