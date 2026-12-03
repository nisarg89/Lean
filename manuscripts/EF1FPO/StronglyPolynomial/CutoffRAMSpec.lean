import EF1FPO.StronglyPolynomial.Cutoff
import EF1FPO.StronglyPolynomial.RamBridge
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Fixed row layout and RAM code for a bundle gate in a finite spending test. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5CutoffRAM

open OAI.Optimization.LinearProgramming.RAM
open Prod.Lex

abbrev Key := ℚ ×ₗ ℚ
abbrev Mem := Memory ℚ

def ReadKey (m : Mem) (v b : ℕ) : Key := toLex (m.data v, m.data b)

def cell (s : ℕ) (m : Mem) (base j : ℕ) : ℕ := m.index base + s * j

def key (s : ℕ) (m : Mem) (j : ℕ) : Key := ReadKey m (cell s m 52 j) (cell s m 54 j)

def weight (s : ℕ) (m : Mem) (j : ℕ) : ℚ := m.data (cell s m 56 j)

def total (s : ℕ) (m : Mem) (x : Key) (j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if key s m i ≤ x then weight s m i else 0

def power (strict : Bool) (m : Mem) : ℕ := if strict then 1 else m.index 58

def score (strict : Bool) (m : Mem) (x : ℚ) : ℚ := m.data 50 * x ^ power strict m

def accepts (strict : Bool) (m : Mem) (x : ℚ) : Prop :=
  if strict then 1 < score strict m x else 1 ≤ score strict m x

instance (strict : Bool) (m : Mem) (x : ℚ) : Decidable (accepts strict m x) :=
  by unfold accepts; infer_instance

def best (s : ℕ) (strict : Bool) (m : Mem) : ℕ → Key
  | 0 => ReadKey m 56 58
  | j + 1 =>
      if accepts strict m (total s m (key s m j) (m.index 50)) then
        min (best s strict m j) (key s m j)
      else best s strict m j

def result (s : ℕ) (strict : Bool) (m : Mem) : Key :=
  min (ReadKey m 56 58) (max (ReadKey m 52 54) (best s strict m (m.index 50)))

/-- Data scratch is even and below 26; the address bank obeys the same frame. -/
def Kept (a : ℕ) : Prop := a % 2 = 1 ∨ 26 ≤ a

def Frame (initial final : Mem) : Prop :=
  (∀ a, Kept a → final.data a = initial.data a) ∧
  (∀ a, Kept a → final.index a = initial.index a)

structure Layout (s : ℕ) (m : Mem) : Prop where
  stride : 0 < s
  values : ∀ j < m.index 50, Kept (cell s m 52 j)
  marks : ∀ j < m.index 50, Kept (cell s m 54 j)
  weights : ∀ j < m.index 50, Kept (cell s m 56 j)

structure Safe (P : ℚ → Prop) (s : ℕ) (strict : Bool) (m : Mem) : Prop where
  input : m.AllData P
  zero : P 0
  one : P 1
  sums : ∀ i < m.index 50, ∀ j ≤ m.index 50, P (total s m (key s m i) j)
  powers : ∀ i < m.index 50, ∀ j ≤ power strict m,
    P (total s m (key s m i) (m.index 50) ^ j)
  scores : ∀ i < m.index 50, P (score strict m (total s m (key s m i) (m.index 50)))

def advance (p s : ℕ) : Block := .straight (List.replicate s (.incr p p))

def lexBranch (a b c d : ℕ) (yes no : Block) : Block :=
  .branch (.scalarLT a c) yes
    (.branch (.scalarLT c a) no (.branch (.scalarLT b d) yes no))

def inner (s : ℕ) : Block :=
  .seq (.straight [.load 8 10, .load 10 12, .load 12 14])
    (.seq (lexBranch 4 6 8 10 .skip (.op (.add 14 14 12)))
      (.seq (advance 10 s) (.seq (advance 12 s) (advance 14 s))))

def scan (s : ℕ) : Block :=
  .seq (.straight [.const 14 0, .addrCopy 10 52, .addrCopy 12 54, .addrCopy 14 56])
    (.forRange 8 50 (inner s))

def product (strict : Bool) : Block :=
  if strict then .op (.mul 16 50 14) else
    .seq (.op (.const 16 1))
      (.seq (.forRange 16 58 (.op (.mul 16 16 14))) (.op (.mul 16 50 16)))

def copyKey (a b c d : ℕ) : Block := .straight [.copy a c, .copy b d]

def update (strict : Bool) : Block :=
  let improve := lexBranch 4 6 0 2 (copyKey 0 2 4 6) .skip
  if strict then .branch (.scalarLT 18 16) improve .skip
  else .branch (.scalarLT 16 18) .skip improve

def outer (s : ℕ) (strict : Bool) : Block :=
  .seq (.straight [.load 4 4, .load 6 6])
    (.seq (scan s) (.seq (product strict) (.seq (update strict)
      (.seq (advance 4 s) (advance 6 s)))))

def clip : Block :=
  lexBranch 56 58 52 54 (copyKey 0 2 56 58)
    (lexBranch 0 2 52 54 (copyKey 0 2 52 54) .skip)

def row (s : ℕ) (strict : Bool) : Block :=
  .seq (.straight [.copy 0 56, .copy 2 58, .const 18 1, .addrCopy 4 52, .addrCopy 6 54])
    (.seq (.forRange 2 50 (outer s strict)) clip)

def fragment (s : ℕ) (strict : Bool) : Callable.Fragment := .ofBlock (row s strict)

def scanCost (s n : ℕ) : ℕ := 6 + n * (14 + 3 * s)

def productCost (strict : Bool) (n : ℕ) : ℕ := if strict then 1 else 4 + 4 * n

def cost (s n e : ℕ) (strict : Bool) : ℕ :=
  25 + n * (20 + 2 * s + scanCost s n + productCost strict e)

end EF1FPO.V5CutoffRAM
