import OAI.Optimization.LinearProgramming.RAM.CallableBase
import OAI.Optimization.LinearProgramming.RAM.Array

/-! Native scalar row scaling: register layout and the independent contract vocabulary. -/

namespace EF1FPO.V5RowRAM

open OAI.Optimization.LinearProgramming.RAM
open scoped BigOperators

/-- The length and the three bases live in index registers 4–7. Runtime address
    work uses index registers 0–3; scalar scratch is in physical data cells 0, 2, 4.
    All three arrays have the same statically chosen stride; e.g. four reaches
    successive numerator/denominator pairs in the odd physical input bank. -/
def cell {K : Type*} (s : ℕ) (m : Memory K) (base j : ℕ) : ℕ :=
  m.index base + s * j

def num {K : Type*} (s : ℕ) (m : Memory K) (j : ℕ) : K := m.data (cell s m 5 j)
def den {K : Type*} (s : ℕ) (m : Memory K) (j : ℕ) : K := m.data (cell s m 6 j)
def product {K : Type*} [CommMonoid K] (s : ℕ) (m : Memory K) (j : ℕ) : K :=
  ∏ l ∈ Finset.range j, den s m l

def value {K : Type*} [CommMonoid K] [Div K] (s : ℕ) (m : Memory K) (n j : ℕ) : K :=
  num s m j * (product s m n / den s m j)

def OutsideScratch (r : ℕ) : Prop := r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4

def BeforeOutput {K : Type*} (s : ℕ) (m : Memory K) (j r : ℕ) : Prop :=
  ∀ l < j, r ≠ cell s m 7 l

structure Layout {K : Type*} (s : ℕ) (m : Memory K) (n : ℕ) : Prop where
  length : m.index 4 = n
  stride_pos : 0 < s
  num_scratch : ∀ j < n, OutsideScratch (cell s m 5 j)
  den_scratch : ∀ j < n, OutsideScratch (cell s m 6 j)
  out_scratch : ∀ j < n, OutsideScratch (cell s m 7 j)
  num_preserved : ∀ j < n, BeforeOutput s m n (cell s m 5 j)
  den_preserved : ∀ j < n, BeforeOutput s m n (cell s m 6 j)

/-- Scalar-height obligations are separated from the semantics of this machine.
    Inputs read from memory already satisfy the initial all-data bound. -/
structure ScalarSafety {K : Type*} [Field K] (P : K → Prop)
    (s : ℕ) (m : Memory K) (n : ℕ) : Prop where
  initial : m.AllData P
  prefix_safe : ∀ j ≤ n, P (product s m j)
  nonzero : ∀ j < n, den s m j ≠ 0
  quotient : ∀ j < n, P (product s m n / den s m j)
  result : ∀ j < n, P (value s m n j)

def advance (p s : ℕ) : Block := Block.straight (List.replicate s (.incr p p))

def productBody (s : ℕ) : Block :=
  .seq (.op (.load 2 1)) (.seq (.op (.mul 0 0 2)) (advance 1 s))

def productPass (s : ℕ) : Block :=
  .seq (.op (.const 0 1)) (.seq (.op (.addrCopy 1 6)) (.forRange 0 4 (productBody s)))

def scaleBody (s : ℕ) : Block :=
  .seq (.op (.load 4 2)) (.seq (.op (.load 2 1)) (.seq (.op (.div 2 0 2))
    (.seq (.op (.mul 4 4 2)) (.seq (.op (.store 3 4))
      (.seq (advance 1 s) (.seq (advance 2 s) (advance 3 s)))))))

def scalePass (s : ℕ) : Block :=
  .seq (.op (.addrCopy 1 6)) (.seq (.op (.addrCopy 2 5))
    (.seq (.op (.addrCopy 3 7)) (.forRange 0 4 (scaleBody s))))

def fragment (s : ℕ) : Callable.Fragment := .ofBlock (.seq (productPass s) (scalePass s))

def productCost (s n : ℕ) : ℕ := 1 + (1 + (n * ((1 + (1 + s)) + 3) + 2))

def scaleCost (s n : ℕ) : ℕ :=
  1 + (1 + (1 + (n * ((1 + (1 + (1 + (1 + (1 + (s + (s + s))))))) + 3) + 2)))

def cost (s n : ℕ) : ℕ := productCost s n + scaleCost s n

structure ProductAt {K : Type*} [CommMonoid K] (P : K → Prop)
    (s : ℕ) (m : Memory K) (j : ℕ) (t : Memory K) : Prop where
  safe : t.AllData P
  count : t.index 0 = j
  den_ptr : t.index 1 = cell s m 6 j
  product_eq : t.data 0 = product s m j
  frame : ∀ r, OutsideScratch r → t.data r = m.data r
  index_frame : ∀ r, 4 ≤ r → t.index r = m.index r

structure ScaleAt {K : Type*} [Field K] (P : K → Prop)
    (s : ℕ) (m : Memory K) (n j : ℕ) (t : Memory K) : Prop where
  safe : t.AllData P
  count : t.index 0 = j
  den_ptr : t.index 1 = cell s m 6 j
  num_ptr : t.index 2 = cell s m 5 j
  out_ptr : t.index 3 = cell s m 7 j
  product_eq : t.data 0 = product s m n
  written : ∀ l < j, t.data (cell s m 7 l) = value s m n l
  frame : ∀ r, OutsideScratch r → BeforeOutput s m j r → t.data r = m.data r
  index_frame : ∀ r, 4 ≤ r → t.index r = m.index r

end EF1FPO.V5RowRAM
