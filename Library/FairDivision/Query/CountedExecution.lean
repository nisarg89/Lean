import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Conv

/-! Counted word computations and separate counters for oracle calls and additional work. -/

set_option autoImplicit false

namespace FairDivision.Query.CountedExecution

/-- Pure word computation with its count. `op` is one modeled primitive;
`bind` sequences instructions. Counters are semantic, not program data. -/
abbrev Work (α : Type) := α × ℕ
def op {α : Type} (x : α) : Work α := (x, 1)
def seq {α β : Type} (a : Work α) (f : α → Work β) : Work β :=
  let b := f a.1
  (b.1, a.2 + b.2)

/-- Direct counter scan: test the remaining count, increment the index,
decrement the count, and emit one list cell. No index list, map, length
traversal or reversal is used by the runner. -/
def scan {α : Type} (cell : ℕ → Work α) : ℕ → ℕ → Work (List α)
  | 0, _ => ([], 1)
  | n+1, g =>
    let x := cell g
    let xs := scan cell n (g+1)
    (x.1 :: xs.1, x.2 + xs.2 + 4)

theorem scan_length {α : Type} (cell : ℕ → Work α) (n g : ℕ) :
    (scan cell n g).1.length = n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp [scan, ih]

theorem scan_get {α : Type} (cell : ℕ → Work α) (n g i : ℕ) (h : i < n) :
    (scan cell n g).1[i]'(by rwa [scan_length]) = (cell (g+i)).1 := by
  induction n generalizing g i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [scan]
    | succ i =>
      have h' := ih (g+1) i (by omega)
      simpa [scan, Nat.add_right_comm, Nat.add_assoc] using h'

theorem scan_cost {α : Type} (cell : ℕ → Work α) (c n g : ℕ)
    (h : ∀ i, (cell i).2 ≤ c) : (scan cell n g).2 ≤ (c+4)*n+1 := by
  induction n generalizing g with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan, Nat.mul_succ]
    have := ih (g+1)
    have := h g
    omega

/-- Separate semantic counters for oracle calls and additional operations. -/
structure Execution (α : Type) where
  value : α
  calls : ℕ
  work : ℕ

namespace Execution

def pure {α : Type} (x : α) : Execution α := ⟨x, 0, 0⟩

def bind {α β : Type} (x : Execution α) (k : α → Execution β) : Execution β :=
  let y := k x.value
  ⟨y.value, x.calls + y.calls, x.work + y.work⟩

def lift {α : Type} (x : Work α) : Execution α := ⟨x.1, 0, x.2⟩

def step {α : Type} (x : α) : Execution α := lift (op x)

instance : Monad Execution where
  pure := pure
  bind := bind

@[simp] theorem bind_value {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).value = (f a.value).value := rfl
@[simp] theorem bind_calls {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).calls = a.calls + (f a.value).calls := rfl
@[simp] theorem bind_work {α β : Type} (a : Execution α) (f : α → Execution β) :
    (a >>= f).work = a.work + (f a.value).work := rfl
@[simp] theorem pure_value {α : Type} (a : α) : (Pure.pure (f := Execution) a).value = a := rfl
@[simp] theorem pure_calls {α : Type} (a : α) : (Pure.pure (f := Execution) a).calls = 0 := rfl
@[simp] theorem pure_work {α : Type} (a : α) : (Pure.pure (f := Execution) a).work = 0 := rfl

end Execution

/-- The loop tests for zero, halves the word and increments a counter.
The returned bit length is computed by the loop, not obtained for free. -/
def halving (n : ℕ) : Work ℕ :=
  if n = 0 then (0, 1) else
    let r := halving (n / 2)
    (r.1 + 1, r.2 + 1 + 1 + 1)
termination_by n
decreasing_by omega

theorem halving_spec (n : ℕ) : halving n = (n.size, 3*n.size+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [halving]
    by_cases h : n = 0
    · simp [h]
    · rw [ite_eq_right h, ih (n/2) (by omega)]
      have hs : n.size = (n/2).size + 1 := by
        have he := Nat.bit_bodd_div2 n
        conv_lhs => rw [← he]
        rw [Nat.size_bit (by rwa [he])]
        rfl
      rw [hs]
      congr 1 <;> omega

end FairDivision.Query.CountedExecution
