import Cslib.Algorithms.Lean.TimeM
import Lean4CStheory.Init
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Basic time-complexity infrastructure

Natural-number costs and basic operations for CSLib's timing monad.
-/

namespace Lean4CStheory.Time

universe u

/-- `TimeM` specialized to natural-number costs, backed by CSLib's timing monad. -/
abbrev TimeM (α : Type u) := Cslib.Algorithms.Lean.TimeM Nat α

namespace TimeM

/-- Return a value with zero time cost. -/
def pure {α : Type u} (a : α) : TimeM α :=
  ⟨a, 0⟩

/-- Sequential composition of timed computations, adding their time costs. -/
def bind {α β : Type u} (m : TimeM α) (f : α → TimeM β) : TimeM β :=
  m >>= f

/-- Return a value while charging a specified natural-number time cost. -/
@[simp]
def tick {α : Type u} (a : α) (c : Nat := 1) : TimeM α :=
  ⟨a, c⟩

/--
Operations and notation for timed computations.

* `tick a c` means "return `a` and charge cost `c`"
* `tick a` means "return `a` and charge cost `1`"
* `⟪tm⟫` extracts the returned value of a timed computation
-/
scoped notation:max "⟪" tm "⟫" => (TimeM.ret tm)

/-- A unit-valued computation with cost `1`. -/
def tickUnit : TimeM Unit :=
  tick ()

/-- The time of a pure computation is `0`. -/
@[simp] theorem time_of_pure {α : Type u} (a : α) :
    (pure a).time = 0 := rfl

/-- The returned value of a pure computation is the input value. -/
@[simp] theorem ret_pure {α : Type u} (a : α) :
    (pure a).ret = a := rfl

/-- The time of a bound computation is the sum of the times of its two stages. -/
@[simp] theorem time_of_bind {α β : Type u} (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).time = m.time + (f m.ret).time := rfl

/-- The time recorded by `tick a c` is exactly `c`. -/
@[simp] theorem time_of_tick {α : Type u} (a : α) (c : Nat) :
    (tick a c).time = c := rfl

/-- The returned value of a bound computation is the returned value produced by the second stage. -/
@[simp] theorem ret_bind {α β : Type u} (m : TimeM α) (f : α → TimeM β) :
    (m >>= f).ret = (f m.ret).ret := rfl

end TimeM

/-- Return a value while charging a specified natural-number time cost. -/
abbrev tick {α : Type u} (a : α) (c : Nat := 1) : TimeM α :=
  TimeM.tick a c

end Lean4CStheory.Time
