import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Log
import Init.Data.Vector.OfFn

/-! Abstract scalar programs and two interpreters for their arithmetic operations. The
only data-dependent scalar primitives are binary rational arithmetic and comparison.
Finite indexing, control, and moving existing values do not count as scalar operations. -/

set_option autoImplicit false

open scoped BigOperators

namespace ArithmeticPrograms

/-- Primitive effects. Code polymorphic in `R` uses the supplied handles as opaque values. -/
structure Arithmetic (R : Type) (M : Type → Type) where
  zero : R
  one : R
  add : R → R → M R
  sub : R → R → M R
  mul : R → R → M R
  div : R → R → M R
  le : R → R → M Bool
  lt : R → R → M Bool
  eq : R → R → M Bool

/-- A deterministic value with its number of arithmetic and comparison steps. -/
@[ext] structure Counted (α : Type) where
  value : α
  cost : ℕ

namespace Counted

instance : Monad Counted where
  pure x := ⟨x, 0⟩
  bind x f := let y := f x.value; ⟨y.value, x.cost + y.cost⟩

variable {α β : Type}

@[simp] theorem value_pure (x : α) : (pure x : Counted α).value = x := rfl
@[simp] theorem cost_pure (x : α) : (pure x : Counted α).cost = 0 := rfl
@[simp] theorem value_bind (x : Counted α) (f : α → Counted β) :
    (x >>= f).value = (f x.value).value := rfl
@[simp] theorem cost_bind (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.value).cost := rfl
@[simp] theorem value_map (f : α → β) (x : Counted α) :
    (f <$> x).value = f x.value := rfl
@[simp] theorem cost_map (f : α → β) (x : Counted α) :
    (f <$> x).cost = x.cost := rfl

instance : LawfulMonad Counted := .mk'
  (id_map := by intro α x; cases x; rfl)
  (pure_bind := by intros; ext <;> simp)
  (bind_assoc := by intros; ext <;> simp [Nat.add_assoc])

theorem ofFnM_value {n : ℕ} (f : Fin n → Counted α) :
    (Vector.ofFnM f).value = Vector.ofFn fun i => (f i).value := by
  induction n with
  | zero => simp
  | succ n ih => rw [Vector.ofFnM_succ]; simp [ih, Vector.ofFn_succ, Fin.last]

theorem ofFnM_cost {n : ℕ} (f : Fin n → Counted α) :
    (Vector.ofFnM f).cost = ∑ i, (f i).cost := by
  induction n with
  | zero => simp
  | succ n ih => rw [Vector.ofFnM_succ, Fin.sum_univ_castSucc]; simp [ih]

theorem foldlM_cost_le {xs : List α} {f : β → α → Counted β} {C : ℕ}
    (h : ∀ y x, x ∈ xs → (f y x).cost ≤ C) (y : β) :
    (xs.foldlM f y).cost ≤ xs.length * C := by
  induction xs generalizing y with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldlM_cons, cost_bind, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (h y x (by simp))
        (ih (fun z u hu => h z u (by simp [hu])) _)).trans (by omega)

end Counted

namespace Arithmetic

/-- Concrete semantics of the arithmetic primitive effects, one step per effect. -/
def counted : Arithmetic ℚ Counted where
  zero := 0
  one := 1
  add x y := ⟨x + y, 1⟩
  sub x y := ⟨x - y, 1⟩
  mul x y := ⟨x * y, 1⟩
  div x y := ⟨x / y, 1⟩
  le x y := ⟨decide (x ≤ y), 1⟩
  lt x y := ⟨decide (x < y), 1⟩
  eq x y := ⟨decide (x = y), 1⟩

variable {R : Type} {M : Type → Type} [Monad M] {α : Type}

/-- Eagerly evaluate each entry once and return an array-backed finite lookup. -/
def tabulate {n : ℕ} (f : Fin n → M α) : M (Fin n → α) := do
  let entries ← Vector.ofFnM f
  return entries.get

def maximum (ops : Arithmetic R M) (x y : R) : M R := do
  if ← ops.le x y then return y else return x

def maxList (ops : Arithmetic R M) (xs : List R) : M R :=
  xs.foldlM ops.maximum ops.zero

def sumList (ops : Arithmetic R M) (xs : List R) : M R :=
  xs.foldlM ops.add ops.zero

theorem tabulate_value {n : ℕ} (f : Fin n → Counted α) (i : Fin n) :
    (tabulate f).value i = (f i).value := by
  simp [tabulate, Counted.ofFnM_value, Vector.get]

theorem tabulate_cost {n : ℕ} (f : Fin n → Counted α) :
    (tabulate f).cost = ∑ i, (f i).cost := by
  simp [tabulate, Counted.ofFnM_cost]

end Arithmetic

/-- An input coordinate or the address of an intermediate result. A continuation never
receives the rational stored at an intermediate address. -/
inductive Register where
  | zero | one
  | input (address : ℕ)
  | saved (address : ℕ)
  deriving DecidableEq

inductive ArithmeticOp where
  | add | sub | mul | div

inductive ComparisonOp where
  | le | lt | eq

/-- Finite, uniform arithmetic and comparison code with continuations on handles or bits. -/
inductive Script (α : Type) where
  | done (value : α)
  | arithmetic (op : ArithmeticOp) (x y : Register) (next : Register → Script α)
  | compare (op : ComparisonOp) (x y : Register) (next : Bool → Script α)

namespace Script

variable {α β : Type}

def bind (code : Script α) (f : α → Script β) : Script β :=
  match code with
  | .done a => f a
  | .arithmetic op x y next => .arithmetic op x y (fun r => bind (next r) f)
  | .compare op x y next => .compare op x y (fun b => bind (next b) f)

instance : Monad Script where
  pure := .done
  bind := bind

private theorem bind_done (code : Script α) : code.bind .done = code := by
  induction code with
  | done => rfl
  | arithmetic _ _ _ _ ih => simp [bind, ih]
  | compare _ _ _ _ ih => simp [bind, ih]

private theorem bind_bind {γ : Type} (code : Script α) (f : α → Script β) (g : β → Script γ) :
    (code.bind f).bind g = code.bind (fun a => (f a).bind g) := by
  induction code with
  | done => rfl
  | arithmetic _ _ _ _ ih => simp [bind, ih]
  | compare _ _ _ _ ih => simp [bind, ih]

instance : LawfulMonad Script := .mk'
  (id_map := fun _ => bind_done _)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_bind)

def operations : Arithmetic Register Script where
  zero := .zero
  one := .one
  add x y := .arithmetic .add x y .done
  sub x y := .arithmetic .sub x y .done
  mul x y := .arithmetic .mul x y .done
  div x y := .arithmetic .div x y .done
  le x y := .compare .le x y .done
  lt x y := .compare .lt x y .done
  eq x y := .compare .eq x y .done

structure Memory where
  input : ℕ → ℚ
  cells : Array ℚ

def Memory.get (s : Memory) : Register → ℚ
  | .zero => 0
  | .one => 1
  | .input address => s.input address
  | .saved address => s.cells[address]?.getD 0

def Memory.Extends (s t : Memory) : Prop :=
  t.input = s.input ∧ s.cells.size ≤ t.cells.size ∧
    ∀ j < s.cells.size, t.cells[j]? = s.cells[j]?

def Memory.HasValue (s : Memory) (r : Register) (x : ℚ) : Prop :=
  s.get r = x ∧ ∀ j, r = .saved j → j < s.cells.size

def applyArithmetic (op : ArithmeticOp) (x y : ℚ) : ℚ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

def applyComparison (op : ComparisonOp) (x y : ℚ) : Bool :=
  match op with
  | .le => decide (x ≤ y)
  | .lt => decide (x < y)
  | .eq => decide (x = y)

/-- Execute the finite code, assigning fresh intermediate addresses and charging one
step per instruction. Input lookup refers to the original immutable input. -/
def eval (code : Script α) (s : Memory) : Counted (α × Memory) :=
  match code with
  | .done a => pure (a, s)
  | .arithmetic op x y next =>
      (⟨(), 1⟩ : Counted Unit) >>= fun _ =>
        eval (next (.saved s.cells.size))
          { s with cells := s.cells.push (applyArithmetic op (s.get x) (s.get y)) }
  | .compare op x y next =>
      (⟨(), 1⟩ : Counted Unit) >>= fun _ =>
        eval (next (applyComparison op (s.get x) (s.get y))) s

theorem eval_bind (code : Script α) (f : α → Script β) (s : Memory) :
    eval (code >>= f) s = (do
      let (a, t) ← eval code s
      eval (f a) t) := by
  change eval (code.bind f) s = _
  induction code generalizing s with
  | done => simp [bind, eval]
  | arithmetic _ _ _ _ ih => simp [bind, eval, ih]
  | compare _ _ _ _ ih => simp [bind, eval, ih]

theorem Memory.Extends.refl (s : Memory) : s.Extends s :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl⟩

theorem Memory.Extends.trans {s t u : Memory} (h : s.Extends t) (h' : t.Extends u) :
    s.Extends u := by
  exact ⟨h'.1.trans h.1, h.2.1.trans h'.2.1,
    fun j hj => (h'.2.2 j (hj.trans_le h.2.1)).trans (h.2.2 j hj)⟩

theorem Memory.extends_push (s : Memory) (x : ℚ) :
    s.Extends { s with cells := s.cells.push x } := by
  refine ⟨rfl, by simp, fun j hj => ?_⟩
  simp [Array.getElem?_push, Nat.ne_of_lt hj]

theorem Memory.HasValue.of_extends {s t : Memory} {r : Register} {x : ℚ}
    (h : s.HasValue r x) (ht : s.Extends t) : t.HasValue r x := by
  cases r with
  | zero | one => simpa [Memory.HasValue, Memory.get] using h
  | input j => simpa [Memory.HasValue, Memory.get, ht.1] using h
  | saved j =>
      have hj := h.2 j rfl
      refine ⟨?_, fun _ e => by cases e; exact hj.trans_le ht.2.1⟩
      simpa [Memory.get, ht.2.2 j hj] using h.1

theorem eval_extends (code : Script α) (s : Memory) :
    s.Extends (code.eval s).value.2 := by
  induction code generalizing s with
  | done => exact Memory.Extends.refl s
  | arithmetic op x y next ih =>
      simpa [eval] using (s.extends_push (applyArithmetic op (s.get x) (s.get y))).trans (ih _ _)
  | compare op x y next ih => simpa [eval] using ih (applyComparison op (s.get x) (s.get y)) s

/-- Simulation of the concrete counted model by register code, with result relation
interpreted in the extended register store. -/
def Refines (P : Memory → α → β → Prop) (s : Memory)
    (code : Script α) (computation : Counted β) : Prop :=
  (code.eval s).cost = computation.cost ∧
    P (code.eval s).value.2 (code.eval s).value.1 computation.value

theorem Refines.pure {P : Memory → α → β → Prop} {s : Memory} {a : α} {b : β}
    (h : P s a b) : Refines P s (pure a) (pure b) := by
  exact ⟨rfl, h⟩

theorem Refines.mono {P Q : Memory → α → β → Prop} {s : Memory}
    {code : Script α} {computation : Counted β} (h : Refines P s code computation)
    (step : ∀ t a b, P t a b → Q t a b) : Refines Q s code computation := by
  exact ⟨h.1, step _ _ _ h.2⟩

theorem Refines.bind {γ δ : Type} {P : Memory → α → β → Prop}
    {Q : Memory → γ → δ → Prop} {s : Memory} {code : Script α}
    {computation : Counted β} {f : α → Script γ} {g : β → Counted δ}
    (h : Refines P s code computation)
    (step : ∀ t a b, s.Extends t → P t a b → Refines Q t (f a) (g b)) :
    Refines Q s (code >>= f) (computation >>= g) := by
  have h' := step _ _ _ (eval_extends code s) h.2
  refine ⟨?_, ?_⟩
  · rw [eval_bind]
    exact congrArg₂ (· + ·) h.1 h'.1
  · rw [eval_bind]
    exact h'.2

theorem arithmetic_refines (op : ArithmeticOp) {s : Memory} {a b : Register} {x y : ℚ}
    (ha : s.HasValue a x) (hb : s.HasValue b y) :
    Refines Memory.HasValue s (.arithmetic op a b .done) ⟨applyArithmetic op x y, 1⟩ := by
  refine ⟨rfl, ?_⟩
  change ({s with cells := s.cells.push (applyArithmetic op (s.get a) (s.get b))} : Memory).HasValue
    (.saved s.cells.size) (applyArithmetic op x y)
  rw [ha.1, hb.1]
  simp [Memory.HasValue, Memory.get]

theorem compare_refines (op : ComparisonOp) {s : Memory} {a b : Register} {x y : ℚ}
    (ha : s.HasValue a x) (hb : s.HasValue b y) :
    Refines (fun _ r q => r = q) s (.compare op a b .done) ⟨applyComparison op x y, 1⟩ := by
  exact ⟨rfl, by simp [eval, ha.1, hb.1]⟩

theorem tabulate_refines {n : ℕ} {P : Memory → α → β → Prop} {s : Memory}
    {code : Fin n → Script α} {model : Fin n → Counted β}
    (monotone : ∀ t u a b, t.Extends u → P t a b → P u a b)
    (h : ∀ t, s.Extends t → ∀ i, Refines P t (code i) (model i)) :
    Refines (fun t r q => ∀ i, P t (r i) (q i)) s
      (Arithmetic.tabulate code) (Arithmetic.tabulate model) := by
  suffices aux : Refines (fun t (r : Vector α n) (q : Vector β n) =>
      ∀ i, P t (r.get i) (q.get i)) s (Vector.ofFnM code) (Vector.ofFnM model) by
    exact aux.bind fun _ _ _ _ hx => Refines.pure hx
  induction n generalizing s with
  | zero =>
      simp only [Vector.ofFnM_zero]
      exact Refines.pure fun i => Fin.elim0 i
  | succ n ih =>
      rw [Vector.ofFnM_succ, Vector.ofFnM_succ]
      refine (ih (code := fun i => code i.castSucc) (model := fun i => model i.castSucc)
        (fun t ht i => h t ht i.castSucc)).bind ?_
      intro t rs qs ht hrs
      refine (h t ht (Fin.last n)).bind ?_
      intro u r q hu hlast
      apply Refines.pure
      refine Fin.lastCases ?_ (fun i => ?_)
      · change P u (rs.push r)[n] (qs.push q)[n]
        simpa only [Vector.getElem_push_eq] using hlast
      · change P u (rs.push r)[i.val] (qs.push q)[i.val]
        rw [Vector.getElem_push_lt i.isLt, Vector.getElem_push_lt i.isLt]
        exact monotone t u _ _ hu (hrs i)

theorem foldlM_refines {γ : Type} {P : Memory → α → β → Prop} {s : Memory}
    {steps : List γ} {code : α → γ → Script α} {model : β → γ → Counted β}
    {a : α} {b : β} (start : P s a b)
    (h : ∀ t, s.Extends t → ∀ x y g, g ∈ steps → P t x y → Refines P t (code x g) (model y g)) :
    Refines P s (steps.foldlM code a) (steps.foldlM model b) := by
  induction steps generalizing s a b with
  | nil => exact Refines.pure start
  | cons g gs ih =>
      simp only [List.foldlM_cons]
      refine (h s (Memory.Extends.refl s) a b g (by simp) start).bind ?_
      intro t x y ht hxy
      exact ih hxy (fun u hu v w e he => h u (ht.trans hu) v w e (by simp [he]))

end Script

end ArithmeticPrograms
