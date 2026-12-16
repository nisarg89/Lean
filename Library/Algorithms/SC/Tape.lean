import Algorithms.SC.FiniteProgram
import Complexitylib.Models.TuringMachine

/-! A Complexitylib tape as two lists around a finite head symbol.
Each list uses four synchronized binary stacks, one for each symbol.
The right side has an implicit infinite suffix of blank cells. -/
namespace SantaClaus
open Complexity

structure Ribbon where
  left : List Γ
  focus : Γ
  right : List Γ

def Ribbon.rep (z : Ribbon) (t : Tape) : Prop :=
  z.left.length = t.head ∧ z.focus = t.read ∧
  (∀ i < t.head, z.left[i]?.getD .blank = t.cells (t.head - (i + 1))) ∧
  (∀ i, z.right[i]?.getD .blank = t.cells (t.head + 1 + i))

def Ribbon.load (xs : List Γ) : Ribbon := ⟨[], .start, xs⟩

def Ribbon.write (z : Ribbon) (a : Γ) : Ribbon :=
  if z.left.isEmpty then z else {z with focus := a}

def Ribbon.move (z : Ribbon) : Dir3 → Ribbon
  | .stay => z
  | .left => if z.left.isEmpty then z
             else ⟨z.left.tail, z.left.head?.getD .blank, z.focus :: z.right⟩
  | .right => ⟨z.focus :: z.left, z.right.head?.getD .blank, z.right.tail⟩

theorem Ribbon.load_rep (xs : List Γ) : (Ribbon.load xs).rep (Tape.init xs) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp
  · intro i
    simpa [Ribbon.load, Nat.add_comm] using (Tape.init_cells_succ xs i).symm

theorem Ribbon.rep_write {z : Ribbon} {t : Tape} (h : z.rep t) (a : Γ) :
    (z.write a).rep (t.write a) := by
  obtain ⟨hL, hf, hl, hr⟩ := h
  by_cases h0 : t.head = 0
  · have he : z.left = [] := List.length_eq_zero_iff.mp (hL.trans h0)
    simpa [Ribbon.write, Tape.write, he, h0] using (show z.rep t from ⟨hL, hf, hl, hr⟩)
  have he : z.left ≠ [] := fun h => h0 (by rw [← hL, h]; rfl)
  simp only [Ribbon.write, List.isEmpty_iff, he, ite_false, Tape.write, h0]
  refine ⟨hL, ?_, ?_, ?_⟩
  · simp [Tape.read]
  · intro i hi
    change i < t.head at hi
    change _ = Function.update t.cells t.head a (t.head - (i + 1))
    rw [Function.update_of_ne (by omega)]
    exact hl i hi
  · intro i
    change _ = Function.update t.cells t.head a (t.head + 1 + i)
    rw [Function.update_of_ne (by omega)]
    exact hr i

theorem Ribbon.rep_move {z : Ribbon} {t : Tape} (h : z.rep t) (d : Dir3) :
    (z.move d).rep (t.move d) := by
  cases d with
  | stay => exact h
  | right =>
    obtain ⟨hL, hf, hl, hr⟩ := h
    simp only [Ribbon.move, Tape.move, Ribbon.rep, Tape.read]
    refine ⟨by simp [hL], ?_, ?_, ?_⟩
    · simpa only [List.head?_eq_getElem?, Nat.add_zero] using hr 0
    · rintro (_|i) hi
      · simpa [Tape.read] using hf
      · simp only [List.getElem?_cons_succ]
        rw [hl i (by omega)]
        congr 1
        omega
    · intro i
      rw [List.getElem?_tail, hr]
      congr 1
      omega
  | left =>
    by_cases h0 : t.head = 0
    · have he : z.left = [] := List.length_eq_zero_iff.mp (h.1.trans h0)
      simpa [Ribbon.move, Tape.move, Ribbon.rep, Tape.read, he, h0] using h
    obtain ⟨hL, hf, hl, hr⟩ := h
    have he : z.left ≠ [] := fun h => h0 (by rw [← hL, h]; rfl)
    simp only [Ribbon.move, List.isEmpty_iff, he, ite_false, Tape.move, Ribbon.rep, Tape.read]
    refine ⟨by simp [hL], ?_, ?_, ?_⟩
    · rw [List.head?_eq_getElem?]
      exact hl 0 (by omega)
    · intro i hi
      rw [List.getElem?_tail, hl (i+1) (by omega)]
      congr 1
      omega
    · rintro (_|i)
      · simp [Nat.sub_add_cancel (show 1 ≤ t.head by omega)]
        exact hf
      · rw [List.getElem?_cons_succ, hr]
        congr 1
        omega

abbrev Track := Bool × Γ

def Ribbon.encode (xs : List Γ) (a : Γ) : Word := xs.map (fun b => decide (b = a))

def Ribbon.bits (z : Ribbon) (i : Track) : Word :=
  Ribbon.encode (if i.1 then z.right else z.left) i.2

def Ribbon.top (z : Ribbon) (i : Track) : Option Bool := (z.bits i).head?

def Ribbon.peek (f : Track → Option Bool) (r : Bool) : Γ :=
  if f (r, .zero) = some true then .zero else
  if f (r, .one) = some true then .one else
  if f (r, .start) = some true then .start else .blank

def Ribbon.next (f : Track → Option Bool) (a : Γ) : Dir3 → Γ
  | .stay => a
  | .left => if f (false, .zero) = none then a else Ribbon.peek f false
  | .right => Ribbon.peek f true

def Ribbon.op (f : Track → Option Bool) (a : Γ) (d : Dir3) (i : Track) : StackAction :=
  match d with
  | .stay => .keep
  | .left => if f (false, .zero) = none then .keep
             else if i.1 then .push (decide (a = i.2)) else .pop
  | .right => if i.1 then .pop else .push (decide (a = i.2))

def Ribbon.writable (f : Track → Option Bool) (x a : Γ) : Γ :=
  if f (false, .zero) = none then x else a

theorem Ribbon.peek_right (z : Ribbon) :
    Ribbon.peek z.top true = z.right.head?.getD .blank := by
  rcases z with ⟨l, x, _|⟨a,r⟩⟩
  · rfl
  · cases a <;> rfl

theorem Ribbon.next_eq (z : Ribbon) (d : Dir3) :
    Ribbon.next z.top z.focus d = (z.move d).focus := by
  cases d with
  | stay => rfl
  | right => exact z.peek_right
  | left =>
    rcases z with ⟨_|⟨a,l⟩, x, r⟩
    · rfl
    · cases a <;> rfl

theorem Ribbon.op_eq (z : Ribbon) (d : Dir3) (i : Track) :
    (Ribbon.op z.top z.focus d i).apply (z.bits i) = (z.move d).bits i := by
  rcases z with ⟨_|⟨a,l⟩, x, _|⟨b,r⟩⟩ <;>
    rcases i with ⟨_|_, k⟩ <;> cases d <;> rfl

theorem Ribbon.writable_eq (z : Ribbon) (a : Γ) :
    Ribbon.writable z.top z.focus a = (z.write a).focus := by
  rcases z with ⟨_|⟨b,l⟩, x, r⟩ <;> rfl

theorem Ribbon.bits_write (z : Ribbon) (a : Γ) :
    (z.write a).bits = z.bits := by
  unfold Ribbon.write
  split <;> rfl

end SantaClaus
