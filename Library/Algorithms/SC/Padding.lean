import Algorithms.SC.Retain
import Algorithms.SC.Search
import Algorithms.SC.Compose
import Complexitylib.Mathlib.NatBits

/-! Output-sensitive unary expansion and exponential padding directly on the
finite stack machine. Every transfer and every emitted bit is charged. -/
noncomputable section
namespace SantaClaus

private inductive BinStack where
  | src | rev | acc | tmp
  deriving DecidableEq

private instance : Fintype BinStack :=
  ⟨{.src,.rev,.acc,.tmp}, by intro i; cases i <;> simp⟩

private inductive BinPhase where
  | load | read | double | again | restore | emit
  deriving DecidableEq

private instance : Fintype BinPhase :=
  ⟨{.load,.read,.double,.again,.restore,.emit}, by intro i; cases i <;> simp⟩

private def store4 {α : Type} (a b c d : α) : BinStack → α
  | .src => a
  | .rev => b
  | .acc => c
  | .tmp => d

private def expansion (exponential : Bool) : FiniteProgram BinPhase BinStack where
  input := .src
  start := .load
  step q top :=
    match q with
    | .load => match top .src with
      | some b => (some .load, store4 .pop (.push (if exponential then false else b)) .keep .keep, none)
      | none => (some .read, store4 .keep .keep (if exponential then .push true else .keep) .keep, none)
    | .read => match top .rev with
      | some b => (some .double, store4 .keep .pop .keep (if b then .push true else .keep), none)
      | none => (some .emit, store4 .keep .keep .keep .keep, none)
    | .double => match top .acc with
      | some _ => (some .again, store4 .keep .keep .pop (.push true), none)
      | none => (some .restore, store4 .keep .keep .keep .keep, none)
    | .again => (some .double, store4 .keep .keep .keep (.push true), none)
    | .restore => match top .tmp with
      | some _ => (some .restore, store4 .keep .keep (.push true) .pop, none)
      | none => (some .read, store4 .keep .keep .keep .keep, none)
    | .emit => match top .acc with
      | some _ => (some .emit, store4 .keep .keep .pop .keep, some true)
      | none => (none, store4 .keep .keep .keep .keep, none)

def decodeUnary := (expansion false).compile
def exponentialPad := (expansion true).compile
def padMachine (M : Machine) := retain (compose (compose M decodeUnary) exponentialPad)

private abbrev units (n : ℕ) := List.replicate n true

private theorem binStep {e : Bool} {q : BinPhase} {u q' r s out tmp result t}
    {a b c d : StackAction} {v : Option Bool}
    (hh : (expansion e).step q (fun i => (store4 (α := Word) u r s tmp i).head?) =
      (q', store4 a b c d, v))
    (hr : (expansion e).Done q' (store4 (a.apply u) (b.apply r) (c.apply s) (d.apply tmp))
      (v.toList ++ out) result t) :
    (expansion e).Done (some q) (store4 u r s tmp) out result (t+1) := by
  apply FiniteProgram.Done.step
  simp only [FiniteProgram.transition,hh]
  convert hr using 1
  funext i
  cases i <;> rfl

private theorem binEmit (e : Bool) (n m : ℕ) :
    (expansion e).Done (some .emit) (store4 [] [] (units n) [])
      (units m) (units (n+m)) (n+1) := by
  induction n generalizing m with
  | zero =>
    apply FiniteProgram.Done.step
    apply FiniteProgram.Done.halt
    simp [FiniteProgram.transition, expansion, store4, units]
  | succ n ih =>
    rw [units, List.replicate_succ]
    apply binStep (q' := some .emit) (a := .keep) (b := .keep) (c := .pop) (d := .keep)
      (v := some true) rfl
    have h := ih (m+1)
    rw [show n+(m+1) = n+1+m by omega] at h
    simpa [units, List.replicate_succ, StackAction.apply] using h

private theorem binRestore {e : Bool} {r y : Word} {t : ℕ} (m n : ℕ)
    (h : (expansion e).Done (some .read) (store4 [] r (units (m+n)) []) [] y t) :
    (expansion e).Done (some .restore) (store4 [] r (units m) (units n)) [] y (t+1+n) := by
  induction n generalizing m with
  | zero =>
    apply binStep (q' := some .read) (a := .keep) (b := .keep) (c := .keep) (d := .keep)
      (v := none) rfl
    exact h
  | succ n ih =>
    rw [show units (n+1) = true :: units n from List.replicate_succ]
    apply binStep (q' := some .restore) (a := .keep) (b := .keep) (c := .push true)
      (d := .pop) (v := none) rfl
    have h' := ih (m+1) (by rwa [show m+1+n = m+(n+1) by omega])
    simpa [units,List.replicate_succ, StackAction.apply] using h'

private theorem binDouble {e : Bool} {r y : Word} {t : ℕ} (m n : ℕ)
    (h : (expansion e).Done (some .restore) (store4 [] r [] (units (m+2*n))) [] y t) :
    (expansion e).Done (some .double) (store4 [] r (units n) (units m)) [] y (t+1+2*n) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    apply binStep (q' := some .restore) (a := .keep) (b := .keep) (c := .keep) (d := .keep)
      (v := none) rfl
    simpa [StackAction.apply, units] using h
  | succ n ih =>
    rw [show units (n+1) = true :: units n from List.replicate_succ, Nat.mul_succ]
    apply binStep (q' := some .again) (a := .keep) (b := .keep) (c := .pop) (d := .push true)
      (v := none) rfl
    apply binStep (q' := some .double) (a := .keep) (b := .keep) (c := .keep) (d := .push true)
      (v := none) rfl
    have h' := ih (m+2) (by rwa [show m+2+2*n = m+2*(n+1) by omega])
    simpa [units,List.replicate_succ, StackAction.apply] using h'

private def valAt (e : Bool) (w : Word) := if e then 2^w.length else Nat.fromBitsLE w
private def digitAt (e b : Bool) := if e then false else b

private theorem valAt_cons (e b : Bool) (w : Word) :
    valAt e (b :: w) = (if digitAt e b then 1 else 0) + 2 * valAt e w := by
  cases e <;> simp [valAt, digitAt, Nat.fromBitsLE_cons, pow_succ, Nat.mul_comm]

private theorem valAt_mono (e : Bool) (u w : Word) : valAt e w ≤ valAt e (u ++ w) := by
  induction u with
  | nil => exact le_rfl
  | cons b u ih =>
    rw [List.cons_append,valAt_cons]
    omega

private theorem binRead (e : Bool) (u w : Word) :
    (expansion e).Done (some .read)
      (store4 [] (u.reverse.map (digitAt e)) (units (valAt e w)) [])
      [] (units (valAt e (u ++ w))) (5*valAt e (u ++ w)+3*u.length+2-4*valAt e w) := by
  induction u using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.length_nil]
    rw [show 5*valAt e w + 3*0+2-4*valAt e w = valAt e w + 1 + 1 by omega]
    apply binStep (q' := some .emit) (a := .keep) (b := .keep) (c := .keep) (d := .keep)
      (v := none) rfl
    exact binEmit e (valAt e w) 0
  | append_singleton u b ih =>
    let m := if digitAt e b then 1 else 0
    let n := valAt e w
    let r := u.reverse.map (digitAt e)
    let s := valAt e (u ++ b :: w)
    let t := 5*s + 3*u.length + 2 - 4*valAt e (b :: w)
    have hv : valAt e (b :: w) = m + 2*n := valAt_cons _ _ _
    have hm : m + 2*n ≤ s := hv ▸ valAt_mono e u (b::w)
    have h0 : (expansion e).Done (some .read) (store4 [] r (units (0+(m+2*n))) [])
        [] (units s) t := by
      rw [Nat.zero_add, ← hv]
      exact ih (b::w)
    have h1 := binRestore 0 (m+2*n) h0
    have h2 := binDouble m n h1
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    apply FiniteProgram.Done.weaken (t := t+1+(m+2*n)+1+2*n+1)
    · apply binStep (q' := some .double) (a := .keep) (b := .pop) (c := .keep)
        (d := if digitAt e b then .push true else .keep) (v := none) rfl
      have hh : (if digitAt e b then StackAction.push true else .keep).apply [] = units m := by
        unfold m
        cases digitAt e b <;> rfl
      rw [hh]
      exact h2
    · change _ ≤ 5*s+3*(u.length+1)+2-4*n
      unfold t
      omega

private theorem binLoad {e : Bool} {y : Word} {t : ℕ} (u r : Word)
    (h : (expansion e).Done (some .read)
      (store4 [] (u.reverse.map (digitAt e) ++ r) (units (valAt e [])) []) [] y t) :
    (expansion e).Done (some .load) (store4 u r [] []) [] y (t+1+u.length) := by
  induction u generalizing r with
  | nil =>
    apply binStep (q' := some .read) (a := .keep) (b := .keep)
      (c := if e then .push true else .keep) (d := .keep) (v := none) rfl
    cases e <;> exact h
  | cons b u ih =>
    rw [List.length_cons]
    apply binStep (q' := some .load) (a := .pop) (b := .push (digitAt e b))
      (c := .keep) (d := .keep) (v := none) rfl
    exact ih _ (by simpa [StackAction.apply] using h)

private theorem expansion_runs (e : Bool) (w : Word) :
    Runs (expansion e).compile w (units (valAt e w))
      ((5*valAt e w + 4*w.length + 3 : ℕ) : ℝ) := by
  have h := binRead e w []
  rw [List.append_nil] at h
  have k := binLoad (e := e) (y := units (valAt e w))
    (t := 5*valAt e w+3*w.length+2-4*valAt e []) w [] (by simpa using h)
  apply (expansion e).runs
  have hinit : (fun i => if i = (expansion e).input then w else []) =
      store4 w [] [] [] := by funext i; cases i <;> rfl
  rw [hinit]
  exact k.weaken (by omega)

theorem decodeUnary_runs (w : Word) :
    Runs decodeUnary w (List.replicate (Nat.fromBitsLE w) true)
      (5 * (Nat.fromBitsLE w : ℝ) + 4 * w.length + 3) := by
  simpa [decodeUnary,units,valAt] using expansion_runs false w

theorem decodeUnary_bits (n : ℕ) :
    Runs decodeUnary (natBits n) (List.replicate n true)
      (5 * (n : ℝ) + 4 * (natBits n).length + 3) := by
  simpa [natBits, Nat.fromBitsLE_bits] using decodeUnary_runs (natBits n)

theorem exponentialPad_runs (w : Word) :
    Runs exponentialPad w (List.replicate (2^w.length) true)
      (5 * (2 : ℝ)^w.length + 4 * w.length + 3) := by
  simpa [exponentialPad,units,valAt] using expansion_runs true w

theorem Runs.padEncoded {M : Machine} {x : Word} {H : ℕ} {T : ℝ}
    (h : Runs M x (natBits H) T) :
    Runs (padMachine M) x (frame x ++ List.replicate (2^H) true)
      (6*T + 3*x.length + 32*(2 : ℝ)^H + 20) := by
  have p := exponentialPad_runs (List.replicate H true)
  simp only [List.length_replicate] at p
  have full := ((h.comp (decodeUnary_bits H)).comp p).retain
  apply full.mono
  simp only [List.length_replicate]
  have hH : (H : ℝ) ≤ (2 : ℝ)^H := by exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
  have hw := h.length_le
  linarith [show (0 : ℝ) ≤ H by positivity]

end SantaClaus
