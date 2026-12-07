import Complexitylib.Tactic.PolyTime
import Mathlib.Tactic

/-!
# Actual FP loops with explicit protected state bounds

The loop retains an immutable unary cap and clips the work state after each
step. This gives polynomial time on every malformed input as well. On the
canonical states the application proves its literal state-size bound, so all
clipping disappears and the result is the exact unmodified iteration.

This is an application of Complexitylib's existing machine-based iteration
theorem, not an assumption that any bounded-looking Lean recursion is fast.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformBoundedLoop

open Complexity Complexity.Tactic.PolyTime

abbrev Word := List Bool

def protectedStep (step : Word → Word) (w : Word) : Word :=
  pair (pairFst w) ((step (pairSnd w)).take (pairFst w).length)

def initial (init : Word → Word) (cap : Word → ℕ) (z : Word) : Word :=
  pair (List.replicate (cap z) true) ((init z).take (cap z))

def run (step init : Word → Word) (count cap : Word → ℕ) (z : Word) : Word :=
  pairSnd ((protectedStep step)^[count z] (initial init cap z))

theorem protectedStep_mem_FP {step : Word → Word} (h : step ∈ FP) :
    protectedStep step ∈ FP := by
  exact mem_FP_pair Cobham.fstBlock_mem_FP
    (take_mem_FP (mem_FP_comp Cobham.sndBlock_mem_FP h)
      (UnaryFn.length Cobham.fstBlock_mem_FP))

theorem initial_mem_FP {init : Word → Word} {cap : Word → ℕ}
    (hi : init ∈ FP) (hc : UnaryFn cap) : initial init cap ∈ FP :=
  mem_FP_pair hc.mem_FP (take_mem_FP hi hc)

@[simp] theorem protectedStep_header (step : Word → Word) (h w : Word) :
    pairFst (protectedStep step (pair h w)) = h := by simp [protectedStep]

theorem iterate_header (step : Word → Word) (h w : Word) (n : ℕ) :
    pairFst ((protectedStep step)^[n] (pair h w)) = h := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [protectedStep, ih]

theorem iterate_length (step : Word → Word) (h w : Word) (hw : w.length ≤ h.length)
    (n : ℕ) : ((protectedStep step)^[n] (pair h w)).length ≤ 3 * h.length + 2 := by
  cases n with
  | zero => simp [pair_length]; omega
  | succ n =>
      rw [Function.iterate_succ_apply']
      simp only [protectedStep, pair_length, List.length_take,
        iterate_header step h w n]
      omega

/-- A total finite-state string loop with actual upstream FP evidence. -/
theorem run_mem_FP {step init : Word → Word} {count cap : Word → ℕ}
    (hs : step ∈ FP) (hi : init ∈ FP) (hn : UnaryFn count) (hc : UnaryFn cap) :
    run step init count cap ∈ FP := by
  have hWidth : (fun z => List.replicate (3 * cap z + 2) true) ∈ FP :=
    (((UnaryFn.const 3).mul hc).add (UnaryFn.const 2)).mem_FP
  have hIterate := iterate_mem_FP (protectedStep_mem_FP hs) (initial_mem_FP hi hc)
    hn.mem_FP hWidth (fun z n _ => by
      simpa only [initial, List.length_replicate] using
        iterate_length step (List.replicate (cap z) true) ((init z).take (cap z))
          (by simp) n)
  change (fun z : Word => pairSnd
    ((protectedStep step)^[count z] (initial init cap z))) ∈ FP
  simpa only [Function.comp_def, List.length_replicate] using
    mem_FP_comp hIterate Cobham.sndBlock_mem_FP

theorem iterate_exact (step : Word → Word) (cap : ℕ) (start : Word) (n : ℕ)
    (h : ∀ j ≤ n, (step^[j] start).length ≤ cap) :
    (protectedStep step)^[n] (pair (List.replicate cap true) start) =
      pair (List.replicate cap true) (step^[n] start) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih (fun j hj => h j (by omega))]
      simp only [protectedStep, pairFst_pair, pairSnd_pair, List.length_replicate]
      rw [List.take_of_length_le]
      · rw [Function.iterate_succ_apply']
      · simpa only [Function.iterate_succ_apply'] using h (n + 1) le_rfl

/-- Application-side invariant removes every protective truncation. -/
theorem run_exact (step init : Word → Word) (count cap : Word → ℕ) (z : Word)
    (h : ∀ j ≤ count z, (step^[j] (init z)).length ≤ cap z) :
    run step init count cap z = step^[count z] (init z) := by
  rw [run, initial, List.take_of_length_le (by simpa using h 0 (Nat.zero_le _)),
    iterate_exact step (cap z) (init z) (count z) h, pairSnd_pair]

end FairDivision.Optimization.UniformBoundedLoop
