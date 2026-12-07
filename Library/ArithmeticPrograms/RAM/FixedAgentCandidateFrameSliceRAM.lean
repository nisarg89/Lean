import ArithmeticPrograms.RAM.SparseSelectedMinorWordInput
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Mathlib.Tactic

/-!
# Counted word slices for the fixed-agent candidate-frame machine

Candidate frames retain original rational words unchanged. Their
preparation and update routines can therefore copy literal word
intervals, without decoding and re-encoding every rational number.
This file supplies a fixed offset/count writer and a complete physical
length-prefixed word-array loader. Both are reused by the candidate
frame preparation and post-decision update.


-/

set_option autoImplicit false

namespace FairDivision.FE.CandidateFrameSliceRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Emit one word from the offset slice and advance its local cursor. -/
def writeStep (source : String) : Com :=
  .seq (.write (.get source
    (.add (.var "slice.start") (.var "slice.i"))))
    (.assign "slice.i" (.add (.var "slice.i") (.lit 1)))

/-- The finite syntax is independent of the slice's offset and length. -/
def writeSlice (source : String) : Com :=
  .seq (.assign "slice.i" (.lit 0))
    (.while (.lt (.var "slice.i") (.var "slice.count"))
      (writeStep source))

def Invariant (source : String) (xs O : List ℕ)
    (start count : ℕ) (ρ : Env) : Prop :=
  ρ.arrs source = xs ∧
  ρ.vars "slice.start" = start ∧
  ρ.vars "slice.count" = count ∧
  ρ.vars "slice.i" ≤ count ∧
  ρ.out = O ++ (xs.drop start).take (ρ.vars "slice.i")

/-- The one-step invariant is literal slice output in original order. -/
theorem writeStep_spec
    (B : ℕ) (source : String) (xs O : List ℕ)
    (start count : ℕ)
    (hEnd : start + count ≤ xs.length)
    (hEndB : start + count < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B
      (fun ρ => Invariant source xs O start count ρ ∧
        ρ.vars "slice.i" < count)
      (writeStep source)
      (fun ρ τ => Invariant source xs O start count τ ∧
        τ.vars "slice.i" = ρ.vars "slice.i" + 1)
      9 := by
  intro ρ ⟨⟨hArray, hStart, hCount, hLe, hOut⟩, hLt⟩
  let i := ρ.vars "slice.i"
  have hi : i < count := hLt
  have hiB : i < B := by omega
  have hStartB : start < B := by omega
  have hIndex : start + i < xs.length := by omega
  have hIndexB : start + i < B := by omega
  have hWordB : xs[start + i] < B :=
    hWords _ (List.getElem_mem hIndex)
  have hEvalIndex :
      (Expr.add (.var "slice.start") (.var "slice.i")).evalB B ρ =
        some (start + i) := by
    simpa [hStart, i, Bop.apply_add] using
      evalB_bin (op := .add)
        (evalB_var (B := B) (σ := ρ) (x := "slice.start")
          (by simpa [hStart] using hStartB))
        (evalB_var (B := B) (σ := ρ) (x := "slice.i") hiB)
        (by simpa [hStart, i, Bop.apply_add] using hIndexB)
  have hCell : (ρ.arrs source)[start + i]? =
      some xs[start + i] := by
    simp [hArray, hIndex]
  have hGet := evalB_get hEvalIndex hCell hWordB
  let υ : Env := { ρ with out := ρ.out ++ [xs[start + i]] }
  have hWrite : Run B
      (.write (.get source
        (.add (.var "slice.start") (.var "slice.i"))))
      ρ υ 5 := by
    simpa [υ, Expr.size] using Run.write hGet
  have hiNextB : i + 1 < B := by omega
  have hNext :
      (Expr.add (.var "slice.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
    simpa [υ, i, Bop.apply_add] using
      evalB_bin (op := .add)
        (evalB_var (B := B) (σ := υ) (x := "slice.i")
          (by simpa [υ, i] using hiB))
        (evalB_lit (B := B) (σ := υ) (by omega : 1 < B))
        (by simpa [υ, i, Bop.apply_add] using hiNextB)
  let τ := υ.setVar "slice.i" (i + 1)
  have hInc : Run B
      (.assign "slice.i" (.add (.var "slice.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using Run.assign (x := "slice.i") hNext
  have hiDrop : i < (xs.drop start).length := by
    simp only [List.length_drop]
    omega
  have hDropCell : (xs.drop start)[i] = xs[start + i] := by
    simp [List.getElem_drop, Nat.add_comm]
  have hTake : (xs.drop start).take (i + 1) =
      (xs.drop start).take i ++ [xs[start + i]] := by
    rw [List.take_succ_eq_append_getElem hiDrop, hDropCell]
  refine ⟨τ, by simpa [writeStep] using hWrite.seq hInc, ?_, ?_⟩
  · refine ⟨by simpa [τ, υ] using hArray,
      by simpa [τ, υ] using hStart,
      by simpa [τ, υ] using hCount,
      by simp [τ]; omega, ?_⟩
    simpa [τ, υ, hOut, hTake, i, List.append_assoc]
  · simp [τ, i]

/-- Literal slice emission costs at most thirteen instructions per
word, including its loop guard and cursor increment. -/
theorem writeSlice_spec
    (B : ℕ) (source : String) (xs : List ℕ)
    (start count : ℕ)
    (hEnd : start + count ≤ xs.length)
    (hEndB : start + count < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B
      (fun σ => σ.arrs source = xs ∧
        σ.vars "slice.start" = start ∧
        σ.vars "slice.count" = count)
      (writeSlice source)
      (fun σ τ =>
        τ.out = σ.out ++ (xs.drop start).take count ∧
        τ.arrs = σ.arrs ∧
        τ.vars "slice.start" = start ∧
        τ.vars "slice.count" = count)
      (13 * count + 6) := by
  intro σ ⟨hArray, hStart, hCount⟩
  let Inv := Invariant source xs σ.out start count
  have hStep := writeStep_spec B source xs σ.out
    start count hEnd hEndB hWords
  have hLe : ∀ ρ, Inv ρ → ρ.vars "slice.i" ≤ count :=
    fun _ h => h.2.2.2.1
  have hLimit : ∀ ρ, Inv ρ → ρ.vars "slice.count" = count :=
    fun _ h => h.2.2.1
  have hLoop := Spec.forRangeZero "slice.i" "slice.count"
    Inv count 9 (by omega) hLe hLimit hStep
  have hPre : Inv (σ.setVar "slice.i" 0) := by
    exact ⟨by simpa using hArray, by simpa using hStart,
      by simpa using hCount, by simp, by simp⟩
  obtain ⟨τ, hr, hInv, hCursor⟩ := hLoop σ hPre
  refine ⟨τ, by simpa [writeSlice] using hr, ?_,
    hr.frame_arrs_eqOn (by simp [writeSlice, writeStep, Com.warrs]),
    hInv.2.1, hInv.2.2.1⟩
  have h := hInv.2.2.2.2
  simpa [hCursor] using h

/-- Read the physical length prefix directly into the generic loader's
extent register, and load the entire logical word frame. -/
def loadFrame (source : String) : Com :=
  .seq (.read "minor.n") (sparseReadWordArray source)

/-- This loader needs no semantic decoding hypotheses at all. -/
theorem loadFrame_spec
    (B : ℕ) (source : String) (xs : List ℕ)
    (hLength : xs.length < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B
      (fun σ => σ.arrs source = List.replicate xs.length 0 ∧
        σ.inp = xs.length :: xs)
      (loadFrame source)
      (fun σ τ => τ.arrs source = xs ∧ τ.inp = [] ∧
        τ.out = σ.out ∧ τ.vars "minor.n" = xs.length)
      (12 * xs.length + 9) := by
  intro σ ⟨hZero, hInput⟩
  let υ : Env := { σ.setVar "minor.n" xs.length with inp := xs }
  have hRead : Run B (.read "minor.n") σ υ 1 := Run.read hInput
  obtain ⟨τ, hLoad, hArray, hInp, hCount, _⟩ :=
    (sparseReadWordArray_spec B source xs [] hLength hWords)
      υ ⟨by simpa [υ] using hZero, by simp [υ], by simp [υ]⟩
  have hClock : 1 + (12 * xs.length + 8) = 12 * xs.length + 9 := by omega
  refine ⟨τ, by simpa only [loadFrame, hClock] using hRead.seq hLoad,
    hArray, hInp, ?_, hCount⟩
  rw [hLoad.out_eq (by
    simp [sparseReadWordArray, sparseWordInputBody, Com.NoWrite]),
    hRead.out_eq (by simp [Com.NoWrite])]

end FairDivision.FE.CandidateFrameSliceRAM
