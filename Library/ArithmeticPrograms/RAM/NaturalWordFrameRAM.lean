import Mathlib.Data.List.GetD
import ArithmeticPrograms.WordPrograms.NaturalWordFrame
import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Actual literal reader and frame-description interpreter

The command is fixed finite syntax. It first reads the entire physical word
frame. A finite guarded initializer copies the constant-index cells used by
its expressions into a zero-padded private header. Every later expression is
ordinary IMP arithmetic over that header and the immutable length register.
Thus a missing cell really produces zero without an out-of-bounds RAM read.
The writer copies every selected source interval with the existing counted
forward slice loop. No encoding or decoding routine is assumed.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.NaturalWordFrameRAM

open NaturalWordFrame
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE FairDivision.FE.CandidateFrameSliceRAM

abbrev FrameExpr := NaturalWordFrame.Expr

/-- The padded header is immutable once the initializer has finished. -/
def header (H : ℕ) (xs : List ℕ) : List ℕ :=
  arrOf H (fun i => xs.getD i 0)

def headerPrefix (H j : ℕ) (xs : List ℕ) : List ℕ :=
  arrOf H (fun i => if i < j then xs.getD i 0 else 0)

@[simp] theorem headerPrefix_zero (H : ℕ) (xs : List ℕ) :
    headerPrefix H 0 xs = List.replicate H 0 := by
  simp [headerPrefix, ← replicate_eq_arrOf]

theorem headerPrefix_full (H : ℕ) (xs : List ℕ) :
    headerPrefix H H xs = header H xs := by
  apply arrOf_congr
  intro i hi
  simp [headerPrefix, header, hi]

theorem headerPrefix_set (H j : ℕ) (xs : List ℕ) (hj : j < H) :
    (headerPrefix H j xs).set j (xs.getD j 0) = headerPrefix H (j + 1) xs := by
  rw [headerPrefix, set_arrOf]
  apply arrOf_congr
  intro i hi
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j
    · simp [hij, hlt, show i < j + 1 by omega]
    · simp [hij, hlt, show ¬ i < j + 1 by omega]

/-- One guarded fixed-index read; both branches write a real header cell. -/
def initializeCell (i : ℕ) : Com :=
  .ite (.lt (.lit i) (.var "minor.n"))
    (.store "word.header" (.lit i) (.get "word.frame" (.lit i)))
    (.store "word.header" (.lit i) (.lit 0))

def initializeHeader : ℕ → Com
  | 0 => .skip
  | j + 1 => .seq (initializeHeader j) (initializeCell j)

@[simp] theorem initializeHeader_wvars (j : ℕ) :
    (initializeHeader j).wvars = [] := by
  induction j with
  | zero => simp [initializeHeader, Com.wvars]
  | succ j ih => simp [initializeHeader, initializeCell, Com.wvars, ih]

theorem initializeHeader_source (j : ℕ) :
    "word.frame" ∉ (initializeHeader j).warrs := by
  induction j with
  | zero => simp [initializeHeader, Com.warrs]
  | succ j ih => simp [initializeHeader, initializeCell, Com.warrs, ih]

theorem initializeHeader_noWrite (j : ℕ) : (initializeHeader j).NoWrite := by
  induction j with
  | zero => simp [initializeHeader, Com.NoWrite]
  | succ j ih => simp [initializeHeader, initializeCell, Com.NoWrite, ih]

theorem initializeCell_spec (B H i : ℕ) (xs : List ℕ)
    (hi : i < H) (hH : H < B) (hLength : xs.length < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B (fun σ => σ.arrs "word.frame" = xs ∧
      σ.vars "minor.n" = xs.length ∧ (σ.arrs "word.header").length = H)
      (initializeCell i)
      (fun σ τ => τ = σ.setArr "word.header" i (xs.getD i 0)) 8 := by
  intro σ ⟨hA, hN, hHeader⟩
  have hiB : i < B := hi.trans hH
  have hLit := evalB_lit (B := B) (σ := σ) hiB
  have hLen : (Lax808846Proofs.Imp.Expr.var "minor.n").evalB B σ = some xs.length := by
    simpa only [hN] using evalB_var (B := B) (σ := σ) (x := "minor.n")
      (by simpa only [hN] using hLength)
  have hGuard := evalB_condLt hLit hLen
  have hSlot : i < (σ.arrs "word.header").length := by omega
  by_cases hIn : i < xs.length
  · have hCell : (σ.arrs "word.frame")[i]? = some xs[i] := by simp [hA, hIn]
    have hWord : xs[i] < B := hWords _ (List.getElem_mem hIn)
    have hGet := evalB_get hLit hCell hWord
    have hStore := Run.store hLit hGet hSlot
    have hTrue : (Cond.lt (.lit i) (.var "minor.n")).evalB B σ = some true := by
      simpa only [hIn, decide_true] using hGuard
    have hRun := Run.ite_true
      (d := .store "word.header" (.lit i) (.lit 0)) hTrue hStore
    refine ⟨σ.setArr "word.header" i xs[i], ?_, ?_⟩
    · simpa only [initializeCell, Cond.size, Lax808846Proofs.Imp.Expr.size] using hRun
    · change σ.setArr "word.header" i xs[i] =
        σ.setArr "word.header" i (xs.getD i 0)
      rw [List.getD_eq_getElem xs 0 hIn]
  · have hZero : 0 < B := by omega
    have hStore := Run.store hLit (evalB_lit (σ := σ) hZero) hSlot
    have hFalse : (Cond.lt (.lit i) (.var "minor.n")).evalB B σ = some false := by
      simpa only [hIn, decide_false] using hGuard
    have hRun := Run.ite_false
      (c := .store "word.header" (.lit i) (.get "word.frame" (.lit i))) hFalse hStore
    refine ⟨σ.setArr "word.header" i 0, ?_, ?_⟩
    · simpa only [initializeCell] using
        hRun.mono (K' := 8) (by
          simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]
          omega)
    · change σ.setArr "word.header" i 0 =
        σ.setArr "word.header" i (xs.getD i 0)
      rw [List.getD_eq_default xs 0 (by omega : xs.length ≤ i)]

/-- Finite unrolling, with a fixed-capacity zero array as its only workspace. -/
theorem initializeHeader_prefix_spec (B H j : ℕ) (xs : List ℕ)
    (hj : j ≤ H) (hH : H < B) (hLength : xs.length < B)
    (hWords : ∀ u ∈ xs, u < B) :
    Spec B (fun σ => σ.arrs "word.frame" = xs ∧
      σ.vars "minor.n" = xs.length ∧
      σ.arrs "word.header" = List.replicate H 0)
      (initializeHeader j)
      (fun σ τ => τ.arrs "word.header" = headerPrefix H j xs ∧
        τ.arrs "word.frame" = xs ∧ τ.vars "minor.n" = xs.length ∧
        τ.out = σ.out) (12 * j + 1) := by
  induction j with
  | zero =>
      intro σ ⟨hA, hN, hHeader⟩
      exact ⟨σ, Run.skip, by simpa using hHeader, hA, hN, rfl⟩
  | succ j ih =>
      intro σ hσ
      obtain ⟨υ, hInit, hHeader, hA, hN, hO⟩ :=
        ih (by omega) σ hσ
      obtain ⟨τ, hCell, hτ⟩ :=
        (initializeCell_spec B H j xs (by omega) hH hLength hWords) υ
          ⟨hA, hN, by simp [hHeader, headerPrefix]⟩
      refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
      · change Run B (.seq (initializeHeader j) (initializeCell j)) σ τ (12 * (j + 1) + 1)
        exact (hInit.seq hCell).mono (by omega)
      · simpa [hτ, hHeader] using headerPrefix_set H j xs (by omega)
      · simpa [hτ] using hA
      · simpa [hτ] using hN
      · simpa [hτ] using hO

/-- Every expression is translated directly to bounded IMP arithmetic. -/
def expression : FrameExpr → Lax808846Proofs.Imp.Expr
  | .cell i => .get "word.header" (.lit i)
  | .length => .var "minor.n"
  | .literal n => .lit n
  | .add e f => .add (expression e) (expression f)
  | .mul e f => .mul (expression e) (expression f)
  | .sub e f => .sub (expression e) (expression f)

def Data (H : ℕ) (xs : List ℕ) (σ : Env) : Prop :=
  σ.arrs "word.frame" = xs ∧ σ.arrs "word.header" = header H xs ∧
    σ.vars "minor.n" = xs.length

/-- The same width bound is used for all subexpressions, including those in
truncated differences. No cancellation is used to justify machine widths. -/
theorem expression_evalB (B H W : ℕ) (xs : List ℕ) (e : FrameExpr)
    (hCapacity : e.capacity ≤ H) (hWeight : e.weight ≤ W)
    (hH : H < B)
    (hSmall : ∀ f : FrameExpr, f.weight ≤ W → f.eval xs < B)
    {σ : Env} (hData : Data H xs σ) :
    (expression e).evalB B σ = some (e.eval xs) := by
  induction e with
  | cell i =>
      have hi : i < H := by simpa [NaturalWordFrame.Expr.capacity] using hCapacity
      have hiB : i < B := hi.trans hH
      apply evalB_get (evalB_lit hiB)
      · change (σ.arrs "word.header")[i]? = some (xs.getD i 0)
        rw [hData.2.1]
        exact getElem?_arrOf (fun j => xs.getD j 0) hi
      · exact hSmall (.cell i) hWeight
  | length =>
      simpa [expression, NaturalWordFrame.Expr.eval, hData.2.2] using
        (evalB_var (B := B) (σ := σ) (x := "minor.n")
          (by simpa only [hData.2.2, NaturalWordFrame.Expr.eval]
            using hSmall .length hWeight))
  | literal n => exact evalB_lit (hSmall (.literal n) hWeight)
  | add e f ihe ihf =>
      have heC : e.capacity ≤ H := (Nat.le_max_left _ _).trans hCapacity
      have hfC : f.capacity ≤ H := (Nat.le_max_right _ _).trans hCapacity
      have heW : e.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      have hfW : f.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      simpa [expression, NaturalWordFrame.Expr.eval] using
        evalB_bin (op := .add) (ihe heC heW) (ihf hfC hfW)
          (by simpa only [NaturalWordFrame.Expr.eval, Bop.apply]
            using hSmall (.add e f) hWeight)
  | mul e f ihe ihf =>
      have heC : e.capacity ≤ H := (Nat.le_max_left _ _).trans hCapacity
      have hfC : f.capacity ≤ H := (Nat.le_max_right _ _).trans hCapacity
      have heW : e.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      have hfW : f.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      simpa [expression, NaturalWordFrame.Expr.eval] using
        evalB_bin (op := .mul) (ihe heC heW) (ihf hfC hfW)
          (by simpa only [NaturalWordFrame.Expr.eval, Bop.apply]
            using hSmall (.mul e f) hWeight)
  | sub e f ihe ihf =>
      have heC : e.capacity ≤ H := (Nat.le_max_left _ _).trans hCapacity
      have hfC : f.capacity ≤ H := (Nat.le_max_right _ _).trans hCapacity
      have heW : e.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      have hfW : f.weight ≤ W := by simp only [NaturalWordFrame.Expr.weight] at hWeight; omega
      simpa [expression, NaturalWordFrame.Expr.eval] using
        evalB_bin (op := .sub) (ihe heC heW) (ihf hfC hfW)
          (by simpa only [NaturalWordFrame.Expr.eval, Bop.apply]
            using hSmall (.sub e f) hWeight)

/-- Slice offsets are evaluated before the existing forward writer starts. -/
def piece : Piece → Com
  | .emitWord e => .write (expression e)
  | .emitSlice first count =>
      .seq (.assign "slice.start" (expression first))
        (.seq (.assign "slice.count" (expression count)) (writeSlice "word.frame"))

def pieces : Plan → Com
  | [] => .skip
  | p :: ps => .seq (piece p) (pieces ps)

@[simp] theorem piece_warrs (p : Piece) : (piece p).warrs = [] := by
  cases p <;> simp [piece, writeSlice, writeStep, Com.warrs]

theorem piece_preserves_length (p : Piece) : "minor.n" ∉ (piece p).wvars := by
  cases p <;> simp [piece, writeSlice, writeStep, Com.wvars]

@[simp] theorem pieces_warrs (plan : Plan) : (pieces plan).warrs = [] := by
  induction plan with
  | nil => simp [pieces, Com.warrs]
  | cons p ps ih => simp [pieces, Com.warrs, ih]

theorem pieces_preserves_length (plan : Plan) : "minor.n" ∉ (pieces plan).wvars := by
  induction plan with
  | nil => simp [pieces, Com.wvars]
  | cons p ps ih => simp [pieces, Com.wvars, piece_preserves_length, ih]

theorem data_of_run {B H K : ℕ} {xs : List ℕ} {c : Com} {σ τ : Env}
    (hr : Run B c σ τ K) (hArrays : c.warrs = [])
    (hLength : "minor.n" ∉ c.wvars) (hData : Data H xs σ) : Data H xs τ := by
  have hA := hr.frame_arrs_eqOn hArrays
  have hN := hr.frame_var "minor.n" hLength
  exact ⟨by simpa [hA] using hData.1,
    by simpa [hA] using hData.2.1, by simpa [hN] using hData.2.2⟩

def pieceCost (xs : List ℕ) : Piece → ℕ
  | .emitWord e => 1 + (expression e).size
  | .emitSlice s n => (expression s).size + (expression n).size + 13 * n.eval xs + 8

def piecesCost (xs : List ℕ) : Plan → ℕ
  | [] => 1
  | p :: ps => pieceCost xs p + piecesCost xs ps

/-- Every literal slice is bounded by the physical source length. -/
theorem piece_spec (B H W : ℕ) (xs : List ℕ) (p : Piece)
    (hCap : p.capacity ≤ H) (hWeight : p.weight ≤ W) (hH : H < B)
    (hLength : xs.length < B) (hWords : ∀ u ∈ xs, u < B)
    (hSmall : ∀ f : FrameExpr, f.weight ≤ W → f.eval xs < B)
    (hValid : p.Valid xs) :
    Spec B (Data H xs) (piece p)
      (fun σ τ => Data H xs τ ∧ τ.out = σ.out ++ p.output xs)
      (pieceCost xs p) := by
  intro σ hData
  cases p with
  | emitWord e =>
      have hEval := expression_evalB B H W xs e hCap hWeight hH hSmall hData
      have hRun := Run.write hEval
      exact ⟨_, hRun, data_of_run hRun rfl (by simp [Com.wvars]) hData, rfl⟩
  | emitSlice first count =>
      have hFC : first.capacity ≤ H := (Nat.le_max_left _ _).trans hCap
      have hCC : count.capacity ≤ H := (Nat.le_max_right _ _).trans hCap
      have hFW : first.weight ≤ W := by simp only [Piece.weight] at hWeight; omega
      have hCW : count.weight ≤ W := by simp only [Piece.weight] at hWeight; omega
      have hFirst := expression_evalB B H W xs first hFC hFW hH hSmall hData
      let υ := σ.setVar "slice.start" (first.eval xs)
      have hSetFirst : Run B (.assign "slice.start" (expression first)) σ υ
          (1 + (expression first).size) := Run.assign hFirst
      have hDataυ : Data H xs υ := data_of_run hSetFirst (by simp [Com.warrs])
        (by simp [Com.wvars]) hData
      have hCount := expression_evalB B H W xs count hCC hCW hH hSmall hDataυ
      let ρ := υ.setVar "slice.count" (count.eval xs)
      have hSetCount : Run B (.assign "slice.count" (expression count)) υ ρ
          (1 + (expression count).size) := Run.assign hCount
      have hDataρ := data_of_run hSetCount (by simp [Com.warrs])
        (by simp [Com.wvars]) hDataυ
      have hEnd : first.eval xs + count.eval xs ≤ xs.length := hValid
      obtain ⟨τ, hSlice, hOut, _, _, _⟩ :=
        (writeSlice_spec B "word.frame" xs (first.eval xs) (count.eval xs)
          hEnd (hEnd.trans_lt hLength) hWords) ρ
          ⟨hDataρ.1, by simp [ρ, υ], by simp [ρ]⟩
      have hRun : Run B (piece (.emitSlice first count)) σ τ
          (pieceCost xs (.emitSlice first count)) := by
        have hClock : (1 + (expression first).size) +
            ((1 + (expression count).size) + (13 * count.eval xs + 6)) ≤
            (expression first).size + (expression count).size +
              13 * count.eval xs + 8 := by omega
        exact (hSetFirst.seq (hSetCount.seq hSlice)).mono hClock
      exact ⟨τ, hRun, data_of_run hRun (by simp) (piece_preserves_length _) hData,
        by simpa [ρ, υ, Piece.output] using hOut⟩

/-- Sequential piece output is exactly the declarative frame, in source order. -/
theorem pieces_spec (B H W : ℕ) (xs : List ℕ) (plan : Plan)
    (hCap : ∀ p ∈ plan, p.capacity ≤ H)
    (hWeight : ∀ p ∈ plan, p.weight ≤ W) (hH : H < B)
    (hLength : xs.length < B) (hWords : ∀ u ∈ xs, u < B)
    (hSmall : ∀ f : FrameExpr, f.weight ≤ W → f.eval xs < B)
    (hValid : Valid xs plan) :
    Spec B (Data H xs) (pieces plan)
      (fun σ τ => Data H xs τ ∧ τ.out = σ.out ++ output plan xs)
      (piecesCost xs plan) := by
  induction plan with
  | nil =>
      intro σ hData
      exact ⟨σ, Run.skip, hData, by simp⟩
  | cons p ps ih =>
      intro σ hData
      obtain ⟨υ, hFirst, hDυ, hOυ⟩ :=
        (piece_spec B H W xs p (hCap p (by simp)) (hWeight p (by simp))
          hH hLength hWords hSmall ((valid_cons xs p ps).mp hValid).1) σ hData
      obtain ⟨τ, hRest, hDτ, hOτ⟩ :=
        (ih (fun q hq => hCap q (by simp [hq]))
          (fun q hq => hWeight q (by simp [hq]))
          ((valid_cons xs p ps).mp hValid).2) υ hDυ
      exact ⟨τ, by simpa [pieces, piecesCost] using hFirst.seq hRest,
        hDτ, by simp [hOτ, hOυ, List.append_assoc]⟩

/-- Workspace extents are determined by the literal source length and the
fixed expression syntax, and every RAM cell begins at zero. -/
def extent (plan : Plan) (xs : List ℕ) (name : String) : ℕ :=
  if name = "word.frame" then xs.length
  else if name = "word.header" then capacity plan else 0

def program (plan : Plan) : Com :=
  .seq (loadFrame "word.frame")
    (.seq (initializeHeader (capacity plan)) (pieces plan))

def programCost (plan : Plan) (xs : List ℕ) : ℕ :=
  12 * xs.length + 9 + (12 * capacity plan + 1) + piecesCost xs plan

/-- Complete zero-memory reader and writer correctness. The machine premises
are explicit here and are discharged uniformly in `NaturalWordFrameTM2`. -/
theorem program_spec (B : ℕ) (plan : Plan) (xs : List ℕ)
    (hH : capacity plan < B) (hLength : xs.length < B)
    (hWords : ∀ u ∈ xs, u < B)
    (hSmall : ∀ e : FrameExpr, e.weight ≤ weight plan → e.eval xs < B)
    (hValid : Valid xs plan) :
    Spec B (fun σ => σ = initEnv (extent plan xs) (xs.length :: xs))
      (program plan) (fun _ τ => τ.out = output plan xs)
      (programCost plan xs) := by
  intro σ hInit
  obtain ⟨υ, hLoad, hAυ, _, hOυ, hNυ⟩ :=
    (loadFrame_spec B "word.frame" xs hLength hWords) σ
      ⟨by simp [hInit, initEnv, extent], by simp [hInit, initEnv]⟩
  have hHeaderυ : υ.arrs "word.header" = List.replicate (capacity plan) 0 := by
    rw [hLoad.frame_arr "word.header" (by decide), hInit]
    simp [initEnv, extent]
  obtain ⟨ρ, hHeader, hHρ, hAρ, hNρ, hOρ⟩ :=
    (initializeHeader_prefix_spec B (capacity plan) (capacity plan) xs
      le_rfl hH hLength hWords) υ ⟨hAυ, hNυ, hHeaderυ⟩
  have hDataρ : Data (capacity plan) xs ρ :=
    ⟨hAρ, hHρ.trans (headerPrefix_full _ _), hNρ⟩
  obtain ⟨τ, hWrite, _, hOut⟩ :=
    (pieces_spec B (capacity plan) (weight plan) xs plan
      (fun _ hp => piece_capacity_le hp) (fun _ hp => piece_weight_le hp)
      hH hLength hWords hSmall hValid) ρ hDataρ
  refine ⟨τ, ?_, ?_⟩
  · unfold program programCost
    exact (hLoad.seq (hHeader.seq hWrite)).mono (by omega)
  · change τ.out = output plan xs
    rw [hOut, hOρ, hOυ, hInit]
    simp [initEnv]

/-- The instruction coefficient depends only on the fixed description. -/
def pieceSlope : Piece → ℕ
  | .emitWord e => 1 + (expression e).size
  | .emitSlice s n => (expression s).size + (expression n).size + 21

def slope (plan : Plan) : ℕ := 1 + (plan.map pieceSlope).sum

theorem pieceCost_le (xs : List ℕ) (p : Piece) (hValid : p.Valid xs) :
    pieceCost xs p ≤ pieceSlope p * (xs.length + 1) := by
  cases p with
  | emitWord e => simp only [pieceCost, pieceSlope]; nlinarith
  | emitSlice s n =>
      have hEnd : s.eval xs + n.eval xs ≤ xs.length := hValid
      simp only [pieceCost, pieceSlope]
      nlinarith

theorem piecesCost_le (xs : List ℕ) (plan : Plan) (hValid : Valid xs plan) :
    piecesCost xs plan ≤ slope plan * (xs.length + 1) := by
  induction plan with
  | nil => simp [piecesCost, slope]
  | cons p ps ih =>
      have hV := (valid_cons xs p ps).mp hValid
      have hFirst := pieceCost_le xs p hV.1
      have hRest := ih hV.2
      simp only [piecesCost, slope, List.map_cons, List.sum_cons] at *
      nlinarith

end FairDivision.Optimization.NaturalWordFrameRAM
