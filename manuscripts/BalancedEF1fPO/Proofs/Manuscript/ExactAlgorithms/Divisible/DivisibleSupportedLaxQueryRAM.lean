import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportedLaxNumericCode
import FairDivision.Computation.Optimization.Convexity.ImpCommandList
import ArithmeticPrograms.WordPrograms.FixedBlockWordSlices
import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM

/-!
# Literal divisible feasibility query writer

All dimensions and support decisions are read from the input word.
Each coefficient is a literal or one signed copy of a rational source
triple. This command never enumerates assignments on a tied face.
-/

set_option autoImplicit false

namespace FairDivision.FE.DivisibleSupportedLaxQueryRAM

open DivisibleSupportedLaxProgram DivisibleSupportedLaxNumericCode
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open FairDivision.Optimization
open SpernerCommonLPClassifierRAM (commands)

abbrev frameArray : String := "div.input"

def rem (x y : Expr) : Expr := .sub x (.mul y (.div x y))

def literal (kind : ℕ) : Com := .assign "div.kind" (.lit kind)

def bankEntry (index negative : Expr) : Com := commands
  [.assign "div.kind" (.lit 3), .assign "div.bank" index,
    .assign "div.negative" negative]

def prepare : Com := commands
  [.assign "div.n" (.get frameArray (.lit 0)),
    .assign "div.m" (.get frameArray (.lit 1)),
    .assign "div.N" (.mul (.var "div.n") (.var "div.m")),
    .assign "div.afterCol" (.add (.var "div.N") (.mul (.lit 2) (.var "div.m"))),
    .assign "div.afterRow" (.add (.var "div.afterCol") (.mul (.lit 2) (.var "div.n"))),
    .assign "div.afterEnvy" (.add (.var "div.afterRow") (.mul (.var "div.n") (.var "div.n"))),
    .assign "div.R" (.add (.var "div.afterEnvy") (.var "div.N")),
    .assign "div.matrixCount" (.mul (.var "div.R") (.var "div.N")),
    .assign "div.entries" (.add (.add (.var "div.matrixCount") (.var "div.R")) (.var "div.N")),
    .assign "div.maskStart" (.add (.lit 5) (.mul (.lit 3) (.var "div.N")))]

def envy : Com := commands
  [.assign "div.e" (.sub (.var "div.r") (.var "div.afterRow")),
    .assign "div.i" (.div (.var "div.e") (.var "div.n")),
    .assign "div.j" (rem (.var "div.e") (.var "div.n")),
    .ite (.eq (.var "div.i") (.var "div.j")) (literal 0)
      (.ite (.eq (.var "div.ci") (.var "div.i"))
        (bankEntry (.add (.mul (.var "div.i") (.var "div.m")) (.var "div.cg")) (.lit 1))
        (.ite (.eq (.var "div.ci") (.var "div.j"))
          (bankEntry (.add (.mul (.var "div.i") (.var "div.m")) (.var "div.cg")) (.lit 0))
          (literal 0)))]

def supported : Com :=
  .ite (.eq (.var "div.c") (.sub (.var "div.r") (.var "div.afterEnvy")))
    (.ite (.eq (.get frameArray (.add (.var "div.maskStart") (.var "div.c"))) (.lit 0))
      (literal 1) (literal 0)) (literal 0)

def classifyMatrix : Com := commands
  [.assign "div.r" (.div (.var "div.t") (.var "div.N")),
    .assign "div.c" (rem (.var "div.t") (.var "div.N")),
    .assign "div.ci" (.div (.var "div.c") (.var "div.m")),
    .assign "div.cg" (rem (.var "div.c") (.var "div.m")),
    .ite (.lt (.var "div.r") (.var "div.N"))
      (.ite (.eq (.var "div.c") (.var "div.r")) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.add (.var "div.N") (.var "div.m")))
      (.ite (.eq (.var "div.cg") (.sub (.var "div.r") (.var "div.N"))) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterCol"))
      (.ite (.eq (.var "div.cg") (.sub (.var "div.r") (.add (.var "div.N") (.var "div.m"))))
        (literal 1) (literal 0))
    (.ite (.lt (.var "div.r") (.add (.var "div.afterCol") (.var "div.n")))
      (.ite (.eq (.var "div.ci") (.sub (.var "div.r") (.var "div.afterCol"))) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterRow"))
      (.ite (.eq (.var "div.ci") (.sub (.var "div.r") (.add (.var "div.afterCol") (.var "div.n"))))
        (literal 1) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterEnvy")) envy supported)))))]

def classifyRhs : Com := commands
  [.assign "div.r" (.sub (.var "div.t") (.var "div.matrixCount")),
    .ite (.lt (.var "div.r") (.var "div.N")) (literal 0)
    (.ite (.lt (.var "div.r") (.add (.var "div.N") (.var "div.m"))) (literal 2)
    (.ite (.lt (.var "div.r") (.var "div.afterCol")) (literal 1)
    (.ite (.lt (.var "div.r") (.add (.var "div.afterCol") (.var "div.n")))
      (bankEntry (.var "div.N") (.lit 1))
    (.ite (.lt (.var "div.r") (.var "div.afterRow"))
      (bankEntry (.var "div.N") (.lit 0)) (literal 0)))))]

def classify : Com :=
  .ite (.lt (.var "div.t") (.var "div.matrixCount")) classifyMatrix
    (.ite (.lt (.var "div.t") (.add (.var "div.matrixCount") (.var "div.R")))
      classifyRhs (literal 0))

def triple (s u d : ℕ) : Com := commands [.write (.lit s), .write (.lit u), .write (.lit d)]

def emitBank : Com := commands
  [.assign "div.raw" (.add (.lit 2) (.mul (.lit 3) (.var "div.bank"))),
    .assign "div.sign" (.get frameArray (.var "div.raw")),
    .assign "div.num" (.get frameArray (.add (.var "div.raw") (.lit 1))),
    .assign "div.den" (.get frameArray (.add (.var "div.raw") (.lit 2))),
    .ite (.eq (.var "div.negative") (.lit 1))
      (.ite (.lt (.lit 0) (.var "div.num"))
        (.assign "div.sign" (.sub (.lit 1) (.var "div.sign"))) .skip) .skip,
    .write (.var "div.sign"), .write (.var "div.num"), .write (.var "div.den")]

def emit : Com := .ite (.eq (.var "div.kind") (.lit 0)) (triple 0 0 1)
  (.ite (.eq (.var "div.kind") (.lit 1)) (triple 0 1 1)
    (.ite (.eq (.var "div.kind") (.lit 2)) (triple 1 1 1) emitBank))

def body : Com := commands [classify, emit, .assign "div.t" (.add (.var "div.t") (.lit 1))]

def program : Com := commands
  [CandidateFrameSliceRAM.loadFrame frameArray, prepare,
    .write (.var "div.R"), .write (.var "div.N"), .assign "div.t" (.lit 0),
    .while (.lt (.var "div.t") (.var "div.entries")) body]

def extent (a : Input) (name : String) := if name = frameArray then (words a).length else 0

def entries (a : Input) := rowCount a * columnCount a + rowCount a + columnCount a

def numericBound (a : Input) := ((words a).length + entries a + a.n + a.m + 20) ^ 3

def cost (a : Input) := 12 * (words a).length + 2000 * entries a + 300

def Context (a : Input) (σ : Env) : Prop :=
  σ.arrs frameArray = words a ∧ σ.vars "div.n" = a.n ∧ σ.vars "div.m" = a.m ∧
  σ.vars "div.N" = columnCount a ∧ σ.vars "div.afterCol" = afterColumns a.n a.m ∧
  σ.vars "div.afterRow" = afterRows a.n a.m ∧ σ.vars "div.afterEnvy" = afterEnvy a.n a.m ∧
  σ.vars "div.R" = rowCount a ∧ σ.vars "div.matrixCount" = rowCount a * columnCount a ∧
  σ.vars "div.entries" = entries a ∧ σ.vars "div.maskStart" = 5 + 3 * columnCount a

/-- Registers describing the immutable request, separated from scratch
registers so code emission does not repeatedly unfold the whole LP context. -/
private def contextFields : List String :=
  ["div.n", "div.m", "div.N", "div.afterCol", "div.afterRow", "div.afterEnvy",
    "div.R", "div.matrixCount", "div.entries", "div.maskStart"]

private theorem context_frame {a : Input} {B K : ℕ} {c : Com} {σ τ : Env}
    (hr : Run B c σ τ K) (hArray : frameArray ∉ c.warrs)
    (hVars : ∀ name ∈ contextFields, name ∉ c.wvars)
    (hContext : Context a σ) : Context a τ := by
  rcases hContext with ⟨ha, hn, hm, hN, hc, hrw, he, hR, hM, hE, hs⟩
  refine ⟨(hr.frame_arr _ hArray).trans ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hr.frame_var "div.n" (hVars _ (by simp [contextFields]))).trans hn
  · exact (hr.frame_var "div.m" (hVars _ (by simp [contextFields]))).trans hm
  · exact (hr.frame_var "div.N" (hVars _ (by simp [contextFields]))).trans hN
  · exact (hr.frame_var "div.afterCol" (hVars _ (by simp [contextFields]))).trans hc
  · exact (hr.frame_var "div.afterRow" (hVars _ (by simp [contextFields]))).trans hrw
  · exact (hr.frame_var "div.afterEnvy" (hVars _ (by simp [contextFields]))).trans he
  · exact (hr.frame_var "div.R" (hVars _ (by simp [contextFields]))).trans hR
  · exact (hr.frame_var "div.matrixCount" (hVars _ (by simp [contextFields]))).trans hM
  · exact (hr.frame_var "div.entries" (hVars _ (by simp [contextFields]))).trans hE
  · exact (hr.frame_var "div.maskStart" (hVars _ (by simp [contextFields]))).trans hs

theorem mask_getD (a : Input) (c : ℕ) (hc : c < columnCount a) :
    (words a).getD (5 + 3 * columnCount a + c) 0 = (mask a).getD c 0 := by
  have hPrefix : ([a.n, a.m] ++
      Lax109476Proofs.WordDecoding.encodeRows a.values ++ encodeRational (mass a)).length =
      5 + 3 * columnCount a := by
    simp [columnCount, Lax109476Proofs.WordDecoding.encodeRows_length,
      encodeRational, Nat.mul_assoc]
    omega
  rw [words, List.getD_append_right _ _ _ _ (by rw [hPrefix]; omega), hPrefix]
  simp only [Nat.add_sub_cancel_left]

/-- The matrix and RHS commands are verified separately.  Their replies
contain only the three numeric code fields, so no LP interpretation is
expanded during bounded symbolic execution. -/
private def Classified (code : ComparisonLaxNumericCode) (τ : Env) : Prop :=
  τ.vars "div.kind" = code.kind ∧
    (code.kind = 3 → τ.vars "div.bank" = code.bankIndex ∧
      τ.vars "div.negative" = code.negative)

private theorem literal_classified_spec (B k : ℕ) (hk : k < B) (h3 : k ≠ 3) :
    Spec B (fun _ => True) (literal k)
      (fun _ τ => Classified ⟨k, 0, 0⟩ τ) 2 := by
  intro σ _
  refine ⟨σ.setVar "div.kind" k, Run.assign (evalB_lit hk), ?_⟩
  simp [Classified, Env.setVar, h3]

/-- Only the three envy-index assignments and their two signed replies.
This small phase is independent of the six outer matrix-row tests. -/
private theorem envy_classified_spec (a : Input) (B r c : ℕ)
    (hB : numericBound a < B) (hr : r < afterEnvy a.n a.m)
    (hc : c < columnCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.r" = r ∧
      σ.vars "div.ci" = c / a.m ∧ σ.vars "div.cg" = c % a.m) envy
      (fun _ τ => Classified
        (let e := r - afterRows a.n a.m
         let i := e / a.n
         let j := e % a.n
         if i = j then zero else if c / a.m = i then source (i * a.m + c % a.m) 1
         else if c / a.m = j then source (i * a.m + c % a.m) 0 else zero) τ) 100 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hnB : a.n < B := by dsimp only [S] at hSB; omega
  have hmB : a.m < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hRowB : rowCount a < B := by dsimp only [entries] at hEntry; omega
  have hAfter : afterEnvy a.n a.m < B := by
    dsimp only [afterEnvy, afterRows, afterColumns, rowCount, columnCount] at *
    omega
  have hRows : afterRows a.n a.m < B := by dsimp only [afterEnvy] at hAfter; omega
  have hrB : r < B := hr.trans hAfter
  have hOffsetB : r - afterRows a.n a.m < B := (Nat.sub_le _ _).trans_lt hrB
  have hOffset : r - afterRows a.n a.m < a.n * a.n := by
    have hPos := Nat.mul_pos a.positive a.positive
    dsimp only [afterEnvy] at hr
    omega
  have hi : (r - afterRows a.n a.m) / a.n < a.n :=
    (Nat.div_lt_iff_lt_mul a.positive).2 hOffset
  have hj := Nat.mod_lt (r - afterRows a.n a.m) a.positive
  have hg := Nat.mod_lt c a.nonempty
  have hDivC : c / a.m < B := (Nat.div_le_self _ _).trans_lt
    (hc.trans (by dsimp only [entries] at hEntry; omega))
  have hIndex : ((r - afterRows a.n a.m) / a.n) * a.m + c % a.m < columnCount a := by
    have hMul := Nat.mul_le_mul_right a.m (Nat.succ_le_of_lt hi)
    dsimp only [columnCount]
    nlinarith
  have hColumnB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hIndexB := hIndex.trans hColumnB
  have hProductB : a.n * ((r - afterRows a.n a.m) / a.n) < B := by
    simpa only [Nat.mul_comm] using
      (Nat.div_mul_le_self (r - afterRows a.n a.m) a.n).trans_lt hOffsetB
  have hRem : (r - afterRows a.n a.m) -
      a.n * ((r - afterRows a.n a.m) / a.n) =
      (r - afterRows a.n a.m) % a.n := Nat.mod_eq_sub_mul_div.symm
  intro σ ⟨hCtx, hR, hCI, hCG⟩
  rcases hCtx with ⟨hArray, hnσ, hmσ, hNσ, hcσ, hrσ, heσ, hRσ, hMσ, hEσ, hsσ⟩
  clear hB hSB S
  dsimp only [envy, literal, bankEntry, commands, List.foldr_cons,
    List.foldr_nil, rem, Classified]
  run_vcg
  all_goals simp_all [vars_setVar, arrs_setVar, hRem,
    zero, source, Bop.apply_add, Bop.apply_sub, Bop.apply_mul, Bop.apply_div]
  all_goals first | omega | nlinarith

private theorem supported_classified_spec (a : Input) (B r c : ℕ)
    (hB : numericBound a < B) (hr : r < rowCount a) (hc : c < columnCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.r" = r ∧ σ.vars "div.c" = c) supported
      (fun _ τ => Classified
        (if c = r - afterEnvy a.n a.m then
          if (mask a).getD c 0 = 0 then one else zero else zero) τ) 50 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hLength : (words a).length < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hColumnB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hcB := hc.trans hColumnB
  have hMaskAddress : 5 + 3 * columnCount a + c < (words a).length := by
    rw [words_length]
    dsimp only [columnCount] at hc ⊢
    nlinarith
  have hMaskValue : (mask a).getD c 0 ≤ 1 := by
    rw [List.getD_eq_getElem _ _ (by simpa only [mask, List.length_ofFn] using hc)]
    simp only [mask, List.getElem_ofFn]
    split_ifs <;> omega
  have hMaskCell := mask_getD a c hc
  have hAfterB : afterEnvy a.n a.m < B := by
    have hRow : rowCount a < B := by dsimp only [entries] at hEntry; omega
    dsimp only [afterEnvy, afterRows, afterColumns, rowCount, columnCount] at *
    omega
  intro σ ⟨hCtx, hR, hC⟩
  rcases hCtx with ⟨hArray, hnσ, hmσ, hNσ, hcσ, hrσ, heσ, hRσ, hMσ, hEσ, hsσ⟩
  have hrB : r < B := by
    have hRow : rowCount a < B := by dsimp only [entries] at hEntry; omega
    exact hr.trans hRow
  clear hB hSB S
  dsimp only [supported, literal, Classified]
  run_vcg
  all_goals simp_all [vars_setVar, arrs_setVar, zero, one, hMaskCell]
  all_goals omega

/-- The exact matrix tail, from an already computed row/column pair.
Every outer guard is evaluated once; branch composition uses Run's
conditional rules and never symbolically executes an untaken branch. -/
private theorem matrixChoice_spec (a : Input) (B r c : ℕ)
    (hB : numericBound a < B) (hr : r < rowCount a) (hc : c < columnCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.r" = r ∧ σ.vars "div.c" = c ∧
      σ.vars "div.ci" = c / a.m ∧ σ.vars "div.cg" = c % a.m)
      (.ite (.lt (.var "div.r") (.var "div.N"))
      (.ite (.eq (.var "div.c") (.var "div.r")) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.add (.var "div.N") (.var "div.m")))
      (.ite (.eq (.var "div.cg") (.sub (.var "div.r") (.var "div.N"))) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterCol"))
      (.ite (.eq (.var "div.cg") (.sub (.var "div.r") (.add (.var "div.N") (.var "div.m"))))
        (literal 1) (literal 0))
    (.ite (.lt (.var "div.r") (.add (.var "div.afterCol") (.var "div.n")))
      (.ite (.eq (.var "div.ci") (.sub (.var "div.r") (.var "div.afterCol"))) (literal 2) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterRow"))
      (.ite (.eq (.var "div.ci") (.sub (.var "div.r") (.add (.var "div.afterCol") (.var "div.n"))))
        (literal 1) (literal 0))
    (.ite (.lt (.var "div.r") (.var "div.afterEnvy")) envy supported))))))
      (fun _ τ => Classified (matrix a.n a.m (mask a) r c) τ) 200 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hnB : a.n < B := by dsimp only [S] at hSB; omega
  have hmB : a.m < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hRowB : rowCount a < B := by dsimp only [entries] at hEntry; omega
  have hColumnB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hrB := hr.trans hRowB
  have hcB := hc.trans hColumnB
  have hAfterB : afterEnvy a.n a.m < B := by
    dsimp only [afterEnvy, afterRows, afterColumns, rowCount, columnCount] at *
    omega
  have hRowsB : afterRows a.n a.m < B := by dsimp only [afterEnvy] at hAfterB; omega
  have hACNB : afterColumns a.n a.m + a.n < B := by
    dsimp only [afterRows] at hRowsB; omega
  have hACB : afterColumns a.n a.m < B := by omega
  have hNMB : columnCount a + a.m < B := by
    dsimp only [afterColumns, columnCount] at hACB ⊢
    omega
  have hCIB : c / a.m < B := (Nat.div_le_self _ _).trans_lt hcB
  have hCGB : c % a.m < B := (Nat.mod_lt c a.nonempty).trans hmB
  intro σ ⟨hCtx, hR, hC, hCI, hCG⟩
  rcases hCtx with ⟨hArray, hnσ, hmσ, hNσ, hcσ, hrσ, heσ, hRσ, hMσ, hEσ, hsσ⟩
  have hCtx : Context a σ := ⟨hArray, hnσ, hmσ, hNσ, hcσ, hrσ, heσ, hRσ, hMσ, hEσ, hsσ⟩
  have eR : (Expr.var "div.r").evalB B σ = some r := by
    simpa only [hR] using (evalB_var (B := B) (σ := σ) (x := "div.r") (by omega))
  have eC : (Expr.var "div.c").evalB B σ = some c := by
    simpa only [hC] using (evalB_var (B := B) (σ := σ) (x := "div.c") (by omega))
  have eCI : (Expr.var "div.ci").evalB B σ = some (c / a.m) := by
    simpa only [hCI] using (evalB_var (B := B) (σ := σ) (x := "div.ci") (by omega))
  have eCG : (Expr.var "div.cg").evalB B σ = some (c % a.m) := by
    simpa only [hCG] using (evalB_var (B := B) (σ := σ) (x := "div.cg") (by omega))
  have eN : (Expr.var "div.N").evalB B σ = some (columnCount a) := by
    simpa only [hNσ] using (evalB_var (B := B) (σ := σ) (x := "div.N") (by omega))
  have en : (Expr.var "div.n").evalB B σ = some a.n := by
    simpa only [hnσ] using (evalB_var (B := B) (σ := σ) (x := "div.n") (by omega))
  have em : (Expr.var "div.m").evalB B σ = some a.m := by
    simpa only [hmσ] using (evalB_var (B := B) (σ := σ) (x := "div.m") (by omega))
  have eAC : (Expr.var "div.afterCol").evalB B σ = some (afterColumns a.n a.m) := by
    simpa only [hcσ] using (evalB_var (B := B) (σ := σ) (x := "div.afterCol") (by omega))
  have eAR : (Expr.var "div.afterRow").evalB B σ = some (afterRows a.n a.m) := by
    simpa only [hrσ] using (evalB_var (B := B) (σ := σ) (x := "div.afterRow") (by omega))
  have eAE : (Expr.var "div.afterEnvy").evalB B σ = some (afterEnvy a.n a.m) := by
    simpa only [heσ] using (evalB_var (B := B) (σ := σ) (x := "div.afterEnvy") (by omega))
  have eNM : (Expr.add (.var "div.N") (.var "div.m")).evalB B σ =
      some (columnCount a + a.m) := evalB_bin eN em hNMB
  have eACN : (Expr.add (.var "div.afterCol") (.var "div.n")).evalB B σ =
      some (afterColumns a.n a.m + a.n) := evalB_bin eAC en hACNB
  have eSubN : (Expr.sub (.var "div.r") (.var "div.N")).evalB B σ =
      some (r - columnCount a) := evalB_bin eR eN (by simpa using (Nat.sub_le r _).trans_lt hrB)
  have eSubNM : (Expr.sub (.var "div.r") (.add (.var "div.N") (.var "div.m"))).evalB B σ =
      some (r - (columnCount a + a.m)) :=
    evalB_bin eR eNM (by simpa using (Nat.sub_le r _).trans_lt hrB)
  have eSubAC : (Expr.sub (.var "div.r") (.var "div.afterCol")).evalB B σ =
      some (r - afterColumns a.n a.m) :=
    evalB_bin eR eAC (by simpa using (Nat.sub_le r _).trans_lt hrB)
  have eSubACN : (Expr.sub (.var "div.r") (.add (.var "div.afterCol") (.var "div.n"))).evalB B σ =
      some (r - (afterColumns a.n a.m + a.n)) :=
    evalB_bin eR eACN (by simpa using (Nat.sub_le r _).trans_lt hrB)
  have test0 := evalB_condLt eR eN
  have test1 := evalB_condLt eR eNM
  have test2 := evalB_condLt eR eAC
  have test3 := evalB_condLt eR eACN
  have test4 := evalB_condLt eR eAR
  have test5 := evalB_condLt eR eAE
  have eq0 := evalB_condEq eC eR
  have eq1 := evalB_condEq eCG eSubN
  have eq2 := evalB_condEq eCG eSubNM
  have eq3 := evalB_condEq eCI eSubAC
  have eq4 := evalB_condEq eCI eSubACN
  have hZero := literal_classified_spec B 0 (by omega) (by decide) σ trivial
  have hOne := literal_classified_spec B 1 (by omega) (by decide) σ trivial
  have hMinus := literal_classified_spec B 2 (by omega) (by decide) σ trivial
  have hEnvy (h : r < afterEnvy a.n a.m) :=
    envy_classified_spec a B r c hB h hc σ ⟨hCtx, hR, hCI, hCG⟩
  have hSupported := supported_classified_spec a B r c hB hr hc σ ⟨hCtx, hR, hC⟩
  by_cases h0 : r < a.n * a.m
  · by_cases he0 : c = r
    · obtain ⟨τ, hRun, hReply⟩ := hMinus
      refine ⟨τ, (show Run B _ σ τ 10 from ?_).mono (by decide), ?_⟩
      · exact (Run.ite_true (by simpa only [columnCount, h0, decide_true] using test0)
          (Run.ite_true (by simpa only [columnCount, Bool.beq_eq_decide_eq, he0, decide_true] using eq0)
          hRun))
      · simpa only [matrix, if_pos h0, if_pos he0, minusOne] using hReply
    · obtain ⟨τ, hRun, hReply⟩ := hZero
      refine ⟨τ, (show Run B _ σ τ 10 from ?_).mono (by decide), ?_⟩
      · exact (Run.ite_true (by simpa only [columnCount, h0, decide_true] using test0)
          (Run.ite_false (by simpa only [columnCount, Bool.beq_eq_decide_eq, he0, decide_false] using eq0)
          hRun))
      · simpa only [matrix, if_pos h0, if_neg he0, zero] using hReply
  · by_cases h1 : r < a.n * a.m + a.m
    · by_cases he1 : c % a.m = r - a.n * a.m
      · obtain ⟨τ, hRun, hReply⟩ := hMinus
        refine ⟨τ, (show Run B _ σ τ 18 from ?_).mono (by decide), ?_⟩
        · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
            (Run.ite_true (by simpa only [columnCount, h1, decide_true] using test1)
            (Run.ite_true (by simpa only [columnCount, Bool.beq_eq_decide_eq, he1, decide_true] using eq1)
            hRun)))
        · simpa only [matrix, if_neg h0, if_pos h1, if_pos he1, minusOne] using hReply
      · obtain ⟨τ, hRun, hReply⟩ := hZero
        refine ⟨τ, (show Run B _ σ τ 18 from ?_).mono (by decide), ?_⟩
        · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
            (Run.ite_true (by simpa only [columnCount, h1, decide_true] using test1)
            (Run.ite_false (by simpa only [columnCount, Bool.beq_eq_decide_eq, he1, decide_false] using eq1)
            hRun)))
        · simpa only [matrix, if_neg h0, if_pos h1, if_neg he1, zero] using hReply
    · by_cases h2 : r < afterColumns a.n a.m
      · by_cases he2 : c % a.m = r - (a.n * a.m + a.m)
        · obtain ⟨τ, hRun, hReply⟩ := hOne
          refine ⟨τ, (show Run B _ σ τ 24 from ?_).mono (by decide), ?_⟩
          · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
              (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
              (Run.ite_true (by simpa only [columnCount, h2, decide_true] using test2)
              (Run.ite_true (by simpa only [columnCount, Bool.beq_eq_decide_eq, he2, decide_true] using eq2)
              hRun))))
          · simpa only [matrix, if_neg h0, if_neg h1, if_pos h2, if_pos he2, one] using hReply
        · obtain ⟨τ, hRun, hReply⟩ := hZero
          refine ⟨τ, (show Run B _ σ τ 24 from ?_).mono (by decide), ?_⟩
          · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
              (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
              (Run.ite_true (by simpa only [columnCount, h2, decide_true] using test2)
              (Run.ite_false (by simpa only [columnCount, Bool.beq_eq_decide_eq, he2, decide_false] using eq2)
              hRun))))
          · simpa only [matrix, if_neg h0, if_neg h1, if_pos h2, if_neg he2, zero] using hReply
      · by_cases h3 : r < afterColumns a.n a.m + a.n
        · by_cases he3 : c / a.m = r - afterColumns a.n a.m
          · obtain ⟨τ, hRun, hReply⟩ := hMinus
            refine ⟨τ, (show Run B _ σ τ 28 from ?_).mono (by decide), ?_⟩
            · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                (Run.ite_true (by simpa only [columnCount, h3, decide_true] using test3)
                (Run.ite_true (by simpa only [columnCount, Bool.beq_eq_decide_eq, he3, decide_true] using eq3)
                hRun)))))
            · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_pos he3, minusOne] using hReply
          · obtain ⟨τ, hRun, hReply⟩ := hZero
            refine ⟨τ, (show Run B _ σ τ 28 from ?_).mono (by decide), ?_⟩
            · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                (Run.ite_true (by simpa only [columnCount, h3, decide_true] using test3)
                (Run.ite_false (by simpa only [columnCount, Bool.beq_eq_decide_eq, he3, decide_false] using eq3)
                hRun)))))
            · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg he3, zero] using hReply
        · by_cases h4 : r < afterRows a.n a.m
          · by_cases he4 : c / a.m = r - (afterColumns a.n a.m + a.n)
            · obtain ⟨τ, hRun, hReply⟩ := hOne
              refine ⟨τ, (show Run B _ σ τ 34 from ?_).mono (by decide), ?_⟩
              · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                  (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                  (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                  (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                  (Run.ite_true (by simpa only [columnCount, h4, decide_true] using test4)
                  (Run.ite_true (by simpa only [columnCount, Bool.beq_eq_decide_eq, he4, decide_true] using eq4)
                  hRun))))))
              · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos he4, one] using hReply
            · obtain ⟨τ, hRun, hReply⟩ := hZero
              refine ⟨τ, (show Run B _ σ τ 34 from ?_).mono (by decide), ?_⟩
              · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                  (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                  (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                  (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                  (Run.ite_true (by simpa only [columnCount, h4, decide_true] using test4)
                  (Run.ite_false (by simpa only [columnCount, Bool.beq_eq_decide_eq, he4, decide_false] using eq4)
                  hRun))))))
              · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg he4, zero] using hReply
          · by_cases h5 : r < afterEnvy a.n a.m
            · obtain ⟨τ, hRun, hReply⟩ := hEnvy h5
              refine ⟨τ, (show Run B _ σ τ 128 from ?_).mono (by decide), ?_⟩
              · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                  (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                  (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                  (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                  (Run.ite_false (by simpa only [columnCount, h4, decide_false] using test4)
                  (Run.ite_true (by simpa only [columnCount, h5, decide_true] using test5)
                  hRun))))))
              · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] using hReply
            · obtain ⟨τ, hRun, hReply⟩ := hSupported
              refine ⟨τ, (show Run B _ σ τ 78 from ?_).mono (by decide), ?_⟩
              · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                  (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                  (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                  (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                  (Run.ite_false (by simpa only [columnCount, h4, decide_false] using test4)
                  (Run.ite_false (by simpa only [columnCount, h5, decide_false] using test5)
                  hRun))))))
              · simpa only [matrix, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5] using hReply

/-- Four bounded arithmetic assignments followed by the proved scalar
matrix choice.  The request command and final 1800 clock are unchanged. -/
private theorem classifyMatrix_spec (a : Input) (B t : ℕ)
    (hB : numericBound a < B) (hMatrix : t < rowCount a * columnCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.t" = t) classifyMatrix
      (fun _ τ => Classified
        (matrix a.n a.m (mask a) (t / columnCount a) (t % columnCount a)) τ) 1790 := by
  let r := t / columnCount a
  let c := t % columnCount a
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hNB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hmB : a.m < B := by dsimp only [S] at hSB; omega
  have htB : t < B := by dsimp only [entries] at hEntry; omega
  have hN : 0 < columnCount a := Nat.mul_pos a.positive a.nonempty
  have hr : r < rowCount a := (Nat.div_lt_iff_lt_mul hN).2 hMatrix
  have hc : c < columnCount a := Nat.mod_lt t hN
  have hrB : r < B := (Nat.div_le_self _ _).trans_lt htB
  have hcB := hc.trans hNB
  have hCIB : c / a.m < B := (Nat.div_le_self _ _).trans_lt hcB
  have hCGB : c % a.m < B := (Nat.mod_lt c a.nonempty).trans hmB
  have hMulN : columnCount a * r < B := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_le_self t (columnCount a)).trans_lt htB
  have hMulM : a.m * (c / a.m) < B := by
    simpa only [Nat.mul_comm] using (Nat.div_mul_le_self c a.m).trans_lt hcB
  have hRemN : t - columnCount a * r = c := Nat.mod_eq_sub_mul_div.symm
  have hRemM : c - a.m * (c / a.m) = c % a.m := Nat.mod_eq_sub_mul_div.symm
  intro σ ⟨hCtx, hT⟩
  have hNσ := hCtx.2.2.2.1
  have hmσ := hCtx.2.2.1
  let σ1 := σ.setVar "div.r" r
  let σ2 := σ1.setVar "div.c" c
  let σ3 := σ2.setVar "div.ci" (c / a.m)
  let σ4 := σ3.setVar "div.cg" (c % a.m)
  have ev (ρ : Env) (name : String) (v : ℕ) (heq : ρ.vars name = v) (hv : v < B) :
      (Expr.var name).evalB B ρ = some v := by
    simpa only [heq] using (evalB_var (B := B) (σ := ρ) (x := name) (by omega))
  have r1 : Run B (.assign "div.r" (.div (.var "div.t") (.var "div.N"))) σ σ1 4 := by
    exact Run.assign (evalB_bin (ev σ _ _ hT htB) (ev σ _ _ hNσ hNB) hrB)
  have et1 := ev σ1 "div.t" t (by simp [σ1, Env.setVar, hT]) htB
  have eN1 := ev σ1 "div.N" (columnCount a) (by simp [σ1, Env.setVar, hNσ]) hNB
  have er1 : (Expr.div (.var "div.t") (.var "div.N")).evalB B σ1 = some r :=
    evalB_bin et1 eN1 hrB
  have emul1 := evalB_bin (op := .mul) eN1 er1 hMulN
  have erem1 := evalB_bin (op := .sub) et1 emul1 (by
    simpa only [Bop.apply_sub, Bop.apply_mul, hRemN] using hcB)
  have r2 : Run B (.assign "div.c" (rem (.var "div.t") (.var "div.N"))) σ1 σ2 8 := by
    apply Run.assign
    simpa only [rem, Bop.apply_sub, Bop.apply_mul, hRemN] using erem1
  have ec2 := ev σ2 "div.c" c (by simp [σ2, Env.setVar]) hcB
  have em2 := ev σ2 "div.m" a.m (by simp [σ2, σ1, Env.setVar, hmσ]) hmB
  have r3 : Run B (.assign "div.ci" (.div (.var "div.c") (.var "div.m"))) σ2 σ3 4 :=
    Run.assign (evalB_bin ec2 em2 hCIB)
  have ec3 := ev σ3 "div.c" c (by simp [σ3, σ2, Env.setVar]) hcB
  have em3 := ev σ3 "div.m" a.m (by simp [σ3, σ2, σ1, Env.setVar, hmσ]) hmB
  have eci3 : (Expr.div (.var "div.c") (.var "div.m")).evalB B σ3 = some (c / a.m) :=
    evalB_bin ec3 em3 hCIB
  have emul3 := evalB_bin (op := .mul) em3 eci3 hMulM
  have erem3 := evalB_bin (op := .sub) ec3 emul3 (by
    simpa only [Bop.apply_sub, Bop.apply_mul, hRemM] using hCGB)
  have r4 : Run B (.assign "div.cg" (rem (.var "div.c") (.var "div.m"))) σ3 σ4 8 := by
    apply Run.assign
    simpa only [rem, Bop.apply_sub, Bop.apply_mul, hRemM] using erem3
  have hCtx4 : Context a σ4 := by
    simpa [Context, σ4, σ3, σ2, σ1, Env.setVar] using hCtx
  obtain ⟨τ, hChoice, hReply⟩ := matrixChoice_spec a B r c hB hr hc σ4
    ⟨hCtx4, by simp [σ4, σ3, σ2, σ1, Env.setVar],
      by simp [σ4, σ3, σ2, Env.setVar], by simp [σ4, σ3, Env.setVar],
      by simp [σ4, Env.setVar]⟩
  refine ⟨τ, ?_, hReply⟩
  simpa only [classifyMatrix, commands, List.foldr_cons, List.foldr_nil] using
    (r1.seq (r2.seq (r3.seq (r4.seq (hChoice.seq Run.skip))))).mono (by decide)

/-- The RHS uses only one signed copy of the already encoded mass.
This three-assignment leaf has its literal seven-step clock. -/
private theorem mass_classified_spec (a : Input) (B negative : ℕ)
    (hB : numericBound a < B) (hNegative : negative < B) :
    Spec B (Context a) (bankEntry (.var "div.N") (.lit negative))
      (fun _ τ => Classified (source (columnCount a) negative) τ) 7 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 3 < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hColumnB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  intro σ hCtx
  have hN := hCtx.2.2.2.1
  clear hB hSB S hCtx
  dsimp only [bankEntry, commands, List.foldr_cons, List.foldr_nil, Classified, source]
  run_vcg
  all_goals simp_all [vars_setVar]

private theorem rhsChoice_spec (a : Input) (B r : ℕ)
    (hB : numericBound a < B) (hr : r < rowCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.r" = r)
      (.ite (.lt (.var "div.r") (.var "div.N")) (literal 0)
    (.ite (.lt (.var "div.r") (.add (.var "div.N") (.var "div.m"))) (literal 2)
    (.ite (.lt (.var "div.r") (.var "div.afterCol")) (literal 1)
    (.ite (.lt (.var "div.r") (.add (.var "div.afterCol") (.var "div.n")))
      (bankEntry (.var "div.N") (.lit 1))
    (.ite (.lt (.var "div.r") (.var "div.afterRow"))
      (bankEntry (.var "div.N") (.lit 0)) (literal 0))))))
      (fun _ τ => Classified (rhs a.n a.m r) τ) 100 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hnB : a.n < B := by dsimp only [S] at hSB; omega
  have hmB : a.m < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hRowB : rowCount a < B := by dsimp only [entries] at hEntry; omega
  have hColumnB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hrB := hr.trans hRowB
  have hRowsB : afterRows a.n a.m < B := by
    dsimp only [afterRows, afterColumns, rowCount, columnCount] at *
    omega
  have hACNB : afterColumns a.n a.m + a.n < B := by
    dsimp only [afterRows] at hRowsB; omega
  have hACB : afterColumns a.n a.m < B := by omega
  have hNMB : columnCount a + a.m < B := by
    dsimp only [afterColumns, columnCount] at hACB ⊢
    omega
  intro σ ⟨hCtx, hR⟩
  have hNσ := hCtx.2.2.2.1
  have hnσ := hCtx.2.1
  have hmσ := hCtx.2.2.1
  have hcσ := hCtx.2.2.2.2.1
  have hrσ := hCtx.2.2.2.2.2.1
  have eR : (Expr.var "div.r").evalB B σ = some r := by
    simpa only [hR] using (evalB_var (B := B) (σ := σ) (x := "div.r") (by omega))
  have eN : (Expr.var "div.N").evalB B σ = some (columnCount a) := by
    simpa only [hNσ] using (evalB_var (B := B) (σ := σ) (x := "div.N") (by omega))
  have en : (Expr.var "div.n").evalB B σ = some a.n := by
    simpa only [hnσ] using (evalB_var (B := B) (σ := σ) (x := "div.n") (by omega))
  have em : (Expr.var "div.m").evalB B σ = some a.m := by
    simpa only [hmσ] using (evalB_var (B := B) (σ := σ) (x := "div.m") (by omega))
  have eAC : (Expr.var "div.afterCol").evalB B σ = some (afterColumns a.n a.m) := by
    simpa only [hcσ] using (evalB_var (B := B) (σ := σ) (x := "div.afterCol") (by omega))
  have eAR : (Expr.var "div.afterRow").evalB B σ = some (afterRows a.n a.m) := by
    simpa only [hrσ] using (evalB_var (B := B) (σ := σ) (x := "div.afterRow") (by omega))
  have eNM : (Expr.add (.var "div.N") (.var "div.m")).evalB B σ =
      some (columnCount a + a.m) := evalB_bin eN em hNMB
  have eACN : (Expr.add (.var "div.afterCol") (.var "div.n")).evalB B σ =
      some (afterColumns a.n a.m + a.n) := evalB_bin eAC en hACNB
  have test0 := evalB_condLt eR eN
  have test1 := evalB_condLt eR eNM
  have test2 := evalB_condLt eR eAC
  have test3 := evalB_condLt eR eACN
  have test4 := evalB_condLt eR eAR
  have hZero := literal_classified_spec B 0 (by omega) (by decide) σ trivial
  have hOne := literal_classified_spec B 1 (by omega) (by decide) σ trivial
  have hMinus := literal_classified_spec B 2 (by omega) (by decide) σ trivial
  have hMass1 := mass_classified_spec a B 1 hB (by omega) σ hCtx
  have hMass0 := mass_classified_spec a B 0 hB (by omega) σ hCtx
  by_cases h0 : r < a.n * a.m
  · obtain ⟨τ, hRun, hReply⟩ := hZero
    refine ⟨τ, (show Run B _ σ τ 6 from ?_).mono (by decide), ?_⟩
    · exact (Run.ite_true (by simpa only [columnCount, h0, decide_true] using test0)
        hRun)
    · simpa only [rhs, if_pos h0, zero] using hReply
  · by_cases h1 : r < a.n * a.m + a.m
    · obtain ⟨τ, hRun, hReply⟩ := hMinus
      refine ⟨τ, (show Run B _ σ τ 12 from ?_).mono (by decide), ?_⟩
      · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
          (Run.ite_true (by simpa only [columnCount, h1, decide_true] using test1)
          hRun))
      · simpa only [rhs, if_neg h0, if_pos h1, minusOne] using hReply
    · by_cases h2 : r < afterColumns a.n a.m
      · obtain ⟨τ, hRun, hReply⟩ := hOne
        refine ⟨τ, (show Run B _ σ τ 16 from ?_).mono (by decide), ?_⟩
        · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
            (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
            (Run.ite_true (by simpa only [columnCount, h2, decide_true] using test2)
            hRun)))
        · simpa only [rhs, if_neg h0, if_neg h1, if_pos h2, one] using hReply
      · by_cases h3 : r < afterColumns a.n a.m + a.n
        · obtain ⟨τ, hRun, hReply⟩ := hMass1
          refine ⟨τ, (show Run B _ σ τ 27 from ?_).mono (by decide), ?_⟩
          · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
              (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
              (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
              (Run.ite_true (by simpa only [columnCount, h3, decide_true] using test3)
              hRun))))
          · simpa only [rhs, if_neg h0, if_neg h1, if_neg h2, if_pos h3, source, columnCount] using hReply
        · by_cases h4 : r < afterRows a.n a.m
          · obtain ⟨τ, hRun, hReply⟩ := hMass0
            refine ⟨τ, (show Run B _ σ τ 31 from ?_).mono (by decide), ?_⟩
            · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                (Run.ite_true (by simpa only [columnCount, h4, decide_true] using test4)
                hRun)))))
            · simpa only [rhs, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, source, columnCount] using hReply
          · obtain ⟨τ, hRun, hReply⟩ := hZero
            refine ⟨τ, (show Run B _ σ τ 26 from ?_).mono (by decide), ?_⟩
            · exact (Run.ite_false (by simpa only [columnCount, h0, decide_false] using test0)
                (Run.ite_false (by simpa only [columnCount, h1, decide_false] using test1)
                (Run.ite_false (by simpa only [columnCount, h2, decide_false] using test2)
                (Run.ite_false (by simpa only [columnCount, h3, decide_false] using test3)
                (Run.ite_false (by simpa only [columnCount, h4, decide_false] using test4)
                hRun)))))
            · simpa only [rhs, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, zero] using hReply

private theorem classifyRhs_spec (a : Input) (B t : ℕ)
    (hB : numericBound a < B)
    (ht : t < rowCount a * columnCount a + rowCount a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.t" = t) classifyRhs
      (fun _ τ => Classified (rhs a.n a.m (t - rowCount a * columnCount a)) τ) 1790 := by
  let r := t - rowCount a * columnCount a
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have htB : t < B := by dsimp only [entries] at hEntry; omega
  have hMatrixB : rowCount a * columnCount a < B := by
    dsimp only [entries] at hEntry; omega
  have hRpos : 0 < rowCount a := by
    have hN : 0 < a.n * a.m := Nat.mul_pos a.positive a.nonempty
    dsimp only [rowCount]
    omega
  have hr : r < rowCount a := by dsimp only [r]; omega
  have hrB : r < B := (Nat.sub_le _ _).trans_lt htB
  intro σ ⟨hCtx, hT⟩
  have hM := hCtx.2.2.2.2.2.2.2.2.1
  have et : (Expr.var "div.t").evalB B σ = some t := by
    simpa only [hT] using (evalB_var (B := B) (σ := σ) (x := "div.t") (by omega))
  have eM : (Expr.var "div.matrixCount").evalB B σ =
      some (rowCount a * columnCount a) := by
    simpa only [hM] using (evalB_var (B := B) (σ := σ) (x := "div.matrixCount") (by omega))
  let ρ := σ.setVar "div.r" r
  have hHeader : Run B (.assign "div.r"
      (.sub (.var "div.t") (.var "div.matrixCount"))) σ ρ 4 :=
    Run.assign (evalB_bin et eM hrB)
  have hCtxρ : Context a ρ := by simpa [Context, ρ, Env.setVar] using hCtx
  obtain ⟨τ, hChoice, hReply⟩ := rhsChoice_spec a B r hB hr ρ
    ⟨hCtxρ, by simp [ρ, Env.setVar]⟩
  refine ⟨τ, ?_, hReply⟩
  simpa only [classifyRhs, commands, List.foldr_cons, List.foldr_nil] using
    (hHeader.seq (hChoice.seq Run.skip)).mono (by decide)

/-- Only the two dispatch tests are executed here; each complete branch
uses its independently proved specification and the original 1800 clock. -/
theorem classify_spec (a : Input) (B t : ℕ) (hB : numericBound a < B)
    (ht : t < entries a) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.t" = t) classify
      (fun σ τ => Context a τ ∧ τ.vars "div.t" = t ∧ τ.vars "div.kind" = (flat a t).kind ∧
        ((flat a t).kind = 3 → τ.vars "div.bank" = (flat a t).bankIndex ∧
          τ.vars "div.negative" = (flat a t).negative) ∧ τ.out = σ.out) 1800 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B := (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have htB : t < B := ht.trans hEntry
  have hMatrixB : rowCount a * columnCount a < B := by
    dsimp only [entries] at hEntry; omega
  have hRhsB : rowCount a * columnCount a + rowCount a < B := by
    dsimp only [entries] at hEntry; omega
  have hCode : Spec B (fun σ => Context a σ ∧ σ.vars "div.t" = t) classify
      (fun _ τ => Classified (flat a t) τ) 1800 := by
    intro σ hσ
    have hT := hσ.2
    have hContext := hσ.1
    have hMatrixReg := hContext.2.2.2.2.2.2.2.2.1
    have hRowsReg := hContext.2.2.2.2.2.2.2.1
    have hTValue : (Expr.var "div.t").evalB B σ = some t := by
      simpa only [hT] using (evalB_var (B := B) (σ := σ) (x := "div.t") (by omega))
    have hMatrixValue : (Expr.var "div.matrixCount").evalB B σ =
        some (rowCount a * columnCount a) := by
      simpa only [hMatrixReg] using
        (evalB_var (B := B) (σ := σ) (x := "div.matrixCount") (by omega))
    have hRowsValue : (Expr.var "div.R").evalB B σ = some (rowCount a) := by
      simpa only [hRowsReg] using
        (evalB_var (B := B) (σ := σ) (x := "div.R") (by
          dsimp only [entries] at hEntry; omega))
    have hRhsValue := evalB_bin (op := .add) hMatrixValue hRowsValue
      (by simpa only [Bop.apply_add] using hRhsB)
    by_cases hMatrix : t < rowCount a * columnCount a
    · obtain ⟨τ, hr, hReply⟩ := classifyMatrix_spec a B t hB hMatrix σ hσ
      have hTest : (Cond.lt (.var "div.t") (.var "div.matrixCount")).evalB B σ =
          some true := by
        simpa only [hMatrix, decide_true] using evalB_condLt hTValue hMatrixValue
      refine ⟨τ, ?_, ?_⟩
      · exact (Run.ite_true hTest hr).mono (by decide)
      · simpa only [flat, if_pos hMatrix] using hReply
    · have hTest : (Cond.lt (.var "div.t") (.var "div.matrixCount")).evalB B σ =
          some false := by
        simpa only [hMatrix, decide_false] using evalB_condLt hTValue hMatrixValue
      by_cases hRhs : t < rowCount a * columnCount a + rowCount a
      · obtain ⟨τ, hr, hReply⟩ := classifyRhs_spec a B t hB hRhs σ hσ
        have hTestRhs : (Cond.lt (.var "div.t")
            (.add (.var "div.matrixCount") (.var "div.R"))).evalB B σ = some true := by
          simpa only [Bop.apply_add, hRhs, decide_true] using evalB_condLt hTValue hRhsValue
        refine ⟨τ, ?_, ?_⟩
        · exact (Run.ite_false hTest (Run.ite_true hTestRhs hr)).mono (by decide)
        · simpa only [flat, if_neg hMatrix, if_pos hRhs] using hReply
      · have hTestRhs : (Cond.lt (.var "div.t")
            (.add (.var "div.matrixCount") (.var "div.R"))).evalB B σ = some false := by
          simpa only [Bop.apply_add, hRhs, decide_false] using evalB_condLt hTValue hRhsValue
        let τ := σ.setVar "div.kind" 0
        have hr : Run B (literal 0) σ τ 2 := Run.assign (evalB_lit (by
          dsimp only [S] at hSB; omega))
        refine ⟨τ, ?_, ?_⟩
        · exact (Run.ite_false hTest (Run.ite_false hTestRhs hr)).mono (by decide)
        · simp [Classified, flat, hMatrix, hRhs, zero, τ, Env.setVar]
  intro σ hσ
  obtain ⟨τ, hr, hKind, hBank⟩ := hCode σ hσ
  refine ⟨τ, hr, context_frame hr (by decide) ?_ hσ.1,
    (hr.frame_var _ (by decide)).trans hσ.2, hKind, hBank, hr.out_eq (by decide)⟩
  intro name hName
  simp only [contextFields, List.mem_cons, List.not_mem_nil, or_false] at hName
  rcases hName with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bank_triple (a : Input) (i c : ℕ) (hi : i < (bank a).length) (hc : c < 3) :
    (words a).getD (2 + 3 * i + c) 0 =
      (encodeRational ((bank a)[i])).getD c 0 := by
  have hLength : ((bank a).flatMap encodeRational).length = 3 * (bank a).length :=
    FixedBlockWordSlices.flatMap_length (bank a) encodeRational 3
      (by intro q hq; simp [encodeRational])
  have hField : 3 * i + c < ((bank a).flatMap encodeRational).length := by
    rw [hLength]
    omega
  have h := FixedBlockWordSlices.flatMap_field (bank a) encodeRational 3
    (by intro q hq; simp [encodeRational]) ⟨i, hi⟩ ⟨c, hc⟩
  rw [words_bank, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  have hIndex : 2 + 3 * i + c - [a.n, a.m].length = 3 * i + c := by simp; omega
  rw [hIndex, List.getD_append _ _ _ _ hField]
  exact h

/-- Three literal writes, including the command-list terminal skip. -/
private theorem triple_spec (B s u d : ℕ) (hs : s < B) (hu : u < B) (hd : d < B) :
    Spec B (fun _ => True) (triple s u d)
      (fun σ τ => τ.out = σ.out ++ [s, u, d]) 7 := by
  intro σ _
  run_vcg
  all_goals simp_all [triple, commands, List.append_assoc]

/-- The literal branches are chosen before execution, so no unreachable
source-array branch generates spurious word obligations. -/
private theorem emit_literal_spec (B k : ℕ) (hB : 3 < B) (hk : k < 3) :
    Spec B (fun σ => σ.vars "div.kind" = k) emit
      (fun σ τ => τ.out = σ.out ++
        encodeRational (if k = 0 then 0 else if k = 1 then 1 else -1)) 160 := by
  intro σ hTag
  have hTagB : σ.vars "div.kind" < B := by omega
  have hEq (j : ℕ) (hj : j < B) :
      (Cond.eq (.var "div.kind") (.lit j)).evalB B σ = some (decide (k = j)) := by
    exact evalB_condEq
      (by simpa only [hTag] using evalB_var hTagB) (evalB_lit hj)
  interval_cases k
  · obtain ⟨τ, hr, hOut⟩ := triple_spec B 0 0 1 (by omega) (by omega) (by omega) σ trivial
    have hRun : Run B emit σ τ 11 := by
      unfold emit
      exact Run.ite_true (by simpa using hEq 0 (by omega)) hr
    exact ⟨τ, hRun.mono (by decide), by simpa [encodeRational] using hOut⟩
  · obtain ⟨τ, hr, hOut⟩ := triple_spec B 0 1 1 (by omega) (by omega) (by omega) σ trivial
    have hRun : Run B emit σ τ 15 := by
      unfold emit
      exact Run.ite_false (by simpa using hEq 0 (by omega))
        (Run.ite_true (by simpa using hEq 1 (by omega)) hr)
    exact ⟨τ, hRun.mono (by decide), by simpa [encodeRational] using hOut⟩
  · obtain ⟨τ, hr, hOut⟩ := triple_spec B 1 1 1 (by omega) (by omega) (by omega) σ trivial
    have hRun : Run B emit σ τ 19 := by
      unfold emit
      exact Run.ite_false (by simpa using hEq 0 (by omega))
        (Run.ite_false (by simpa using hEq 1 (by omega))
          (Run.ite_true (by simpa using hEq 2 (by omega)) hr))
    exact ⟨τ, hRun.mono (by decide), by simpa [encodeRational] using hOut⟩

/-- This is only the canonical rational word representation: zero keeps
sign zero, and precisely the nonzero numerator flips its sign bit. -/
private theorem encodeRational_negation (q : ℚ) : encodeRational (-q) =
    [if 0 < q.num.natAbs then 1 - (if q.num < 0 then 1 else 0)
      else (if q.num < 0 then 1 else 0), q.num.natAbs, q.den] := by
  by_cases hz : q.num = 0
  · simp only [encodeRational, Rat.neg_num, Rat.neg_den, hz, neg_zero,
      Int.natAbs_zero, lt_self_iff_false, ↓reduceIte]
  · have hMag : 0 < q.num.natAbs := Int.natAbs_pos.mpr hz
    by_cases hSign : q.num < 0
    · have hNeg : ¬ -q.num < 0 := by omega
      simp only [encodeRational, Rat.neg_num, Rat.neg_den, Int.natAbs_neg,
        if_pos hMag, if_pos hSign, if_neg hNeg, Nat.sub_self]
    · have hNeg : -q.num < 0 := by omega
      simp only [encodeRational, Rat.neg_num, Rat.neg_den, Int.natAbs_neg,
        if_pos hMag, if_neg hSign, if_pos hNeg, Nat.sub_zero]

/-- The source-triple phase is independent of all LP dimensions and tags. -/
private theorem emit_bank_spec (B : ℕ) (w : List ℕ) (i negative : ℕ) (q : ℚ)
    (hB : 3 < B) (hLength : w.length < B) (hWords : ∀ u ∈ w, u < B)
    (hRaw : 2 + 3 * i + 2 < w.length) (hNegative : negative ≤ 1)
    (hDigits : ∀ c < 3, w.getD (2 + 3 * i + c) 0 = (encodeRational q).getD c 0) :
    Spec B (fun σ => σ.arrs frameArray = w ∧ σ.vars "div.bank" = i ∧
      σ.vars "div.negative" = negative) emitBank
      (fun σ τ => τ.out = σ.out ++ encodeRational (if negative = 1 then -q else q)) 100 := by
  have hRawB : 2 + 3 * i + 2 < B := hRaw.trans hLength
  have hGet0 : w.getD (2 + 3 * i) 0 = if q.num < 0 then 1 else 0 := by
    simpa [encodeRational] using hDigits 0 (by decide)
  have hGet1 : w.getD (2 + 3 * i + 1) 0 = q.num.natAbs := by
    simpa [encodeRational] using hDigits 1 (by decide)
  have hGet2 : w.getD (2 + 3 * i + 2) 0 = q.den := by
    simpa [encodeRational] using hDigits 2 (by decide)
  have hSource (c : ℕ) (hc : c < 3) : w.getD (2 + 3 * i + c) 0 < B := by
    have hIndex : 2 + 3 * i + c < w.length := by omega
    rw [List.getD_eq_getElem _ _ hIndex]
    exact hWords _ (List.getElem_mem hIndex)
  have hSource0 := hSource 0 (by decide)
  have hSource1 := hSource 1 (by decide)
  have hSource2 := hSource 2 (by decide)
  have hNegEncoding := encodeRational_negation q
  clear hDigits hSource
  intro σ ⟨hArray, hIndex, hFlag⟩
  interval_cases negative <;> run_vcg
  all_goals simp_all [emitBank, commands, hNegEncoding,
    encodeRational, Bop.apply_add, Bop.apply_sub, Bop.apply_mul, List.append_assoc]
  all_goals first | omega | aesop

theorem emit_spec (a : Input) (B : ℕ) (code : ComparisonLaxNumericCode)
    (hB : numericBound a < B) (hWords : ∀ u ∈ words a, u < B)
    (hKind : code.kind ≤ 3)
    (hBank : code.kind = 3 → code.bankIndex < (bank a).length ∧ code.negative ≤ 1) :
    Spec B (fun σ => Context a σ ∧ σ.vars "div.kind" = code.kind ∧
      (code.kind = 3 → σ.vars "div.bank" = code.bankIndex ∧ σ.vars "div.negative" = code.negative))
      emit (fun σ τ => Context a τ ∧ τ.out = σ.out ++
        encodeRational (comparisonLaxNumericValue (bank a) code)) 160 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B :=
    (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hLength : (words a).length < B := by dsimp only [S] at hSB; omega
  intro σ ⟨hContext, hTag, hCode⟩
  have hOutput : ∃ τ, Run B emit σ τ 160 ∧ τ.out = σ.out ++
      encodeRational (comparisonLaxNumericValue (bank a) code) := by
    by_cases hLiteral : code.kind < 3
    · obtain ⟨τ, hr, hOut⟩ := emit_literal_spec B code.kind (by omega) hLiteral σ hTag
      refine ⟨τ, hr, ?_⟩
      have hThird : code.kind ≠ 0 → code.kind ≠ 1 → code.kind = 2 := by omega
      by_cases h0 : code.kind = 0
      · simpa only [comparisonLaxNumericValue, if_pos h0] using hOut
      · by_cases h1 : code.kind = 1
        · simpa only [comparisonLaxNumericValue, if_neg h0, if_pos h1] using hOut
        · simpa only [comparisonLaxNumericValue, if_neg h0, if_neg h1,
            if_pos (hThird h0 h1)] using hOut
    · have hThree : code.kind = 3 := by omega
      obtain ⟨hi, hNeg⟩ := hBank hThree
      have hRaw : 2 + 3 * code.bankIndex + 2 < (words a).length := by
        simp only [bank_length] at hi
        rw [words_length]
        nlinarith
      let q := (bank a).get ⟨code.bankIndex, hi⟩
      obtain ⟨τ, hr, hOut⟩ := emit_bank_spec B (words a) code.bankIndex code.negative q
        (by omega) hLength hWords hRaw hNeg
        (fun c hc => bank_triple a code.bankIndex c hi hc) σ ⟨hContext.1, hCode hThree⟩
      have hEq (j : ℕ) (hj : j < B) :
          (Cond.eq (.var "div.kind") (.lit j)).evalB B σ =
            some (decide ((3 : ℕ) = j)) := by
        exact evalB_condEq
          (by simpa only [hTag, hThree] using
            (evalB_var (B := B) (σ := σ) (x := "div.kind") (by omega))) (evalB_lit hj)
      have hRun : Run B emit σ τ 112 := by
        unfold emit
        exact Run.ite_false (by simpa using hEq 0 (by omega))
          (Run.ite_false (by simpa using hEq 1 (by omega))
            (Run.ite_false (by simpa using hEq 2 (by omega)) hr))
      refine ⟨τ, hRun.mono (by decide), ?_⟩
      have hGet : (bank a).getD code.bankIndex 0 = q := by
        rw [List.getD_eq_getElem _ _ hi]
        rfl
      simpa only [comparisonLaxNumericValue, hThree, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        if_false, hGet] using hOut
  obtain ⟨τ, hr, hOut⟩ := hOutput
  refine ⟨τ, hr, context_frame hr (by decide) ?_ hContext, hOut⟩
  intro name hName
  simp only [contextFields, List.mem_cons, List.not_mem_nil, or_false] at hName
  rcases hName with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The ten fixed header arithmetic assignments, separated from the
coefficient loop so their state transport does not normalize the LP itself. -/
theorem prepare_spec (a : Input) (B : ℕ) (hB : numericBound a < B) :
    Spec B (fun σ => σ.arrs frameArray = words a) prepare
      (fun _ τ => Context a τ) 200 := by
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B :=
    (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hSmall : 5 < B := by dsimp only [S] at hSB; omega
  have hnB : a.n < B := by dsimp only [S] at hSB; omega
  have hmB : a.m < B := by dsimp only [S] at hSB; omega
  have hLength : (words a).length < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hNB : columnCount a < B := by dsimp only [entries] at hEntry; omega
  have hRB : rowCount a < B := by dsimp only [entries] at hEntry; omega
  have hMatrix : rowCount a * columnCount a < B := by
    dsimp only [entries] at hEntry; omega
  have hMatrixRows : rowCount a * columnCount a + rowCount a < B := by
    dsimp only [entries] at hEntry; omega
  have hRows : rowCount a = afterEnvy a.n a.m + columnCount a := by
    dsimp only [rowCount, afterEnvy, afterRows, afterColumns, columnCount]
    omega
  have hEnvy : afterEnvy a.n a.m < B := by rw [hRows] at hRB; omega
  have hAfterRow : afterRows a.n a.m < B := by
    dsimp only [afterEnvy] at hEnvy; omega
  have hAfterCol : afterColumns a.n a.m < B := by
    dsimp only [afterRows] at hAfterRow; omega
  have hDoubleM : 2 * a.m < B := by dsimp only [afterColumns] at hAfterCol; omega
  have hDoubleN : 2 * a.n < B := by dsimp only [afterRows] at hAfterRow; omega
  have hSquare : a.n * a.n < B := by dsimp only [afterEnvy] at hEnvy; omega
  have hMask : 5 + 3 * columnCount a < B := by
    rw [words_length] at hLength
    dsimp only [columnCount]
    simp only [Nat.mul_assoc] at hLength
    omega
  have hTripleN : 3 * columnCount a < B := by omega
  intro σ hArray
  have hVar (ρ : Env) (name : String) (v : ℕ)
      (hValue : ρ.vars name = v) (hBound : v < B) :
      (Expr.var name).evalB B ρ = some v := by
    simpa only [hValue] using
      (evalB_var (B := B) (σ := ρ) (x := name) (by rw [hValue]; exact hBound))
  let σ1 := σ.setVar "div.n" a.n
  let σ2 := σ1.setVar "div.m" a.m
  let σ3 := σ2.setVar "div.N" (columnCount a)
  let σ4 := σ3.setVar "div.afterCol" (afterColumns a.n a.m)
  let σ5 := σ4.setVar "div.afterRow" (afterRows a.n a.m)
  let σ6 := σ5.setVar "div.afterEnvy" (afterEnvy a.n a.m)
  let σ7 := σ6.setVar "div.R" (rowCount a)
  let σ8 := σ7.setVar "div.matrixCount" (rowCount a * columnCount a)
  let σ9 := σ8.setVar "div.entries" (entries a)
  let σ10 := σ9.setVar "div.maskStart" (5 + 3 * columnCount a)
  have r1 : Run B (.assign "div.n" (.get frameArray (.lit 0))) σ σ1 3 := by
    apply Run.assign
    apply evalB_get (evalB_lit (by omega : 0 < B)) _ hnB
    rw [hArray]
    rfl
  have r2 : Run B (.assign "div.m" (.get frameArray (.lit 1))) σ1 σ2 3 := by
    apply Run.assign
    apply evalB_get (evalB_lit (by omega : 1 < B)) _ hmB
    change (σ.arrs frameArray)[1]? = some a.m
    rw [hArray]
    rfl
  have r3 : Run B (.assign "div.N" (.mul (.var "div.n") (.var "div.m"))) σ2 σ3 4 := by
    apply Run.assign
    exact evalB_bin (op := .mul)
      (hVar σ2 "div.n" a.n (by simp [σ2, σ1, Env.setVar]) hnB)
      (hVar σ2 "div.m" a.m (by simp [σ2, Env.setVar]) hmB)
      (by simpa only [Bop.apply_mul, columnCount] using hNB)
  have r4 : Run B (.assign "div.afterCol"
      (.add (.var "div.N") (.mul (.lit 2) (.var "div.m")))) σ3 σ4 6 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ3 "div.N" (columnCount a) (by simp [σ3, Env.setVar]) hNB)
      (evalB_bin (op := .mul) (evalB_lit (by omega : 2 < B))
        (hVar σ3 "div.m" a.m (by simp [σ3, σ2, Env.setVar]) hmB)
        (by simpa only [Bop.apply_mul] using hDoubleM))
      (by simpa only [Bop.apply_add, afterColumns, columnCount] using hAfterCol)
  have r5 : Run B (.assign "div.afterRow"
      (.add (.var "div.afterCol") (.mul (.lit 2) (.var "div.n")))) σ4 σ5 6 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ4 "div.afterCol" (afterColumns a.n a.m) (by simp [σ4, Env.setVar]) hAfterCol)
      (evalB_bin (op := .mul) (evalB_lit (by omega : 2 < B))
        (hVar σ4 "div.n" a.n (by simp [σ4, σ3, σ2, σ1, Env.setVar]) hnB)
        (by simpa only [Bop.apply_mul] using hDoubleN))
      (by simpa only [Bop.apply_add, afterRows] using hAfterRow)
  have r6 : Run B (.assign "div.afterEnvy"
      (.add (.var "div.afterRow") (.mul (.var "div.n") (.var "div.n")))) σ5 σ6 6 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (hVar σ5 "div.afterRow" (afterRows a.n a.m) (by simp [σ5, Env.setVar]) hAfterRow)
      (evalB_bin (op := .mul)
        (hVar σ5 "div.n" a.n (by simp [σ5, σ4, σ3, σ2, σ1, Env.setVar]) hnB)
        (hVar σ5 "div.n" a.n (by simp [σ5, σ4, σ3, σ2, σ1, Env.setVar]) hnB)
        (by simpa only [Bop.apply_mul] using hSquare))
      (by simpa only [Bop.apply_add, afterEnvy] using hEnvy)
  have r7 : Run B (.assign "div.R" (.add (.var "div.afterEnvy") (.var "div.N"))) σ6 σ7 4 := by
    apply Run.assign
    simpa only [hRows, Bop.apply_add] using
      (evalB_bin (op := .add)
        (hVar σ6 "div.afterEnvy" (afterEnvy a.n a.m) (by simp [σ6, Env.setVar]) hEnvy)
        (hVar σ6 "div.N" (columnCount a) (by simp [σ6, σ5, σ4, σ3, Env.setVar]) hNB)
        (by simpa only [Bop.apply_add, hRows] using hRB))
  have r8 : Run B (.assign "div.matrixCount" (.mul (.var "div.R") (.var "div.N"))) σ7 σ8 4 := by
    apply Run.assign
    exact evalB_bin (op := .mul)
      (hVar σ7 "div.R" (rowCount a) (by simp [σ7, Env.setVar]) hRB)
      (hVar σ7 "div.N" (columnCount a) (by simp [σ7, σ6, σ5, σ4, σ3, Env.setVar]) hNB)
      (by simpa only [Bop.apply_mul] using hMatrix)
  have r9 : Run B (.assign "div.entries"
      (.add (.add (.var "div.matrixCount") (.var "div.R")) (.var "div.N"))) σ8 σ9 6 := by
    apply Run.assign
    exact evalB_bin (op := .add)
      (evalB_bin (op := .add)
        (hVar σ8 "div.matrixCount" (rowCount a * columnCount a) (by simp [σ8, Env.setVar]) hMatrix)
        (hVar σ8 "div.R" (rowCount a) (by simp [σ8, σ7, Env.setVar]) hRB)
        (by simpa only [Bop.apply_add] using hMatrixRows))
      (hVar σ8 "div.N" (columnCount a) (by simp [σ8, σ7, σ6, σ5, σ4, σ3, Env.setVar]) hNB)
      (by simpa only [Bop.apply_add, entries] using hEntry)
  have r10 : Run B (.assign "div.maskStart" (.add (.lit 5) (.mul (.lit 3) (.var "div.N")))) σ9 σ10 6 := by
    apply Run.assign
    exact evalB_bin (op := .add) (evalB_lit hSmall)
      (evalB_bin (op := .mul) (evalB_lit (by omega : 3 < B))
        (hVar σ9 "div.N" (columnCount a) (by simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, Env.setVar]) hNB)
        (by simpa only [Bop.apply_mul] using hTripleN))
      (by simpa only [Bop.apply_add] using hMask)
  refine ⟨σ10, ?_, ?_⟩
  · simpa only [prepare, commands, List.foldr_cons, List.foldr_nil] using
      (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq
        (r10.seq Run.skip)))))))))).mono (by omega)
  · change Context a σ10
    simp [Context, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, Env.setVar, hArray]

/-- Complete literal request production; all loops have displayed source
instruction counts and begin at the ordinary zero-memory environment. -/
theorem program_spec (a : Input) (B : ℕ)
    (hB : numericBound a < B) (hWords : ∀ u ∈ words a, u < B) :
    Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) program
      (fun _ τ => τ.out = encodeProgram (DivisibleSupportedLaxProgram.program a)) (cost a) := by
  let data := flatProgramData (DivisibleSupportedLaxProgram.program a)
  let S := (words a).length + entries a + a.n + a.m + 20
  have hSB : S < B :=
    (Nat.le_self_pow (n := 3) (by decide) S).trans_lt hB
  have hLength : (words a).length < B := by dsimp only [S] at hSB; omega
  have hEntry : entries a < B := by dsimp only [S] at hSB; omega
  have hPrepare := prepare_spec a B hB
  intro σ hInit
  obtain ⟨υ, hLoad, hArray, _, hOut, hCount⟩ :=
    (CandidateFrameSliceRAM.loadFrame_spec B frameArray (words a) hLength hWords) σ
      ⟨by simp [hInit, initEnv, extent], by simp [hInit, initEnv]⟩
  obtain ⟨η, hPrep, hContext⟩ := hPrepare υ hArray
  let Inv := fun (O : List ℕ) (θ : Env) => Context a θ ∧ θ.vars "div.t" ≤ entries a ∧
    θ.out = O ++ (data.take (θ.vars "div.t")).flatMap encodeRational
  have hStep (O : List ℕ) : Spec B (fun θ => Inv O θ ∧ θ.vars "div.t" < entries a) body
      (fun θ τ => Inv O τ ∧ τ.vars "div.t" = θ.vars "div.t" + 1) 1965 := by
    intro θ ⟨hI, hLt⟩
    rcases hI with ⟨hCtxθ, hLeθ, hOutputθ⟩
    let t := θ.vars "div.t"
    have ht : t < data.length := by
      simpa only [data, flatProgramData_length, entries] using hLt
    obtain ⟨hKind, hBank⟩ := flat_bounds a t ht
    obtain ⟨ξ, hrClass, hCtxξ, htξ, hKindξ, hBankξ, hOutputξ⟩ :=
      classify_spec a B t hB hLt θ ⟨hCtxθ, rfl⟩
    obtain ⟨ζ, hrEmit, hCtxζ, hOutputζ⟩ :=
      emit_spec a B (flat a t) hB hWords hKind hBank ξ ⟨hCtxξ, hKindξ, hBankξ⟩
    have htζ : ζ.vars "div.t" = t := (hrEmit.frame_var _ (by decide)).trans htξ
    let τ := ζ.setVar "div.t" (t + 1)
    have hrInc : Run B (.assign "div.t" (.add (.var "div.t") (.lit 1))) ζ τ 4 := by
      apply Run.assign
      apply evalB_bin (op := .add)
      · simpa only [htζ] using
          (evalB_var (B := B) (σ := ζ) (x := "div.t") (by rw [htζ]; omega))
      · exact evalB_lit (by dsimp only [S] at hSB; omega)
      · simpa only [Bop.apply_add] using (show t + 1 < B by omega)
    have hCtxτ : Context a τ := by
      simpa [Context, τ, Env.setVar] using hCtxζ
    have htτ : τ.vars "div.t" = t + 1 := by simp [τ, Env.setVar]
    have hValue : comparisonLaxNumericValue (bank a) (flat a t) = data[t] := by
      change comparisonLaxNumericValue (bank a) (flat a t) = data[t]
      have h := flat_value a t ht
      change comparisonLaxNumericValue (bank a) (flat a t) = data.getD t 0 at h
      rw [List.getD_eq_getElem _ _ ht] at h
      exact h
    have hOutputτ : τ.out = O ++ (data.take (t + 1)).flatMap encodeRational := by
      change ζ.out = _
      rw [hOutputζ, hOutputξ, hOutputθ]
      rw [List.take_succ_eq_append_getElem ht]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hValue, List.append_assoc]
      rfl
    refine ⟨τ, ?_, ⟨hCtxτ, ?_, ?_⟩, ?_⟩
    · simpa only [body, commands, List.foldr_cons, List.foldr_nil] using
        hrClass.seq (hrEmit.seq (hrInc.seq Run.skip))
    · rw [htτ]
      exact Nat.succ_le_of_lt hLt
    · simpa only [htτ] using hOutputτ
    · exact htτ

  have hLoop (O : List ℕ) := Spec.forRangeZero "div.t" "div.entries" (Inv O) (entries a) 1965
    hEntry (by intro θ h; exact h.2.1)
    (by intro θ h; rcases h.1 with ⟨_, _, _, _, _, _, _, _, _, hCount, _⟩; exact hCount)
    (hStep O)
  have hFinish : Spec B (fun θ => Context a θ)
      (commands [.write (.var "div.R"), .write (.var "div.N"), .assign "div.t" (.lit 0),
        .while (.lt (.var "div.t") (.var "div.entries")) body])
      (fun θ τ => τ.out = θ.out ++ encodeProgram (DivisibleSupportedLaxProgram.program a))
      (2000 * entries a + 30) := by
    intro θ hθ
    have hRB : rowCount a < B := by dsimp only [entries] at hEntry; omega
    have hNB : columnCount a < B := by dsimp only [entries] at hEntry; omega
    let θ1 : Env := { θ with out := θ.out ++ [rowCount a] }
    let θ2 : Env := { θ1 with out := θ1.out ++ [columnCount a] }
    have hr1 : Run B (.write (.var "div.R")) θ θ1 2 := by
      apply Run.write
      simpa only [hθ.2.2.2.2.2.2.2.1] using
        (evalB_var (B := B) (σ := θ) (x := "div.R")
          (by rw [hθ.2.2.2.2.2.2.2.1]; exact hRB))
    have hr2 : Run B (.write (.var "div.N")) θ1 θ2 2 := by
      apply Run.write
      have hNθ : θ1.vars "div.N" = columnCount a := hθ.2.2.2.1
      simpa only [hNθ] using
        (evalB_var (B := B) (σ := θ1) (x := "div.N") (by rw [hNθ]; exact hNB))
    let O := θ.out ++ [rowCount a, columnCount a]
    have hCtx2 : Context a θ2 := hθ
    have hOutput2 : θ2.out = O := by simp only [θ2, θ1, O, List.append_assoc]; rfl
    have hInitial : Inv O (θ2.setVar "div.t" 0) := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [Context, Env.setVar] using hCtx2
      · simp [Env.setVar]
      · simpa [Env.setVar] using hOutput2
    obtain ⟨τ, hrLoop, hInvτ, htτ⟩ := hLoop O θ2 hInitial
    have hDataLength : data.length = entries a := flatProgramData_length _
    have hTake : data.take (entries a) = data := by
      rw [← hDataLength, List.take_length]
    obtain ⟨θ3, K1, K2, hrInit, hrWhile, hPay⟩ :=
      RunStep.seq_inv B _ _ θ2 τ _ hrLoop
    refine ⟨τ, ?_, ?_⟩
    · simpa only [commands, List.foldr_cons, List.foldr_nil] using
        (hr1.seq (hr2.seq (hrInit.seq (hrWhile.seq Run.skip)))).mono (by omega)
    · change τ.out = θ.out ++ encodeProgram (DivisibleSupportedLaxProgram.program a)
      rw [hInvτ.2.2, htτ, hTake]
      simp only [O, data, encodeProgram_flat, List.append_assoc]

  obtain ⟨τ, hRun, hResult⟩ := hFinish η hContext
  refine ⟨τ, ?_, ?_⟩
  · have hBudget:(12*(words a).length+9)+(200+(2000*entries a+30))≤cost a:=by
      unfold cost
      omega
    simpa only [program,commands,List.foldr_cons,List.foldr_nil] using
      (hLoad.seq (hPrep.seq hRun)).mono hBudget
  · change τ.out = encodeProgram (DivisibleSupportedLaxProgram.program a)
    rw [hResult, hPrep.out_eq (by decide), hOut]
    simp [hInit, initEnv]

end FairDivision.FE.DivisibleSupportedLaxQueryRAM
