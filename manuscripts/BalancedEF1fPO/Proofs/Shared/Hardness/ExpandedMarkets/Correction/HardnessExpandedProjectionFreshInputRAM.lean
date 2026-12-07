import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceCutoffPriceVectorRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryAllowedTableRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRetainedProjectionFromAllocationRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryDataPortsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalSquareDataWriterRAM
import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamEllipsoidUpdate
import Lax109476Proofs.RamReadArray
import Lax109476Proofs.RamReadMatrix
import Mathlib.Tactic

/-!
# Literal input and fresh loader for the copied-allocation projection

The public record contains source dimensions, the source utility matrix,
the actual expanded allocation, actual minimal copied prices, calculated
largest expenditure, and cutoff. It supplies neither normalized source
prices, support bits nor a projected source allocation. Copy zero is fixed
in the code. Every input coordinate is read from canonical rational words.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ProjectionFreshInputRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamEllipsoidUpdate (represents_frame)
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.RAMArrayLengthPreservation

structure Input where
  n : ℕ
  k : ℕ
  T : ℕ
  d : ℕ
  sourcePositive : 0 < n
  copiesPositive : 0 < k
  u : Fin n → Fin n → ℚ
  nonnegative : ∀ i g, 0 ≤ u i g
  x : Fin (expandedAgentCount n k T) → Fin (expandedAgentCount n k T) → ℚ
  p : Fin (expandedAgentCount n k T) → ℚ
  bmax : ℚ
  rho : ℚ

def agents (a : Input) := expandedAgentCount a.n a.k a.T

def words (a : Input) : List ℕ :=
  [a.n, a.k, a.T, a.d] ++ encodeRows a.u ++ encodeRows a.x ++
    encodeVector a.p ++ encodeRational a.bmax ++ encodeRational a.rho

def scalarVector (a : Input) : Fin 2 → ℚ := ![a.bmax, a.rho]

theorem scalarVector_words (a : Input) :
    encodeVector (scalarVector a) = encodeRational a.bmax ++ encodeRational a.rho := by
  simp [scalarVector, encodeVector, List.ofFn_succ]

def sourcePrices (a : Input) : Fin a.n → ℚ :=
  SourceCutoffPriceVectorRAM.sourcePrices (d := a.d) a.p a.bmax a.rho
    ⟨0, a.copiesPositive⟩

def retained (a : Input) : Fin a.n → Fin a.n → ℚ :=
  expandedRetainedSourceMassRat (d := a.d) a.u (sourcePrices a) a.x

def metadata (a : Input) (i : Fin a.n) : ℚ :=
  if i.val = 0 then (144 * a.d : ℕ) else 0

def result (a : Input) : CommonPriceInputRAM.Input where
  market := ⟨⟨a.n, a.u, retained a⟩, a.sourcePositive⟩
  alpha := sourcePrices a
  xi := metadata a

@[simp] theorem result_cap (a : Input) : RecoveryDataPortsRAM.capValue (result a) = 144 * a.d := by
  simp [RecoveryDataPortsRAM.capValue, result, metadata]

def sourceArrays : List String := ["fe.source.u.s", "fe.source.u.n", "fe.source.u.d"]
def expandedArrays : List String := ["fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"]
def priceArrays : List String := ["fe.common.price.s", "fe.common.price.n", "fe.common.price.d"]
def scalarArrays : List String := ["projection.input.scalar.s", "projection.input.scalar.n", "projection.input.scalar.d"]
def resultArrays : List String := ["fe.recovery.Y.s", "fe.recovery.Y.n", "fe.recovery.Y.d"]
def sourceVectorArrays : List String :=
  ["fe.recovery.q.s", "fe.recovery.q.n", "fe.recovery.q.d",
    "projection.metadata.s", "projection.metadata.n", "projection.metadata.d"]

def extent (a : Input) (name : String) : ℕ :=
  if name ∈ sourceArrays ∨ name ∈ resultArrays ∨ name = "fe.allowed" then a.n * a.n
  else if name ∈ expandedArrays then agents a * agents a
  else if name ∈ priceArrays then agents a
  else if name ∈ scalarArrays then 2
  else if name ∈ sourceVectorArrays then a.n else 0

def Dimensions (a : Input) (σ : Env) : Prop :=
  σ.vars "fe.n" = a.n ∧ σ.vars "fe.k" = a.k ∧ σ.vars "fe.T" = a.T ∧
  σ.vars "fe.d" = a.d ∧ σ.vars "fe.a" = agents a ∧
  σ.vars "fe.a2" = agents a * agents a ∧ σ.vars "fe.n2" = a.n * a.n ∧
  σ.vars "fe.source.copy" = 0

def Data (a : Input) (σ : Env) : Prop :=
  Represents "fe.source.u" (RationalMatrixRows.flat a.u) σ ∧
  Represents "fe.recovery.x" (RationalMatrixRows.flat a.x) σ ∧
  Represents "fe.common.price" (List.ofFn a.p) σ ∧
  Value "fe.common.bmax" a.bmax σ ∧ Value "fe.common.rho" a.rho σ ∧ Dimensions a σ

def header : Com :=
  .seq (.read "input.remaining")
  (.seq (.read "fe.n") (.seq (.read "fe.k") (.seq (.read "fe.T") (.seq (.read "fe.d")
  (.seq (.assign "input.remaining" (.sub (.var "input.remaining") (.lit 4)))
  (.seq (.assign "input.valid" (.lit 1))
  (.seq (.assign "fe.a" (.add (.mul (.mul (.lit 2) (.var "fe.k")) (.var "fe.n"))
    (.mul (.var "fe.n") (.sub (.mul (.lit 2) (.var "fe.T")) (.lit 1)))))
  (.seq (.assign "fe.a2" (.mul (.var "fe.a") (.var "fe.a")))
  (.seq (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n")))
    (.assign "fe.source.copy" (.lit 0)))))))))))

def readVector (name count : String) : Com :=
  .seq (.assign "vec.n" (.var count)) (Lax109476Proofs.RamReadArray.readArray name)

def copyScalars : Com :=
  .seq (.assign "vec.i" (.lit 0))
  (.seq (Lax109476Proofs.RamArrayResult.load "projection.input.scalar")
  (.seq (Lax109476Proofs.RamRationalScalars.save "fe.common.bmax")
  (.seq (.assign "vec.i" (.lit 1))
  (.seq (Lax109476Proofs.RamArrayResult.load "projection.input.scalar")
    (Lax109476Proofs.RamRationalScalars.save "fe.common.rho")))))

def program : Com :=
  .seq header
  (.seq (readVector "fe.source.u" "fe.n2")
  (.seq (readVector "fe.recovery.x" "fe.a2")
  (.seq (readVector "fe.common.price" "fe.a")
  (.seq (.assign "vec.n" (.lit 2))
    (.seq (Lax109476Proofs.RamReadArray.readArray "projection.input.scalar") copyScalars)))))

def programCost (a : Input) (H : ℕ) : ℕ :=
  52 + (2 + ((36 * H.size + 115) * (a.n * a.n) + 24)) +
    (2 + ((36 * H.size + 115) * (agents a * agents a) + 24)) +
    (2 + ((36 * H.size + 115) * agents a + 24)) +
    2 + ((36 * H.size + 115) * 2 + 24) + 46

/-- Scalar vector decoding is followed by two exact indexed reads and saves. -/
theorem copyScalars_spec (a : Input) (B H : ℕ) (hB : 2 < B) (hHB : H < B)
    (hb : Height a.bmax H) (hrho : Height a.rho H) :
    Spec B (Represents "projection.input.scalar" [a.bmax, a.rho]) copyScalars
      (fun _ τ => Value "fe.common.bmax" a.bmax τ ∧ Value "fe.common.rho" a.rho τ) 46 := by
  have hFirst := Lax109476Proofs.RamArrayResult.load_spec B "projection.input.scalar"
    [a.bmax, a.rho] 0 (by simp) (by omega) (by omega)
    (by simpa using hb.1.trans_lt hHB) (by simpa using hb.2.trans_lt hHB)
  have hSaveFirst := Lax109476Proofs.RamRationalScalars.save_spec B "fe.common.bmax"
    a.bmax (by omega) (hb.1.trans_lt hHB) (hb.2.trans_lt hHB) (by decide)
  have hSecond := Lax109476Proofs.RamArrayResult.load_spec B "projection.input.scalar"
    [a.bmax, a.rho] 1 (by simp) (by omega) (by omega)
    (by simpa using hrho.1.trans_lt hHB) (by simpa using hrho.2.trans_lt hHB)
  have hSaveSecond := Lax109476Proofs.RamRationalScalars.save_spec B "fe.common.rho"
    a.rho (by omega) (hrho.1.trans_lt hHB) (hrho.2.trans_lt hHB) (by decide)
  intro σ hσ
  let first := σ.setVar "vec.i" 0
  have hSetFirst : Run B (.assign "vec.i" (.lit 0)) σ first 2 :=
    Run.assign (by simp [Expr.evalB, fit, show 0 < B by omega])
  obtain ⟨υ, hLoadFirst, hFirstValue⟩ := hFirst first ⟨hσ, by simp [first]⟩
  obtain ⟨η, hStoreFirst, hBmax⟩ := hSaveFirst υ hFirstValue
  let second := η.setVar "vec.i" 1
  have hSetSecond : Run B (.assign "vec.i" (.lit 1)) η second 2 :=
    Run.assign (by simp [Expr.evalB, fit, show 1 < B by omega])
  have hToSecond := hSetFirst.seq (hLoadFirst.seq (hStoreFirst.seq hSetSecond))
  have hScalars := represents_frame hToSecond "projection.input.scalar" _ hσ
    (by decide) (by decide) (by decide)
  obtain ⟨θ, hLoadSecond, hSecondValue⟩ := hSecond second ⟨hScalars, by simp [second]⟩
  obtain ⟨τ, hStoreSecond, hRho⟩ := hSaveSecond θ hSecondValue
  have hSecondPart := hSetSecond.seq (hLoadSecond.seq hStoreSecond)
  have hBmaxτ : Value "fe.common.bmax" a.bmax τ := by
    simpa only [Value,
      hSecondPart.frame_var ("fe.common.bmax" ++ ".s") (by decide),
      hSecondPart.frame_var ("fe.common.bmax" ++ ".n") (by decide),
      hSecondPart.frame_var ("fe.common.bmax" ++ ".d") (by decide)] using hBmax
  exact ⟨τ, hSetFirst.seq (hLoadFirst.seq (hStoreFirst.seq hSecondPart)), hBmaxτ, hRho⟩

/-- All parser/address expressions are bounded by this literal numeric budget. -/
def HeaderBound (a : Input) (B : ℕ) : Prop :=
  agents a * agents a + a.n * a.n + 2 * a.T + 2 * a.k * a.n +
    agents a + a.n + a.k + 10 < B

theorem header_spec (a : Input) (B : ℕ) (hB : 4 < B)
    (hDim : HeaderBound a B) (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u < B) :
    Spec B (fun σ => σ.inp = (words a).length :: words a ∧ σ.InpBounded B) header
      (fun σ τ => Dimensions a τ ∧
        τ.inp = encodeRows a.u ++ encodeRows a.x ++ encodeVector a.p ++
          encodeRational a.bmax ++ encodeRational a.rho ∧
        τ.vars "input.remaining" = (words a).length - 4 ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧ τ.arrs = σ.arrs ∧ τ.out = σ.out) 52 := by
  intro σ ⟨hInput, hInputBounded⟩
  let rest := encodeRows a.u ++ encodeRows a.x ++ encodeVector a.p ++
    encodeRational a.bmax ++ encodeRational a.rho
  have hnB := hWords a.n (by simp [words])
  have hkB := hWords a.k (by simp [words])
  have hTB := hWords a.T (by simp [words])
  have hTwiceK : 2 * a.k < B := by
    have h := Nat.le_mul_of_pos_right (2 * a.k) a.sourcePositive
    unfold HeaderBound at hDim
    omega
  have hOriginal : 2 * a.k * a.n < B := by unfold HeaderBound at hDim; omega
  have hTwiceT : 2 * a.T < B := by unfold HeaderBound at hDim; omega
  have hInterpolation : a.n * (2 * a.T - 1) < B := by
    have hExpanded : agents a = 2 * a.k * a.n + a.n * (2 * a.T - 1) := rfl
    unfold HeaderBound at hDim
    omega
  have haB : agents a < B := by unfold HeaderBound at hDim; omega
  have ha2B : agents a * agents a < B := by unfold HeaderBound at hDim; omega
  have hn2B : a.n * a.n < B := by unfold HeaderBound at hDim; omega
  let lengthRead := {σ.setVar "input.remaining" (words a).length with inp := words a}
  have hReadLength : Run B (.read "input.remaining") σ lengthRead 1 := Run.read hInput
  let nRead := {lengthRead.setVar "fe.n" a.n with inp := a.k :: a.T :: a.d :: rest}
  have hReadN : Run B (.read "fe.n") lengthRead nRead 1 := Run.read rfl
  let kRead := {nRead.setVar "fe.k" a.k with inp := a.T :: a.d :: rest}
  have hReadK : Run B (.read "fe.k") nRead kRead 1 := Run.read rfl
  let tRead := {kRead.setVar "fe.T" a.T with inp := a.d :: rest}
  have hReadT : Run B (.read "fe.T") kRead tRead 1 := Run.read rfl
  let dRead := {tRead.setVar "fe.d" a.d with inp := rest}
  have hReadD : Run B (.read "fe.d") tRead dRead 1 := Run.read rfl
  let remaining := dRead.setVar "input.remaining" ((words a).length - 4)
  have hLengthVar : dRead.vars "input.remaining" = (words a).length := by
    simp [dRead, tRead, kRead, nRead, lengthRead]
  have hSetRemaining : Run B
      (.assign "input.remaining" (.sub (.var "input.remaining") (.lit 4))) dRead remaining _ :=
    Run.assign (evalB_bin_iff.mpr ⟨(words a).length, 4,
      evalB_var_iff.mpr ⟨hLengthVar.symm, hLengthVar ▸ hLength⟩,
      evalB_lit_iff.mpr ⟨rfl, hB⟩, rfl, by omega⟩)
  let valid := remaining.setVar "input.valid" 1
  have hSetValid : Run B (.assign "input.valid" (.lit 1)) remaining valid _ :=
    Run.assign (evalB_lit_iff.mpr ⟨rfl, by omega⟩)
  have hVarN : valid.vars "fe.n" = a.n := by simp [valid, remaining, dRead, tRead, kRead, nRead]
  have hVarK : valid.vars "fe.k" = a.k := by simp [valid, remaining, dRead, tRead, kRead]
  have hVarT : valid.vars "fe.T" = a.T := by simp [valid, remaining, dRead, tRead]
  have hn : (Expr.var "fe.n").evalB B valid = some a.n :=
    evalB_var_iff.mpr ⟨hVarN.symm, hVarN ▸ hnB⟩
  have hk : (Expr.var "fe.k").evalB B valid = some a.k :=
    evalB_var_iff.mpr ⟨hVarK.symm, hVarK ▸ hkB⟩
  have ht : (Expr.var "fe.T").evalB B valid = some a.T :=
    evalB_var_iff.mpr ⟨hVarT.symm, hVarT ▸ hTB⟩
  have two : (Expr.lit 2).evalB B valid = some 2 := evalB_lit_iff.mpr ⟨rfl, by omega⟩
  have one : (Expr.lit 1).evalB B valid = some 1 := evalB_lit_iff.mpr ⟨rfl, by omega⟩
  have twiceK : (Expr.mul (.lit 2) (.var "fe.k")).evalB B valid = some (2 * a.k) :=
    evalB_bin_iff.mpr ⟨2, a.k, two, hk, rfl, hTwiceK⟩
  have original : (Expr.mul (.mul (.lit 2) (.var "fe.k")) (.var "fe.n")).evalB B valid =
      some (2 * a.k * a.n) :=
    evalB_bin_iff.mpr ⟨2 * a.k, a.n, twiceK, hn, rfl, hOriginal⟩
  have twiceT : (Expr.mul (.lit 2) (.var "fe.T")).evalB B valid = some (2 * a.T) :=
    evalB_bin_iff.mpr ⟨2, a.T, two, ht, rfl, hTwiceT⟩
  have block : (Expr.sub (.mul (.lit 2) (.var "fe.T")) (.lit 1)).evalB B valid =
      some (2 * a.T - 1) :=
    evalB_bin_iff.mpr ⟨2 * a.T, 1, twiceT, one, rfl, by omega⟩
  have interpolation :
      (Expr.mul (.var "fe.n") (.sub (.mul (.lit 2) (.var "fe.T")) (.lit 1))).evalB B valid =
        some (a.n * (2 * a.T - 1)) :=
    evalB_bin_iff.mpr ⟨a.n, 2 * a.T - 1, hn, block, rfl, hInterpolation⟩
  let expanded := valid.setVar "fe.a" (agents a)
  have hSetA : Run B (.assign "fe.a" (.add (.mul (.mul (.lit 2) (.var "fe.k")) (.var "fe.n"))
      (.mul (.var "fe.n") (.sub (.mul (.lit 2) (.var "fe.T")) (.lit 1))))) valid expanded _ :=
    Run.assign (evalB_bin_iff.mpr ⟨2 * a.k * a.n, a.n * (2 * a.T - 1),
      original, interpolation, rfl, haB⟩)
  have ha : (Expr.var "fe.a").evalB B expanded = some (agents a) :=
    evalB_var_iff.mpr ⟨by simp [expanded], by simpa [expanded] using haB⟩
  let squareA := expanded.setVar "fe.a2" (agents a * agents a)
  have hSetA2 : Run B (.assign "fe.a2" (.mul (.var "fe.a") (.var "fe.a"))) expanded squareA _ :=
    Run.assign (evalB_bin_iff.mpr ⟨agents a, agents a, ha, ha, rfl, ha2B⟩)
  have hVarN' : squareA.vars "fe.n" = a.n := by simpa [squareA, expanded] using hVarN
  have hn' : (Expr.var "fe.n").evalB B squareA = some a.n :=
    evalB_var_iff.mpr ⟨hVarN'.symm, hVarN' ▸ hnB⟩
  let squareN := squareA.setVar "fe.n2" (a.n * a.n)
  have hSetN2 : Run B (.assign "fe.n2" (.mul (.var "fe.n") (.var "fe.n"))) squareA squareN _ :=
    Run.assign (evalB_bin_iff.mpr ⟨a.n, a.n, hn', hn', rfl, hn2B⟩)
  let τ := squareN.setVar "fe.source.copy" 0
  have hSetCopy : Run B (.assign "fe.source.copy" (.lit 0)) squareN τ _ :=
    Run.assign (evalB_lit_iff.mpr ⟨rfl, by omega⟩)
  have hr := hReadLength.seq (hReadN.seq (hReadK.seq (hReadT.seq (hReadD.seq
    (hSetRemaining.seq (hSetValid.seq (hSetA.seq (hSetA2.seq (hSetN2.seq hSetCopy)))))))))
  refine ⟨τ, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact (show Run B header σ τ _ from hr).mono (by decide)
  · simp [Dimensions, τ, squareN, squareA, expanded, valid, remaining, dRead, tRead, kRead, nRead]
  · simp [τ, squareN, squareA, expanded, valid, remaining]
  · simp [τ, squareN, squareA, expanded, valid]
  · intro u hu
    apply hInputBounded u
    change u ∈ rest at hu
    rw [hInput]
    change u ∈ (words a).length :: a.n :: a.k :: a.T :: a.d :: rest
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))))

/-- Fresh initial environment to every exact source bank and dimension field. -/
theorem from_initEnv (a : Input) (B H : ℕ) (hB : 4 < B) (hHB : H < B) (hH : 1 ≤ H)
    (hDim : HeaderBound a B) (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u ≤ H) :
    Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) program
      (fun _ τ => Data a τ ∧ τ.inp = [] ∧ τ.out = []) (programCost a H) := by
  let tailS := encodeRational a.bmax ++ encodeRational a.rho
  let tailP := encodeVector a.p ++ tailS
  let tailX := encodeRows a.x ++ tailP
  let tailU := encodeRows a.u ++ tailX
  have hnB : a.n * a.n < B := by unfold HeaderBound at hDim; omega
  have haB : agents a < B := by unfold HeaderBound at hDim; omega
  have ha2B : agents a * agents a < B := by unfold HeaderBound at hDim; omega
  have hWordSplit : words a = [a.n, a.k, a.T, a.d] ++ tailU := by
    simp only [words, tailU, tailX, tailP, tailS, List.append_assoc]
  have hUlen : tailU.length < B := by
    rw [hWordSplit, List.length_append] at hLength
    omega
  have hXlen : tailX.length < B := by
    simp only [tailU, List.length_append] at hUlen
    omega
  have hPlen : tailP.length < B := by
    simp only [tailX, List.length_append] at hXlen
    omega
  have hSlen : tailS.length < B := by
    simp only [tailP, List.length_append] at hPlen
    omega
  have hUwords : ∀ u ∈ tailU, u ≤ H := by
    intro u hu
    apply hWords u
    rw [hWordSplit]
    exact List.mem_append_right _ hu
  have hXwords : ∀ u ∈ tailX, u ≤ H :=
    fun u hu => hUwords u (List.mem_append_right _ hu)
  have hPwords : ∀ u ∈ tailP, u ≤ H :=
    fun u hu => hXwords u (List.mem_append_right _ hu)
  have hSwords : ∀ u ∈ tailS, u ≤ H :=
    fun u hu => hPwords u (List.mem_append_right _ hu)
  have hU := Lax109476Proofs.RamReadMatrix.readRows_valid_spec B H a.n a.n
    "fe.source.u" a.u tailX (by omega) hHB hH hnB hUlen hUwords
  have hX := Lax109476Proofs.RamReadMatrix.readRows_valid_spec B H (agents a) (agents a)
    "fe.recovery.x" a.x tailP (by omega) hHB hH ha2B hXlen hXwords
  have hP := Lax109476Proofs.RamReadArray.readArray_valid_spec B H (agents a) "fe.common.price"
    tailP a.p tailS (by omega) hHB hH haB hPlen hPwords (readVector_encode _ _ _)
  have hS := Lax109476Proofs.RamReadArray.readArray_valid_spec B H 2 "projection.input.scalar"
    tailS (scalarVector a) [] (by omega) hHB hH (by omega) hSlen hSwords (by
      change Lax109476Proofs.WordDecoding.readVector 2 (encodeRational a.bmax ++ encodeRational a.rho) = _
      rw [← scalarVector_words]
      simpa using readVector_encode 2 (scalarVector a) [])
  have hb := FairDivision.FE.rationalPareto_encodeVector_height (scalarVector a) H (by
    rw [scalarVector_words]
    exact hSwords)
  have hScalars := copyScalars_spec a B H (by omega) hHB
    (by simpa [scalarVector] using hb 0) (by simpa [scalarVector] using hb 1)
  intro σ hInit
  have hInputBounded : σ.InpBounded B := by
    rw [hInit]
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLength
    · exact (hWords u hu).trans_lt hHB
  obtain ⟨υ, hHead, hDimensions, hInpU, hRemainingU, hValidU, hBoundedU, _, _⟩ :=
    header_spec a B hB hDim hLength (fun u hu => (hWords u hu).trans_lt hHB) σ
      ⟨by rw [hInit]; rfl, hInputBounded⟩
  have hRemainingEq : (words a).length - 4 = tailU.length := by
    rw [hWordSplit, List.length_append]
    simp <;> omega
  have hInpUEq : υ.inp = tailU := by
    simpa only [tailU, tailX, tailP, tailS, List.append_assoc] using hInpU
  let readyU := υ.setVar "vec.n" (a.n * a.n)
  have hSetU : Run B (.assign "vec.n" (.var "fe.n2")) υ readyU 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hDimensions.2.2.2.2.2.2.1.symm,
      hDimensions.2.2.2.2.2.2.1 ▸ hnB⟩)
  have hToU := hHead.seq hSetU
  have initialCapacity {K : ℕ} {c : Com} {ρ : Env} (hr : Run B c σ ρ K) (port : String) :
      (ρ.arrs port).length = extent a port := by
    rw [run_array_length hr port, hInit]
    simp [initEnv]
  obtain ⟨η, hReadU, hRawU, hInpX, hRemainingX, hValidX, hBoundedX, _⟩ := hU readyU
    ⟨(initialCapacity hToU "fe.source.u.s").trans (by simp [extent, sourceArrays]),
      (initialCapacity hToU "fe.source.u.n").trans (by simp [extent, sourceArrays]),
      (initialCapacity hToU "fe.source.u.d").trans (by simp [extent, sourceArrays]),
      hInpUEq, hRemainingU.trans hRemainingEq, hValidU, hBoundedU, by simp [readyU]⟩
  have ha2η := ((hSetU.seq hReadU).frame_var "fe.a2" (by decide)).trans hDimensions.2.2.2.2.2.1
  let readyX := η.setVar "vec.n" (agents a * agents a)
  have hSetX : Run B (.assign "vec.n" (.var "fe.a2")) η readyX 2 :=
    Run.assign (evalB_var_iff.mpr ⟨ha2η.symm, ha2η ▸ ha2B⟩)
  have hToX := hToU.seq (hReadU.seq hSetX)
  obtain ⟨θ, hReadX, hRawX, hInpP, hRemainingP, hValidP, hBoundedP, _⟩ := hX readyX
    ⟨(initialCapacity hToX "fe.recovery.x.s").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays]),
      (initialCapacity hToX "fe.recovery.x.n").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays]),
      (initialCapacity hToX "fe.recovery.x.d").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays]),
      hInpX, hRemainingX, hValidX, hBoundedX, by simp [readyX]⟩
  have haθ := ((hSetU.seq (hReadU.seq (hSetX.seq hReadX))).frame_var "fe.a" (by decide)).trans
    hDimensions.2.2.2.2.1
  let readyP := θ.setVar "vec.n" (agents a)
  have hSetP : Run B (.assign "vec.n" (.var "fe.a")) θ readyP 2 :=
    Run.assign (evalB_var_iff.mpr ⟨haθ.symm, haθ ▸ haB⟩)
  have hToP := hToX.seq (hReadX.seq hSetP)
  obtain ⟨ξ, hReadP, hRawP, hInpS, hRemainingS, hValidS, hBoundedS, _⟩ := hP readyP
    ⟨(initialCapacity hToP "fe.common.price.s").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays]),
      (initialCapacity hToP "fe.common.price.n").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays]),
      (initialCapacity hToP "fe.common.price.d").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays]),
      hInpP, hRemainingP, hValidP, hBoundedP, by simp [readyP]⟩
  let readyS := ξ.setVar "vec.n" 2
  have hSetS : Run B (.assign "vec.n" (.lit 2)) ξ readyS 2 :=
    Run.assign (by simp [Expr.evalB, fit, show 2 < B by omega])
  have hToS := hToP.seq (hReadP.seq hSetS)
  obtain ⟨ζ, hReadS, hRawS, hEmpty, _, _, _, _⟩ := hS readyS
    ⟨(initialCapacity hToS "projection.input.scalar.s").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays]),
      (initialCapacity hToS "projection.input.scalar.n").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays]),
      (initialCapacity hToS "projection.input.scalar.d").trans
        (by simp [extent, sourceArrays, resultArrays, expandedArrays, priceArrays, scalarArrays]),
      hInpS, hRemainingS, hValidS, hBoundedS, by simp [readyS]⟩
  obtain ⟨τ, hCopy, hBmax, hRho⟩ := hScalars ζ (by
    simpa only [scalarVector, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ] using hRawS)
  have hAfterP := hSetS.seq (hReadS.seq hCopy)
  have hAfterX := hSetP.seq (hReadP.seq hAfterP)
  have hAfterU := hSetX.seq (hReadX.seq hAfterX)
  have hFromHeader := hSetU.seq (hReadU.seq hAfterU)
  have hUτ := represents_frame hAfterU "fe.source.u" _ hRawU
    (by decide) (by decide) (by decide)
  have hXτ := represents_frame hAfterX "fe.recovery.x" _ hRawX
    (by decide) (by decide) (by decide)
  have hPτ := represents_frame hAfterP "fe.common.price" _ hRawP
    (by decide) (by decide) (by decide)
  have hDimsτ : Dimensions a τ := by
    simpa only [Dimensions, hFromHeader.frame_var "fe.n" (by decide),
      hFromHeader.frame_var "fe.k" (by decide), hFromHeader.frame_var "fe.T" (by decide),
      hFromHeader.frame_var "fe.d" (by decide), hFromHeader.frame_var "fe.a" (by decide),
      hFromHeader.frame_var "fe.a2" (by decide), hFromHeader.frame_var "fe.n2" (by decide),
      hFromHeader.frame_var "fe.source.copy" (by decide)] using hDimensions
  refine ⟨τ, ?_, ⟨?_, ?_, hPτ, hBmax, hRho, hDimsτ⟩, ?_, ?_⟩
  · simpa only [program, programCost, readVector, Nat.add_assoc] using
      hHead.seq ((hSetU.seq hReadU).seq ((hSetX.seq hReadX).seq ((hSetP.seq hReadP).seq hAfterP)))
  · simpa only [RationalMatrixRows.flat_eq_flatten] using hUτ
  · rw [RationalMatrixRows.flat_eq_flatten]
    exact hXτ
  · exact (hCopy.frame_inp (by decide)).trans hEmpty
  · rw [(hHead.seq hFromHeader).out_eq (by decide), hInit] <;> rfl

end FairDivision.FE.Hardness.ProjectionFreshInputRAM
