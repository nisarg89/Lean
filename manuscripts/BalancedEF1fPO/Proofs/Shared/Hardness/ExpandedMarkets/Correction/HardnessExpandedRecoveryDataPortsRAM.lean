import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.CommonImprovement.HardnessExpandedRationalCommonPriceInputRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedRecoveryAllowedTableRAM
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamEllipsoidUpdate
import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamRationalScalars
import Mathlib.Tactic

/-!
# Shared literal data reader for both source-recovery LPs

Reuse the market/two-vector input format. The matrices are source
utilities and the current source allocation, the first vector is the
price vector, and the first coordinate of the second vector is the
column-completion cap. The remaining second-vector coordinates are
retained metadata and are ignored by these two LP requests. This
internal convention changes no mathematical recovery argument.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RecoveryDataPortsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamRational (FractionOutput)
open Lax109476Proofs.RamEllipsoidUpdate (represents_frame)
open Lax109476Proofs.RamFrame
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.FE.RAMArrayLengthPreservation

abbrev Input := CommonPriceInputRAM.Input

def capValue (a : Input) : ℚ := a.xi ⟨0, a.market.2⟩

def sourceMatrixArrays : List String :=
  ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
    "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d",
    "fe.source.u.s", "fe.source.u.n", "fe.source.u.d",
    "fe.recovery.Y.s", "fe.recovery.Y.n", "fe.recovery.Y.d"]

def sourceVectorArrays : List String :=
  ["fe.common.alpha.s", "fe.common.alpha.n", "fe.common.alpha.d",
    "fe.common.xi.s", "fe.common.xi.n", "fe.common.xi.d",
    "fe.recovery.q.s", "fe.recovery.q.n", "fe.recovery.q.d"]

/-- Source capacities, extended later by each isolated LP workspace. -/
def extent (n : ℕ) (name : String) : ℕ :=
  if name ∈ sourceMatrixArrays then n * n
  else if name ∈ sourceVectorArrays then n else 0

def Capacities (n : ℕ) (σ : Env) : Prop :=
  (∀ name ∈ sourceMatrixArrays, (σ.arrs name).length = n * n) ∧
  (∀ name ∈ sourceVectorArrays, (σ.arrs name).length = n)

def Data (a : Input) (σ : Env) : Prop :=
  Represents "fe.source.u" (RationalMatrixRows.flat a.market.1.values) σ ∧
  Represents "fe.recovery.Y" (RationalMatrixRows.flat a.market.1.allocation) σ ∧
  Represents "fe.recovery.q" (List.ofFn a.alpha) σ ∧
  Value "fe.column.M" (capValue a) σ ∧
  σ.vars "fe.n" = a.market.1.agents ∧
  σ.vars "fe.n2" = a.market.1.agents * a.market.1.agents

/-- Copies and one indexed scalar read are existing exact library operations. -/
def preparePorts : Com :=
  .seq (.assign "vec.n" (.var "fe.a2"))
    (.seq (Lax109476Proofs.RamCopy.copyRationalArray "fe.recovery.w" "fe.source.u")
      (.seq (Lax109476Proofs.RamCopy.copyRationalArray "fe.recovery.x" "fe.recovery.Y")
        (.seq (.assign "vec.n" (.var "fe.a"))
          (.seq (Lax109476Proofs.RamCopy.copyRationalArray "fe.common.alpha" "fe.recovery.q")
            (.seq (.assign "vec.i" (.lit 0))
              (.seq (Lax109476Proofs.RamArrayResult.load "fe.common.xi")
                (.seq (Lax109476Proofs.RamRationalScalars.save "fe.column.M")
                  (.seq (.assign "fe.n" (.var "fe.a"))
                    (.assign "fe.n2" (.var "fe.a2"))))))))))

@[local simp] def preparePortsCost (n : ℕ) : ℕ :=
  2 + (71 * (n * n) + 24) + (71 * (n * n) + 24) +
    2 + (71 * n + 24) + 2 + 15 + 6 + 2 + 2

/-- The internal source ports contain exactly the represented input
coordinates, with no support bits or derived LP data assumed. -/
theorem preparePorts_spec (a : Input) (B H : ℕ)
    (hB : 1 < B) (hHB : H < B)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hu : ∀ i g, Height (a.market.1.values i g) H)
    (hY : ∀ i g, Height (a.market.1.allocation i g) H)
    (hq : ∀ g, Height (a.alpha g) H) (hCap : Height (capValue a) H) :
    Spec B
      (fun σ => CommonPriceInputRAM.Data a σ ∧ Capacities a.market.1.agents σ)
      preparePorts (fun _ τ => Data a τ) (preparePortsCost a.market.1.agents) := by
  let A := a.market.1.agents
  have hAB : A < B := by dsimp [A]; omega
  have hA2B : A * A < B := by dsimp [A]; omega
  have hU := Lax109476Proofs.RamCopy.copyRationalArray_spec B (A * A) H
    "fe.recovery.w" "fe.source.u"
    (fun t : Fin (A * A) => a.market.1.values (finProdFinEquiv.symm t).1
      (finProdFinEquiv.symm t).2)
    hB hA2B hHB (fun t => hu _ _) (by
      intro x hx y hy
      simp only [Lax109476Proofs.RamCopy.suffixes, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide)
  have hYCopy := Lax109476Proofs.RamCopy.copyRationalArray_spec B (A * A) H
    "fe.recovery.x" "fe.recovery.Y"
    (fun t : Fin (A * A) => a.market.1.allocation (finProdFinEquiv.symm t).1
      (finProdFinEquiv.symm t).2)
    hB hA2B hHB (fun t => hY _ _) (by
      intro x hx y hy
      simp only [Lax109476Proofs.RamCopy.suffixes, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide)
  have hQ := Lax109476Proofs.RamCopy.copyRationalArray_spec B A H
    "fe.common.alpha" "fe.recovery.q" a.alpha hB hAB hHB hq (by
      intro x hx y hy
      simp only [Lax109476Proofs.RamCopy.suffixes, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide)
  have hIdx : 0 < (List.ofFn a.xi).length := by simpa [A] using a.market.2
  have hAtZero : (List.ofFn a.xi)[0]'hIdx = capValue a := by simp [capValue]
  have hCapLoad := Lax109476Proofs.RamArrayResult.load_spec B "fe.common.xi"
    (List.ofFn a.xi) 0 hIdx hB (by omega)
    (hAtZero ▸ hCap.1.trans_lt hHB) (hAtZero ▸ hCap.2.trans_lt hHB)
  have hCapSave := Lax109476Proofs.RamRationalScalars.save_spec B "fe.column.M"
    (capValue a) hB (hCap.1.trans_lt hHB) (hCap.2.trans_lt hHB) (by decide)
  intro σ ⟨⟨hWσ, hXσ, hAlphaσ, hXiσ, hnσ, hn2σ⟩, hCaps⟩
  let matrixReady := σ.setVar "vec.n" (A * A)
  have hSetMatrix : Run B (.assign "vec.n" (.var "fe.a2")) σ matrixReady 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hn2σ.symm, hn2σ ▸ hA2B⟩)
  obtain ⟨υ, hCopyU, hUυ, _, hCountυ⟩ := hU matrixReady
    ⟨by simpa only [RationalMatrixRows.flat, Represents, matrixReady, arrs_setVar] using hWσ,
      hCaps.1 _ (by decide), hCaps.1 _ (by decide), hCaps.1 _ (by decide),
      by simp [matrixReady]⟩
  have hToU := hSetMatrix.seq hCopyU
  have hXυ := represents_frame hToU "fe.recovery.x" _ hXσ
    (by decide) (by decide) (by decide)
  obtain ⟨θ, hCopyY, hYθ, _, _⟩ := hYCopy υ
    ⟨by simpa only [RationalMatrixRows.flat] using hXυ,
      (run_array_length hToU "fe.recovery.Y.s").trans (hCaps.1 _ (by decide)),
      (run_array_length hToU "fe.recovery.Y.n").trans (hCaps.1 _ (by decide)),
      (run_array_length hToU "fe.recovery.Y.d").trans (hCaps.1 _ (by decide)), hCountυ⟩
  have hToY := hToU.seq hCopyY
  have hnθ := (hToY.frame_var "fe.a" (by decide)).trans hnσ
  let vectorReady := θ.setVar "vec.n" A
  have hSetVector : Run B (.assign "vec.n" (.var "fe.a")) θ vectorReady 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hnθ.symm, hnθ ▸ hAB⟩)
  have hToVector := hToY.seq hSetVector
  have hAlphaReady := represents_frame hToVector "fe.common.alpha" _ hAlphaσ
    (by decide) (by decide) (by decide)
  obtain ⟨ξ, hCopyQ, hQξ, _, _⟩ := hQ vectorReady
    ⟨hAlphaReady,
      (run_array_length hToVector "fe.recovery.q.s").trans (hCaps.2 _ (by decide)),
      (run_array_length hToVector "fe.recovery.q.n").trans (hCaps.2 _ (by decide)),
      (run_array_length hToVector "fe.recovery.q.d").trans (hCaps.2 _ (by decide)),
      by simp [vectorReady]⟩
  let capReady := ξ.setVar "vec.i" 0
  have hSetIndex : Run B (.assign "vec.i" (.lit 0)) ξ capReady 2 :=
    Run.assign (by simp [Expr.evalB, fit, show 0 < B by omega])
  have hToIndex := hToVector.seq (hCopyQ.seq hSetIndex)
  have hXiReady := represents_frame hToIndex "fe.common.xi" _ hXiσ
    (by decide) (by decide) (by decide)
  obtain ⟨η, hLoad, hCapη⟩ := hCapLoad capReady ⟨hXiReady, by simp [capReady]⟩
  have hValue : FractionOutput (capValue a) η := hAtZero ▸ hCapη
  obtain ⟨ρ, hSave, hCapρ⟩ := hCapSave η hValue
  have hToCap := hToIndex.seq (hLoad.seq hSave)
  have hnρ := (hToCap.frame_var "fe.a" (by decide)).trans hnσ
  have hn2ρ := (hToCap.frame_var "fe.a2" (by decide)).trans hn2σ
  let dimReady := ρ.setVar "fe.n" A
  let τ := dimReady.setVar "fe.n2" (A * A)
  have hSetN : Run B (.assign "fe.n" (.var "fe.a")) ρ dimReady 2 :=
    Run.assign (evalB_var_iff.mpr ⟨hnρ.symm, hnρ ▸ hAB⟩)
  have hSetN2 : Run B (.assign "fe.n2" (.var "fe.a2")) dimReady τ 2 :=
    Run.assign (evalB_var_iff.mpr ⟨by simpa [dimReady] using hn2ρ.symm,
      by simpa [dimReady] using hn2ρ ▸ hA2B⟩)
  have hTail := hSetIndex.seq (hLoad.seq (hSave.seq (hSetN.seq hSetN2)))
  have hFinalU := represents_frame (hCopyY.seq (hSetVector.seq (hCopyQ.seq hTail)))
    "fe.source.u" _ hUυ (by decide) (by decide) (by decide)
  have hFinalY := represents_frame (hSetVector.seq (hCopyQ.seq hTail))
    "fe.recovery.Y" _ hYθ (by decide) (by decide) (by decide)
  have hFinalQ := represents_frame hTail "fe.recovery.q" _ hQξ
    (by decide) (by decide) (by decide)
  refine ⟨τ, ?_, ?_⟩
  · simpa only [preparePorts, preparePortsCost, A, Nat.add_assoc] using
      hSetMatrix.seq (hCopyU.seq (hCopyY.seq (hSetVector.seq (hCopyQ.seq hTail))))
  · exact ⟨hFinalU, hFinalY, hFinalQ,
      by simpa only [Value, τ, dimReady, vars_setVar, ite_eq_right (by decide : "fe.column.M" ++ ".s" ≠ "fe.n2"),
          ite_eq_right (by decide : "fe.column.M" ++ ".n" ≠ "fe.n2"),
          ite_eq_right (by decide : "fe.column.M" ++ ".d" ≠ "fe.n2"),
          ite_eq_right (by decide : "fe.column.M" ++ ".s" ≠ "fe.n"),
          ite_eq_right (by decide : "fe.column.M" ++ ".n" ≠ "fe.n"),
          ite_eq_right (by decide : "fe.column.M" ++ ".d" ≠ "fe.n")] using hCapρ,
      by simp [τ, dimReady, A], by simp [τ, A]⟩

def program : Com := .seq CommonPriceInputRAM.program preparePorts

def programCost (n H : ℕ) : ℕ :=
  CommonPriceInputRAM.programCost n H + preparePortsCost n

/-- The source reader works in any larger fixed workspace satisfying
these capacities, allowing the two LP requests to have separate banks. -/
theorem program_spec (a : Input) (B H : ℕ)
    (hB : 2 < B) (hHB : H < B) (hH : 1 ≤ H)
    (hDim : a.market.1.agents * a.market.1.agents + a.market.1.agents + 1 < B)
    (hLength : (CommonPriceInputRAM.words a).length < B)
    (hWords : ∀ u ∈ CommonPriceInputRAM.words a, u ≤ H) :
    Spec B
      (fun σ => σ.inp = (CommonPriceInputRAM.words a).length :: CommonPriceInputRAM.words a ∧
        σ.InpBounded B ∧ Capacities a.market.1.agents σ)
      program (fun σ τ => Data a τ ∧ τ.inp = [] ∧ τ.out = σ.out)
      (programCost a.market.1.agents H) := by
  rcases CommonPriceInputRAM.heights a H hWords with ⟨hu, hY, hq, hXi⟩
  have hRead := CommonPriceInputRAM.program_spec a B H hB hHB hH hDim hLength hWords
  have hPorts := preparePorts_spec a B H (by omega) hHB hDim hu hY hq (hXi _)
  intro σ ⟨hInput, hBounded, hCaps⟩
  obtain ⟨υ, hReadRun, hData, hEmpty, hOut⟩ := hRead σ ⟨hInput, hBounded,
    by
      intro name hname
      exact hCaps.1 name (by simp only [sourceMatrixArrays, List.mem_cons, List.mem_singleton] at *; tauto),
    by
      intro name hname
      exact hCaps.2 name (by simp only [sourceVectorArrays, List.mem_cons, List.mem_singleton] at *; tauto)⟩
  have hCapsυ : Capacities a.market.1.agents υ := by
    simpa only [Capacities, run_array_length hReadRun] using hCaps
  obtain ⟨τ, hPortsRun, hDataτ⟩ := hPorts υ ⟨hData, hCapsυ⟩
  refine ⟨τ, by simpa [program, programCost] using hReadRun.seq hPortsRun,
    hDataτ, ?_, ?_⟩
  · exact (hPortsRun.frame_inp (by decide)).trans hEmpty
  · exact (hPortsRun.out_eq (by decide)).trans hOut

end RecoveryDataPortsRAM
end FairDivision.FE.Hardness
