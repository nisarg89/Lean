import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoMarginReadRAM
import ArithmeticPrograms.LinearProgramming.LaxGuardedOptimalTagReader
import ArithmeticPrograms.LinearProgramming.LaxOptimalCertificateFlatPayload
import Mathlib.Tactic

/-!
# Canonical optimal Pareto LP reply to one Boolean word

The guarded Lax parser reads a canonical optimal certificate into
represented rational arrays. A constant-time coordinate read then
tests the gain margin. The parser command is uniform in both LP
dimensions; the variable margin address is a scalar register.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476.RationalCertificates
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.Optimization

/-- Guard the optimal tag, then write its positive margin bit. -/
def rationalParetoOptimalReplyCommand (source : String) : Com :=
  .seq
    (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector source)
    (.ite (.eq (.var "input.valid") (.lit 1))
      (rationalParetoReadMarginPositive source)
      (.write (.lit 0)))

/-- On a canonical optimal certificate, the reply command emits the
Boolean comparison of its exact rational gain margin with zero. -/
theorem rationalParetoOptimalReplyCommand_optimal_spec
    {n m : ℕ}
    (x : Fin (n * m + 1) → ℚ)
    (dual : Fin
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1)) → ℚ)
    (B M : ℕ) (source : String)
    (hB : 2 < B) (hM : M < B) (hMOne : 1 ≤ M)
    (hN : (n * m + 1) +
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1)) < B)
    (hInput : (encodeCertificate (.optimal x dual)).length < B)
    (hWords : ∀ u ∈ encodeVector (flatOptimalPayload x dual),
      u ≤ M)
    (hPayload : ∀ j : Fin ((n * m + 1) +
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))),
      Height (flatOptimalPayload x dual j) M) :
    let margin := rationalParetoColumnCode n m (.inr ())
    let N := (n * m + 1) +
      ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))
    Spec B
      (fun σ => Represents source (List.replicate N 0) σ ∧
        σ.inp = encodeCertificate (.optimal x dual) ∧
        σ.vars "input.remaining" =
          (encodeCertificate (.optimal x dual)).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B ∧ σ.vars "vec.n" = N ∧
        σ.vars "fe.margin.index" = margin.val)
      (rationalParetoOptimalReplyCommand source)
      (fun σ τ =>
        τ.out = σ.out ++ [if 0 < x margin then 1 else 0])
      (((36 * M.size + 82) * N + 30) + 25) := by
  dsimp
  let margin := rationalParetoColumnCode n m (.inr ())
  let qs := List.ofFn (flatOptimalPayload x dual)
  intro σ ⟨hRep, hInp, hRemain, hValid, hBounded,
    hVec, hIndex⟩
  obtain ⟨υ, hrRead, hRepυ, _, _, hValidυ,
      _, hVecυ⟩ :=
    (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector_spec
      B M source (flatOptimalPayload x dual)
      hB hM hMOne hN
      (by simpa [encodeOptimalCertificate_flat] using hInput)
      hWords)
      σ ⟨hRep, by simpa [encodeOptimalCertificate_flat] using hInp,
        by simpa [encodeOptimalCertificate_flat] using hRemain,
        hValid, hBounded, hVec⟩
  have hReaderFrame : "fe.margin.index" ∉
      (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector source).wvars := by
    simp only [LaxGuardedOptimalTagReader.guardedOptimalTagAndVector,
      Lax109476Proofs.RamReadArray.readLoop,
      Lax109476Proofs.RamReadArray.readStep, storeReduced, Com.wvars]
    decide
  have hReaderNoWrite :
      (LaxGuardedOptimalTagReader.guardedOptimalTagAndVector source).NoWrite := by
    simp only [LaxGuardedOptimalTagReader.guardedOptimalTagAndVector,
      Lax109476Proofs.RamReadArray.readLoop,
      Lax109476Proofs.RamReadArray.readStep, storeReduced, Com.NoWrite]
    decide
  have hIndexυ : υ.vars "fe.margin.index" = margin.val :=
    (hrRead.frame_var _ hReaderFrame).trans hIndex
  have hi : margin.val < qs.length := by
    simp [qs]
    have hm := margin.isLt
    omega
  have hQsB : qs.length < B := by
    simpa only [qs, List.length_ofFn] using hN
  have hq : qs[margin.val] = x margin := by
    have hList : qs = List.ofFn x ++ List.ofFn dual :=
      List.ofFn_fin_append x dual
    have hPrimal : margin.val < (List.ofFn x).length := by
      simpa only [List.length_ofFn] using margin.isLt
    have hGet : qs.getD margin.val 0 = x margin := by
      rw [hList, List.getD_append _ _ _ _ hPrimal,
        List.getD_eq_getElem _ _ hPrimal]
      simpa only [List.getElem_ofFn, Fin.eta]
    simpa only [List.getD_eq_getElem _ _ hi] using hGet
  have hHeight : Height qs[margin.val] M := by
    rw [hq]
    have h := hPayload
      (Fin.castAdd
        ((m * 2 + (n * 2 + (n + 1))) + (n * m + 1))
        margin)
    simpa [flatOptimalPayload, Fin.addCases_left] using h
  obtain ⟨τ, hrMargin, hOut⟩ :=
    (rationalParetoReadMarginPositive_spec
      B source qs margin.val hi
      (by omega) (hi.trans hQsB)
      (hHeight.1.trans_lt hM)
      (hHeight.2.trans_lt hM))
      υ ⟨by simpa [qs] using hRepυ, hIndexυ⟩
  have hb :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some true := by
    simpa [hValidυ] using evalB_condEq
      (evalB_var (B := B) (σ := υ)
        (x := "input.valid") (by rw [hValidυ]; omega))
      (evalB_lit (by omega : 1 < B))
  have hRun := hrRead.seq
    (Run.ite_true (d := Com.write (.lit 0)) hb hrMargin)
  refine ⟨τ, ?_, ?_⟩
  · simpa [rationalParetoOptimalReplyCommand] using
      hRun.mono (by simp only [Cond.size, Expr.size]; omega)
  · change τ.out = σ.out ++ [if 0 < x margin then 1 else 0]
    rw [hOut, hrRead.out_eq hReaderNoWrite, hq]

end FairDivision.FE
