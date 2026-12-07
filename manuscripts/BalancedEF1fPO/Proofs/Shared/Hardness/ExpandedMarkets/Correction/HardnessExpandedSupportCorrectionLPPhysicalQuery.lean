import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedLPProducerContext
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPClassifierSpec
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPClassifiedEntry
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Correction.HardnessExpandedSupportCorrectionLPHeight
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatProducerShell
import Mathlib.Tactic

/-!
# Physical exact support-correction LP request

The correction request shares the counted rational producer and Lax
serializer with the other FE LPs.  Its local classifier reads the
Boolean allowed-edge table and the prepared completed-allocation bank.
The resulting machine word is exactly the rational program request.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SupportCorrectionLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open ExactLPFlatProducer

/-- A fixed counted loop and exact Lax serializer. -/
def correctionLPPhysicalQuery : Com :=
  .seq (flatProducer correctionLPFlatClassifierRAM
    "fe.correction.lp")
    (writeProgramFromFlatArrayDynamic "fe.correction.lp")

def CorrectionProducerContext {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ) :
    Env → Prop :=
  ExpandedLPProducer.Context (sourceBank Y budget)
    (allowedWordArray allowed)
    n (Fintype.card (Constraint n))
    (Fintype.card (Variable n)) (entryCount n)

private def CorrectionCode {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (t : Fin (entryCount n)) (σ : Env) : Prop :=
  σ.vars "fe.entry.kind" = (flatCode allowed t).kind ∧
  ((flatCode allowed t).kind = 3 →
    σ.vars "fe.bank.index" =
      (flatCode allowed t).bankIndex ∧
    σ.vars "fe.bank.negative" =
      (flatCode allowed t).negative)

/-- The physical correction-LP command emits the exact solver query. -/
theorem correctionLPPhysicalQuery_spec
    {n H K : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ) (budget : ℚ)
    (B : ℕ)
    (hWidth : CorrectionClassifierWidth n B)
    (hHeightB : queryHeight H K < B)
    (hCountB : entryCount n < B)
    (hY : ∀ i g, Height (Y i g) H)
    (hbudget : Height budget K) :
    Spec B
      (fun σ =>
        Represents "fe.correction.lp"
          (List.replicate (entryCount n) 0) σ ∧
        CorrectionProducerContext allowed Y budget σ)
      correctionLPPhysicalQuery
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (program allowed Y budget))
      ((519 + 4) * entryCount n + 6 +
        (35 * entryCount n + 12)) := by
  let data := flatProgramData (program allowed Y budget)
  have hLen : data.length = entryCount n := by
    simp [data, entryCount, flatProgramData_length]
  have hListLength : (flatProgramData (program allowed Y budget)).length = entryCount n := hLen
  have hMargin : entryCount n + n * n + n + 12 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hProgram := program_height allowed Y budget
    hY hbudget
  have hEntry : ∀ (current : List ℚ) (i : ℕ),
      RationalPrefixFilled data current i →
      ∀ (hi : i < data.length),
      Spec B
        (fun σ => Represents "fe.correction.lp" current σ ∧
          σ.vars "build.i" = i ∧
          σ.vars "build.count" = data.length ∧
          CorrectionProducerContext allowed Y budget σ)
        (entryBody correctionLPFlatClassifierRAM
          "fe.correction.lp")
        (fun _ τ => Represents "fe.correction.lp"
          (current.set i (data.get ⟨i, hi⟩)) τ ∧
          τ.vars "build.i" = i + 1 ∧
          τ.vars "build.count" = data.length ∧
          CorrectionProducerContext allowed Y budget τ)
        519 := by
    intro current i hPrefix hi
    let t : Fin (entryCount n) :=
      ⟨i, by simpa [hLen] using hi⟩
    have hCur : i < current.length := by
      rw [hPrefix.1]
      exact hi
    have hDatum : Height data[i] (queryHeight H K) :=
      hProgram _ (List.getElem_mem hi)
    have hClass : Spec B
        (fun σ => CorrectionProducerContext allowed Y budget σ ∧
          σ.vars "build.i" = i)
        correctionLPFlatClassifierRAM
        (fun _ τ => CorrectionCode allowed t τ) 400 := by
      intro σ ⟨hctx, hcursor⟩
      change ExpandedLPProducer.Context _ _ _ _ _ _ σ at hctx
      rcases hctx with ⟨_, hallowed, hn, _, hn2,
        hrows, hcols, _⟩
      have hraw := correctionLPFlatClassifierRAM_spec
        allowed hWidth t σ
        ⟨hallowed, hcursor, hn, hn2,
          hrows, hcols⟩
      simpa [CorrectionCode] using hraw
    have hClassPres : ∀ σ τ,
        Run B correctionLPFlatClassifierRAM σ τ 400 →
          CorrectionProducerContext allowed Y budget σ →
          CorrectionProducerContext allowed Y budget τ := by
      intro σ τ hrun hctx
      exact ExpandedLPProducer.context_frame
        (sourceBank Y budget) (allowedWordArray allowed)
        n (Fintype.card (Constraint n))
        (Fintype.card (Variable n)) (entryCount n)
        hrun hctx
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide)
    have hSelect : Spec B
        (fun σ => CorrectionProducerContext allowed Y budget σ ∧
          CorrectionCode allowed t σ)
        FairDivision.FE.comparisonLaxClassifiedCoefficient
        (fun _ τ => FractionOutput data[i] τ) 100 := by
      have hraw := classifiedEntry_spec
        allowed Y budget B t
        (by omega)
        (by omega)
        (by omega)
        hHeightB hY hbudget
      intro σ ⟨hctx, hcode⟩
      change ExpandedLPProducer.Context _ _ _ _ _ _ σ at hctx
      rcases hctx with ⟨hbank, _, hn, hm, _,
        _, _, _⟩
      have hresult := hraw σ
        ⟨hbank, hn, hm, hcode⟩
      simpa [data, CorrectionCode] using hresult
    have hBodyPres : ∀ σ τ,
        Run B
          (entryBody correctionLPFlatClassifierRAM
            "fe.correction.lp") σ τ (400 + 119) →
          CorrectionProducerContext allowed Y budget σ →
          CorrectionProducerContext allowed Y budget τ := by
      intro σ τ hrun hctx
      exact ExpandedLPProducer.context_frame
        (sourceBank Y budget) (allowedWordArray allowed)
        n (Fintype.card (Constraint n))
        (Fintype.card (Variable n)) (entryCount n)
        hrun hctx
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide)
    simpa only [List.get_eq_getElem] using
      entryBody_of_classifier_and_selector_spec
        "fe.correction.lp" correctionLPFlatClassifierRAM
        (CorrectionProducerContext allowed Y budget)
        (CorrectionCode allowed t)
        data current i hi hCur
        (by omega)
        (by omega) hHeightB hDatum
        (by decide) (by decide) (by decide)
        (by decide) (by decide)
        hClass hClassPres hSelect hBodyPres
  have hShell := flatProduceAndWrite_of_entry_spec
    (program allowed Y budget) B (queryHeight H K)
    519 "fe.correction.lp" correctionLPFlatClassifierRAM
    (CorrectionProducerContext allowed Y budget)
    (by omega)
    hHeightB (by simpa only [hListLength] using hCountB)
    hProgram
    (by
      intro σ h
      simpa only [CorrectionProducerContext, ExpandedLPProducer.Context, Represents,
        arrs_setVar, vars_setVar, String.reduceEq, ite_false] using h)
    (by
      intro σ h
      exact h.2.2.2.2.2.1)
    (by
      intro σ h
      exact h.2.2.2.2.2.2.1)
    (by
      intro σ h
      simpa only [hListLength] using h.2.2.2.2.2.2.2)
    hEntry (by decide)
  simpa only [correctionLPPhysicalQuery, hListLength] using hShell

end SupportCorrectionLP
end FairDivision.FE.Hardness
