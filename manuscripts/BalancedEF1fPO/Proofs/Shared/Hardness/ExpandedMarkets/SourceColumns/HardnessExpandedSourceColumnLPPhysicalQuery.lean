import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedLPProducerContext
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPClassifierSpec
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPClassifiedEntry
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceColumns.HardnessExpandedSourceColumnLPDataHeight
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.HardnessExactLPFlatProducerShell
import Mathlib.Tactic

/-!
# Physical exact source-column LP request

The prepared rational source bank and Boolean support table are read
by a fixed classifier/selector loop.  The loop fills the Lax flat
array in wire order and the shared writer emits the exact source-column
LP request consumed by the verified rational solver.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace SourceColumnLP

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRational
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open ExactLPFlatProducer

/-- One fixed command constructs and emits the column LP query. -/
def columnLPPhysicalQuery : Com :=
  .seq (flatProducer columnLPFlatClassifierRAM
    "fe.column.lp")
    (writeProgramFromFlatArrayDynamic "fe.column.lp")

def ColumnProducerContext {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ) : Env → Prop :=
  ExpandedLPProducer.Context (sourceBank Y q M)
    (SupportCorrectionLP.allowedWordArray allowed)
    n (Fintype.card (Constraint n))
    (Fintype.card (Variable n)) (entryCount n)

private def ColumnCode {n : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (t : Fin (entryCount n)) (σ : Env) : Prop :=
  σ.vars "fe.entry.kind" = (flatCode allowed t).kind ∧
  ((flatCode allowed t).kind = 3 →
    σ.vars "fe.bank.index" =
      (flatCode allowed t).bankIndex ∧
    σ.vars "fe.bank.negative" =
      (flatCode allowed t).negative)

/-- The complete source-column LP request is produced with a linear
number of fixed-cost iterations over its flat rational data. -/
theorem columnLPPhysicalQuery_spec
    {n HY HQ HM : ℕ}
    (allowed : Fin n → Fin n → Bool)
    (Y : Fin n → Fin n → ℚ)
    (q : Fin n → ℚ) (M : ℚ)
    (B : ℕ)
    (hWidth : ColumnClassifierWidth n B)
    (hHeightB : queryHeight HY HQ
      (priceCapHeight q HY HQ HM)
      (budgetHeight q HY) < B)
    (hCountB : entryCount n < B)
    (hY : ∀ i g, Height (Y i g) HY)
    (hq : ∀ g, Height (q g) HQ)
    (hM : Height M HM) :
    Spec B
      (fun σ =>
        Represents "fe.column.lp"
          (List.replicate (entryCount n) 0) σ ∧
        ColumnProducerContext allowed Y q M σ)
      columnLPPhysicalQuery
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram
          (program allowed Y q M))
      ((549 + 4) * entryCount n + 6 +
        (35 * entryCount n + 12)) := by
  let data := flatProgramData (program allowed Y q M)
  have hLen : data.length = entryCount n := by
    simp [data, entryCount, flatProgramData_length]
  have hListLength : (flatProgramData (program allowed Y q M)).length = entryCount n := hLen
  have hMargin : entryCount n + n * n + n + 16 < B :=
    (Nat.le_self_pow (n := 2) (by decide) _).trans_lt hWidth.bound
  have hnCount : n ≤ entryCount n := by
    change n ≤ Fintype.card (Constraint n) * Fintype.card (Variable n) +
      Fintype.card (Constraint n) + Fintype.card (Variable n)
    rw [var_card]
    omega
  have hProgram := program_height_from_inputs
    allowed Y q M hY hq hM
  have hEntry : ∀ (current : List ℚ) (i : ℕ),
      RationalPrefixFilled data current i →
      ∀ (hi : i < data.length),
      Spec B
        (fun σ => Represents "fe.column.lp" current σ ∧
          σ.vars "build.i" = i ∧
          σ.vars "build.count" = data.length ∧
          ColumnProducerContext allowed Y q M σ)
        (entryBody columnLPFlatClassifierRAM
          "fe.column.lp")
        (fun _ τ => Represents "fe.column.lp"
          (current.set i (data.get ⟨i, hi⟩)) τ ∧
          τ.vars "build.i" = i + 1 ∧
          τ.vars "build.count" = data.length ∧
          ColumnProducerContext allowed Y q M τ)
        549 := by
    intro current i hPrefix hi
    let t : Fin (entryCount n) :=
      ⟨i, by simpa [hLen] using hi⟩
    have hCur : i < current.length := by
      rw [hPrefix.1]
      exact hi
    have hDatum : Height data[i]
        (queryHeight HY HQ
          (priceCapHeight q HY HQ HM)
          (budgetHeight q HY)) := by
      exact hProgram _ (List.getElem_mem hi)
    have hClass : Spec B
        (fun σ => ColumnProducerContext allowed Y q M σ ∧
          σ.vars "build.i" = i)
        columnLPFlatClassifierRAM
        (fun _ τ => ColumnCode allowed t τ) 430 := by
      intro σ ⟨hctx, hcursor⟩
      change ExpandedLPProducer.Context _ _ _ _ _ _ σ at hctx
      rcases hctx with ⟨_, hallowed, hn, _, hn2,
        hrows, hcols, _⟩
      have hraw := columnLPFlatClassifierRAM_spec
        allowed hWidth t σ
        ⟨hallowed, hcursor, hn, hn2,
          hrows, hcols⟩
      simpa [ColumnCode] using hraw
    have hClassPres : ∀ σ τ,
        Run B columnLPFlatClassifierRAM σ τ 430 →
          ColumnProducerContext allowed Y q M σ →
          ColumnProducerContext allowed Y q M τ := by
      intro σ τ hrun hctx
      exact ExpandedLPProducer.context_frame
        (sourceBank Y q M)
        (SupportCorrectionLP.allowedWordArray allowed)
        n (Fintype.card (Constraint n))
        (Fintype.card (Variable n)) (entryCount n)
        hrun hctx
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide)
    have hSelect : Spec B
        (fun σ => ColumnProducerContext allowed Y q M σ ∧
          ColumnCode allowed t σ)
        FairDivision.FE.comparisonLaxClassifiedCoefficient
        (fun _ τ => FractionOutput data[i] τ) 100 := by
      have hraw := classifiedEntry_spec
        allowed Y q M B t
        (by omega)
        (by omega)
        (by omega)
        hHeightB hY hq hM
      intro σ ⟨hctx, hcode⟩
      change ExpandedLPProducer.Context _ _ _ _ _ _ σ at hctx
      rcases hctx with ⟨hbank, _, hn, hm, _,
        _, _, _⟩
      have hresult := hraw σ
        ⟨hbank, hn, hm, hcode⟩
      simpa [data, ColumnCode] using hresult
    have hBodyPres : ∀ σ τ,
        Run B
          (entryBody columnLPFlatClassifierRAM
            "fe.column.lp") σ τ (430 + 119) →
          ColumnProducerContext allowed Y q M σ →
          ColumnProducerContext allowed Y q M τ := by
      intro σ τ hrun hctx
      exact ExpandedLPProducer.context_frame
        (sourceBank Y q M)
        (SupportCorrectionLP.allowedWordArray allowed)
        n (Fintype.card (Constraint n))
        (Fintype.card (Variable n)) (entryCount n)
        hrun hctx
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide)
    simpa only [List.get_eq_getElem] using
      entryBody_of_classifier_and_selector_spec
        "fe.column.lp" columnLPFlatClassifierRAM
        (ColumnProducerContext allowed Y q M)
        (ColumnCode allowed t)
        data current i hi hCur
        (by omega)
        (by omega) hHeightB hDatum
        (by decide) (by decide) (by decide)
        (by decide) (by decide)
        hClass hClassPres hSelect hBodyPres
  have hShell := flatProduceAndWrite_of_entry_spec
    (program allowed Y q M) B
    (queryHeight HY HQ
      (priceCapHeight q HY HQ HM)
      (budgetHeight q HY))
    549 "fe.column.lp" columnLPFlatClassifierRAM
    (ColumnProducerContext allowed Y q M)
    (by omega)
    hHeightB (by simpa only [hListLength] using hCountB)
    hProgram
    (by
      intro σ h
      simpa only [ColumnProducerContext, ExpandedLPProducer.Context, Represents,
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
  simpa only [columnLPPhysicalQuery, hListLength] using hShell

end SourceColumnLP
end FairDivision.FE.Hardness
