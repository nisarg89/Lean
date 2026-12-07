import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxClassifiedCoefficientRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoFlatArrayLoop
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Mathlib.Tactic

/-!
# Shared counted flat-array producer for the three FE exact LPs

The common-gain, column-completion, and support-correction requests all
use the same Lax rational wire order and the same four-way classified
coefficient executor.  This module certifies one fixed counted loop
and one exact serialization step.  Each LP supplies its own classifier
and one-entry proof; no solver proposition is introduced here.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExactLPFlatProducer

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.Optimization

/-- One classified rational datum, stored at the current cursor. -/
def entryBody (classify : Com) (target : String) : Com :=
  .seq classify
    (.seq FairDivision.FE.comparisonLaxClassifiedCoefficient
      (.seq (.assign "vec.i" (.var "build.i"))
        (.seq (storeReduced target)
          (.assign "build.i"
            (.add (.var "build.i") (.lit 1))))))

/-- Fixed counted rational array producer. -/
def flatProducer (classify : Com)
    (target : String) : Com :=
  .seq (.assign "build.i" (.lit 0))
    (.while (.lt (.var "build.i")
      (.var "build.count"))
      (entryBody classify target))

/-- The loop and serializer compose after the local exact-entry Spec.
The local Spec is discharged by the classifier and bank modules for
each of the three manuscript LPs. -/
theorem flatProduceAndWrite_of_entry_spec
    {m n : ℕ} (P : Lax109476.LinearProgram.Program ℚ m n)
    (B H Kb : ℕ) (target : String)
    (classify : Com) (Context : Env → Prop)
    (hB : 1 < B)
    (hHeight : H < B)
    (hCount :
      (flatProgramData P).length < B)
    (hProgram : ∀ q ∈ flatProgramData P,
      Lax109476Proofs.RationalArithmeticBounds.Height q H)
    (hContextZero : ∀ σ, Context σ →
      Context (σ.setVar "build.i" 0))
    (hRows : ∀ σ, Context σ → σ.vars "fe.rows" = m)
    (hCols : ∀ σ, Context σ → σ.vars "fe.split" = n)
    (hCountVar : ∀ σ, Context σ →
      σ.vars "build.count" = (flatProgramData P).length)
    (hEntry : ∀ (current : List ℚ) (i : ℕ),
      RationalPrefixFilled (flatProgramData P)
        current i →
      ∀ (hi : i < (flatProgramData P).length),
      Spec B
        (fun σ => Represents target current σ ∧
          σ.vars "build.i" = i ∧
          σ.vars "build.count" =
            (flatProgramData P).length ∧
          Context σ)
        (entryBody classify target)
        (fun _ τ => Represents target
          (current.set i ((flatProgramData P).get ⟨i, hi⟩)) τ ∧
          τ.vars "build.i" = i + 1 ∧
          τ.vars "build.count" =
            (flatProgramData P).length ∧
          Context τ)
        Kb)
    (hNoWrite : classify.NoWrite) :
    Spec B
      (fun σ => Represents target
          (List.replicate
            (flatProgramData P).length 0) σ ∧
        Context σ)
      (.seq (flatProducer classify target)
        (writeProgramFromFlatArrayDynamic target))
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram P)
      ((Kb + 4) * (flatProgramData P).length + 6 +
        (35 * (flatProgramData P).length + 12)) := by
  have hLoop := rationalParetoFlatArrayLoop_spec
    B Kb target "build.count" "build.i"
    (flatProgramData P)
    (entryBody classify target) Context
    hCount (by decide) hEntry
  have hWrite := writeProgramFromFlatArrayDynamic_spec
    P B H target hB hHeight
      (by simpa only [flatProgramData_length] using hCount) hProgram
  simp only [← flatProgramData_length P] at hWrite
  have hNoWriteLoop : (flatProducer classify target).NoWrite := by
    change True ∧ classify.NoWrite ∧
      FairDivision.FE.comparisonLaxClassifiedCoefficient.NoWrite ∧
      True ∧ (storeReduced target).NoWrite ∧ True
    exact ⟨True.intro, hNoWrite, by decide,
      True.intro, by simp [storeReduced, Com.NoWrite], True.intro⟩
  intro σ ⟨hZero, hCtx⟩
  obtain ⟨υ, hRunLoop, hTarget, hCtxυ⟩ :=
    hLoop σ ⟨hZero,
      hCountVar σ hCtx,
      hContextZero σ hCtx⟩
  obtain ⟨τ, hRunWrite, hOut⟩ := hWrite υ
    ⟨hTarget, hRows υ hCtxυ,
      hCols υ hCtxυ,
      hCountVar υ hCtxυ⟩
  refine ⟨τ, ?_, ?_⟩
  · simpa only [flatProducer] using
      hRunLoop.seq hRunWrite
  · change τ.out = σ.out ++ Lax109476.RationalEncoding.encodeProgram P
    rw [hOut, hRunLoop.out_eq hNoWriteLoop]

end ExactLPFlatProducer
end FairDivision.FE.Hardness
