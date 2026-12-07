import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput
import Lax109476Proofs.RamEncoding
import Lax109476Proofs.RamRationalScalars

/-!
# Shared counted word-prefix and rational-radius writer source

These generic command declarations and the radius specification are moved
unchanged from the expanded determinant-bank writer and its radius facade.
The original files import this module and retain all their original APIs.
The preprocessor needs these same writers without depending on the bank
producer whose output they eventually serialize.
-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalScalars

/-- A fixed list of commands in program order. -/
def sparseFESequence : List Com → Com
  | [] => .skip
  | c :: cs => .seq c (sparseFESequence cs)

/-- Write the live prefix of a fixed-capacity word array, using a
scalar register for its logical length. -/
def sparseFEWriteLivePrefix
    (source countVar : String) : Com :=
  .seq (.assign "output.count" (.var countVar))
    (sparseWriteWordPrefix source)

/-- Copy the saved radius triple into the proved canonical rational
writer's registers. Its writer normalizes the sign of zero. -/
def sparseFEWriteExpandedRadius : Com :=
  .seq (.assign "rat.s" (.var "fe.radius.s"))
    (.seq (.assign "rat.n" (.var "fe.radius.n"))
      (.seq (.assign "rat.d" (.var "fe.radius.d"))
        Lax109476Proofs.RamEncoding.writeReducedFraction))

/-- The expanded-payload radius block is emitted in sixteen
bounded-RAM instructions. -/
theorem sparseFEWriteExpandedRadius_spec
    (B : ℕ) (q : ℚ)
    (hB : 1 < B)
    (hn : q.num.natAbs < B)
    (hd : q.den < B) :
    Spec B
      (Value "fe.radius" q)
      sparseFEWriteExpandedRadius
      (fun σ τ =>
        τ.out = σ.out ++
          Lax109476.RationalEncoding.encodeRational q ∧
        Value "fe.radius" q τ ∧
        τ.arrs = σ.arrs)
      16 := by
  have hwrite :=
    Lax109476Proofs.RamEncoding.writeReducedFraction_spec
      B q hB hn hd
  rintro σ ⟨hval, hnum, hden, hsign⟩
  have hSName : "fe.radius" ++ ".s" = "fe.radius.s" := by decide
  have hNName : "fe.radius" ++ ".n" = "fe.radius.n" := by decide
  have hDName : "fe.radius" ++ ".d" = "fe.radius.d" := by decide
  simp only [hSName, hNName, hDName] at hval hnum hden hsign
  have hsB : σ.vars "fe.radius.s" < B := hsign.trans_lt hB
  have hnB : σ.vars "fe.radius.n" < B := by
    rw [hnum]; exact hn
  have hdB : σ.vars "fe.radius.d" < B := by
    rw [hden]; exact hd
  let σ₁ := σ.setVar "rat.s" (σ.vars "fe.radius.s")
  have hSEval : (Expr.var "fe.radius.s").evalB B σ =
      some (σ.vars "fe.radius.s") := evalB_var hsB
  have hCopyS : Run B (.assign "rat.s" (.var "fe.radius.s")) σ σ₁ 2 :=
    Run.assign hSEval
  let σ₂ := σ₁.setVar "rat.n" (σ.vars "fe.radius.n")
  have hNEval : (Expr.var "fe.radius.n").evalB B σ₁ =
      some (σ.vars "fe.radius.n") := by
    have hnB₁ : σ₁.vars "fe.radius.n" < B := by
      simpa [σ₁, Env.setVar] using hnB
    simpa [σ₁, Env.setVar] using
      (evalB_var (B := B) (σ := σ₁) (x := "fe.radius.n") hnB₁)
  have hCopyN : Run B (.assign "rat.n" (.var "fe.radius.n")) σ₁ σ₂ 2 :=
    Run.assign hNEval
  let σ₃ := σ₂.setVar "rat.d" (σ.vars "fe.radius.d")
  have hDEval : (Expr.var "fe.radius.d").evalB B σ₂ =
      some (σ.vars "fe.radius.d") := by
    have hdB₂ : σ₂.vars "fe.radius.d" < B := by
      simpa [σ₂, σ₁, Env.setVar] using hdB
    simpa [σ₂, σ₁, Env.setVar] using
      (evalB_var (B := B) (σ := σ₂) (x := "fe.radius.d") hdB₂)
  have hCopyD : Run B (.assign "rat.d" (.var "fe.radius.d")) σ₂ σ₃ 2 :=
    Run.assign hDEval
  have hWriterPre : Lax109476Proofs.RamRational.FractionOutput q σ₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [σ₃, σ₂, σ₁, Env.setVar] using hval
    · simpa [σ₃, σ₂, σ₁, Env.setVar] using hnum
    · simpa [σ₃, σ₂, σ₁, Env.setVar] using hden
    · simpa [σ₃, σ₂, σ₁, Env.setVar] using hsign
  obtain ⟨τ, hWriteRun, hOut⟩ := hwrite σ₃ hWriterPre
  have hSτ : τ.vars "fe.radius.s" = σ.vars "fe.radius.s" := by
    rw [hWriteRun.frame_var "fe.radius.s" (by decide)]
    simp [σ₃, σ₂, σ₁, Env.setVar]
  have hNτ : τ.vars "fe.radius.n" = σ.vars "fe.radius.n" := by
    rw [hWriteRun.frame_var "fe.radius.n" (by decide)]
    simp [σ₃, σ₂, σ₁, Env.setVar]
  have hDτ : τ.vars "fe.radius.d" = σ.vars "fe.radius.d" := by
    rw [hWriteRun.frame_var "fe.radius.d" (by decide)]
    simp [σ₃, σ₂, σ₁, Env.setVar]
  have hValueτ : Value "fe.radius" q τ := by
    simp only [Value, hSName, hNName, hDName, hSτ, hNτ, hDτ]
    exact ⟨hval, hnum, hden, hsign⟩
  have hDTail := hCopyD.seq hWriteRun
  have hNTail := hCopyN.seq hDTail
  refine ⟨τ, ?_, ?_, hValueτ, ?_⟩
  · simpa only [sparseFEWriteExpandedRadius] using hCopyS.seq hNTail
  · simpa [σ₃, σ₂, σ₁] using hOut
  · simpa [σ₃, σ₂, σ₁] using hWriteRun.frame_arrs_eqOn (by decide)

end FairDivision.FE
