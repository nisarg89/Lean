import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitClassifyAndEmitRAM

/-!
# One counted Pure-Circuit answer vertex step

After the rational threshold-answer array has been parsed, this body
loads the next original-wire coordinate, compares it to the two fixed
thresholds, emits its two-bit Pure-Circuit value, and advances the
wire cursor. Its contract preserves the parsed array and threshold
constants for the next iteration.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitVertexStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM
open CircuitCoordinateSelectRAM CircuitClassifyAndEmitRAM

private theorem represents_frame
    {B K : ℕ} {c : Com} {σ τ : Env}
    (a : String) (xs : List ℚ) (hr : Run B c σ τ K)
    (hs : a ++ ".s" ∉ c.warrs)
    (hn : a ++ ".n" ∉ c.warrs)
    (hd : a ++ ".d" ∉ c.warrs)
    (h : Represents a xs σ) : Represents a xs τ := by
  rcases h with ⟨hσs, hσn, hσd⟩
  exact ⟨by rw [hr.frame_arr _ hs]; exact hσs,
    by rw [hr.frame_arr _ hn]; exact hσn,
    by rw [hr.frame_arr _ hd]; exact hσd⟩

/-- One original-wire body with a public cursor. -/
def emitOriginalWireStep : Com :=
  .seq loadOriginalCoordinate
    (.seq classifyAndEmit
      (.assign "circuit.i"
        (.add (.var "circuit.i") (.lit 1))))

/-- The physical step emits exactly the semantic two-bit value at the
next original wire and advances by one. -/
theorem emitOriginalWireStep_spec
    {n gates : ℕ} (B M : ℕ)
    (z : Fin (n + gates * 4) → ℚ) (v : Fin n)
    (hB : 2 * M ^ 2 + 3 < B)
    (hN : n + gates * 4 < B)
    (hz : ∀ i, Height (z i) M)
    (hκ : Height thresholdTolerance M)
    (hupper : Height ((1 : ℚ) - thresholdTolerance) M) :
    Spec B
      (fun σ =>
        Represents "circuit.coord" (List.ofFn z) σ ∧
        Value "threshold.kappa" thresholdTolerance σ ∧
        Value "threshold.upper" (1 - thresholdTolerance) σ ∧
        σ.vars "circuit.i" = v.val)
      emitOriginalWireStep
      (fun σ τ =>
        Represents "circuit.coord" (List.ofFn z) τ ∧
        Value "threshold.kappa" thresholdTolerance τ ∧
        Value "threshold.upper" (1 - thresholdTolerance) τ ∧
        τ.vars "circuit.i" = v.val + 1 ∧
        τ.out = σ.out ++ bitWords
          (pureValueBits
            (thresholdDecodeRational thresholdTolerance
              (z (thresholdGadgetVertexEquiv n gates
                (thresholdOriginal v))))))
      157 := by
  have h1 : 1 < B := by nlinarith
  have hMB : M < B := by nlinarith
  intro σ ⟨hrepσ, hκσ, hupperσ, hcursor⟩
  obtain ⟨υ, hload, hqυ⟩ :=
    loadOriginalCoordinate_spec B M z v h1 hN hMB hz
      σ ⟨hrepσ, hcursor⟩
  have hrepυ : Represents "circuit.coord" (List.ofFn z) υ :=
    represents_frame "circuit.coord" (List.ofFn z) hload
      (by decide) (by decide) (by decide) hrepσ
  have hκυ : Value "threshold.kappa" thresholdTolerance υ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hload "threshold.kappa" thresholdTolerance hκσ
      (by decide) (by decide) (by decide)
  have hupperυ : Value "threshold.upper"
      (1 - thresholdTolerance) υ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hload "threshold.upper" (1 - thresholdTolerance)
      hupperσ (by decide) (by decide) (by decide)
  have hcursorυ : υ.vars "circuit.i" = v.val := by
    rw [hload.frame_var "circuit.i" (by decide)]
    exact hcursor
  obtain ⟨θ, hclass, houtθ⟩ :=
    classifyAndEmit_spec B M
      (z (thresholdGadgetVertexEquiv n gates
        (thresholdOriginal v))) thresholdTolerance
      hB (hz _) hκ hupper υ ⟨hqυ, hκυ, hupperυ⟩
  have hrepθ : Represents "circuit.coord" (List.ofFn z) θ :=
    represents_frame "circuit.coord" (List.ofFn z) hclass
      (by decide) (by decide) (by decide) hrepυ
  have hκθ : Value "threshold.kappa" thresholdTolerance θ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hclass "threshold.kappa" thresholdTolerance hκυ
      (by decide) (by decide) (by decide)
  have hupperθ : Value "threshold.upper"
      (1 - thresholdTolerance) θ :=
    Lax109476Proofs.RamScalarFrame.value_frame
      hclass "threshold.upper" (1 - thresholdTolerance)
      hupperυ (by decide) (by decide) (by decide)
  have hcursorθ : θ.vars "circuit.i" = v.val := by
    rw [hclass.frame_var "circuit.i" (by decide)]
    exact hcursorυ
  have hnextB : v.val + 1 < B := by omega
  have hvar : (Expr.var "circuit.i").evalB B θ =
      some v.val := by
    simpa only [hcursorθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "circuit.i") (by simpa [hcursorθ] using
          (show v.val < B by omega)))
  have hone : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit h1
  have hadd :
      (Expr.add (.var "circuit.i") (.lit 1)).evalB B θ =
        some (v.val + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hvar hone hnextB)
  let τ := θ.setVar "circuit.i" (v.val + 1)
  have hadvance : Run B
      (.assign "circuit.i"
        (.add (.var "circuit.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hadd
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitOriginalWireStep] using
      hload.seq (hclass.seq hadvance)
  · exact represents_frame "circuit.coord" (List.ofFn z)
      hadvance (by decide) (by decide) (by decide) hrepθ
  · exact Lax109476Proofs.RamScalarFrame.value_frame
      hadvance "threshold.kappa" thresholdTolerance hκθ
      (by decide) (by decide) (by decide)
  · exact Lax109476Proofs.RamScalarFrame.value_frame
      hadvance "threshold.upper" (1 - thresholdTolerance)
      hupperθ (by decide) (by decide) (by decide)
  · simp [τ]
  · simpa [τ, hload.out_eq (by decide),
      List.append_assoc] using houtθ

end CircuitVertexStepRAM
end FairDivision.FE.Hardness
