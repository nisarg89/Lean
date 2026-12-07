import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerBaseDescriptorCopyRowRAM
import Mathlib.Tactic

/-!
# Complete physical copy from short free/PURIFY bank to final bank

The fixed loop visits every base gate once. Six physical source columns
have the final circuit's exact full length throughout. The short
`base.*` bank has exactly the base circuit's gate count. The resulting
`DescriptorPrefixes` is the input expected by the Boolean-block
constructor.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBaseDescriptorCopyTableRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerBaseDescriptorCopyRowRAM
open StrongSpernerBaseSeparateBankRAM
open StrongSpernerDescriptorCellStoreRAM

/-- Six exact copies, then one cursor increment. -/
def copyBaseDescriptorBody : Com :=
  .seq copyBaseDescriptorRow
    (.assign "source.gate.i"
      (.add (.var "source.gate.i")
        (.lit 1)))

/-- Fixed loop over the short bank's gate count. -/
def copyAllBaseDescriptors : Com :=
  .seq (.assign "source.gate.i" (.lit 0))
    (.while (.lt (.var "source.gate.i") (.var "base.gate.count")) copyBaseDescriptorBody)

private def Invariant
    {inputs outputs boolGates baseWires baseGates : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (initialIn initialOut : List ℕ)
    (ρ : Env) : Prop :=
  let D := boolBlockRawCircuit
    base Q input zero one
  ρ.vars "source.gate.i" ≤ baseGates ∧
    ρ.vars "base.gate.count" = baseGates ∧
    BaseDescriptorArrays base ρ ∧
    DescriptorPrefixes D
      (ρ.vars "source.gate.i") ρ ∧
    ρ.inp = initialIn ∧ ρ.out = initialOut

/-- Costed exact prefix copy; the precondition carries both short-bank
and final-bank array lengths through their descriptor predicates. -/
theorem copyAllBaseDescriptors_spec
    {inputs outputs boolGates baseWires baseGates B : ℕ}
    (base : PureCircuit baseWires baseGates)
    (Q : FairDivision.FE.BoolCircuit
      inputs outputs boolGates)
    (input : Fin inputs → Fin baseWires)
    (zero one : Fin baseWires)
    (hB : 3 < B)
    (hBaseGatesB : baseGates < B)
    (hFullWiresB :
      baseWires + boolGates * 9 < B) :
    let D := boolBlockRawCircuit
      base Q input zero one
    Spec B
      (fun σ =>
        σ.vars "base.gate.count" = baseGates ∧
        BaseDescriptorArrays base σ ∧
        DescriptorPrefixes D 0 σ)
      copyAllBaseDescriptors
      (fun σ τ =>
        τ.vars "source.gate.i" = baseGates ∧
        BaseDescriptorArrays base τ ∧
        DescriptorPrefixes D baseGates τ ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * baseGates + 6) := by
  dsimp
  intro σ ⟨hLimitσ, hBaseσ,
    hPrefixσ⟩
  let D := boolBlockRawCircuit
    base Q input zero one
  let I := Invariant base Q input zero one
    σ.inp σ.out
  have hstep : Spec B
      (fun ρ => I ρ ∧
        ρ.vars "source.gate.i" < baseGates)
      copyBaseDescriptorBody
      (fun ρ θ => I θ ∧
        θ.vars "source.gate.i" =
          ρ.vars "source.gate.i" + 1)
      28 := by
    intro ρ ⟨⟨hle, hLimitρ,
      hBaseρ, hPrefixρ,
      hinρ, houtρ⟩, hlt⟩
    let k := ρ.vars "source.gate.i"
    let i : Fin baseGates := ⟨k, hlt⟩
    obtain ⟨υ, rRow, hBaseυ,
      hCursorυ, hPrefixυ,
      hinυ, houtυ⟩ :=
      (copyBaseDescriptorRow_spec
        base Q input zero one i
        hB hBaseGatesB hFullWiresB)
        ρ ⟨hBaseρ, rfl,
          hPrefixρ⟩
    have eNext :
        (Expr.add (.var "source.gate.i")
          (.lit 1)).evalB B υ =
            some (k + 1) := by
      simpa only [Bop.apply_add, hCursorυ, i] using
        (evalB_bin (op := .add)
          (evalB_var (B := B) (σ := υ)
            (x := "source.gate.i")
            (by simpa [hCursorυ] using
              i.isLt.trans hBaseGatesB))
          (evalB_lit (by omega : 1 < B))
          (by simpa only [hCursorυ,
            Bop.apply_add] using
            (by omega : k + 1 < B)))
    let θ := υ.setVar "source.gate.i"
      (k + 1)
    have rIncrement : Run B
        (.assign "source.gate.i"
          (.add (.var "source.gate.i")
            (.lit 1))) υ θ 4 := by
      simpa [θ, Expr.size] using
        Run.assign eNext
    have rBody : Run B
        copyBaseDescriptorBody ρ θ 28 := by
      simpa [copyBaseDescriptorBody]
        using rRow.seq rIncrement
    have hIθ : I θ := by
      refine ⟨by simp [θ]; omega,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [rBody.frame_var
          "base.gate.count" (by decide)]
        exact hLimitρ
      · simpa [θ, Env.setVar, baseDescriptorArrays_iff]
          using hBaseυ
      · simpa [θ, Env.setVar, DescriptorPrefixes, i]
          using hPrefixυ
      · exact rBody.frame_inp
          (by decide) |>.trans hinρ
      · exact rBody.out_eq
          (by decide) |>.trans houtρ
    exact ⟨θ, rBody, hIθ,
      by simp [θ, k]⟩
  have hle : ∀ ρ, I ρ →
      ρ.vars "source.gate.i" ≤
        baseGates := fun _ h => h.1
  have hcount : ∀ ρ, I ρ →
      ρ.vars "base.gate.count" =
        baseGates := fun _ h => h.2.1
  have hloop := Spec.forRangeZero
    "source.gate.i" "base.gate.count"
    I baseGates 28 hBaseGatesB
    hle hcount hstep
  have hpre : I
      (σ.setVar "source.gate.i" 0) := by
    refine ⟨by simp [Env.setVar],
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hLimitσ
    · simpa [Env.setVar, baseDescriptorArrays_iff] using hBaseσ
    · simpa [Env.setVar, DescriptorPrefixes] using hPrefixσ
    · simp [Env.setVar]
    · simp [Env.setVar]
  obtain ⟨τ, hr, hIτ,
    hCursorτ⟩ := hloop σ hpre
  rcases hIτ with
    ⟨_, _, hBaseτ, hPrefixτ,
      hinτ, houtτ⟩
  exact ⟨τ,
    by simpa [copyAllBaseDescriptors]
      using hr,
    hCursorτ, hBaseτ,
    by simpa [hCursorτ] using
      hPrefixτ,
    hinτ, houtτ⟩

end StrongSpernerBaseDescriptorCopyTableRAM
end FairDivision.FE.Hardness
