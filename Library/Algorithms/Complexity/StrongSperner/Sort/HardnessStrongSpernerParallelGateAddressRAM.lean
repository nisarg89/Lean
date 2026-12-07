import Algorithms.Complexity.StrongSperner.Sort.HardnessStrongSpernerParallelNumericGateArrays
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical copy-major address arithmetic

One fixed three-assignment RAM command computes the input offset, the
gate offset, and the destination gate address for a parallel Boolean
copy. The destination is the store cursor of the shared three-column
writer.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerParallelGateAddressRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

def prepareParallelGateAddress : Com :=
  .seq
    (.assign "parallel.inputOffset"
      (.mul (.var "label.input.count")
        (.var "parallel.copy")))
    (.seq
      (.assign "parallel.gateOffset"
        (.mul (.var "label.gate.count")
          (.var "parallel.copy")))
      (.assign "raw.gate.i"
        (.add (.var "parallel.gate.i")
          (.var "parallel.gateOffset"))))

theorem prepareParallelGateAddress_spec
    (B inputs gates copy i : ℕ)
    (hinputsB : inputs < B)
    (hgatesB : gates < B)
    (hcopyB : copy < B)
    (hiB : i < B)
    (hinputOffsetB : inputs * copy < B)
    (hgateOffsetB : gates * copy < B)
    (haddressB : i + gates * copy < B) :
    Spec B
      (fun σ =>
        σ.vars "label.input.count" = inputs ∧
        σ.vars "label.gate.count" = gates ∧
        σ.vars "parallel.copy" = copy ∧
        σ.vars "parallel.gate.i" = i)
      prepareParallelGateAddress
      (fun σ τ =>
        τ.vars "parallel.inputOffset" =
          inputs * copy ∧
        τ.vars "parallel.gateOffset" =
          gates * copy ∧
        τ.vars "raw.gate.i" =
          i + gates * copy ∧
        τ.vars "parallel.gate.i" = i ∧
        τ.vars "parallel.copy" = copy ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      12 := by
  intro σ ⟨hinputs, hgates,
    hcopy, hi⟩
  have einputs :
      (Expr.var "label.input.count").evalB B σ =
        some inputs := by
    simpa [hinputs] using
      (evalB_var (B := B) (σ := σ)
        (x := "label.input.count")
        (by simpa [hinputs] using hinputsB))
  have ecopy :
      (Expr.var "parallel.copy").evalB B σ =
        some copy := by
    simpa [hcopy] using
      (evalB_var (B := B) (σ := σ)
        (x := "parallel.copy")
        (by simpa [hcopy] using hcopyB))
  have efirst :
      (Expr.mul (.var "label.input.count")
        (.var "parallel.copy")).evalB B σ =
          some (inputs * copy) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) einputs ecopy
        (by simpa only [hinputs,
            hcopy, Bop.apply_mul]
          using hinputOffsetB))
  let υ := σ.setVar "parallel.inputOffset"
    (inputs * copy)
  have hrFirst : Run B
      (.assign "parallel.inputOffset"
        (.mul (.var "label.input.count")
          (.var "parallel.copy"))) σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign efirst
  have hgatesυ : υ.vars "label.gate.count" =
      gates := by simpa [υ] using hgates
  have hcopyυ : υ.vars "parallel.copy" =
      copy := by simpa [υ] using hcopy
  have egates :
      (Expr.var "label.gate.count").evalB B υ =
        some gates := by
    simpa [hgatesυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "label.gate.count")
        (by simpa [hgatesυ] using hgatesB))
  have ecopyυ :
      (Expr.var "parallel.copy").evalB B υ =
        some copy := by
    simpa [hcopyυ] using
      (evalB_var (B := B) (σ := υ)
        (x := "parallel.copy")
        (by simpa [hcopyυ] using hcopyB))
  have esecond :
      (Expr.mul (.var "label.gate.count")
        (.var "parallel.copy")).evalB B υ =
          some (gates * copy) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) egates ecopyυ
        (by simpa only [hgatesυ,
            hcopyυ, Bop.apply_mul]
          using hgateOffsetB))
  let θ := υ.setVar "parallel.gateOffset"
    (gates * copy)
  have hrSecond : Run B
      (.assign "parallel.gateOffset"
        (.mul (.var "label.gate.count")
          (.var "parallel.copy"))) υ θ 4 := by
    simpa [θ, Expr.size] using Run.assign esecond
  have hiθ : θ.vars "parallel.gate.i" = i := by
    simpa [θ, υ] using hi
  have hoffsetθ : θ.vars "parallel.gateOffset" =
      gates * copy := by simp [θ]
  have ei :
      (Expr.var "parallel.gate.i").evalB B θ =
        some i := by
    simpa [hiθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "parallel.gate.i")
        (by simpa [hiθ] using hiB))
  have eoffset :
      (Expr.var "parallel.gateOffset").evalB B θ =
        some (gates * copy) := by
    simpa [hoffsetθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "parallel.gateOffset")
        (by simpa [hoffsetθ] using
          hgateOffsetB))
  have ethird :
      (Expr.add (.var "parallel.gate.i")
        (.var "parallel.gateOffset")).evalB B θ =
          some (i + gates * copy) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ei eoffset
        (by simpa only [hiθ,
            hoffsetθ, Bop.apply_add]
          using haddressB))
  let τ := θ.setVar "raw.gate.i"
    (i + gates * copy)
  have hrThird : Run B
      (.assign "raw.gate.i"
        (.add (.var "parallel.gate.i")
          (.var "parallel.gateOffset"))) θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign ethird
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa [prepareParallelGateAddress] using
      hrFirst.seq (hrSecond.seq hrThird)
  · simp [τ, θ, υ]
  · simp [τ, θ]
  · simp [τ]
  · simpa [τ, θ, υ] using hi
  · simpa [τ, θ, υ] using hcopy
  · simp [τ, θ, υ]
  · simp [τ, θ, υ]
  · simp [τ, θ, υ]

end StrongSpernerParallelGateAddressRAM
end FairDivision.FE.Hardness
