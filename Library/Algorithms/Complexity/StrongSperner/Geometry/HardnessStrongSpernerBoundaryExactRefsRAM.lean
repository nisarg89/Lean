import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryFieldsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed physical addresses for three exact-count boundary inputs

One coordinate needs the exact-count gates for counts `0`, `1`, and
`M`.  The command computes their numeric addresses from the decoder
block base and the last exact-count offset.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoundaryExactRefsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedBoundaryNumeric

def prepareBoundaryExactRefs : Com :=
  .seq
    (.assign "unary.boundary.coordBase"
      (.mul (.var "unary.decoderGateCount")
        (.var "unary.boundary.coordinate")))
    (.seq
      (.assign "unary.boundary.exact0"
        (.add
          (.add (.var "unary.boundary.coordBase")
            (.var "unary.exactBase"))
          (.lit 1)))
      (.seq
        (.assign "unary.boundary.exact1"
          (.add (.var "unary.boundary.exact0")
            (.lit 2)))
        (.assign "unary.boundary.exactM"
          (.add (.var "unary.boundary.exact0")
            (.var "unary.twiceM")))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

theorem prepareBoundaryExactRefs_spec
    (N M coordinate B : ℕ)
    (hB : 7 < B)
    (hDecoderB : unaryDecoderGates M < B)
    (hCoordB : coordinate < B)
    (hExactBaseB :
      unaryDecoderThresholdGates M < B)
    (hTwiceMB : 2 * M < B)
    (hCoordBaseB :
      unaryDecoderGates M * coordinate < B)
    (hExactSumB :
      unaryDecoderGates M * coordinate +
        unaryDecoderThresholdGates M < B)
    (hExact0B : exactReference N M 0
      coordinate < B)
    (hExact1B : exactReference N M 1
      coordinate < B)
    (hExactMB : exactReference N M M
      coordinate < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.boundary.coordinate" =
          coordinate ∧
        σ.vars "unary.decoderGateCount" =
          unaryDecoderGates M ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M ∧
        σ.vars "unary.twiceM" = 2 * M)
      prepareBoundaryExactRefs
      (fun σ τ =>
        τ.vars "unary.boundary.exact0" =
          exactReference N M 0 coordinate ∧
        τ.vars "unary.boundary.exact1" =
          exactReference N M 1 coordinate ∧
        τ.vars "unary.boundary.exactM" =
          exactReference N M M coordinate ∧
        τ.vars "unary.boundary.coordinate" =
          coordinate ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  intro σ ⟨hCoordσ, hDecoderσ,
    hExactσ, hTwiceσ⟩
  let base := unaryDecoderGates M * coordinate
  let e0 := exactReference N M 0 coordinate
  let e1 := exactReference N M 1 coordinate
  let eM := exactReference N M M coordinate
  have eBase :
      (Expr.mul (.var "unary.decoderGateCount")
        (.var "unary.boundary.coordinate")).evalB B σ = some base := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalVar σ "unary.decoderGateCount"
          (unaryDecoderGates M) hDecoderB
          hDecoderσ)
        (evalVar σ "unary.boundary.coordinate"
          coordinate hCoordB hCoordσ)
        (by simpa only [Bop.apply_mul]
          using hCoordBaseB))
  let σ1 := σ.setVar
    "unary.boundary.coordBase" base
  have rBase : Run B
      (.assign "unary.boundary.coordBase"
        (.mul (.var "unary.decoderGateCount")
          (.var "unary.boundary.coordinate")))
      σ σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eBase
  have eSum :
      (Expr.add (.var "unary.boundary.coordBase")
        (.var "unary.exactBase")).evalB B σ1 =
          some (base +
            unaryDecoderThresholdGates M) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalVar σ1 "unary.boundary.coordBase"
          base hCoordBaseB (by simp [σ1]))
        (evalVar σ1 "unary.exactBase"
          (unaryDecoderThresholdGates M)
          hExactBaseB
          (by simp [σ1, hExactσ]))
        (by simpa only [Bop.apply_add]
          using hExactSumB))
  have eExact0 :
      (Expr.add
        (.add (.var "unary.boundary.coordBase")
          (.var "unary.exactBase"))
        (.lit 1)).evalB B σ1 =
          some e0 := by
    simpa [base, e0, exactReference,
      Bop.apply_add] using
      (evalB_bin (op := .add) eSum
        (evalB_lit (by omega : 1 < B))
        (by simpa [base, e0, exactReference,
          Bop.apply_add] using hExact0B))
  let σ2 := σ1.setVar
    "unary.boundary.exact0" e0
  have rExact0 : Run B
      (.assign "unary.boundary.exact0"
        (.add
          (.add (.var "unary.boundary.coordBase")
            (.var "unary.exactBase"))
          (.lit 1)))
      σ1 σ2 6 := by
    simpa [σ2, Expr.size] using
      Run.assign eExact0
  have eExact1 :
      (Expr.add (.var "unary.boundary.exact0")
        (.lit 2)).evalB B σ2 =
          some e1 := by
    simpa [e0, e1, exactReference,
      Bop.apply_add, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using
      (evalB_bin (op := .add)
        (evalVar σ2 "unary.boundary.exact0"
          e0 hExact0B (by simp [σ2]))
        (evalB_lit (by omega : 2 < B))
        (by simpa [e0, e1,
          exactReference, Bop.apply_add,
          Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hExact1B))
  let σ3 := σ2.setVar
    "unary.boundary.exact1" e1
  have rExact1 : Run B
      (.assign "unary.boundary.exact1"
        (.add (.var "unary.boundary.exact0")
          (.lit 2)))
      σ2 σ3 4 := by
    simpa [σ3, Expr.size] using
      Run.assign eExact1
  have eExactM :
      (Expr.add (.var "unary.boundary.exact0")
        (.var "unary.twiceM")).evalB B σ3 = some eM := by
    simpa [e0, eM, exactReference,
      Bop.apply_add, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using
      (evalB_bin (op := .add)
        (evalVar σ3 "unary.boundary.exact0"
          e0 hExact0B
          (by simp [σ3, σ2]))
        (evalVar σ3 "unary.twiceM"
          (2 * M) hTwiceMB
          (by simp [σ3, σ2, σ1,
            hTwiceσ]))
        (by simpa [e0, eM,
          exactReference, Bop.apply_add,
          Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm] using hExactMB))
  let τ := σ3.setVar
    "unary.boundary.exactM" eM
  have rExactM : Run B
      (.assign "unary.boundary.exactM"
        (.add (.var "unary.boundary.exact0")
          (.var "unary.twiceM")))
      σ3 τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign eExactM
  exact ⟨τ,
    by simpa [prepareBoundaryExactRefs]
      using rBase.seq (rExact0.seq
        (rExact1.seq rExactM)),
    by simp [τ, σ3, σ2, σ1, e0],
    by simp [τ, σ3, σ2, σ1, e1],
    by simp [τ, σ3, σ2, σ1, eM],
    by simp [τ, σ3, σ2, σ1,
      hCoordσ],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1],
    by simp [τ, σ3, σ2, σ1]⟩

end StrongSpernerBoundaryExactRefsRAM
end FairDivision.FE.Hardness
