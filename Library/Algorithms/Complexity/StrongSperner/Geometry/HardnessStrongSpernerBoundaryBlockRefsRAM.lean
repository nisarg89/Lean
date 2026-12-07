import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryExactRefsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed physical references to a coordinate's boundary gates

The command computes the coordinate's four-gate block start and the
two prior slots used by later correction gates.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerBoundaryBlockRefsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedBoundaryNumeric

def prepareBoundaryBlockRefs : Com :=
  .seq
    (.assign "unary.boundary.fourCoordinate"
      (.mul (.lit 4)
        (.var "unary.boundary.coordinate")))
    (.seq
      (.assign "unary.boundary.base0"
        (.add (.var "unary.boundary.rawGateBase")
          (.var "unary.boundary.fourCoordinate")))
      (.seq
        (.assign "unary.boundary.base1"
          (.add (.var "unary.boundary.base0")
            (.lit 1)))
        (.assign "unary.boundary.base2"
          (.add (.var "unary.boundary.base0")
            (.lit 2)))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

theorem prepareBoundaryBlockRefs_spec
    (N M gates coordinate B : ℕ)
    (hB : 7 < B)
    (hCoordB : coordinate < B)
    (hRawBaseB :
      N * unaryDecoderGates M + gates < B)
    (hFourB : 4 * coordinate < B)
    (hBase0 : boundaryReference
      N M gates coordinate 0 < B)
    (hBase1 : boundaryReference
      N M gates coordinate 1 < B)
    (hBase2 : boundaryReference
      N M gates coordinate 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.boundary.coordinate" =
          coordinate ∧
        σ.vars "unary.boundary.rawGateBase" =
          N * unaryDecoderGates M + gates)
      prepareBoundaryBlockRefs
      (fun σ τ =>
        τ.vars "unary.boundary.base0" =
          boundaryReference N M gates
            coordinate 0 ∧
        τ.vars "unary.boundary.base1" =
          boundaryReference N M gates
            coordinate 1 ∧
        τ.vars "unary.boundary.base2" =
          boundaryReference N M gates
            coordinate 2 ∧
        τ.vars "unary.boundary.coordinate" =
          coordinate ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      16 := by
  intro σ ⟨hCoordσ, hRawσ⟩
  let base0 := boundaryReference
    N M gates coordinate 0
  let base1 := boundaryReference
    N M gates coordinate 1
  let base2 := boundaryReference
    N M gates coordinate 2
  have eFour :
      (Expr.mul (.lit 4)
        (.var "unary.boundary.coordinate")).evalB B σ =
          some (4 * coordinate) := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul)
        (evalB_lit (by omega : 4 < B))
        (evalVar σ "unary.boundary.coordinate"
          coordinate hCoordB hCoordσ)
        (by simpa only [Bop.apply_mul]
          using hFourB))
  let σ1 := σ.setVar
    "unary.boundary.fourCoordinate"
    (4 * coordinate)
  have rFour : Run B
      (.assign "unary.boundary.fourCoordinate"
        (.mul (.lit 4)
          (.var "unary.boundary.coordinate")))
      σ σ1 4 := by
    simpa [σ1, Expr.size] using
      Run.assign eFour
  have eBase0 :
      (Expr.add
        (.var "unary.boundary.rawGateBase")
        (.var "unary.boundary.fourCoordinate")).evalB B σ1 = some base0 := by
    simpa [base0, boundaryReference,
      Bop.apply_add] using
      (evalB_bin (op := .add)
        (evalVar σ1
          "unary.boundary.rawGateBase"
          (N * unaryDecoderGates M + gates)
          hRawBaseB
          (by simp [σ1, hRawσ]))
        (evalVar σ1
          "unary.boundary.fourCoordinate"
          (4 * coordinate) hFourB
          (by simp [σ1]))
        (by simpa [base0,
          boundaryReference, Bop.apply_add]
          using hBase0))
  let σ2 := σ1.setVar
    "unary.boundary.base0" base0
  have rBase0 : Run B
      (.assign "unary.boundary.base0"
        (.add
          (.var "unary.boundary.rawGateBase")
          (.var "unary.boundary.fourCoordinate")))
      σ1 σ2 4 := by
    simpa [σ2, Expr.size] using
      Run.assign eBase0
  have eBase1 :
      (Expr.add (.var "unary.boundary.base0")
        (.lit 1)).evalB B σ2 =
          some base1 := by
    simpa [base0, base1,
      boundaryReference, Bop.apply_add]
      using
        (evalB_bin (op := .add)
          (evalVar σ2 "unary.boundary.base0"
            base0 hBase0 (by simp [σ2]))
          (evalB_lit (by omega : 1 < B))
          (by simpa [base0, base1,
            boundaryReference, Bop.apply_add]
            using hBase1))
  let σ3 := σ2.setVar
    "unary.boundary.base1" base1
  have rBase1 : Run B
      (.assign "unary.boundary.base1"
        (.add (.var "unary.boundary.base0")
          (.lit 1)))
      σ2 σ3 4 := by
    simpa [σ3, Expr.size] using
      Run.assign eBase1
  have eBase2 :
      (Expr.add (.var "unary.boundary.base0")
        (.lit 2)).evalB B σ3 =
          some base2 := by
    simpa [base0, base2,
      boundaryReference, Bop.apply_add]
      using
        (evalB_bin (op := .add)
          (evalVar σ3 "unary.boundary.base0"
            base0 hBase0
            (by simp [σ3, σ2]))
          (evalB_lit (by omega : 2 < B))
          (by simpa [base0, base2,
            boundaryReference, Bop.apply_add]
            using hBase2))
  let τ := σ3.setVar
    "unary.boundary.base2" base2
  have rBase2 : Run B
      (.assign "unary.boundary.base2"
        (.add (.var "unary.boundary.base0")
          (.lit 2)))
      σ3 τ 4 := by
    simpa [τ, Expr.size] using
      Run.assign eBase2
  exact ⟨τ,
    by simpa [prepareBoundaryBlockRefs]
      using rFour.seq (rBase0.seq
        (rBase1.seq rBase2)),
    by simp [τ, σ3, σ2, σ1, base0, base1, base2],
    by simp [τ, σ3, σ2, σ1, base0, base1, base2],
    by simp [τ, σ3, σ2, σ1, base0, base1, base2],
    by simp [τ, σ3, σ2, σ1,
      hCoordσ],
    by simp [τ, σ3, σ2, σ1, base0, base1, base2],
    by simp [τ, σ3, σ2, σ1, base0, base1, base2],
    by simp [τ, σ3, σ2, σ1]⟩

end StrongSpernerBoundaryBlockRefsRAM
end FairDivision.FE.Hardness
