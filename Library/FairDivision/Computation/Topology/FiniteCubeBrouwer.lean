import EconCSLib.Math.FixedPoint.Brouwer
import FairDivision.Topology.FiniteSimplexCubeBody

/-!
# Brouwer fixed point theorem for a finite unit cube

Transport the already imported simplex theorem through the shared
simplex-to-cube homeomorphism. The FE divisible pseudo-market construction
uses a bounded box of prices, for which this is the convenient fixed-point
model.
-/

set_option autoImplicit false

open scoped Topology

namespace FairDivision.Topology

/-- Every continuous self-map of a finite coordinate unit cube has a fixed
point. The `n = 0` case is included. -/
theorem finiteUnitCube_fixedPoint (n : ℕ)
    (f : finiteUnitCube n → finiteUnitCube n) (hf : Continuous f) :
    ∃ x : finiteUnitCube n, f x = x := by
  let e := standardSimplexCubeBodyHomeomorph n
  let g : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (n + 1)) :=
    fun y => e.symm (f (e y))
  have hg : Continuous g :=
    e.symm.continuous.comp (hf.comp e.continuous)
  obtain ⟨y, hy⟩ := Brouwer (n := ⟨n + 1, Nat.succ_pos n⟩) (f := g) hg
  refine ⟨e y, ?_⟩
  have h := congrArg e hy
  simpa [g] using h

end FairDivision.Topology
