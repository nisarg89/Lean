import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxQueryCap
import ArithmeticPrograms.LinearProgramming.LaxProgramRamWriter
import Lax109476Proofs.RamRationalArrays

/-!
# Counted exact LP serialization for the FE Pareto test

Once the literal matrix, right-hand-side, and objective entries are
present in one represented rational array, the shared Lax writer
emits exactly `encodeProgram` for the FE Pareto LP. The missing
machine producer is precisely the array-filling pass, including
candidate-utility sums; it is not hidden in this theorem.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- The exact row-major rational data that the shared LP writer reads. -/
def rationalParetoLaxFlatData {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) : List ℚ :=
  FairDivision.Optimization.flatProgramData
    (rationalParetoLaxProgram v A)

/-- A represented FE Pareto LP array serializes to precisely the
published solver's input words with the shared counted writer. -/
theorem rationalParetoLaxQueryWriter_spec
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m)
    (B : ℕ)
    (hB : 1 < B)
    (hHeight : rationalParetoProgramHeight v < B)
    (hCount :
      let R := (m * 2 + (n * 2 + (n + 1))) + (n * m + 1)
      let S := n * m + 1
      R * S + R + S < B) :
    let R := (m * 2 + (n * 2 + (n + 1))) + (n * m + 1)
    let S := n * m + 1
    let P := rationalParetoLaxProgram v A
    Spec B
      (fun σ =>
        Represents "fe.pareto.lp" (rationalParetoLaxFlatData v A) σ ∧
        σ.vars "fe.rows" = R ∧
        σ.vars "fe.split" = S ∧
        σ.vars "build.count" = R * S + R + S)
      (FairDivision.Optimization.writeProgramFromFlatArrayDynamic
        "fe.pareto.lp")
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram P)
      (35 * (R * S + R + S) + 12) := by
  dsimp
  let P := rationalParetoLaxProgram v A
  obtain ⟨hA, hb, hc⟩ := rationalParetoLaxProgram_height v A
  have hFlat : ∀ q ∈ rationalParetoLaxFlatData v A,
      Height q (rationalParetoProgramHeight v) := by
    intro q hq
    simp only [rationalParetoLaxFlatData,
      FairDivision.Optimization.flatProgramData,
      List.mem_append] at hq
    rcases hq with (hMatrix | hRhs) | hCost
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hMatrix
      exact hA k.divNat k.modNat
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRhs
      exact hb i
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hCost
      exact hc j
  have hWrite :=
    FairDivision.Optimization.writeProgramFromFlatArrayDynamic_spec
      P B (rationalParetoProgramHeight v) "fe.pareto.lp"
      hB hHeight hCount hFlat
  intro σ ⟨hRep, hRows, hSplit, hBuild⟩
  exact hWrite σ ⟨hRep, hRows, hSplit, hBuild⟩

end FairDivision.FE
