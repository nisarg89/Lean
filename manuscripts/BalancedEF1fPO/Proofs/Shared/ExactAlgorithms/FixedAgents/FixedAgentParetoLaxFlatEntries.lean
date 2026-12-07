import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxProgram
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentParetoLaxEntries
import Mathlib.Tactic

/-!
# Descriptor stream for the complete FE Pareto LP

The structural descriptors below are in exactly the shared Lax
writer's matrix/RHS/objective order. This equality is the semantic
target for the physical entry-selector loop.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Matrix descriptors use the same `Fin.divNat` and `Fin.modNat`
row-major split as `flatProgramData`. -/
def rationalParetoLaxFlatEntries (n m : ℕ) :
    List (RationalParetoEntry n m) :=
  let R := rationalParetoLaxRows n m
  let S := rationalParetoLaxColumns n m
  List.ofFn (fun k : Fin (R * S) =>
    rationalParetoLaxMatrixEntry
      ((rationalParetoBoxRowCode n m).symm k.divNat)
      ((rationalParetoColumnCode n m).symm k.modNat)) ++
    List.ofFn (fun k : Fin R =>
      rationalParetoLaxRhsEntry
        ((rationalParetoBoxRowCode n m).symm k)) ++
    List.ofFn (fun k : Fin S =>
      rationalParetoLaxCostEntry
        ((rationalParetoColumnCode n m).symm k))

theorem rationalParetoLaxFlatEntries_length (n m : ℕ) :
    (rationalParetoLaxFlatEntries n m).length =
      rationalParetoLaxEntryCount n m := by
  simp [rationalParetoLaxFlatEntries,
    rationalParetoLaxEntryCount, Nat.add_assoc]

/-- No numerical coefficient is supplied by an oracle: each flat
entry is one of the finite cases in `RationalParetoEntry`. -/
theorem rationalParetoLaxFlatEntries_values
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (A : Allocation n m) :
    (rationalParetoLaxFlatEntries n m).map
      (RationalParetoEntry.value v A) =
        rationalParetoLaxFlatData v A := by
  let R := rationalParetoLaxRows n m
  let S := rationalParetoLaxColumns n m
  have hMatrix :
      List.ofFn (fun k : Fin (R*S) =>
        (rationalParetoLaxMatrixEntry
          ((rationalParetoBoxRowCode n m).symm k.divNat)
          ((rationalParetoColumnCode n m).symm k.modNat)).value v A) =
      List.ofFn (fun k : Fin (R*S) => (rationalParetoLaxProgram v A).A k.divNat k.modNat) := by
    apply congrArg (fun f : Fin (R*S) → ℚ => List.ofFn f)
    funext k
    exact (rationalParetoLaxMatrixEntry_value v A
      ((rationalParetoBoxRowCode n m).symm k.divNat)
      ((rationalParetoColumnCode n m).symm k.modNat)).trans
        (congrArg₂ (rationalParetoLaxProgram v A).A
          (Equiv.apply_symm_apply (rationalParetoBoxRowCode n m) k.divNat)
          (Equiv.apply_symm_apply (rationalParetoColumnCode n m) k.modNat))
  have hRhs :
      List.ofFn (fun k : Fin R =>
        (rationalParetoLaxRhsEntry ((rationalParetoBoxRowCode n m).symm k)).value v A) =
      List.ofFn (rationalParetoLaxProgram v A).b := by
    apply congrArg (fun f : Fin R → ℚ => List.ofFn f)
    funext k
    exact (rationalParetoLaxRhsEntry_value v A
      ((rationalParetoBoxRowCode n m).symm k)).trans
        (congrArg (rationalParetoLaxProgram v A).b
          (Equiv.apply_symm_apply (rationalParetoBoxRowCode n m) k))
  have hCost :
      List.ofFn (fun k : Fin S =>
        (rationalParetoLaxCostEntry ((rationalParetoColumnCode n m).symm k)).value v A) =
      List.ofFn (rationalParetoLaxProgram v A).c := by
    apply congrArg (fun f : Fin S → ℚ => List.ofFn f)
    funext k
    exact (rationalParetoLaxCostEntry_value v A
      ((rationalParetoColumnCode n m).symm k)).trans
        (congrArg (rationalParetoLaxProgram v A).c
          (Equiv.apply_symm_apply (rationalParetoColumnCode n m) k))
  simpa only [rationalParetoLaxFlatEntries,rationalParetoLaxFlatData,
    FairDivision.Optimization.flatProgramData,List.map_append,List.map_ofFn,
    Function.comp_def,List.append_assoc,R,S,rationalParetoLaxRows,rationalParetoLaxColumns,Fin.cast_eq_self] using
      congrArg₂ (fun xs ys : List ℚ => xs++ys) hMatrix
        (congrArg₂ (fun xs ys : List ℚ => xs++ys) hRhs hCost)

end FairDivision.FE
