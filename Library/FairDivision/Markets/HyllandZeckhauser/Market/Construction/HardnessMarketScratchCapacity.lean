import ArithmeticPrograms.RAM.SparseArrayExtensionRun
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketSegmentCopyStepRAM
import Mathlib.Tactic

/-!
# Reuse a uniform-capacity descriptor scratch array

The market writer has fixed physical memory, although different graph
vertices have different local buyer and good populations. A local
writer proved on its exact logical array is replayed on the larger
physical scratch array. The unused suffix is unchanged in length and
irrelevant to the following segment copy.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketScratchCapacity

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketSegmentCopyStepRAM

/-- The logical environment in which one scratch array is shortened
to the current local block size. All other arrays and tapes coincide. -/
def truncateScratch (σ : Env) (name : String)
    (logicalLength : ℕ) : Env :=
  { σ with arrs := fun a =>
      if a = name then
        (σ.arrs name).take logicalLength
      else σ.arrs a }

theorem truncateScratch_array
    (σ : Env) (name : String) (logicalLength : ℕ) :
    (truncateScratch σ name logicalLength).arrs name =
      (σ.arrs name).take logicalLength := by
  simp [truncateScratch]

theorem truncateScratch_other_array
    (σ : Env) (name other : String)
    (logicalLength : ℕ) (hother : other ≠ name) :
    (truncateScratch σ name logicalLength).arrs other =
      σ.arrs other := by
  simp [truncateScratch, hother]

theorem truncateScratch_length
    (σ : Env) (name : String) (logicalLength : ℕ)
    (hcapacity : logicalLength ≤ (σ.arrs name).length) :
    ((truncateScratch σ name logicalLength).arrs name).length =
      logicalLength := by
  simp [truncateScratch_array, List.length_take,
    Nat.min_eq_left hcapacity]

theorem truncateScratch_extension
    (σ : Env) (name : String) (logicalLength : ℕ) :
    FairDivision.FE.SparseArrayExtension
      (truncateScratch σ name logicalLength) σ := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro a
  by_cases ha : a = name
  · subst a
    refine ⟨(σ.arrs name).drop logicalLength, ?_⟩
    simpa [truncateScratch_array] using
      (List.take_append_drop logicalLength (σ.arrs name)).symm
  · exact ⟨[], by simp [truncateScratch_other_array,
      ha]⟩

/-- Replay an exact-array local descriptor run with a fixed physical
capacity. The output's logical prefix is precisely the exact result. -/
theorem run_truncatedScratch
    {B K : ℕ} {c : Com} {σ small' : Env}
    (name : String) (logicalLength : ℕ)
    (hr : Run B c
      (truncateScratch σ name logicalLength) small' K) :
    ∃ τ, Run B c σ τ K ∧
      ∃ extra : List ℕ,
        τ.arrs name = small'.arrs name ++ extra := by
  obtain ⟨τ, hrun, hext⟩ :=
    FairDivision.FE.sparseRun_extend_arrays hr
      (truncateScratch_extension σ name logicalLength)
  obtain ⟨extra, hname⟩ := hext.2.2.2 name
  exact ⟨τ, hrun, extra, hname⟩

theorem sourcePrefix_of_extended_result
    (name : String) (block extra : List ℕ)
    (τ : Env)
    (hresult : τ.arrs name = block ++ extra) :
    SourcePrefix name block τ := by
  intro j hj
  rw [hresult]
  rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

end MarketScratchCapacity
end FairDivision.FE.Hardness
