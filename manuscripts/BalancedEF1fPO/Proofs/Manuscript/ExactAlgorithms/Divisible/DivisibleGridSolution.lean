import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Regions.ComparisonFaceGrid
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleFixedAgentSeedMagnitude
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Divisible.DivisibleUniformRuntimeData
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportedLaxActualCallTM2
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePositiveDualBox
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleFaceTransport
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSignedExistence

/-! Exact allocation returned by scanning the universal list and running the published LP solver. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleGridSolution
open DivisibleUniformRuntime
open Lax109476Proofs.WordDecoding

def anchor (a : Input) : Fin a.n := ⟨0,a.positive⟩

abbrev Point (a : Input) := ComparisonMarginColumn a.n (anchor a) → ℚ
abbrev Allocation (a : Input) := Fin a.n → Fin a.table.m → ℚ

def query (a : Input) (hm : 0<a.table.m) (z : Point a) : DivisibleSupportedLaxProgram.Input :=
  ⟨a.n,a.table.m,a.positive,hm,a.table.values,(fun i => z (.inl (.inl i))),
    comparisonPotential (anchor a) (comparisonMarginPoint z)⟩

noncomputable def probe (a : Input) (hm : 0<a.table.m) (z : Point a) : Option (Allocation a) :=
  if ∀ i : Fin a.n, 0<z (.inl (.inl i)) then
    (DivisibleSupportedLaxActualCallTM2.solution (query a hm z)).map
      (fun p i g => DivisibleSupportedLaxProgram.allocation (query a hm z) p i g)
  else none

noncomputable def points (a : Input) := ComparisonFaceGrid.points a.table.values (anchor a)
  (DivisibleFixedAgentSeedTM2.radius a.table)

noncomputable def run (a : Input) : Option (Allocation a) :=
  if hm : 0<a.table.m then (points a).findSome? (probe a hm) else some (fun _ _ => 0)

noncomputable def resultWords (a : Input) : List ℕ :=
  match run a with
  | some y => 1 :: encodeRows y
  | none => [0]

def Good (a : Input) (y : Allocation a) := IsEqualMassFractional (fun i g => (y i g : ℝ)) ∧
  IsDivisibleEF (fun i g => (a.table.values i g : ℝ)) (fun i g => (y i g : ℝ)) ∧
  IsDivisiblePO (fun i g => (a.table.values i g : ℝ)) (fun i g => (y i g : ℝ))

theorem probe_sound (a : Input) (hm : 0<a.table.m) (z : Point a) (y : Allocation a)
    (hy : probe a hm z = some y) : Good a y := by
  by_cases h : ∀ i : Fin a.n, 0<z (.inl (.inl i))
  · rw [probe,if_pos h] at hy
    cases hr : DivisibleSupportedLaxActualCallTM2.solution (query a hm z) with
    | none => simp [hr] at hy
    | some p =>
      rw [hr] at hy
      have heq := Option.some.inj hy
      subst y
      exact DivisibleSupportedLaxProgram.face_EF_PO (query a hm z) h p
        (DivisibleSupportedLaxActualCallTM2.solution_feasible (query a hm z) p hr)
  · simp [probe,h] at hy

theorem feasible_probe (a : Input) (hm : 0<a.table.m) :
    ∃ z ∈ points a, (probe a hm z).isSome := by
  obtain ⟨u,mass,ef,po⟩ := exists_divisibleEFPO a.positive (fun i g => (a.table.values i g : ℝ))
  obtain ⟨α,ξ,p,positive,normalized,anchored,bounded,dual,_,objective⟩ :=
    exists_boxed_normalized_divisible_dual_of_pareto a.positive hm
      (fun i g => (a.table.values i g : ℝ)) u mass po (anchor a)
      (DivisibleFixedAgentSeedTM2.magnitude a.table : ℝ) (DivisibleFixedAgentSeedTM2.abs_le_magnitude a.table)
  have hr : ∀ i, |ξ i| ≤ (DivisibleFixedAgentSeedTM2.radius a.table : ℝ) := by
    intro i
    simp only [DivisibleFixedAgentSeedTM2.radius,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
    exact (bounded i).trans (by norm_cast; omega)
  obtain ⟨z,mem,hz,_,hs⟩ := ComparisonFaceGrid.covers a.table.values (anchor a) _ α ξ
    positive normalized anchored hr
  let q := query a hm z
  have hsup := divisible_supportedFace_of_optimal_dual (fun i g => (a.table.values i g : ℝ))
    α ξ p u mass dual objective.symm
  have heq : comparisonFaceSign a.table.values α ξ =
      comparisonFaceSign a.table.values (fun i => (q.beta i : ℝ)) (fun i => (q.zeta i : ℝ)) := hs.symm
  have hsup' := divisibleSupportedFace_of_same_comparisonFaceSign a.table.values α ξ _ _ u heq hsup
  have H := DivisibleSupportedLaxActualCallTM2.solution_complete q
    (DivisibleSupportedLaxProgram.real_feasible q u mass ef hsup')
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp H
  refine ⟨z,mem,?_⟩
  simp only [probe,if_pos hz]
  change ((DivisibleSupportedLaxActualCallTM2.solution q).map _).isSome
  rw [hp]
  rfl

theorem output (a : Input) :
    ∃ y : Allocation a, resultWords a = 1 :: encodeRows y ∧ Good a y := by
  by_cases hm : 0<a.table.m
  · have H : ((points a).findSome? (probe a hm)).isSome := List.findSome?_isSome_iff.mpr (feasible_probe a hm)
    cases hs : (points a).findSome? (probe a hm) with
    | none => simp [hs] at H
    | some y =>
      obtain ⟨z,_,hz⟩ := List.exists_of_findSome?_eq_some hs
      exact ⟨y,by simp [resultWords,run,hm,hs],probe_sound a hm z y hz⟩
  · let y : Allocation a := fun _ _ => 0
    refine ⟨y,by simp [resultWords,run,hm,y],?_⟩
    obtain ⟨x,mass,ef,po⟩ := exists_divisibleEFPO a.positive (fun i g => (a.table.values i g : ℝ))
    have hx : (fun i g => (y i g : ℝ))=x := by
      funext i g
      have hg := g.isLt
      omega
    exact (show Good a y from by unfold Good; rw [hx]; exact ⟨mass,ef,po⟩)

end FairDivision.FE.MixedManna.DivisibleGridSolution
