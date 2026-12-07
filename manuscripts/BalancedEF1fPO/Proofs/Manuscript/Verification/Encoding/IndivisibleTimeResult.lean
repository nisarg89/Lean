import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.IndivisiblePaddedSearch
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CanonicalUniformPipeline

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndivisibleTimeResult
open Complexity Optimization Lax759944.BinaryWordEncoding FixedAgentUniformWorkBounds UniformIndivisibleRuntime
open RationalWordOpsFP CanonicalWordTime IndivisibleSearchBudget

/-- One uniform finite multitape machine for the simultaneous guarantees of Theorem 4. -/
theorem certified :
    ∃ (C a d : ℕ) (solve : UniformIndivisibleRuntime.Input → List ℕ),
      Optimization.CanonicalWordTime.Computer UniformIndivisibleRuntime.words solve
        (fun input => FixedAgentUniformWorkBounds.bitEnvelope C a d input.n input.m
          (bitSize (UniformIndivisibleRuntime.words input))) ∧
      ∀ input : UniformIndivisibleRuntime.Input, ∃ A : Allocation input.n input.m,
        solve input = 1 :: rationalParetoOwnerWords A ∧ IsBalanced A ∧
        IsEF11 (additiveAsBundleValue (fun i g => (input.values i g : ℝ))) A ∧
        IsConstrainedFPO (fun i g => (input.values i g : ℝ)) A ∧
        (input.n ∣ input.m → IsSwapEF (fun i g => (input.values i g : ℝ)) A) := by
  classical
  let n := UniformIndivisibleRuntime.Input.n
  let m (a : Input) := a.m
  let L (a : Input) := bitSize (words a)
  let raw (a : Input) := block (words a)
  let mid (a : Input) := block (padded a)
  have bound : HasInstanceBound n m L L := HasInstanceBound.input n m L
  have lens : HasInstanceBound n m L (fun a=>(raw a).length) := by
    apply (bound.polynomial (2*Polynomial.X)).mono
    intro a
    simp [raw,block,BooleanWordCodecsTM2.encodeSymbols_length,L,bitSize]
  have src : HasInstanceBound n m L (fun a=>UniformMixedRulerTokensRAM.length (token a)) := by
    apply (bound.add (HasInstanceBound.const n m L 8)).mono
    intro a
    exact (sizes a).2.2
  obtain ⟨T,ht,k,M,pad⟩ := CanonicalUniformPipeline.padded (C:=1) (A:=20) (D:=0) (q:=token)
    (fun a=>(sizes a).1) (fun a=>(sizes a).2.1.le) src
  have funded : Runs (prepare∘raw) mid T := by
    refine ⟨k,M,?_⟩
    intro a
    change M.ProducesInTime (prepare (block (words a))) _ _
    rw [preparation.2 a]
    exact pad a
  obtain ⟨time,hBound,km,tm,machine⟩ := CanonicalUniformPipeline.compose preparation.1 IndivisiblePaddedSearch.physical lens funded ht
  obtain ⟨C,A,D,clock⟩ := hBound.to_bitLength_bound
  let alloc (a : Input) := Classical.choose (IndivisiblePaddedSearch.correct a)
  let solve (a : Input) := 1::rationalParetoOwnerWords (alloc a)
  refine ⟨C,A,D,solve,⟨km,tm,?_⟩,?_⟩
  · intro a
    have exactWord := (Classical.choose_spec (IndivisiblePaddedSearch.correct a)).1
    have run := machine a
    change tm.ProducesInTime (block (words a)) (IndivisiblePaddedSearch.finish (block (padded a))) (time a) at run
    rw [exactWord] at run
    exact TM.ProducesInTime.mono (clock a) run
  · intro a
    exact ⟨alloc a,rfl,(Classical.choose_spec (IndivisiblePaddedSearch.correct a)).2⟩
end FairDivision.FE.MixedManna.IndivisibleTimeResult
