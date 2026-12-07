import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisiblePaddedSearch
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CanonicalUniformPipeline

set_option autoImplicit false
namespace FairDivision.FE.MixedManna.DivisibleTimeResult
open Complexity Optimization Lax759944.BinaryWordEncoding FixedAgentUniformWorkBounds DivisibleUniformRuntime
open RationalWordOpsFP CanonicalWordTime DivisiblePaddedSearch

/-- Theorem 5. The rational output has exact equal mass, exact envy-freeness,
and Pareto optimality against all real equal-mass competitors. -/
theorem certified :
    ∃ (C a d : ℕ) (solve : DivisibleUniformRuntime.Input → List ℕ),
      Optimization.CanonicalWordTime.Computer DivisibleUniformRuntime.words solve
        (fun input => FixedAgentUniformWorkBounds.bitEnvelope C a d input.n input.table.m
          (bitSize (DivisibleUniformRuntime.words input))) ∧
      ∀ input : DivisibleUniformRuntime.Input, ∃ y : Fin input.n → Fin input.table.m → ℚ,
        solve input = 1 :: Lax109476Proofs.WordDecoding.encodeRows y ∧
        IsEqualMassFractional (fun i g => (y i g : ℝ)) ∧
        IsDivisibleEF (fun i g => (input.table.values i g : ℝ)) (fun i g => (y i g : ℝ)) ∧
        IsDivisiblePO (fun i g => (input.table.values i g : ℝ)) (fun i g => (y i g : ℝ)) := by
  classical
  let n := DivisibleUniformRuntime.Input.n
  let m (a : Input) := a.table.m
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
  obtain ⟨T,ht,k,M,pad⟩ := CanonicalUniformPipeline.padded (C:=1) (A:=16) (D:=0) (q:=token)
    (fun a=>(sizes a).1) (fun a=>(sizes a).2.1.le) src
  have funded : Runs (prepare∘raw) mid T := by
    refine ⟨k,M,?_⟩
    intro a
    change M.ProducesInTime (prepare (block (words a))) _ _
    rw [preparation.2 a]
    exact pad a
  obtain ⟨time,hBound,km,tm,machine⟩ := CanonicalUniformPipeline.compose preparation.1 check.1 lens funded ht
  obtain ⟨C,A,D,clock⟩ := hBound.to_bitLength_bound
  let y (a : Input) := Classical.choose (check.2 a)
  let solve (a : Input) := 1::Lax109476Proofs.WordDecoding.encodeRows (y a)
  refine ⟨C,A,D,solve,⟨km,tm,?_⟩,?_⟩
  · intro a
    have exactWord := (Classical.choose_spec (check.2 a)).1
    have run := machine a
    change tm.ProducesInTime (block (words a)) (finish (block (padded a))) (time a) at run
    rw [exactWord] at run
    exact TM.ProducesInTime.mono (clock a) run
  · intro a
    exact ⟨y a,rfl,(Classical.choose_spec (check.2 a)).2⟩

end FairDivision.FE.MixedManna.DivisibleTimeResult
