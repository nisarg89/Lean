import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.PublicBudgetWire
import BalancedEF1fPO.Proofs.Addendum.Interval.ExactAlgorithms.Comparison.Search.IntervalCandidateBudget
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformBinaryLengthExport
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.CanonicalUniformPipeline

/-! Composition with one actual canonical multitape machine from the original rational input. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PublicSearchClock
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FixedAgentUniformWorkBounds RationalWordOpsFP
abbrev W := List Bool
noncomputable def middle (z:W):=block (PublicBudgetWire.padded 20 z)
theorem charged {α:Type} (raw:α→W) (n m:α→ℕ) (hn:∀a,PublicBudgetWire.n (raw a) ≤ n a) (hm:∀a,PublicBudgetWire.m (raw a) ≤ m a)
    (finish:W→W) (hf:finish∈FP) : ∃ C A D:ℕ,CanonicalWordTime.Runs raw (fun a=>finish (middle (raw a)))
      (fun a=>bitEnvelope C A D (n a) (m a) (raw a).length) := by
  let L (a : α) := (raw a).length
  let q (a : α) := PublicBudgetWire.token (raw a)
  have hn' (a : α) : UniformMixedRulerTokensRAM.agents (q a) ≤ n a := by
    simpa [UniformMixedRulerTokensRAM.agents,q,PublicBudgetWire.token,PublicBudgetWire.fields] using hn a
  have hm' (a : α) : UniformMixedRulerTokensRAM.items (q a) ≤ m a := by
    simpa [UniformMixedRulerTokensRAM.items,q,PublicBudgetWire.token,PublicBudgetWire.fields] using hm a
  have length : HasInstanceBound n m L L := HasInstanceBound.input n m L
  have size : HasInstanceBound n m L (fun a => UniformMixedRulerTokensRAM.length (q a)) := by
    apply (length.polynomial (7*(Polynomial.X+1))).mono
    intro a
    simpa [L,q] using PublicBudgetWire.size (raw a)
  obtain ⟨T, hT, k, M, pad⟩ := CanonicalUniformPipeline.padded (C:=1) (A:=20) (D:=0) hn' hm' size
  have padded : CanonicalWordTime.Runs (PublicBudgetWire.prepare ∘ raw) (middle ∘ raw) T :=
    ⟨k,M,fun a => pad a⟩
  obtain ⟨time,bound,ca,machine,run⟩ :=
    CanonicalUniformPipeline.compose PublicBudgetWire.physical.1 hf length padded hT
  obtain ⟨C,A,D,clock⟩ := bound.to_bitLength_bound
  exact ⟨C,A,D,ca,machine,fun a => TM.ProducesInTime.mono (clock a) (run a)⟩
theorem funds {n m:ℕ} (hn:0<n) (hm:0 < m) (v:Fin n→Fin m→ℚ) (lo hi:ℚ) :
    let z:=inputBits v lo hi
    IntervalCandidateBudget.faces n m*IntervalCandidateBudget.owners n m≤(middle z).length ∧ (m+1)^n≤(middle z).length := by
  let z := inputBits v lo hi
  let t := PublicBudgetWire.token z
  obtain ⟨items,agents⟩ := PublicBudgetWire.dims hn v lo hi
  have hn' : UniformMixedRulerTokensRAM.agents t=n := by
    suffices PublicBudgetWire.n z=n by
      simpa [UniformMixedRulerTokensRAM.agents,t,PublicBudgetWire.token,PublicBudgetWire.fields] using this
    simpa [z,hm.ne'] using agents
  have hm' : UniformMixedRulerTokensRAM.items t=m := by
    simpa [UniformMixedRulerTokensRAM.items,t,PublicBudgetWire.token,PublicBudgetWire.fields] using items
  let W := UniformMixedRulerTokensRAM.ruler 1 20 0 t
  have Wexact : W = ((n+2)*(m+1))^(20*(n+1)) := by
    simp [W,UniformMixedRulerTokensRAM.ruler,hn',hm']
  have lower : W ≤ (middle z).length := by
    have h := ImpInputReservoir.width_le_bitSize t.val W
    change W ≤ (block (ImpInputReservoir.paddedWords t.val W)).length
    rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
    change W ≤ 2*Lax759944.BinaryWordEncoding.bitSize (ImpInputReservoir.paddedWords t.val W)
    omega
  rw [Wexact] at lower
  exact ⟨(IntervalCandidateBudget.enough hn hm).1.trans lower,(IntervalCandidateBudget.enough hn hm).2.trans lower⟩
end FairDivision.FE.MixedManna.Interval.PublicSearchClock
