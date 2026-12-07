import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.UniformBudgetWord
import ArithmeticPrograms.RAM.CanonicalRunComposition
import Complexitylib.Classes.P.NormalForm

/-! Input-sensitive composition with physically executed FP preprocessing and postprocessing. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.CanonicalUniformPipeline
open Complexity Optimization CanonicalWordTime FixedAgentUniformWorkBounds Polynomial
variable {α : Type} {n m L : α→ℕ}
abbrev W := List Bool
theorem compose {raw mid : α→W} {pre post : W→W} {T : α→ℕ}
    (front : pre∈FP) (endc : post∈FP) (inlen : HasInstanceBound n m L (fun a=>(raw a).length))
    (run : Runs (pre∘raw) mid T) (time : HasInstanceBound n m L T) :
    ∃ cost : α→ℕ, HasInstanceBound n m L cost ∧ Runs raw (post∘mid) cost := by
  obtain ⟨k,M,hM⟩ := run
  obtain ⟨kp,P,F,hf⟩ := mem_FP_iff_computesInTime_polynomial.mp front
  obtain ⟨kq,Q,G,hg⟩ := mem_FP_iff_computesInTime_polynomial.mp endc
  have midlen : HasInstanceBound n m L (fun a=>(mid a).length) := time.mono (by
    intro a
    obtain ⟨_,u,hu,steps,_,output⟩ := hM a
    exact (TM.output_length_le_of_reachesIn steps output).trans hu)
  let sourceTime (a : α) := F.eval (raw a).length
  let outTime (a : α) := G.eval (mid a).length
  let total (a : α) := 4*(4*sourceTime a+11+T a)+11+outTime a
  have t1 : HasInstanceBound n m L sourceTime := inlen.polynomial F
  have t2 : HasInstanceBound n m L outTime := midlen.polynomial G
  have t3 := (((t1.polynomial (4*X+11)).add time).polynomial (4*X+11)).add t2
  refine ⟨total,?_,_,TM.compositionTM (TM.compositionTM P M) Q,?_⟩
  · apply t3.mono
    intro a
    simp [total]
  · intro a
    exact CanonicalRunComposition.compose (CanonicalRunComposition.compose (hf.producesInTime (raw a)) (hM a)) (hg.producesInTime (mid a))

theorem padded {ni mi C A D : ℕ} {q : α→Optimization.UniformMixedRulerTokensRAM.Input ni mi}
    (hn : ∀a, Optimization.UniformMixedRulerTokensRAM.agents (q a)≤n a)
    (hm : ∀a, Optimization.UniformMixedRulerTokensRAM.items (q a)≤m a)
    (hl : HasInstanceBound n m L (fun a=>Optimization.UniformMixedRulerTokensRAM.length (q a))) :
    ∃ T : α→ℕ, HasInstanceBound n m L T ∧ Runs (fun a=>word (q a).val)
      (fun a=>word (UniformMixedRulerReservoirTM2.outputWords ni mi C A D (q a))) T := by
  obtain ⟨T,⟨c,b,d,bound⟩,k,M,run⟩ := UniformBudgetWord.machine ni mi C A D
  refine ⟨T∘q,?_,k,M,fun a=>run (q a)⟩
  apply HasInstanceBound.change_length (r:=fun a=>UniformMixedRulerTokensRAM.length (q a)) _ hl
  refine ⟨c,b,d,?_⟩
  intro a
  apply (bound (q a)).trans
  unfold envelope base
  have pos : 0<(n a+1)*(m a+1)+1 := by omega
  have hbase : (UniformMixedRulerTokensRAM.agents (q a)+1)*(UniformMixedRulerTokensRAM.items (q a)+1)+1 ≤ (n a+1)*(m a+1)+1 := by gcongr <;> first | apply hn | apply hm
  have hpow := (Nat.pow_le_pow_left hbase (b*(UniformMixedRulerTokensRAM.agents (q a)+1))).trans
    (Nat.pow_le_pow_right pos (Nat.mul_le_mul_left b (Nat.add_le_add_right (hn a) 1)))
  exact Nat.mul_le_mul (Nat.mul_le_mul_left c hpow) (Nat.pow_le_pow_left (by dsimp only; have := hn a; have := hm a; omega) d)

end FairDivision.FE.MixedManna.CanonicalUniformPipeline
