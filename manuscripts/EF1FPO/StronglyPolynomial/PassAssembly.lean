import EF1FPO.StronglyPolynomial.PoweredGridService
import EF1FPO.StronglyPolynomial.AmbientEndpointPass
import EF1FPO.StronglyPolynomial.SemanticWitness
import EF1FPO.StronglyPolynomial.StrictCall

/-! Pointwise assembly on the real prepared RAM and all masks it reaches.
Reuse ForestPlacement, AmbientEndpointPass, PoweredBidsFrame, and the
existing ceiling pass result. The remaining closed theorem chooses uniform
ordinary and grid routines before the public input. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.PassAssembly

open OAI.Optimization.LinearProgramming RAM RAM.Callable OracleSpec
open V5NativeProducer (Mem readWeight)
open V5CeilingPassRAM (cost)
open ForestPlacement (protectedData held Ready)

def fragment (oracle : Fragment) (C e : ℕ) (p : BitProgram) (A d gridC gridE : ℕ) : Fragment :=
  V5CeilingPassRAM.fragment (EndpointPass.Ambient.fragment oracle C e)
    ((PoweredGridService.fragment p A d gridC gridE).seq PoweredBidsFrame.build)

noncomputable def fixedPass (strictC strictE C e : ℕ) (p : BitProgram) (A d gridC gridE : ℕ) : Fragment :=
  fragment (StrictCallFrame.fragment (StrictCall.fragment strictC strictE)) C e p A d gridC gridE

theorem aligned {I : Instance} (P : Preparation I true) (s t : Mem)
    (L W C e G T : ℕ) (oracle : Fragment) (p : BitProgram) (A d gridC gridE : ℕ)
    (prep : P.IsPreparation) (boot : V5NativeProducer.BootAt P s t)
    (height : ∀ i g, V5RamSize.Height L (P.prepared.v i g))
    (room : 3+2*(2*V5ForestDriverRAM.heightBudget P.prepared 0 L+L) ≤ W)
    (endpoint : EndpointPass.Ambient.Supplier P (protectedData t) held (Ready t) W C e
      oracle SemanticWitness.endpoints)
    (grid : PoweredBidsFrame.Solved P (readWeight t) (protectedData t) held (Ready t)
      (fun q => ratBits q ≤ W) G SemanticWitness.endpoints SemanticWitness.grid
      (PoweredGridService.fragment p A d gridC gridE))
    (time : cost P.prepared ((EndpointPass.Ambient.time C e).eval (I.n+I.m))
      (G+(V5PoweredBidsRAM.cost P.prepared+4)) ≤ T) :
    V5ProducerWeight.AlignedPass P V5NativeProducer.ports (V5CeilingPassRAM.ports (readWeight t))
      (fragment oracle C e p A d gridC gridE) SemanticWitness.endpoints SemanticWitness.grid
      W T t (protectedData t) held (fun _ => Ready t) := by
  let weight := readWeight t
  have capHigh := boot.placement.keysHigh
  have tableHigh := boot.placement.keysBeforeImmutable
  have immutableHigh := boot.placement.immutableBeforeWorking
  have valHigh : 24 ≤ t.index 11 := by omega
  have finite : V5CeilingLoopRAM.StaticPorts (V5CeilingPassRAM.ports weight) held := by
    constructor <;> simp [V5CeilingPassRAM.ports,held]
  have weightAt : ∀ m, Ready t m → ∀ i : P.prepared.Agent, weight i.val = m.index 45+i.val := by
    intro m hm i
    simp only [weight,readWeight,hm 45 (by simp [V5CeilingPassRAM.staysIndex,held]) (by decide)]
  have weightNZ (i : P.prepared.Agent) : weight i.val ≠ 0 := by
    have h := boot.factors
    have hh := boot.flags
    have hv := boot.mask
    have hhigh : 24 ≤ t.index 45 := by rw [boot.weights]; omega
    unfold weight readWeight
    omega
  let ep := EndpointPass.Ambient.fragment oracle C e
  let gf := (PoweredGridService.fragment p A d gridC gridE).seq PoweredBidsFrame.build
  have epSpec := EndpointPass.Ambient.endpoint_spec P prep (protectedData t) held (Ready t) W C e
    oracle SemanticWitness.endpoints weight weightAt (by simp [held]) endpoint
  have gridSpec := PoweredBidsFrame.grid_spec P weight (protectedData t) held (Ready t)
    (fun q => ratBits q ≤ W) G SemanticWitness.endpoints SemanticWitness.grid
    (PoweredGridService.fragment p A d gridC gridE) grid (by simp [held]) (by simp [held])
  have pass := V5CeilingPassRAM.passSpec P prep weight (protectedData t) held (Ready t)
    (fun q => ratBits q ≤ W) ((EndpointPass.Ambient.time C e).eval (I.n+I.m))
    (G+(V5PoweredBidsRAM.cost P.prepared+4)) (ForestPlacement.geometry P boot height room)
    weightNZ (by simp [held]) SemanticWitness.endpoints SemanticWitness.grid
    SemanticWitness.endpoints_sound SemanticWitness.grid_sound ep gf epSpec gridSpec
  refine ⟨ForestPlacement.covers_static P boot,finite,ForestPlacement.table_free P t valHigh,
    boot.zero,ForestPlacement.initial_ready t,?_⟩
  exact ⟨fun mask w m inv active safe => by
    obtain ⟨u,run,out⟩ := pass.run mask w m inv active safe
    exact ⟨u,run.mono time,out⟩,pass.eraseReady⟩

end EF1FPO.StronglyPolynomial.PassAssembly
