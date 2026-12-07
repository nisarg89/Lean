import ArithmeticPrograms.RAM.ImpPointwiseRuntime

/-! A uniform resource majorant for a native command with a fixed-degree width polynomial. -/
set_option autoImplicit false
namespace FairDivision.Optimization.MixedRulerCommandEnvelope
open Lax808846Proofs.Imp Lax759944.BinaryWordEncoding
open Lax759944Proofs.RamToTM Polynomial
noncomputable def constant (D E : ℕ) := 10000000*(UniformRamInterpreterPushBound.pushConstant+1)*3000^4*D*200000^2*(E*E)
theorem bound (c : Com) (Wp : Polynomial ℕ) (raw : List ℕ) (K R W D E d : ℕ)
    (code : ImpProgramResources.Com.literalBound c+ImpProgramResources.Com.weight c+1≤R)
    (degree : (Wp+C 7).natDegree+1≤D)
    (steps : 54*(10*K+1)+18*bitSize raw+97≤200000*R*(W+1)*(bitSize raw+2)^2)
    (width : UniformRamSimulationTime.widthRuler (Wp+C 7) (bitSize raw)≤E*R*(bitSize raw+2)^d) :
    ImpPointwiseRuntime.time c (ImpPointwiseRuntime.autoLayout c) Wp raw K ≤
      constant D E*R^8*(W+1)^2*(bitSize raw+2)^(4+d*2) := by
  have collect (U V Z D E R W L : ℕ) :
      U*(V*R)^4*D*(Z*R*W*L^2)^2*(E*R*L^d)^2 =
        (U*V^4*D*Z^2*(E*E))*R^8*W^2*L^(4+d*2) := by
    rw [pow_add,pow_mul L d 2]
    ring
  apply (ImpPointwiseRuntime.time_le_command_envelope c Wp raw K).trans
  unfold constant
  apply le_trans _ (le_of_eq (collect (10000000*(UniformRamInterpreterPushBound.pushConstant+1)) 3000 200000 D E R (W+1) (bitSize raw+2)))
  gcongr
end FairDivision.Optimization.MixedRulerCommandEnvelope
