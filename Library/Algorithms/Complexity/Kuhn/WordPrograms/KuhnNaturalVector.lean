import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! Serialize a variable vector of binary natural words without a unary expansion of their values. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnNaturalVector
open FairDivision.Optimization Complexity RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
theorem emit_exact {count : W→ℕ} {component : W→W} {n : ℕ} (z : W) (v : Fin n→ℕ)
    (length : count z=n) (field : ∀i : Fin n,component (child z i)=block [v i]) :
    emit count component z=block (List.ofFn v) := by
  rw [emit,length]
  have gather : (List.range n).map (fun i=>component (child z i))=(List.ofFn v).map (fun a=>block [a]) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    have bound : i<n:=by simpa using hi
    simpa only [List.getElem_map,List.getElem_range,List.getElem_ofFn] using field ⟨i,bound⟩
  change ((List.range n).map (fun i=>component (child z i))).flatten=_
  rw [gather]
  induction (List.ofFn v) with
  | nil => rfl
  | cons a xs ih => simpa [block,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,
      List.flatMap_append] using congrArg (List.append (block [a])) ih
end FairDivision.FE.MixedManna.KuhnNaturalVector
