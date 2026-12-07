import Algorithms.Complexity.Kuhn.WordPrograms.KuhnNaturalVector
import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM

/-! Encode native Boolean fields as the literal zero or one register input words. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnBitPayload
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open Hardness.LiteralBitEmitterRAM

abbrev W := List Bool

noncomputable def field (z : W) := if (pairFst z).getD (pairSnd z).length false then block [1] else block [0]

noncomputable def payload := emit List.length field

theorem physical : payload ∈ FP := by
  exact emit_fp (UnaryFn.length id_mem_FP)
    ((FPPred.getBit Cobham.fstBlock_mem_FP UnaryFn.index).ite_mem_FP
      (constFn_mem_FP (block [1])) (constFn_mem_FP (block [0])))

theorem exact_payload (z : W) : payload z = block (bitWords z) := by
  have spelling : List.ofFn (fun i : Fin z.length => bitWord z[i.val]) = bitWords z := by
    simp only [List.ofFn_getElem_eq_map, bitWords]
  rw [payload, ←spelling]
  apply KuhnNaturalVector.emit_exact _ _ rfl
  intro i
  simp only [field, child, pairFst_pair, pairSnd_pair, List.length_replicate,
    List.getD_eq_getElem z false i.isLt]
  cases z[i.val] <;> rfl

end FairDivision.FE.MixedManna.KuhnBitPayload
