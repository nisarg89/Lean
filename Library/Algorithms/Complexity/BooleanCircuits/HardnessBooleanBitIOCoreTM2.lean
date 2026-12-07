import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import FairDivision.Markets.HyllandZeckhauser.DimensionedAnswer.HardnessHZNumericToBooleanTM2

/-! The original generic finite Boolean/numeric machine reindexings, without the market-specific pair parser. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.BooleanPairFrameTM2

open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization.FiniteTM2

/-- Reindex either literal finite codec without discarding its alphabet data. -/
theorem encode_bits_finitePolytime {α : Type} (bits : α → List Bool) :
    FinitePolytime bits (fun a => encode (bitWords (bits a))) (id : α → α) := by
  let h := HZBooleanToNumericTM2.booleanToNumericFiniteComputer
  exact ⟨{
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    workingAlphabetFinite := h.workingAlphabetFinite
    outputsFun := fun a => h.outputsFun (bits a) }⟩

theorem decode_bits_finitePolytime {α : Type} (bits : α → List Bool) :
    FinitePolytime (fun a => encode (bitWords (bits a))) bits (id : α → α) := by
  let h := HZNumericToBooleanTM2.numericToBooleanFiniteComputer
  exact ⟨{
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    workingAlphabetFinite := h.workingAlphabetFinite
    outputsFun := fun a => h.outputsFun (bits a) }⟩

end FairDivision.FE.Hardness.BooleanPairFrameTM2
