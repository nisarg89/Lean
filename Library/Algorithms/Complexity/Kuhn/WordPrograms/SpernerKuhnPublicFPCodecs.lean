import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import FairDivision.Markets.HyllandZeckhauser.Encoding.Words.HardnessHZBooleanToNumericTM2
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Tactic.PolyTime
import Mathlib.Tactic

/-! Actual finite alphabet encoders used to join the mesh, Boolean vertex
and unary-index count into one graph call. Number coding reuses upstream
`bits_mem_FP`; it is not charged as a unit-time semantic conversion. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnPublicFPCodecs

open FairDivision.Optimization FairDivision.Optimization.FiniteTM2
open FiniteWordTransducerTM2 BooleanWordCodecsTM2 TM2HeterogeneousComposition
open Lax759944.BinaryWordEncoding Complexity Complexity.Tactic.PolyTime

private def digitBits (b : Bool) : List Bool := symbolBits (if b then .one else .zero)
private def digitsEncoder : Transducer Unit Bool Bool where
  initial := ()
  step _ b := ((),digitBits b)
  finish _ := []
  slots := 2

def digitCode (bits : List Bool) : List Bool := bits.flatMap digitBits

theorem digits_output (bits : List Bool) : digitsEncoder.output bits = digitCode bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      cases b <;> simp_all [digitsEncoder,Transducer.output,Transducer.outputFrom,digitCode,digitBits,symbolBits]

theorem digitCode_mem_FP : digitCode ∈ FP := by
  have hf := digitsEncoder.finitePolytime
  obtain ⟨M⟩ := hf
  letI : ∀ k,Fintype (M.tm.Γ k) := M.workingAlphabetFinite
  exact mem_FP_of_eq (Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime) digits_output

def numberCode (n : ℕ) : List Bool := [false,false] ++ digitCode n.bits

theorem numberCode_eq (n : ℕ) : numberCode n = encodeSymbols (encode [n]) := by
  simp [numberCode,digitCode,encodeSymbols,encode,encodeNat,symbolBits,
    List.flatMap_map]
  apply congrArg (fun f : Bool → List Bool => n.bits.flatMap f)
  funext b
  cases b <;> rfl

theorem numberCode_mem_FP {f : List Bool → ℕ} (hf : UnaryFn f) :
    (fun w => numberCode (f w)) ∈ FP := by
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [false,false])
    (mem_FP_comp (bits_mem_FP hf) digitCode_mem_FP)

def bitWordCode (bits : List Bool) : List Bool :=
  encodeSymbols (encode (Hardness.LiteralBitEmitterRAM.bitWords bits))

theorem bitWordCode_finitePolytime : FinitePolytime (id : List Bool → List Bool) id bitWordCode := by
  let M := Hardness.HZBooleanToNumericTM2.booleanToNumericFiniteComputer
  have hNumeric : FinitePolytime (id : List Bool → List Bool) id
      (fun bits => encode (Hardness.LiteralBitEmitterRAM.bitWords bits)) := by
    exact ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun bits => M.outputsFun bits
      workingAlphabetFinite := M.workingAlphabetFinite }⟩
  change FinitePolytime (id : List Bool → List Bool) id
    (encodeSymbols ∘ fun bits => encode (Hardness.LiteralBitEmitterRAM.bitWords bits))
  exact finite_comp hNumeric encodeSymbols_finitePolytime

theorem bitWordCode_mem_FP : bitWordCode ∈ FP := by
  obtain ⟨M⟩ := bitWordCode_finitePolytime
  letI : ∀ k,Fintype (M.tm.Γ k) := M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

private def markerEncoder : Transducer Unit Bool Bool where
  initial := ()
  step _ b := ((),if b then [true] else [])
  finish _ := []
  slots := 1

def trueMarker (bits : List Bool) : List Bool := markerEncoder.output bits

theorem trueMarker_mem_FP : trueMarker ∈ FP := by
  obtain ⟨M⟩ := markerEncoder.finitePolytime
  letI : ∀ k,Fintype (M.tm.Γ k) := M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

@[simp] theorem trueMarker_false : trueMarker [false] = [] := rfl
@[simp] theorem trueMarker_true : trueMarker [true] = [true] := rfl

/-- The identity fallback enforces the graph compiler's all-word width
contract, including on malformed original-instance spellings. -/
def fit (original result : List Bool) : List Bool :=
  if result.length = original.length then result else original

@[simp] theorem fit_length (original result : List Bool) : (fit original result).length = original.length := by
  unfold fit
  split_ifs <;> simp_all

@[simp] theorem fit_of_length (original result : List Bool) (h : result.length = original.length) :
    fit original result = result := by simp [fit,h]

theorem fit_mem_FP {original result : List Bool → List Bool}
    (ho : original ∈ FP) (hr : result ∈ FP) :
    (fun w => fit (original w) (result w)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq (UnaryFn.length hr) (UnaryFn.length ho)) hr ho

end FairDivision.FE.SpernerKuhnPublicFPCodecs
