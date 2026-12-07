import Complexitylib.Interop.Mathlib.TM2.FP
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition

/-! The staged upstream finite-TM2-to-FP theorem applied to the actual
clocked natural-word machines. Both Boolean interfaces retain the concrete
finite working-alphabet witnesses. No unrestricted `Polytime → FP` transfer
is asserted. -/

set_option autoImplicit false

namespace FairDivision.Optimization.FiniteNaturalWordFP

open FairDivision.Optimization FairDivision.Optimization.FiniteTM2
open BooleanWordCodecsTM2 TM2HeterogeneousComposition
open Lax759944.BinaryWordEncoding Complexity

variable {α : Type} {ea eb : α → List ℕ}

noncomputable def symbolRun (M : FiniteComputer (fun a => encode (ea a)) encode eb)
    (bits : List Bool) : List Bool :=
  encodeSymbols (FiniteTM2Totalization.total M (decodeSymbols bits))

noncomputable def bitsRun (M : FiniteComputer (fun a => encode (ea a)) encode eb)
    (bits : List Bool) : List Bool :=
  decodeNaturalBits (FiniteTM2Totalization.total M (decodeSymbols bits))

theorem symbolRun_finitePolytime (M : FiniteComputer (fun a => encode (ea a)) encode eb) :
    FinitePolytime (id : List Bool → List Bool) id (symbolRun M) := by
  change FinitePolytime id id
    (encodeSymbols ∘ (FiniteTM2Totalization.total M ∘ decodeSymbols))
  exact finite_comp
    (finite_comp decodeSymbols_finitePolytime (FiniteTM2Totalization.total_finitePolytime M))
    encodeSymbols_finitePolytime

theorem bitsRun_finitePolytime (M : FiniteComputer (fun a => encode (ea a)) encode eb) :
    FinitePolytime (id : List Bool → List Bool) id (bitsRun M) := by
  change FinitePolytime id id
    (decodeNaturalBits ∘ (FiniteTM2Totalization.total M ∘ decodeSymbols))
  exact finite_comp
    (finite_comp decodeSymbols_finitePolytime (FiniteTM2Totalization.total_finitePolytime M))
    decodeNaturalBits_finitePolytime

theorem symbolRun_mem_FP (M : FiniteComputer (fun a => encode (ea a)) encode eb) : symbolRun M ∈ FP := by
  obtain ⟨C⟩ := symbolRun_finitePolytime M
  letI : ∀ k,Fintype (C.tm.Γ k) := C.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP C.toTM2ComputableInPolyTime

theorem bitsRun_mem_FP (M : FiniteComputer (fun a => encode (ea a)) encode eb) : bitsRun M ∈ FP := by
  obtain ⟨C⟩ := bitsRun_finitePolytime M
  letI : ∀ k,Fintype (C.tm.Γ k) := C.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP C.toTM2ComputableInPolyTime

theorem symbolRun_agreement (M : FiniteComputer (fun a => encode (ea a)) encode eb) (a : α) :
    symbolRun M (encodeSymbols (encode (ea a))) = encodeSymbols (encode (eb a)) := by
  simp [symbolRun,decodeSymbols_encode,FiniteTM2Totalization.total_agreement]

theorem bitsRun_agreement (M : FiniteComputer (fun a => encode (ea a)) encode eb)
    (a : α) (bits : List Bool) (h : eb a = naturalBits bits) :
    bitsRun M (encodeSymbols (encode (ea a))) = bits := by
  simp [bitsRun,decodeSymbols_encode,FiniteTM2Totalization.total_agreement,h,
    decodeNaturalBits_encode]

end FairDivision.Optimization.FiniteNaturalWordFP
