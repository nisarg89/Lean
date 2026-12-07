import ArithmeticPrograms.Rational.UniformFractionTemplate

/-!
# Actual FP source compilation of a complete raw-fraction macro

The three fields follow the same order as RationalAIGMacros.FractionExpr.compile:
negative, numerator, denominator. Only literal address registers are emitted.
A result pairs `[U,negative] ++ numerator ++ denominator` with the exact final
AIG table. All original metadata is retained across field computations.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformFractionTemplate

open Complexity Complexity.Tactic.PolyTime UniformCompilerTemplate UniformAIG UniformNatTable

abbrev Word := List Bool

def outputField (context negative numerator denominator : Word → Word) (u : Word) : ℕ :=
  let z := pairFst u
  let i := (pairSnd u).length
  let w := wordWidth (pairSnd (context z))
  if i = 0 then w else if i = 1 then resultWire (negative z)
  else if i < 2 + w then UniformVectorTable.get (pairFst (numerator z)) (i - 2)
  else UniformVectorTable.get (pairFst (denominator z)) (i - 2 - w)

def package (context negative numerator denominator : Word → Word) (z : Word) : Word :=
  pair (UniformNatTable.produce (fun z => width (resultGraph (denominator z)))
    (fun z => 2 + 2 * wordWidth (pairSnd (context z)))
    (outputField context negative numerator denominator) z) (resultGraph (denominator z))

theorem outputField_unary {context negative numerator denominator : Word → Word}
    (hc : context ∈ FP) (hs : negative ∈ FP) (hn : numerator ∈ FP) (hd : denominator ∈ FP) :
    UnaryFn (outputField context negative numerator denominator) := by
  have hW : UnaryFn (fun z => wordWidth (pairSnd (context z))) :=
    wordWidth_unary.comp (mem_FP_comp hc Cobham.sndBlock_mem_FP)
  have hS := resultWire_unary.comp hs
  have hN : (fun u => pairFst (numerator (pairFst u))) ∈ FP :=
    mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hn) Cobham.fstBlock_mem_FP
  have hD : (fun u => pairFst (denominator (pairFst u))) ∈ FP :=
    mem_FP_comp (mem_FP_comp Cobham.fstBlock_mem_FP hd) Cobham.fstBlock_mem_FP
  have hNI := slot_computed_unary hN ((UnaryFn.const 1).add (UnaryFn.index.sub (UnaryFn.const 2)))
  have hDI := slot_computed_unary hD
    ((UnaryFn.const 1).add ((UnaryFn.index.sub (UnaryFn.const 2)).sub hW.lift))
  unfold outputField
  exact UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 0)) hW.lift
    (UnaryFn.ite (FPPred.eq UnaryFn.index (UnaryFn.const 1)) hS.lift
      (UnaryFn.ite (FPPred.lt UnaryFn.index ((UnaryFn.const 2).add hW.lift)) hNI hDI))

theorem package_mem_FP {context negative numerator denominator : Word → Word}
    (hc : context ∈ FP) (hs : negative ∈ FP) (hn : numerator ∈ FP) (hd : denominator ∈ FP) :
    package context negative numerator denominator ∈ FP := by
  exact mem_FP_pair (UniformNatTable.produce_mem_FP
    (width_unary.comp (mem_FP_comp hd resultGraph_mem_FP))
    ((UnaryFn.const 2).add ((UnaryFn.const 2).mul
      (wordWidth_unary.comp (mem_FP_comp hc Cobham.sndBlock_mem_FP))))
    (outputField_unary hc hs hn hd)) (mem_FP_comp hd resultGraph_mem_FP)

def FractionTemplate.compile (backend : WordBackend) (t : FractionTemplate) : Word → Word :=
  let negative := t.negative.compile backend
  let numerator := fun z => t.numerator.compile backend (continueWith (negative z) z)
  let denominator := fun z => t.denominator.compile backend (continueWith (numerator z) z)
  package id negative numerator denominator

theorem FractionTemplate.compile_mem_FP (backend : WordBackend) (t : FractionTemplate) :
    t.compile backend ∈ FP := by
  have hs := t.negative.compile_mem_FP backend
  have hn := mem_FP_comp (continueWith_mem_FP hs id_mem_FP) (t.numerator.compile_mem_FP backend)
  have hd := mem_FP_comp (continueWith_mem_FP hn id_mem_FP) (t.denominator.compile_mem_FP backend)
  exact package_mem_FP id_mem_FP hs hn hd

/-- Dynamic opcode choice has only fourteen fixed arithmetic templates. -/
def compileInstruction (backend : WordBackend) (opcode : Word → ℕ) (z : Word) : Word :=
  if opcode z = 0 then literal.compile backend z
  else if opcode z = 1 then (atom 0).compile backend z
  else if opcode z = 2 then (instruction 2).compile backend z
  else if opcode z = 3 then (instruction 3).compile backend z
  else if opcode z = 4 then (instruction 4).compile backend z
  else if opcode z = 5 then (instruction 5).compile backend z
  else if opcode z = 6 then (instruction 6).compile backend z
  else if opcode z = 7 then (instruction 7).compile backend z
  else if opcode z = 8 then (instruction 8).compile backend z
  else if opcode z = 9 then (instruction 9).compile backend z
  else if opcode z = 10 then (instruction 10).compile backend z
  else if opcode z = 11 then (instruction 11).compile backend z
  else if opcode z = 12 then (instruction 12).compile backend z
  else if opcode z = 13 then (instruction 13).compile backend z
  else zero.compile backend z

theorem compileInstruction_mem_FP (backend : WordBackend) {opcode : Word → ℕ}
    (ho : UnaryFn opcode) : compileInstruction backend opcode ∈ FP := by
  have h (n : ℕ) := (instruction n).compile_mem_FP backend
  have hz := zero.compile_mem_FP backend
  unfold compileInstruction
  exact (FPPred.eq ho (UnaryFn.const 0)).ite_mem_FP (h 0)
    ((FPPred.eq ho (UnaryFn.const 1)).ite_mem_FP (h 1)
    ((FPPred.eq ho (UnaryFn.const 2)).ite_mem_FP (h 2)
    ((FPPred.eq ho (UnaryFn.const 3)).ite_mem_FP (h 3)
    ((FPPred.eq ho (UnaryFn.const 4)).ite_mem_FP (h 4)
    ((FPPred.eq ho (UnaryFn.const 5)).ite_mem_FP (h 5)
    ((FPPred.eq ho (UnaryFn.const 6)).ite_mem_FP (h 6)
    ((FPPred.eq ho (UnaryFn.const 7)).ite_mem_FP (h 7)
    ((FPPred.eq ho (UnaryFn.const 8)).ite_mem_FP (h 8)
    ((FPPred.eq ho (UnaryFn.const 9)).ite_mem_FP (h 9)
    ((FPPred.eq ho (UnaryFn.const 10)).ite_mem_FP (h 10)
    ((FPPred.eq ho (UnaryFn.const 11)).ite_mem_FP (h 11)
    ((FPPred.eq ho (UnaryFn.const 12)).ite_mem_FP (h 12)
    ((FPPred.eq ho (UnaryFn.const 13)).ite_mem_FP (h 13) hz)))))))))))))

theorem compileInstruction_eq (backend : WordBackend) (opcode : Word → ℕ) (z : Word) :
    compileInstruction backend opcode z = (instruction (opcode z)).compile backend z := by
  by_cases h : opcode z < 14
  · interval_cases heq : opcode z <;> simp [compileInstruction, heq, instruction]
  · have hNone : ∀ k < 14, opcode z ≠ k := by omega
    have hDefault : instruction (opcode z) = zero := by
      rw [show opcode z = opcode z - 14 + 14 by omega]; rfl
    simp [compileInstruction, hNone, hDefault]

end FairDivision.Optimization.UniformFractionTemplate
