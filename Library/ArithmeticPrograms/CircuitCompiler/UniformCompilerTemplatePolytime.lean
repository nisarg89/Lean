import ArithmeticPrograms.CircuitCompiler.UniformCompilerTemplate

/-! Structural machine-based FP evidence for every fixed arithmetic macro.
The proof composes concrete scalar and vector source algorithms and retains
original atom data across every actual child graph update. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformCompilerTemplate

open Complexity Complexity.Tactic.PolyTime AIGExpression UniformAIG UniformNatTable

theorem wordArgumentsFn_eq (context left right : Word → Word) (condition : Word → ℕ) (z : Word) :
    wordArgumentsFn context left right condition z =
      wordArguments (context z) (left z) (right z) (condition z) := by
  simp [wordArgumentsFn, wordArguments, UniformVectorTable.produceRequest,
    UniformNatTable.produce_eq]

theorem binaryCall_mem_FP (backend : WordBackend) {a b c : «Sort»} (op : Binary a b c)
    {context left right : Word → Word} (hc : context ∈ FP) (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun z => binaryCall backend op (context z) (left z) (right z)) ∈ FP := by
  have hGraph := mem_FP_comp hr resultGraph_mem_FP
  have hLeft := resultWire_unary.comp hl
  have hRight := resultWire_unary.comp hr
  have hWords := wordArgumentsFn_mem_FP hc hl hr (UnaryFn.const 0)
  have hRequest : (fun z => wordArguments (context z) (left z) (right z)) ∈ FP :=
    mem_FP_of_eq hWords (wordArgumentsFn_eq context left right (fun _ => 0))
  cases op
  · exact callAnd_mem_FP hGraph hLeft hRight
  · exact callOr_mem_FP hGraph hLeft hRight
  · exact mem_FP_comp (binaryArguments_mem_FP hGraph hLeft hRight) mkXor_mem_FP
  · exact mem_FP_comp (binaryArguments_mem_FP hGraph hLeft hRight) mkBEq_mem_FP
  · exact mem_FP_comp hRequest backend.add_efficient
  · exact mem_FP_comp hRequest backend.sub_efficient
  · exact mem_FP_comp hRequest backend.mul_efficient
  · exact mem_FP_comp hRequest backend.equal_efficient
  · exact mem_FP_comp hRequest backend.less_efficient

theorem scalarConditional_mem_FP {condition left right : Word → Word}
    (hc : condition ∈ FP) (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun z => scalarConditional (condition z) (left z) (right z)) ∈ FP := by
  have hGraph := mem_FP_comp hr resultGraph_mem_FP
  have hW := width_unary.comp hGraph
  have hC := resultWire_unary.comp hc
  have hL := resultWire_unary.comp hl
  have hR := resultWire_unary.comp hr
  have hFields := Cobham.appendFn_mem_FP (field_mem_FP hW hC)
    (Cobham.appendFn_mem_FP (field_mem_FP hW hL) (field_mem_FP hW hR))
  have hArgs := mem_FP_pair hW.mem_FP hFields
  exact mem_FP_of_eq (mem_FP_comp (mem_FP_pair hGraph hArgs) mkIf_mem_FP)
    (fun z => by simp [scalarConditional, UniformNatTable.encode])

theorem selectCall_mem_FP (backend : WordBackend) (s : «Sort»)
    {context condition left right : Word → Word}
    (hContext : context ∈ FP) (hc : condition ∈ FP) (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun z => selectCall backend s (context z) (condition z) (left z) (right z)) ∈ FP := by
  cases s
  · exact scalarConditional_mem_FP hc hl hr
  · have hArgs := wordArgumentsFn_mem_FP hContext hl hr (resultWire_unary.comp hc)
    have hRequest : (fun z => wordArguments (context z) (left z) (right z)
        (resultWire (condition z))) ∈ FP :=
      mem_FP_of_eq hArgs (wordArgumentsFn_eq context left right (fun z => resultWire (condition z)))
    exact mem_FP_comp hRequest backend.select_efficient

/-- Arbitrary template parameters have their actual certified source functions
bundled into Number, so this theorem introduces no evaluator premise. -/
theorem Template.compile_mem_FP (backend : WordBackend) {s : «Sort»} (e : Template s) :
    e.compile backend ∈ FP := by
  induction e with
  | bitAtom a =>
      exact bitResult_mem_FP (slot_computed_unary Cobham.sndBlock_mem_FP
        (a.efficient.comp Cobham.sndBlock_mem_FP))
  | wordAtom a => exact atomWord_mem_FP a
  | literalBit b => exact bitResult_mem_FP (UnaryFn.const b.toNat)
  | literalWord n => exact literalWord_mem_FP n
  | not e ih => exact mem_FP_comp ih complementedResult_mem_FP
  | binary op a b iha ihb =>
      have hContext := continueWith_mem_FP iha id_mem_FP
      have hRight := mem_FP_comp hContext ihb
      exact binaryCall_mem_FP backend op id_mem_FP iha hRight
  | ite c a b ihc iha ihb =>
      have hLeft := mem_FP_comp (continueWith_mem_FP ihc id_mem_FP) iha
      have hRight := mem_FP_comp (continueWith_mem_FP hLeft id_mem_FP) ihb
      exact selectCall_mem_FP backend _ id_mem_FP ihc hLeft hRight

end FairDivision.Optimization.UniformCompilerTemplate
