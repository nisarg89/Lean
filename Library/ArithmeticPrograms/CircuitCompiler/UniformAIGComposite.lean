import ArithmeticPrograms.CircuitCompiler.UniformAIGBounds

/-! Literal finite-word compositions for the remaining Std scalar gates.
Their order of cache updates and saved raw fanins matches upstream exactly. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformAIG

open Complexity Complexity.Tactic.PolyTime UniformNatTable

def resultWire (z : List Bool) : ℕ := (pairFst z).length
def resultGraph (z : List Bool) : List Bool := pairSnd z

def binaryArguments (g : List Bool) (a b : ℕ) : List Bool :=
  pair g (UniformNatTable.encode (width g) [a, b])

def callAnd (g : List Bool) (a b : ℕ) : List Bool := mkAnd (binaryArguments g a b)

def complementedResult (z : List Bool) : List Bool :=
  pair (List.replicate (flip (resultWire z)) true) (resultGraph z)

def mkOr (z : List Bool) : List Bool :=
  complementedResult (callAnd (graph z) (flip (left z)) (flip (right z)))

def mkXor (z : List Bool) : List Bool :=
  let a := callAnd (graph z) (left z) (right z)
  let b := callAnd (resultGraph a) (flip (left z)) (flip (right z))
  callAnd (resultGraph b) (flip (resultWire a)) (flip (resultWire b))

def mkBEq (z : List Bool) : List Bool :=
  let a := callAnd (graph z) (left z) (flip (right z))
  let b := callAnd (resultGraph a) (flip (left z)) (right z)
  callAnd (resultGraph b) (flip (resultWire a)) (flip (resultWire b))

def callOr (g : List Bool) (a b : ℕ) : List Bool := mkOr (binaryArguments g a b)

def third (z : List Bool) : ℕ := loaded z (slot (args z) 2)

def mkIf (z : List Bool) : List Bool :=
  let a := callAnd (graph z) (left z) (right z)
  let b := callAnd (resultGraph a) (flip (left z)) (third z)
  callOr (resultGraph b) (resultWire a) (resultWire b)

@[polytime] theorem resultWire_unary : UnaryFn resultWire :=
  UnaryFn.length Cobham.fstBlock_mem_FP
@[polytime] theorem resultGraph_mem_FP : resultGraph ∈ FP := Cobham.sndBlock_mem_FP

@[polytime] theorem binaryArguments_mem_FP {g : List Bool → List Bool} {a b : List Bool → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => binaryArguments (g z) (a z) (b z)) ∈ FP := by
  have hW := width_unary.comp hg
  have ha' := field_mem_FP hW ha
  have hb' := field_mem_FP hW hb
  have hArgs := mem_FP_pair hW.mem_FP (Cobham.appendFn_mem_FP ha' hb')
  simpa [binaryArguments, UniformNatTable.encode] using mem_FP_pair hg hArgs

@[polytime] theorem callAnd_mem_FP {g : List Bool → List Bool} {a b : List Bool → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => callAnd (g z) (a z) (b z)) ∈ FP :=
  mem_FP_comp (binaryArguments_mem_FP hg ha hb) mkAnd_mem_FP

@[polytime] theorem complementedResult_mem_FP : complementedResult ∈ FP :=
  mem_FP_pair (flip_unary resultWire_unary).mem_FP resultGraph_mem_FP

@[polytime] theorem mkOr_mem_FP : mkOr ∈ FP := by polytime [mkOr]

@[polytime] theorem mkXor_mem_FP : mkXor ∈ FP := by
  have hA : (fun z => callAnd (graph z) (left z) (right z)) ∈ FP :=
    callAnd_mem_FP graph_mem_FP left_unary right_unary
  have hB : (fun z => callAnd (resultGraph (callAnd (graph z) (left z) (right z)))
      (flip (left z)) (flip (right z))) ∈ FP :=
    callAnd_mem_FP (mem_FP_comp hA resultGraph_mem_FP) (flip_unary left_unary) (flip_unary right_unary)
  unfold mkXor
  exact callAnd_mem_FP (mem_FP_comp hB resultGraph_mem_FP)
    (flip_unary (resultWire_unary.comp hA)) (flip_unary (resultWire_unary.comp hB))

@[polytime] theorem mkBEq_mem_FP : mkBEq ∈ FP := by
  have hA : (fun z => callAnd (graph z) (left z) (flip (right z))) ∈ FP :=
    callAnd_mem_FP graph_mem_FP left_unary (flip_unary right_unary)
  have hB : (fun z => callAnd (resultGraph (callAnd (graph z) (left z) (flip (right z))))
      (flip (left z)) (right z)) ∈ FP :=
    callAnd_mem_FP (mem_FP_comp hA resultGraph_mem_FP) (flip_unary left_unary) right_unary
  unfold mkBEq
  exact callAnd_mem_FP (mem_FP_comp hB resultGraph_mem_FP)
    (flip_unary (resultWire_unary.comp hA)) (flip_unary (resultWire_unary.comp hB))

@[polytime] theorem callOr_mem_FP {g : List Bool → List Bool} {a b : List Bool → ℕ}
    (hg : g ∈ FP) (ha : UnaryFn a) (hb : UnaryFn b) :
    (fun z => callOr (g z) (a z) (b z)) ∈ FP :=
  mem_FP_comp (binaryArguments_mem_FP hg ha hb) mkOr_mem_FP

@[polytime] theorem third_unary : UnaryFn third :=
  loaded_unary ((slot_unary (UnaryFn.const 2)).comp args_mem_FP)

@[polytime] theorem mkIf_mem_FP : mkIf ∈ FP := by
  have hA : (fun z => callAnd (graph z) (left z) (right z)) ∈ FP :=
    callAnd_mem_FP graph_mem_FP left_unary right_unary
  have hB : (fun z => callAnd (resultGraph (callAnd (graph z) (left z) (right z)))
      (flip (left z)) (third z)) ∈ FP :=
    callAnd_mem_FP (mem_FP_comp hA resultGraph_mem_FP) (flip_unary left_unary) third_unary
  unfold mkIf
  exact callOr_mem_FP (mem_FP_comp hB resultGraph_mem_FP)
    (resultWire_unary.comp hA) (resultWire_unary.comp hB)

end FairDivision.Optimization.UniformAIG
