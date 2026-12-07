import Mathlib.Data.List.GetD
import ArithmeticPrograms.WordPrograms.UniformVectorTable
import ArithmeticPrograms.WordPrograms.UniformNatTableProduction

/-! Literal finite vector replacement, used by actual address-ordered loops. -/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformVectorTable

open Complexity Complexity.Tactic.PolyTime UniformNatTable

/-- `(oldVector,(unaryIndex,unaryValue))`. -/
def update (z : Word) : Word :=
  produce (fun z => UniformNatTable.width (pairFst z)) (fun z => length (pairFst z))
    (fun u => let z := pairFst u; let i := (pairSnd u).length
      if i = (pairFst (pairSnd z)).length then (pairSnd (pairSnd z)).length
      else get (pairFst z) i) z

@[polytime] theorem update_mem_FP : update ∈ FP := by
  unfold update
  apply UniformVectorTable.produce_mem_FP
  · exact width_unary.comp Cobham.fstBlock_mem_FP
  · exact length_unary.comp Cobham.fstBlock_mem_FP
  · have gi : (fun u : Word => pairFst (pairFst u)) ∈ FP :=
      mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
    have req : (fun u : Word => pairSnd (pairFst u)) ∈ FP :=
      mem_FP_comp Cobham.fstBlock_mem_FP Cobham.sndBlock_mem_FP
    have index : UnaryFn (fun u : Word => (pairFst (pairSnd (pairFst u))).length) :=
      UnaryFn.length (mem_FP_comp req Cobham.fstBlock_mem_FP)
    have newValue : UnaryFn (fun u : Word => (pairSnd (pairSnd (pairFst u))).length) :=
      UnaryFn.length (mem_FP_comp req Cobham.sndBlock_mem_FP)
    exact UnaryFn.ite (FPPred.eq UnaryFn.index index) newValue
      (slot_computed_unary gi ((UnaryFn.const 1).add UnaryFn.index))

theorem update_encode (W : ℕ) (xs : List ℕ) (i value : ℕ)
    (hn : xs.length ≤ W) (hFit : ∀ v ∈ xs, v ≤ W) :
    update (pair (encode W xs) (pair (List.replicate i true) (List.replicate value true))) =
      encode W (xs.set i value) := by
  unfold update
  rw [produce_eq]
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, encode, width_encode]
  have hLength : length (UniformNatTable.encode W (xs.length :: xs)) = xs.length := by
    simp [length, slot_encode, min_eq_left hn]
  rw [hLength]
  apply congrArg (UniformNatTable.encode W)
  have same : ((List.range xs.length).map (fun j => if j=i then value else
      get (UniformNatTable.encode W (xs.length::xs)) j)) = xs.set i value := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      have hj' : j < xs.length := by simpa using hj
      have hj1 : 1+j < (xs.length::xs).length := by simp; omega
      have hRead : get (UniformNatTable.encode W (xs.length :: xs)) j = xs[j] := by
        rw [get, slot_encode W _ (1+j) hj1, Nat.add_comm 1 j,List.getD_cons_succ,
          List.getD_eq_getElem _ _ hj',min_eq_left (hFit _ (List.getElem_mem hj'))]
      simp only [List.getElem_map,List.getElem_range,List.getElem_set]
      by_cases eq : j=i <;> simp [eq,Ne.symm,hRead]
  rw [same]

end FairDivision.Optimization.UniformVectorTable
