import Complexitylib.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-! Exact finite-word equality and bounded conjunction using the upstream
machine-based polynomial predicate rules. No machine simulation is repeated. -/

set_option autoImplicit false

namespace FairDivision.Optimization.FPWordPredicates

open Complexity Complexity.Tactic.PolyTime

abbrev Word := List Bool

theorem allRange {n : Word → ℕ} {p : Word → Prop} [DecidablePred p]
    (hn : UnaryFn n) (hp : FPPred p) :
    FPPred (fun z => ∀ i < n z, p (pair z (List.replicate i true))) :=
  FPPred.forall_lt hn hp

/-- Equality compares the exact finite strings, including their lengths. -/
theorem wordEq {f g : Word → Word} (hf : f ∈ FP) (hg : g ∈ FP) :
    FPPred (fun z => f z = g z) := by
  have hfBit := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hf) UnaryFn.index
  have hgBit := FPPred.getBit (mem_FP_comp Cobham.fstBlock_mem_FP hg) UnaryFn.index
  have hBit := (hfBit.and hgBit).or (hfBit.not.and hgBit.not)
  have hAll := allRange (UnaryFn.length hf) hBit
  apply ((FPPred.eq (UnaryFn.length hf) (UnaryFn.length hg)).and hAll).of_iff
  intro z
  constructor
  · rintro ⟨hLength, h⟩
    apply List.ext_getElem hLength
    intro i hi hj
    have hBit := h i hi
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate] at hBit
    have hEqual : (f z).getD i false=(g z).getD i false := by
      change ((f z).getD i false=true ∧ (g z).getD i false=true) ∨
        (¬(f z).getD i false=true ∧ ¬(g z).getD i false=true) at hBit
      rcases hBit with ⟨hfTrue,hgTrue⟩ | ⟨hfNotTrue,hgNotTrue⟩
      · exact hfTrue.trans hgTrue.symm
      · have hfFalse : (f z).getD i false=false:=Bool.eq_false_iff.mpr hfNotTrue
        have hgFalse : (g z).getD i false=false:=Bool.eq_false_iff.mpr hgNotTrue
        exact hfFalse.trans hgFalse.symm
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using hEqual
  · intro h
    refine ⟨congrArg List.length h, ?_⟩
    intro i hi
    simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
    rw [h]
    by_cases hTrue : (g z)[i]?.getD false=true
    · exact Or.inl ⟨hTrue,hTrue⟩
    · exact Or.inr ⟨hTrue,hTrue⟩

end FairDivision.Optimization.FPWordPredicates
