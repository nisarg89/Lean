import FairDivision.Computation.Optimization.Convexity.BoundedCandidateSearchFP
import ArithmeticPrograms.Rational.RationalWordOrderFP

/-! An index attaining either extremum of a nonempty, variable-length sequence of rational words. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordExtremumFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
abbrev W := List Bool
private def idx (z : W) := (pairSnd z).length
private noncomputable def compare (largest : Bool) (entry : W → W) (z : W) :=
  let left:=entry (pairFst z)
  let right:=entry (child (pairFst (pairFst z)) (idx z))
  if largest then RationalWordOrderFP.le right left else RationalWordOrderFP.le left right
private noncomputable def best (largest : Bool) (k : W → ℕ) (entry : W → W) (z : W) :=
  ∀ j < k (pairFst z), compare largest entry (child z j)
noncomputable def index (largest : Bool) (k : W → ℕ) (entry : W → W) := by
  classical
  exact BoundedCandidateSearchFP.index k (best largest k entry)
noncomputable def extreme (largest : Bool) (k : W → ℕ) (entry : W → W) (z : W) :=
  entry (child z (index largest k entry z))
theorem index_unary (largest : Bool) {k : W→ℕ} {entry : W→W} (hk : UnaryFn k) (he : entry∈FP) :
    UnaryFn (index largest k entry) := by
  classical
  have f:=Cobham.fstBlock_mem_FP
  have l:=mem_FP_comp f he
  have rr:=mem_FP_comp (mem_FP_pair (mem_FP_comp f f) UnaryFn.index.mem_FP) he
  have cmp : FPPred (compare largest entry) := by
    cases largest
    · exact RationalWordOrderFP.le_pred l rr
    · exact RationalWordOrderFP.le_pred rr l
  exact hk.find (FPPred.forall_lt (hk.comp f) cmp)
theorem extreme_fp (largest : Bool) {k : W→ℕ} {entry : W→W} (hk : UnaryFn k) (he : entry∈FP) :
    extreme largest k entry∈FP := by
  exact mem_FP_comp (mem_FP_pair id_mem_FP (index_unary largest hk he).mem_FP) he
theorem correct_first (largest : Bool) {k : W→ℕ} {entry : W→W} (z : W) {d : ℕ} (hd : k z=d) (hne : 0<d) (a : Fin d→ℚ)
    (h : ∀ i : Fin d, entry (child z i.val)=rat (a i)) :
    ∃ i : Fin d, index largest k entry z=i.val ∧ extreme largest k entry z=rat (a i) ∧
      (∀ j, if largest then a j≤a i else a i≤a j) ∧
      (∀ j, (if largest then a i≤a j else a j≤a i) → i.val ≤ j.val) := by
  classical
  let test (i : ℕ) := decide (best largest k entry (child z i))
  have best_iff (i : Fin d) : best largest k entry (child z i.val) ↔
      ∀ j, if largest then a j≤a i else a i≤a j := by
    change (∀ j < k (pairFst (child z i.val)), compare largest entry (child (child z i.val) j)) ↔ _
    rw [show pairFst (child z i.val)=z from pairFst_pair ..,hd]
    have decide_row (j : Fin d) : compare largest entry (child (child z i.val) j.val) ↔
        (if largest then a j≤a i else a i≤a j) := by
      have e : pairFst (child z i.val)=z := pairFst_pair ..
      simp only [compare,idx,child,pairFst_pair,pairSnd_pair,List.length_replicate] at *
      cases largest <;> simp only [Bool.false_eq_true,ite_false,ite_true,h,RationalWordOrderFP.le_exact]
    exact ⟨fun t j => (decide_row j).mp (t j j.isLt), fun t j hj => (decide_row ⟨j,hj⟩).mpr (t ⟨j,hj⟩)⟩
  have nonempty : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hne⟩,Finset.mem_univ _⟩
  have ex : ∃ i : Fin d, best largest k entry (child z i.val) := by
    cases largest
    · obtain ⟨i,_,hh⟩:=Finset.exists_min_image Finset.univ a nonempty
      exact ⟨i,(best_iff i).mpr (fun j => hh j (Finset.mem_univ j))⟩
    · obtain ⟨i,_,hh⟩:=Finset.exists_max_image Finset.univ a nonempty
      exact ⟨i,(best_iff i).mpr (fun j => hh j (Finset.mem_univ j))⟩
  obtain ⟨c,hc⟩:=ex
  have yes : ∃ i∈List.range d,test i=true := ⟨c,List.mem_range.mpr c.isLt, by simpa [test] using hc⟩
  have bound := List.findIdx_lt_length_of_exists yes
  let i : Fin d := ⟨(List.range d).findIdx test,by simpa using bound⟩
  have result : index largest k entry z=i.val := by simp only [index,BoundedCandidateSearchFP.index,hd,i,test]
  have atI := List.findIdx_getElem (w:=bound)
  have hi : best largest k entry (child z i.val) := by simpa [test,i] using atI
  have optimum := (best_iff i).mp hi
  refine ⟨i,result,by simpa only [extreme,result] using h i,optimum,?_⟩
  intro j same
  by_contra hlt
  have earlier : j.val < (List.range d).findIdx test := by
    rw [← show i.val = (List.range d).findIdx test from rfl]
    omega
  have falseTest : test j.val = false := by
    simpa only [List.getElem_range] using
      (List.not_of_lt_findIdx (p := test) (xs := List.range d) earlier)
  have good : best largest k entry (child z j.val) := (best_iff j).mpr (by
    intro t
    have ht := optimum t
    cases largest
    · exact same.trans ht
    · exact ht.trans same)
  simp [test, good] at falseTest

theorem correct (largest : Bool) {k : W→ℕ} {entry : W→W} (z : W) {d : ℕ} (hd : k z=d) (hne : 0<d) (a : Fin d→ℚ)
    (h : ∀ i : Fin d, entry (child z i.val)=rat (a i)) :
    ∃ i : Fin d, index largest k entry z=i.val ∧ extreme largest k entry z=rat (a i) ∧
      ∀ j, if largest then a j≤a i else a i≤a j := by
  obtain ⟨i, hi, eq, opt, _⟩ := correct_first largest z hd hne a h
  exact ⟨i, hi, eq, opt⟩
end FairDivision.Optimization.RationalWordExtremumFP
