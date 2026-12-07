import Algorithms.Complexity.Kuhn.OrientedPaths.KuhnFacetOrientation

/-! Test the source rainbow and the two orientations of its actual facets. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnCellOrientation
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerND KuhnCellLabels

abbrev W := List Bool

def count (z : W) := dimension z + 1

noncomputable def rainbow (label : W → W) (z : W) : Prop :=
  ∀ i < count z, ∃ k < count z, colour label (child z k) = i

noncomputable def hasPositive (label : W → W) (z : W) : Prop :=
  ∃ k < count z, KuhnFacetOrientation.positive label (child z k)

noncomputable def hasNegative (label : W → W) (z : W) : Prop :=
  ∃ k < count z, KuhnFacetOrientation.negative label (child z k)

theorem physical {label : W → W} (hf : label ∈ FP) :
    FPPred (rainbow label) ∧ FPPred (hasPositive label) ∧ FPPred (hasNegative label) := by
  have first := Cobham.fstBlock_mem_FP
  have index : UnaryFn (fun w : W => (pairSnd w).length) := UnaryFn.index
  have width : UnaryFn count := dimension_unary.add (UnaryFn.const 1)
  have splice : (fun w : W => pair (pairFst (pairFst w)) (pairSnd w)) ∈ FP :=
    mem_FP_pair (mem_FP_comp first first) Cobham.sndBlock_mem_FP
  have hits := FPPred.eq ((colour_unary hf).comp splice) (index.comp first)
  have full : FPPred (rainbow label) :=
    (FPPred.forall_lt width (FPPred.exists_lt (width.comp first) hits)).of_iff (by
      intro z
      simp [rainbow, child])
  obtain ⟨neg, pos⟩ := KuhnFacetOrientation.physical hf
  exact ⟨full, FPPred.exists_lt width pos, FPPred.exists_lt width neg⟩

theorem exact_queries {d q : ℕ} (source : W) (top : SpernerColoring d q) (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (j : Fin d) (c : Cell (j.val + 1) q) :
    let low := ((kuhnNestedColoringFromTop top).color j).color
    let z := cellWord source j c
    (rainbow label z ↔ isPanchromatic low c.simplexVerts) ∧
      (hasPositive label z ↔ (kuhnPositiveDoorComparison? low c).isSome) ∧
      (hasNegative label z ↔ (kuhnNegativeDoorComparison? low c).isSome) := by
  classical
  let z := cellWord source j c
  let low := ((kuhnNestedColoringFromTop top).color j).color
  change (rainbow label z ↔ isPanchromatic low c.simplexVerts) ∧
    (hasPositive label z ↔ (kuhnPositiveDoorComparison? low c).isSome) ∧
      (hasNegative label z ↔ (kuhnNegativeDoorComparison? low c).isSome)
  have size : count z = j.val + 2 := by simp [count, z, dimension_exact]
  have spell (k : Fin (j.val + 2)) : colour label (child z k) = (low (c.vertex k)).val :=
    colour_exact source top label reads j c k
  have scan (test : W → Prop) (semantic : Fin (j.val + 2) → Prop)
      (agrees : ∀ k : Fin (j.val + 2), test (child z k) ↔ semantic k) :
      (∃ k < count z, test (child z k)) ↔ ∃ k, semantic k := by
    constructor
    · rintro ⟨k, hk, yes⟩
      let i : Fin (j.val + 2) := ⟨k, by simpa only [size] using hk⟩
      exact ⟨i, (agrees i).mp yes⟩
    · rintro ⟨i, yes⟩
      exact ⟨i, by rw [size]; exact i.isLt, (agrees i).mpr yes⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [isPanchromatic, c.simplexVerts_card, eq_self_iff_true, true_and]
    constructor
    · intro full
      apply Finset.eq_univ_of_forall
      intro i
      have yes := full i.val (by rw [size]; exact i.isLt)
      obtain ⟨k, correct⟩ := (scan (fun t => colour label t = i.val) (fun k => low (c.vertex k) = i)
        (fun k => by rw [spell k]; exact Fin.ext_iff.symm)).mp yes
      exact Finset.mem_image.mpr ⟨c.vertex k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, correct⟩
    · intro all i hi
      let labelIndex : Fin (j.val + 2) := ⟨i, by simpa only [size] using hi⟩
      have appears : labelIndex ∈ c.simplexVerts.image low := by rw [all]; exact Finset.mem_univ _
      obtain ⟨p, known, correct⟩ := Finset.mem_image.mp appears
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
        (show p ∈ Finset.univ.image c.vertex from known)
      exact ⟨k, by rw [size]; exact k.isLt, (spell k).trans (congrArg Fin.val correct)⟩
  · rw [kuhnPositiveDoorComparison?, List.find?_isSome]
    simp only [List.mem_finRange, true_and, decide_eq_true_eq]
    exact scan _ _ (fun k => (KuhnFacetOrientation.exact_signs source top label reads j c k).2)
  · rw [kuhnNegativeDoorComparison?, List.find?_isSome]
    simp only [List.mem_finRange, true_and, decide_eq_true_eq]
    exact scan _ _ (fun k => (KuhnFacetOrientation.exact_signs source top label reads j c k).1)

end FairDivision.FE.MixedManna.KuhnCellOrientation
