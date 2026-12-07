import Algorithms.Complexity.Kuhn.Combinatorics.KuhnCellLabels
import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnInversionCounter
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnSignedComparisonDecision

/-! Bounded door coverage and inversion parity compute the signed local incidence. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnFacetOrientation
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime UniformLaxProgramFP
open CRNT.Analysis.SpernerN SpernerND KuhnCellLabels

abbrev W := List Bool

def count (z : W) := dimension (pairFst z)

def retainedIndex (u : W) := if (pairSnd u).length < (pairSnd (pairFst u)).length then
  (pairSnd u).length else (pairSnd u).length + 1

noncomputable def retainedColour (label : W → W) (u : W) :=
  colour label (child (pairFst (pairFst u)) (retainedIndex u))

noncomputable def door (label : W → W) (z : W) : Prop :=
  ∀ i < count z, ∃ k < count z, retainedColour label (child z k) = i

noncomputable def exponent (label : W → W) (z : W) :=
  KuhnInversionCounter.count dimension root (pairFst z) + (pairSnd z).length +
    KuhnInversionCounter.count count (retainedColour label) z

noncomputable def negative (label : W → W) (z : W) := door label z ∧ exponent label z % 2 = 1
noncomputable def positive (label : W → W) (z : W) := door label z ∧ exponent label z % 2 = 0

theorem physical {label : W → W} (hf : label ∈ FP) :
    FPPred (negative label) ∧ FPPred (positive label) := by
  have first := Cobham.fstBlock_mem_FP
  have index : UnaryFn (fun w : W => (pairSnd w).length) := UnaryFn.index
  have skip : UnaryFn retainedIndex := UnaryFn.ite (FPPred.lt index (index.comp first))
    index (index.add (UnaryFn.const 1))
  have read : UnaryFn (retainedColour label) := (colour_unary hf).comp
    (mem_FP_pair (mem_FP_comp first first) skip.mem_FP)
  have width : UnaryFn count := dimension_unary.comp first
  have splice : (fun u : W => pair (pairFst (pairFst u)) (pairSnd u)) ∈ FP :=
    mem_FP_pair (mem_FP_comp first first) Cobham.sndBlock_mem_FP
  have hasColour := FPPred.eq (read.comp splice) (index.comp first)
  have covers : FPPred (door label) :=
    (FPPred.forall_lt width (FPPred.exists_lt (width.comp first) hasColour)).of_iff (by
      intro z
      simp [door, child])
  have roots := (KuhnInversionCounter.count_unary dimension_unary root_unary).comp first
  have colours := KuhnInversionCounter.count_unary width read
  have parity : UnaryFn (fun z => exponent label z % 2) := ((roots.add index).add colours).mod (UnaryFn.const 2)
  exact ⟨covers.and (FPPred.eq parity (UnaryFn.const 1)),
    covers.and (FPPred.eq parity (UnaryFn.const 0))⟩

theorem exact_signs {d q : ℕ} (source : W) (top : SpernerColoring d q) (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (RationalWordOpsFP.block (List.ofFn p.1)))).length = (top.color p).val)
    (j : Fin d) (c : Cell (j.val + 1) q) (m : Fin (j.val + 2)) :
    let low := ((kuhnNestedColoringFromTop top).color j).color
    let z := child (cellWord source j c) m
    (negative label z ↔ kuhnSignedFacetComparison low c m < 0) ∧
      (positive label z ↔ 0 < kuhnSignedFacetComparison low c m) := by
  let low := ((kuhnNestedColoringFromTop top).color j).color
  let word := cellWord source j c
  let z := child word m
  change (negative label z ↔ kuhnSignedFacetComparison low c m < 0) ∧
    (positive label z ↔ 0 < kuhnSignedFacetComparison low c m)
  have hdim : dimension word = j.val + 1 := dimension_exact source j c
  have parent : pairFst z = word := by simp [z, child]
  have omitted : (pairSnd z).length = m.val := by simp [z, child]
  have hcount : count z = j.val + 1 := by rw [count, parent, hdim]
  have spell (k : Fin (j.val + 1)) :
      retainedColour label (child z k) = (low (c.vertex (m.succAbove k))).val := by
    have index : retainedIndex (child z k) = (m.succAbove k).val := by
      simp only [retainedIndex, child, pairFst_pair, pairSnd_pair, List.length_replicate, omitted]
      by_cases below : k.val < m.val
      · rw [if_pos below, Fin.succAbove_of_castSucc_lt _ _ below]
        rfl
      · have after : m ≤ k.castSucc := Nat.le_of_not_gt below
        rw [if_neg below, Fin.succAbove_of_le_castSucc _ _ after]
        rfl
    simp only [retainedColour, child, pairFst_pair, parent] at index ⊢
    rw [index]
    exact colour_exact source top label reads j c (m.succAbove k)
  have door_iff : door label z ↔ isDoor low (facetVerts c m) := by
    classical
    have cards : ((facetVerts c m).image low).card ≤ (Finset.univ.erase (Fin.last (j.val + 1))).card := by
      exact Finset.card_image_le.trans (by simp [facetVerts_card])
    constructor
    · intro reaches
      have subset : Finset.univ.erase (Fin.last (j.val + 1)) ⊆ (facetVerts c m).image low := by
        intro i hi
        have notLast := (Finset.mem_erase.mp hi).1
        have lower : i.val < count z := by
          rw [hcount]
          have bound := i.isLt
          have ne : i.val ≠ j.val + 1 := fun eq => notLast (Fin.ext eq)
          omega
        obtain ⟨k, bound, hit⟩ := reaches i.val lower
        let idx : Fin (j.val + 1) := ⟨k, by simpa only [hcount] using bound⟩
        refine Finset.mem_image.mpr ⟨c.vertex (m.succAbove idx), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨m.succAbove idx,
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩, rfl⟩
        · exact Fin.ext ((spell idx).symm.trans hit)
      exact ⟨facetVerts_card c m, (Finset.eq_of_subset_of_card_le subset cards).symm⟩
    · rintro ⟨_, covers⟩ i hi
      let colourIndex : Fin (j.val + 2) := ⟨i, by rw [hcount] at hi; omega⟩
      have present : colourIndex ∈ (facetVerts c m).image low := by
        rw [covers]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro equal
        have vals := congrArg Fin.val equal
        rw [hcount] at hi
        simp only [colourIndex, Fin.val_last] at vals
        omega
      obtain ⟨p, hp, hc⟩ := Finset.mem_image.mp present
      obtain ⟨index, kept, rfl⟩ := Finset.mem_image.mp
        (show p ∈ (Finset.univ.erase m).image c.vertex from hp)
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp kept).1
      exact ⟨k, by rw [hcount]; exact k.isLt, (spell k).trans (congrArg Fin.val hc)⟩
  have roots : (-1 : ℤ) ^ KuhnInversionCounter.count dimension root word = kuhnCellSignComparison c :=
    KuhnInversionCounter.sign word (fun i => (c.perm i).val) hdim (root_exact source j c)
  have colours : (-1 : ℤ) ^ KuhnInversionCounter.count count (retainedColour label) z =
      kuhnDoorColorComparisonSign low c m :=
    KuhnInversionCounter.sign z (fun k => (low (c.vertex (m.succAbove k))).val) hcount spell
  have parity : (-1 : ℤ) ^ exponent label z = kuhnSignedFacetColorComparison low c m := by
    simp only [exponent, parent, omitted, pow_add, roots, colours, kuhnSignedFacetColorComparison]
  by_cases covers : door label z
  · rw [kuhnSignedFacetComparison, if_pos (door_iff.mp covers), ←parity, neg_one_pow_eq_pow_mod_two]
    have two : exponent label z % 2 = 0 ∨ exponent label z % 2 = 1 := by omega
    rcases two with zero | one
    · norm_num [negative, positive, covers, zero]
    · norm_num [negative, positive, covers, one]
  · simp [negative, positive, covers, kuhnSignedFacetComparison, not_congr door_iff |>.mp covers]

end FairDivision.FE.MixedManna.KuhnFacetOrientation
