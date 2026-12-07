import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellFieldReadRAM
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordList
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnNestedWordCanonical
/-! The literal padded field layout, independent of the validator's execution. -/
set_option autoImplicit false
namespace FairDivision.FE.SpernerKuhnNestedCellPayloadRAM
/-- The lower cell payload occupies the beginning of the common payload. -/
def paddingLength (n q d : ℕ) : ℕ :=
  ((n + 1) * q.size + n * n.size) - kuhnCellWordBits d q

end FairDivision.FE.SpernerKuhnNestedCellPayloadRAM
namespace FairDivision.FE.SpernerKuhnNestedWordListLayout
open FairDivision.FE CRNT.Analysis.SpernerN SpernerKuhnFixedWidthBitsRAM
open SpernerKuhnNestedCellPayloadRAM
/-- Exact zero padding of any fixed word, including the empty word. -/
theorem pad_toList {a b : ℕ} (h : a ≤ b) (w : EOLWord a) :
    eolWordToList (eolWordPad h w) =
      eolWordToList w ++ List.replicate (b - a) false := by
  apply List.ext_getElem
  · simp [eolWordToList]; omega
  · intro i hi hj
    by_cases hia : i < a
    · simp [eolWordToList,eolWordPad,List.getElem_append,hia]
    · simp [eolWordToList,eolWordPad,List.getElem_append,hia]

/-- Actual padded little-endian bits of the existing binary face tag. -/
theorem dimension_toList {n : ℕ} (j : Fin n) :
    eolWordToList (kuhnNestedDimensionBits j) = bits j.val n.size := by
  rw [bits_eq_bitVec]
  apply congrArg List.ofFn
  funext i
  simp [kuhnNestedDimensionBits,eolWordToList,BitVec.getLsb,BitVec.getLsbD]

theorem cell_toList {n q : ℕ} (j : Fin n) (c : Cell (j.val + 1) q) :
    kuhnRecursiveStateToList (some ⟨j,c⟩) =
      false :: (bits j.val n.size ++
        eolWordToList (kuhnCellFieldsWord (kuhnCellFields c)) ++
        List.replicate (paddingLength n q (j.val + 1)) false) := by
  change eolWordToList (kuhnNestedCellWord j c)=_
  change @eolWordToList (1+n.size+((n+1)*q.size+n*n.size)) (Fin.append (Fin.append (fun _ : Fin 1=>false) (kuhnNestedDimensionBits j)) (kuhnNestedCellPayload j c)) = _
  rw [show eolWordToList
      (Fin.append (Fin.append (fun _ : Fin 1 => false) (kuhnNestedDimensionBits j))
        (kuhnNestedCellPayload j c)) =
      [false] ++ eolWordToList (kuhnNestedDimensionBits j) ++
        eolWordToList (kuhnNestedCellPayload j c) by
          simp [eolWordToList,List.ofFn_fin_append]]
  rw [dimension_toList]
  unfold kuhnNestedCellPayload
  rw [pad_toList]
  simp [paddingLength,List.append_assoc]

theorem source_toList (n q : ℕ) :
    kuhnRecursiveStateToList (none : KuhnRecursiveState n q) =
      true :: List.replicate (kuhnNestedWordBits n q - 1) false := by
  simp [kuhnRecursiveStateToList,kuhnRecursiveStateWord,kuhnNestedSourceWord,
    eolWordToList,List.ofFn_fin_append,kuhnNestedWordBits,
    ← List.replicate_add,List.append_assoc] <;> omega

end FairDivision.FE.SpernerKuhnNestedWordListLayout
