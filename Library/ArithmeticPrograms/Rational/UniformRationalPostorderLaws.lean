import ArithmeticPrograms.Rational.UniformRationalExpressionBuilders
import ArithmeticPrograms.WordPrograms.UniformNatTableProduction

/-!
# Literal field equations for the uniform postorder algorithms

These equations identify the actual copied and relocated fields on every
word. The interval selector is justified by the imported exact first-index
law and additive prefix sums; it is not supplied as a search oracle.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.UniformRationalPostorder

open Complexity
open UniformRationalProgramTable
open scoped BigOperators

@[simp] theorem prefixCells_zero (f : Word → Word) (z : Word) : prefixCells f z 0 = 0 := by
  simp [prefixCells, rangeSum]

@[simp] theorem prefixCells_succ (f : Word → Word) (z : Word) (k : ℕ) :
    prefixCells f z (k + 1) = prefixCells f z k + cells (child f z k) := by
  simp [prefixCells, rangeSum, child, Finset.sum_range_succ]

theorem prefixCells_mono (f : Word → Word) (z : Word) : Monotone (prefixCells f z) := by
  intro a b hab
  unfold prefixCells rangeSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by intros; omega)

theorem childWidth_le_prefixWidths (f : Word → Word) (z : Word) (k i : ℕ) (hi : i < k) :
    UniformNatTable.width (child f z i) ≤ prefixWidths f z k := by
  simpa only [prefixWidths, rangeSum, child] using
    (Finset.single_le_sum
      (f := fun j => UniformNatTable.width (child f z j))
      (by intro j hj; exact Nat.zero_le _) (Finset.mem_range.mpr hi))

private theorem findIdx_range_exact (p : ℕ → Bool) (n j : ℕ) (hj : j < n)
    (hHere : p j = true) (hBefore : ∀ i < j, p i = false) : (List.range n).findIdx p = j := by
  apply (List.findIdx_eq (by simpa only [List.length_range] using hj)).mpr
  constructor
  · simpa only [List.getElem_range] using hHere
  · intro i hi
    simpa only [List.getElem_range] using hBefore i hi

theorem childAt_eq (f : Word → Word) (z : Word) (k row j : ℕ) (hj : j < k)
    (hLower : prefixCells f z j ≤ row) (hUpper : row < prefixCells f z (j + 1)) :
    childAt f k z row = j := by
  apply findIdx_range_exact _ _ _ hj (by simpa using hUpper)
  intro i hi
  have hPrefix := prefixCells_mono f z (show i + 1 ≤ j by omega)
  simp only [decide_eq_false_iff_not]
  omega

theorem exists_child_interval (f : Word → Word) (z : Word) (k row : ℕ)
    (hRow : row < prefixCells f z k) :
    ∃ j < k, prefixCells f z j ≤ row ∧ row < prefixCells f z (j + 1) := by
  induction k with
  | zero => simp at hRow
  | succ k ih =>
      by_cases hEarlier : row < prefixCells f z k
      · obtain ⟨j, hj, hLow, hHigh⟩ := ih hEarlier
        exact ⟨j, by omega, hLow, hHigh⟩
      · exact ⟨k, by omega, by omega, hRow⟩

theorem childAt_interval (f : Word → Word) (z : Word) (k row : ℕ)
    (hRow : row < prefixCells f z k) :
    childAt f k z row < k ∧ prefixCells f z (childAt f k z row) ≤ row ∧
      row < prefixCells f z (childAt f k z row + 1) := by
  obtain ⟨j, hj, hLow, hHigh⟩ := exists_child_interval f z k row hRow
  rw [childAt_eq f z k row j hj hLow hHigh]
  exact ⟨hj, hLow, hHigh⟩

theorem collectWidth_positive (f : Word → Word) (n A count : Word → ℕ) (z : Word) :
    0 < collectWidth f n A count z := by unfold collectWidth; omega

/-- No field is clipped by the actual all-word collection width ruler. -/
theorem collectValue_le_width (f : Word → Word) (n A count : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < collectCount f A count z) :
    collectValue f n A count (pair z (List.replicate i true)) ≤ collectWidth f n A count z := by
  simp only [collectValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  split_ifs with h0 h1 h2 h3 hOut
  · unfold collectWidth; omega
  · unfold collectWidth; omega
  · unfold collectWidth; omega
  · unfold collectWidth; omega
  · let j := i - 4
    have hj : j < count z := by dsimp [j]; omega
    have hRef := UniformNatTable.slot_le_width (child f z j) 4
    have hWidth := childWidth_le_prefixWidths f z (count z) j hj
    have hOffset := prefixCells_mono f z (Nat.le_of_lt hj)
    unfold outputRef collectWidth
    dsimp [j] at *
    omega
  · let r := (i - 4 - count z) / (11 + A z)
    let fld := (i - 4 - count z) % (11 + A z)
    have hr : r < prefixCells f z (count z) := by
      dsimp [r]
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 11 + A z)).mpr
      have hPayload : i - 4 - count z <
          (11 + A z) * prefixCells f z (count z) := by
        unfold collectCount at hi
        omega
      simpa only [Nat.mul_comm] using hPayload
    have hInterval := childAt_interval f z (count z) r hr
    have hWidth := childWidth_le_prefixWidths f z (count z) (childAt f (count z) z r) hInterval.1
    have hOffset := prefixCells_mono f z (Nat.le_of_lt hInterval.1)
    have hField := UniformNatTable.slot_le_width (child f z (childAt f (count z) z r))
      (4 + outputs (child f z (childAt f (count z) z r)) +
        rowWidth (child f z (childAt f (count z) z r)) * (r - prefixCells f z (childAt f (count z) z r)) + fld)
    unfold recordField relocateField collectWidth
    dsimp [r, fld] at *
    split <;> omega

private theorem collect_slot (f : Word → Word) (n A count : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < collectCount f A count z) :
    UniformNatTable.slot (collect f n A count z) i =
      collectValue f n A count (pair z (List.replicate i true)) := by
  exact UniformNatTable.produce_slot _ _ _ z i hi (collectValue_le_width f n A count z i hi)

@[simp] theorem collect_inputs (f : Word → Word) (n A count : Word → ℕ) (z : Word) :
    inputs (collect f n A count z) = n z := by
  simpa [inputs, collectValue] using collect_slot f n A count z 0 (by unfold collectCount; omega)

@[simp] theorem collect_maxArity (f : Word → Word) (n A count : Word → ℕ) (z : Word) :
    maxArity (collect f n A count z) = A z := by
  simpa [maxArity, collectValue] using collect_slot f n A count z 1 (by unfold collectCount; omega)

@[simp] theorem collect_cells (f : Word → Word) (n A count : Word → ℕ) (z : Word) :
    cells (collect f n A count z) = prefixCells f z (count z) := by
  simpa [cells, collectValue] using collect_slot f n A count z 2 (by unfold collectCount; omega)

@[simp] theorem collect_outputs (f : Word → Word) (n A count : Word → ℕ) (z : Word) :
    outputs (collect f n A count z) = count z := by
  simpa [outputs, collectValue] using collect_slot f n A count z 3 (by unfold collectCount; omega)

theorem collect_outputRef (f : Word → Word) (n A count : Word → ℕ) (z : Word) (j : ℕ) (hj : j < count z) :
    outputRef (collect f n A count z) j = outputRef (child f z j) 0 + prefixCells f z j := by
  have h := collect_slot f n A count z (4 + j) (by unfold collectCount; omega)
  simpa [outputRef, collectValue, show ¬ 4 + j = 0 by omega, show ¬ 4 + j = 1 by omega,
    show ¬ 4 + j = 2 by omega, show ¬ 4 + j = 3 by omega, show 4 + j < 4 + count z by omega] using h

theorem collect_recordField (f : Word → Word) (n A count : Word → ℕ) (z : Word) (row fld : ℕ)
    (hr : row < prefixCells f z (count z)) (hf : fld < 11 + A z) :
    recordField (collect f n A count z) row fld =
      let j := childAt f (count z) z row
      let offset := prefixCells f z j
      relocateField offset (recordField (child f z j) (row - offset) 0) fld
        (recordField (child f z j) (row - offset) fld) := by
  have h := collect_slot f n A count z (4 + count z + (11 + A z) * row + fld)
    (by unfold collectCount; nlinarith)
  have hDiv : ((11 + A z) * row + fld) / (11 + A z) = row := by
    rw [Nat.mul_add_div (by omega : 0 < 11 + A z), Nat.div_eq_of_lt hf, Nat.add_zero]
  have hMod : ((11 + A z) * row + fld) % (11 + A z) = fld := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  have hWidth : rowWidth (collect f n A count z) = 11 + A z := by
    simp only [rowWidth, collect_maxArity]
  change UniformNatTable.slot (collect f n A count z)
    (4 + outputs (collect f n A count z) + rowWidth (collect f n A count z) * row + fld) = _
  rw [collect_outputs, hWidth, h]
  simp only [collectValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have hSub : 4 + count z + (11 + A z) * row + fld - 4 - count z =
      (11 + A z) * row + fld := by omega
  simp only [hSub, hDiv, hMod]

/-- Appending also uses a closed width ruler on every input word. -/
theorem appendValue_le_width («prefix» : Word → Word) (record : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < appendCount «prefix» z) :
    appendValue «prefix» record (pair z (List.replicate i true)) ≤ appendWidth «prefix» record z := by
  simp only [appendValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  split_ifs with h0 h1 h2 h3 h4 hOld
  · unfold appendWidth; omega
  · unfold appendWidth; omega
  · unfold appendWidth; omega
  · unfold appendWidth; omega
  · unfold appendWidth; omega
  · have hField := UniformNatTable.slot_le_width («prefix» z)
      (4 + outputs («prefix» z) + rowWidth («prefix» z) * ((i - 5) / rowWidth («prefix» z)) +
        (i - 5) % rowWidth («prefix» z))
    unfold recordField appendWidth
    omega
  · have hFld : (i - 5) % rowWidth («prefix» z) < rowWidth («prefix» z) := Nat.mod_lt _ (by unfold rowWidth; omega)
    have hSup := Finset.le_sup (f := fun j => record (pair z (List.replicate j true)))
      (Finset.mem_range.mpr hFld)
    unfold appendWidth
    omega

private theorem append_slot («prefix» : Word → Word) (record : Word → ℕ) (z : Word) (i : ℕ)
    (hi : i < appendCount «prefix» z) :
    UniformNatTable.slot (append «prefix» record z) i = appendValue «prefix» record (pair z (List.replicate i true)) :=
  UniformNatTable.produce_slot _ _ _ z i hi (appendValue_le_width «prefix» record z i hi)

@[simp] theorem append_inputs («prefix» : Word → Word) (record : Word → ℕ) (z : Word) :
    inputs (append «prefix» record z) = inputs («prefix» z) := by
  simpa [inputs, appendValue] using append_slot «prefix» record z 0 (by unfold appendCount; omega)

@[simp] theorem append_maxArity («prefix» : Word → Word) (record : Word → ℕ) (z : Word) :
    maxArity (append «prefix» record z) = maxArity («prefix» z) := by
  simpa [maxArity, appendValue] using append_slot «prefix» record z 1 (by unfold appendCount; omega)

@[simp] theorem append_cells («prefix» : Word → Word) (record : Word → ℕ) (z : Word) :
    cells (append «prefix» record z) = cells («prefix» z) + 1 := by
  simpa [cells, appendValue] using append_slot «prefix» record z 2 (by unfold appendCount; omega)

@[simp] theorem append_outputs («prefix» : Word → Word) (record : Word → ℕ) (z : Word) :
    outputs (append «prefix» record z) = 1 := by
  simpa [outputs, appendValue] using append_slot «prefix» record z 3 (by unfold appendCount; omega)

@[simp] theorem append_outputRef («prefix» : Word → Word) (record : Word → ℕ) (z : Word) :
    outputRef (append «prefix» record z) 0 = cells («prefix» z) := by
  simpa [outputRef, appendValue] using append_slot «prefix» record z 4 (by unfold appendCount; omega)

theorem append_recordField_old («prefix» : Word → Word) (record : Word → ℕ) (z : Word) (row fld : ℕ)
    (hr : row < cells («prefix» z)) (hf : fld < rowWidth («prefix» z)) :
    recordField (append «prefix» record z) row fld = recordField («prefix» z) row fld := by
  have h := append_slot «prefix» record z (5 + rowWidth («prefix» z) * row + fld)
    (by unfold appendCount; nlinarith)
  have hWidthPos : 0 < rowWidth («prefix» z) := by unfold rowWidth; omega
  have hDiv : (rowWidth («prefix» z) * row + fld) / rowWidth («prefix» z) = row := by
    rw [Nat.mul_add_div hWidthPos, Nat.div_eq_of_lt hf, Nat.add_zero]
  have hMod : (rowWidth («prefix» z) * row + fld) % rowWidth («prefix» z) = fld := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  have hWidth : rowWidth (append «prefix» record z) = rowWidth («prefix» z) := by
    simp only [rowWidth, append_maxArity]
  change UniformNatTable.slot (append «prefix» record z)
    (4 + outputs (append «prefix» record z) +
      rowWidth (append «prefix» record z) * row + fld) = _
  rw [append_outputs, hWidth]
  change UniformNatTable.slot (append «prefix» record z)
    (5 + rowWidth («prefix» z) * row + fld) = _
  rw [h]
  simp only [appendValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have hSub : 5 + rowWidth («prefix» z) * row + fld - 5 =
      rowWidth («prefix» z) * row + fld := by omega
  simp only [hSub, hDiv, hMod, if_pos hr]

theorem append_recordField_last («prefix» : Word → Word) (record : Word → ℕ) (z : Word) (fld : ℕ)
    (hf : fld < rowWidth («prefix» z)) :
    recordField (append «prefix» record z) (cells («prefix» z)) fld = record (pair z (List.replicate fld true)) := by
  have h := append_slot «prefix» record z (5 + rowWidth («prefix» z) * cells («prefix» z) + fld)
    (by unfold appendCount; nlinarith)
  have hWidthPos : 0 < rowWidth («prefix» z) := by unfold rowWidth; omega
  have hDiv :
      (rowWidth («prefix» z) * cells («prefix» z) + fld) / rowWidth («prefix» z) =
        cells («prefix» z) := by
    rw [Nat.mul_add_div hWidthPos, Nat.div_eq_of_lt hf, Nat.add_zero]
  have hMod :
      (rowWidth («prefix» z) * cells («prefix» z) + fld) % rowWidth («prefix» z) = fld := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  have hWidth : rowWidth (append «prefix» record z) = rowWidth («prefix» z) := by
    simp only [rowWidth, append_maxArity]
  change UniformNatTable.slot (append «prefix» record z)
    (4 + outputs (append «prefix» record z) +
      rowWidth (append «prefix» record z) * cells («prefix» z) + fld) = _
  rw [append_outputs, hWidth]
  change UniformNatTable.slot (append «prefix» record z)
    (5 + rowWidth («prefix» z) * cells («prefix» z) + fld) = _
  rw [h]
  simp only [appendValue, pairFst_pair, pairSnd_pair, List.length_replicate]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  have hSub : 5 + rowWidth («prefix» z) * cells («prefix» z) + fld - 5 =
      rowWidth («prefix» z) * cells («prefix» z) + fld := by omega
  simp only [hSub, hDiv, hMod, Nat.lt_irrefl, if_false]

end FairDivision.Optimization.UniformRationalPostorder
