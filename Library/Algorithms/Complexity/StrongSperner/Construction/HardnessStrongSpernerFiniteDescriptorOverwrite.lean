import Algorithms.Complexity.PureCircuit.Representation.HardnessPureCircuitFiniteGateReplacementComputable
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Mathlib.Tactic

/-!
# Finite point-overwrite characterization of gate replacement

The paper feedback circuit replaces finitely many distinct old gates.
The physical pass performs the same point updates in the six numeric
descriptor columns. This generic list lemma identifies the completed
numeric updates with `PureCircuit.replaceGatesFin`, independently of
the FE-specific address formulas.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerFiniteDescriptorOverwrite

open StrongSpernerDescriptorCellStoreRAM

/-- Apply a list of distinct indexed point updates to one complete
numeric descriptor column. -/
def overwriteList
    {k G : ℕ}
    (address : Fin k → Fin G)
    (value : Fin k → ℕ)
    (indices : List (Fin k))
    (base : List ℕ) : List ℕ :=
  indices.foldl
    (fun a i => a.set (address i).val
      (value i)) base

theorem overwriteList_length
    {k G : ℕ}
    (address : Fin k → Fin G)
    (value : Fin k → ℕ)
    (indices : List (Fin k))
    (base : List ℕ) :
    (overwriteList address value
      indices base).length = base.length := by
  induction indices generalizing base with
  | nil => rfl
  | cons i is ih =>
      simpa [overwriteList] using
        ih (base.set (address i).val
          (value i))

/-- If none of the processed addresses names `g`, its old cell is
unchanged. -/
theorem overwriteList_away
    {k G : ℕ}
    (address : Fin k → Fin G)
    (value : Fin k → ℕ)
    (indices : List (Fin k))
    (base : List ℕ)
    (hLength : base.length = G)
    (g : Fin G)
    (hAway : ∀ i ∈ indices,
      address i ≠ g) :
    (overwriteList address value indices base)[g.val]'(by
      simpa only [overwriteList_length, hLength] using g.isLt) =
      base[g.val]'(by simpa only [hLength] using g.isLt) := by
  induction indices generalizing base with
  | nil => rfl
  | cons i is ih =>
      have hi : address i ≠ g :=
        hAway i (by simp)
      have htail : ∀ j ∈ is,
          address j ≠ g := by
        intro j hj
        exact hAway j (by simp [hj])
      have hsetLength :
          (base.set (address i).val
            (value i)).length = G := by
        simp [hLength]
      calc
        _ = (base.set (address i).val (value i))[g.val]'(by
            simpa only [hsetLength] using g.isLt) := ih _ hsetLength htail
        _ = base[g.val]'(by simpa only [hLength] using g.isLt) := by
          have hne : g.val ≠
              (address i).val := by
            intro heq
            exact hi (Fin.ext heq.symm)
          exact List.getElem_set_of_ne hne.symm (value i)
            (by simpa only [hsetLength] using g.isLt)

/-- If an index was processed, its replacement remains at that cell:
all later indices have different addresses by injectivity. -/
theorem overwriteList_at
    {k G : ℕ}
    (address : Fin k → Fin G)
    (value : Fin k → ℕ)
    (hinjective : Function.Injective address)
    (indices : List (Fin k))
    (hNodup : indices.Nodup)
    (base : List ℕ)
    (hLength : base.length = G)
    (i : Fin k)
    (hi : i ∈ indices) :
    (overwriteList address value indices base)[(address i).val]'(by
      simpa only [overwriteList_length, hLength] using (address i).isLt) = value i := by
  induction indices generalizing base with
  | nil => simp at hi
  | cons j js ih =>
      obtain ⟨hjNot, hNodupTail⟩ :=
        List.nodup_cons.mp hNodup
      have hbaseLength :
          (base.set (address j).val
            (value j)).length = G := by
        simp [hLength]
      by_cases hji : j = i
      · subst j
        have hAway : ∀ t ∈ js,
            address t ≠ address i := by
          intro t ht heq
          have hti : t = i := hinjective heq
          subst t
          exact hjNot ht
        calc
          _ = (base.set (address i).val (value i))[(address i).val]'(by
                simpa only [hbaseLength] using (address i).isLt) :=
            overwriteList_away address
              value js _ hbaseLength
              (address i) hAway
          _ = value i := by
            simp [List.getElem_set,
              (address i).isLt,
              hLength]
      · have hiTail : i ∈ js := by
          exact (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
        exact ih hNodupTail
            (base.set (address j).val
              (value j)) hbaseLength
            hiTail

/-- Every finite index occurs in the canonical increasing scan. -/
private theorem mem_finRange
    {k : ℕ} (i : Fin k) :
    i ∈ List.finRange k := by
  simp

/-- Updating all distinct finite addresses gives the exact numeric
column of the computable gate-replacement circuit. -/
theorem overwrite_finRange_eq_descriptorTable
    {wires G k : ℕ}
    (C : PureCircuit wires G)
    (address : Fin k → Fin G)
    (replacement : Fin k → PureGate wires)
    (hinjective : Function.Injective address)
    (f : DescriptorField) :
    overwriteList address
      (fun i => f.value (replacement i))
      (List.finRange k) (f.table C) =
      f.table
        (C.replaceGatesFin
          address replacement) := by
  apply List.ext_getElem
  · simp [overwriteList_length,
      DescriptorField.table_length]
  · intro j hj hk
    let g : Fin G :=
      ⟨j, by simpa only [overwriteList_length, DescriptorField.table_length]
        using hj⟩
    by_cases h : ∃ i : Fin k,
        address i = g
    · obtain ⟨i, hi⟩ := h
      subst g
      have hIndex : (address i).val = j := congrArg Fin.val hi
      subst j
      have hLeft : (address i).val < (overwriteList address
          (fun t => f.value (replacement t)) (List.finRange k) (f.table C)).length := by
        simpa only [overwriteList_length, DescriptorField.table_length] using (address i).isLt
      have hRight : (address i).val < (f.table (C.replaceGatesFin address replacement)).length := by
        simpa only [DescriptorField.table_length] using (address i).isLt
      calc
        (overwriteList address
          (fun t => f.value (replacement t))
          (List.finRange k)
          (f.table C))[(address i).val]'hLeft =
            f.value (replacement i) := by
          exact overwriteList_at
            address
            (fun t => f.value
              (replacement t))
            hinjective
            (List.finRange k)
            (List.nodup_finRange k)
            (f.table C)
            (f.table_length C)
            i (mem_finRange i)
        _ = f.value
          ((C.replaceGatesFin
            address replacement).gate
              (address i)) := by
          rw [C.replaceGatesFin_at
            address replacement
            hinjective i]
        _ = (f.table
          (C.replaceGatesFin
            address replacement))[(address i).val]'hRight := by
          simpa using
            (f.table_at
              (C.replaceGatesFin
                address replacement)
              (address i)).symm
    · have hAway : ∀ i : Fin k,
          address i ≠ g := by
        intro i hi
        exact h ⟨i, hi⟩
      have hAwayList : ∀ i ∈
          List.finRange k,
          address i ≠ g := by
        intro i _
        exact hAway i
      have hjBase : j < (f.table C).length := by
        rw [f.table_length]
        exact g.isLt
      calc
        (overwriteList address
          (fun t => f.value (replacement t))
          (List.finRange k)
          (f.table C))[j] =
            (f.table C)[j]'hjBase := by
          simpa [g] using
            overwriteList_away
              address
              (fun t => f.value
                (replacement t))
              (List.finRange k)
              (f.table C)
              (f.table_length C)
              g hAwayList
        _ = f.value (C.gate g) := by
          simpa [g] using f.table_at C g
        _ = f.value
          ((C.replaceGatesFin
            address replacement).gate g) := by
          rw [C.replaceGatesFin_away
            address replacement g hAway]
        _ = (f.table
          (C.replaceGatesFin
            address replacement))[j] := by
          simpa [g] using
            (f.table_at
              (C.replaceGatesFin
                address replacement)
              g).symm

end StrongSpernerFiniteDescriptorOverwrite
end FairDivision.FE.Hardness

namespace FairDivision.FE.Hardness
namespace StrongSpernerFiniteDescriptorOverwrite

/-- Canonical first `t` indices of a finite point-overwrite pass. -/
def prefixIndices (k t : ℕ) : List (Fin k) :=
  (List.finRange k).take t

theorem prefixIndices_zero (k : ℕ) :
    prefixIndices k 0 = [] := rfl

theorem prefixIndices_succ
    (k t : ℕ) (ht : t < k) :
    prefixIndices k (t + 1) =
      prefixIndices k t ++
        [⟨t, ht⟩] := by
  simp [prefixIndices, List.take_add_one,
    List.getElem_finRange, ht]

theorem prefixIndices_full (k : ℕ) :
    prefixIndices k k =
      List.finRange k := by
  simp [prefixIndices]

/-- The recursive point-update equation used by the physical feedback
loop invariant. -/
theorem overwrite_prefix_step
    {k G : ℕ}
    (address : Fin k → Fin G)
    (value : Fin k → ℕ)
    (base : List ℕ)
    (t : ℕ) (ht : t < k) :
    overwriteList address value
      (prefixIndices k (t + 1)) base =
      (overwriteList address value
        (prefixIndices k t) base).set
        (address ⟨t, ht⟩).val
        (value ⟨t, ht⟩) := by
  rw [prefixIndices_succ k t ht]
  simp [overwriteList,
    List.foldl_append]

/-- At the last cursor the prefix-update array is the final typed
descriptor table of the finite replacement circuit. -/
theorem overwrite_prefix_full
    {wires G k : ℕ}
    (C : PureCircuit wires G)
    (address : Fin k → Fin G)
    (replacement : Fin k → PureGate wires)
    (hinjective : Function.Injective address)
    (f : StrongSpernerDescriptorCellStoreRAM.DescriptorField) :
    overwriteList address
      (fun i => f.value (replacement i))
      (prefixIndices k k) (f.table C) =
      f.table (C.replaceGatesFin
        address replacement) := by
  rw [prefixIndices_full]
  exact overwrite_finRange_eq_descriptorTable
    C address replacement hinjective f

end StrongSpernerFiniteDescriptorOverwrite
end FairDivision.FE.Hardness
