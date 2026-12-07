import Algorithms.Complexity.Kuhn.WordPrograms.KuhnPointerPrograms
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRawOutgoingOrder
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCanonicalListFields

/-! Agreement of each literal outgoing probe with the existing directed slot schedule. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.KuhnPointerSlots
open FairDivision.Optimization Complexity RationalWordOpsFP
open UniformLaxProgramFP (child)
open CRNT.Analysis.SpernerN SpernerND KuhnPointerPrograms SpernerKuhnOrientedAttemptTM2

theorem unpack {d q : ℕ} (A : Attempt) (source vertex : W)
    (width : vertex.length = kuhnNestedWordBits d q) (k : ℕ) :
    let z := child (pair (KuhnMeshFrame.pack source d q) vertex) k
    let reply := (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join)
    (successful A z ↔ reply.isSome) ∧
      ∀ t, reply = some t → candidate A z = kuhnRecursiveStateToList t := by
  dsimp only
  have exactRun := A.exact_run source vertex width k
  let reply := (kuhnRecursiveStateFromList? d q vertex).bind (fun s => (kuhnRawLocalCandidates s)[k]?.join)
  change A.run _ = (match reply with | none => [false] | some t => true :: kuhnRecursiveStateToList t) at exactRun
  change (successful A _ ↔ reply.isSome) ∧ ∀ t, reply = some t → candidate A _ = _
  unfold successful candidate
  rw [exactRun]
  cases h : reply with
  | none => simp
  | some t => simp [child, width]

private theorem lateral_slot {α : Type} {b : ℕ} (a : Option α) (f : Fin b → Option α)
    (up down : Option α) (i : Fin b) :
    (([a] ++ ((List.finRange b).map f) ++ [up, down])[i.val + 1]?).join = f i := by
  change (((List.finRange b).map f ++ [up, down])[i.val]?).join = f i
  have hi : i.val < ((List.finRange b).map f).length := by simpa using i.isLt
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp

private theorem tail_slot {α : Type} {b : ℕ} (a : Option α) (f : Fin b → Option α)
    (up down : Option α) {k : ℕ} (hk : b ≤ k) :
    (([a] ++ ((List.finRange b).map f) ++ [up, down])[k + 1]?).join = ([up, down][k - b]?).join := by
  change (((List.finRange b).map f ++ [up, down])[k]?).join = ([up, down][k - b]?).join
  have hk' : ((List.finRange b).map f).length ≤ k := by simpa using hk
  rw [List.getElem?_append_right hk']
  simp


theorem exact_outgoing {d q : ℕ} (A : Attempt) (source : W) (top : SpernerColoring d q)
    (label : W → W)
    (reads : ∀ p : Pt d q, (label (pair source (block (List.ofFn p.1)))).length = (top.color p).val)
    (s : KuhnRecursiveState d q) (k : ℕ) :
    let z := child (pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)) k
    let reply := (rawOutgoing (kuhnNestedColoringFromTop top) s)[k]?.join
    (outgoingHit A label z ↔ reply.isSome) ∧
      ∀ t, reply = some t → candidate A z = kuhnRecursiveStateToList t := by
  classical
  let C := kuhnNestedColoringFromTop top
  let z := pair (KuhnMeshFrame.pack source d q) (kuhnRecursiveStateToList s)
  let test := (kuhnRecursiveStateToList s).getD 0 false = true ∨
    (0 < k ∧ k ≤ KuhnCellLabels.dimension z + 1 ∧ KuhnFacetOrientation.negative label (child z (k - 1))) ∨
    (k = KuhnCellLabels.dimension z + 2 ∧ KuhnCellOrientation.rainbow label z ∧
      KuhnCellOrientation.hasPositive label z) ∨
    (k = KuhnCellLabels.dimension z + 3 ∧
      KuhnCellOrientation.rainbow label (target A (child z k)) ∧
      KuhnCellOrientation.hasNegative label (target A (child z k)))
  let raw := (kuhnRawLocalCandidates s)[k]?.join
  let oriented := (rawOutgoing C s)[k]?.join
  change (outgoingHit A label (child z k) ↔ oriented.isSome) ∧
    ∀ t, oriented = some t → candidate A (child z k) = kuhnRecursiveStateToList t
  have data : (successful A (child z k) ↔ raw.isSome) ∧
      ∀ t, raw = some t → candidate A (child z k) = kuhnRecursiveStateToList t := by
    simpa only [kuhnRecursiveStateFromList?_encode, Option.bind_some] using
      (unpack A source (kuhnRecursiveStateToList s) (kuhnRecursiveStateToList_length s) k)
  have testEquation : outgoingHit A label (child z k) ↔ raw.isSome ∧ test := by
    simp only [outgoingHit, slot, child, pairFst_pair, pairSnd_pair, List.length_replicate]
    rw [show successful A (pair z (List.replicate k true)) ↔ raw.isSome from data.1]
    simp only [test, child, z, pairSnd_pair]
  have condition : oriented = if test then raw else none := by
    cases s with
    | none =>
      have yes : test := by simp [test, SpernerKuhnNestedWordListLayout.source_toList]
      simp [oriented, raw, rawOutgoing, yes]
    | some tagged =>
      obtain ⟨j, c⟩ := tagged
      have zSpell : z = KuhnCellLabels.cellWord source j c := rfl
      have dim : KuhnCellLabels.dimension z = j.val + 1 := zSpell ▸
        KuhnCellLabels.dimension_exact source j c
      have flag : (kuhnRecursiveStateToList (some ⟨j,c⟩)).getD 0 false = false := by
        simp [SpernerKuhnNestedWordListLayout.cell_toList]
      have signs := KuhnCellOrientation.exact_queries source top label reads j c
      cases k with
      | zero => simp [test, SpernerKuhnNestedWordListLayout.cell_toList, dim, oriented, rawOutgoing]
      | succ k =>
        by_cases lateral : k < j.val + 2
        · let i : Fin (j.val + 2) := ⟨k, lateral⟩
          have notLift : k + 1 ≠ j.val + 1 + 2 := by omega
          have notDrop : k + 1 ≠ j.val + 1 + 3 := by omega
          have side : test ↔ kuhnSignedFacetComparison (C.color j).color c i < 0 := by
            have hk : k + 1 ≤ j.val + 1 + 1 := by omega
            dsimp only [test]
            rw [flag, dim, iff_true_intro hk, iff_false_intro notLift, iff_false_intro notDrop]
            simp only [Bool.false_eq_true, false_or, Nat.succ_pos, true_and, false_and, or_false,
              Nat.add_sub_cancel, zSpell]
            exact (KuhnFacetOrientation.exact_signs source top label reads j c i).1
          simp only [oriented, rawOutgoing, raw, kuhnRawLocalCandidates]
          rw [lateral_slot _ _ _ _ i, lateral_slot _ _ _ _ i]
          simp [side]
        · have beyond : j.val + 2 ≤ k := by omega
          have notSide : ¬ k + 1 ≤ j.val + 1 + 1 := by omega
          simp only [oriented, rawOutgoing, raw, kuhnRawLocalCandidates]
          rw [tail_slot _ _ _ _ beyond, tail_slot _ _ _ _ beyond]
          by_cases up : k = j.val + 2
          · have upIndex : k - (j.val + 2) = 0 := by omega
            have eqUp : k + 1 = j.val + 1 + 2 := by omega
            have noDown : k + 1 ≠ j.val + 1 + 3 := by omega
            have side : test ↔ isPanchromatic (C.color j).color c.simplexVerts ∧
                (kuhnPositiveDoorComparison? (C.color j).color c).isSome := by
              dsimp only [test]
              rw [flag, dim, iff_false_intro notSide, iff_true_intro eqUp, iff_false_intro noDown]
              simp only [Bool.false_eq_true, false_or, false_and, true_and, and_false, or_false,
                zSpell, signs.1, signs.2.1, C]
            simp only [upIndex, List.getElem?_cons_zero, Option.join_some, side,
              kuhnUpwardCandidate?, KuhnNestedColoring.outgoingUpwardCandidate?]
            by_cases hj : j.val + 1 < d
            · by_cases pan : isPanchromatic (C.color j).color c.simplexVerts
              · cases door : kuhnPositiveDoorComparison? (C.color j).color c <;> simp [hj, pan, door]
              · simp [hj, pan]
            · simp [hj]
          · have noUp : k + 1 ≠ j.val + 1 + 2 := by omega
            by_cases down : k = j.val + 3
            · have downIndex : k - (j.val + 2) = 1 := by omega
              have eqDown : k + 1 = j.val + 1 + 3 := by omega
              simp only [downIndex, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.join_some]
              cases hd : kuhnDownwardCandidate? j c with
              | none => simp [KuhnNestedColoring.outgoingDownwardCandidate?, hd]
              | some t =>
                cases t with
                | none =>
                  unfold kuhnDownwardCandidate? at hd
                  split_ifs at hd <;> simp_all
                | some t =>
                  obtain ⟨l, lower⟩ := t
                  have reply : raw = some (some ⟨l, lower⟩) := by
                    simp only [raw, kuhnRawLocalCandidates, tail_slot _ _ _ _ beyond,
                      downIndex, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.join_some, hd]
                  have targetSpell : target A (child z (k + 1)) = KuhnCellLabels.cellWord source l lower := by
                    simpa only [target, child, pairFst_pair, z, KuhnCellLabels.cellWord] using
                      congrArg (pair (KuhnMeshFrame.pack source d q)) (data.2 _ reply)
                  have lowerSigns := KuhnCellOrientation.exact_queries source top label reads l lower
                  have side : test ↔ isPanchromatic (C.color l).color lower.simplexVerts ∧
                      (kuhnNegativeDoorComparison? (C.color l).color lower).isSome := by
                    dsimp only [test]
                    rw [flag, dim, iff_false_intro notSide, iff_false_intro noUp, iff_true_intro eqDown]
                    simp only [Bool.false_eq_true, false_or, false_and, true_and, and_false, or_false,
                      targetSpell, lowerSigns.1, lowerSigns.2.2, C]
                  simp only [KuhnNestedColoring.outgoingDownwardCandidate?, hd, side]
                  by_cases pan : isPanchromatic (C.color l).color lower.simplexVerts
                  · cases door : kuhnNegativeDoorComparison? (C.color l).color lower <;> simp [pan, door]
                  · simp [pan]
            · have bad : 2 ≤ k - (j.val + 2) := by omega
              rw [getElem?_neg _ _ (by simpa using Nat.not_lt.mpr bad),
                getElem?_neg _ _ (by simpa using Nat.not_lt.mpr bad)]
              simp
  constructor
  · rw [testEquation, condition]
    by_cases ht : test <;> simp [ht]
  · intro t eq
    by_cases ht : test
    · exact data.2 t (by simpa only [condition, if_pos ht] using eq)
    · simp [condition, ht] at eq


end FairDivision.FE.MixedManna.KuhnPointerSlots
