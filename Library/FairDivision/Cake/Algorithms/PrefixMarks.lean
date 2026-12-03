import FairDivision.Cake.Algorithms.TargetCompletion
import FairDivision.Cake.Algorithms.RankSplit

/-! Prefix evaluations, halving marks, and the fixed-size cake split. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake MeasureTheory Set

def readInterval {n : ℕ} (i : Agent n) (I : Interval) : IntervalProgram n ℝ :=
  (IntervalProgram.evalPrefix i I.1).bind fun l =>
    (IntervalProgram.evalPrefix i I.2.1).bind fun r => .done (r - l)

theorem readInterval_spec {n : ℕ} (i : Agent n) (I : Interval)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (ordered : I.1 ≤ I.2.1) (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (readInterval i I).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 = (profile i).value I.1 I.2.1 ∧
      AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 = 2 := by
  obtain ⟨hTraceL, hValL, hCutsL, hEvalsL⟩ :=
    IntervalProgram.evalPrefix_spec profile oracle legal h i I.1 knownL
  let L := (IntervalProgram.evalPrefix i I.1).run oracle h
  obtain ⟨hTraceR, hValR, hCutsR, hEvalsR⟩ :=
    IntervalProgram.evalPrefix_spec profile oracle legal L.2 i I.2.1
      (hTraceL.preservesKnown knownR)
  dsimp [readInterval]
  simp only [IntervalProgram.run_bind, IntervalProgram.run]
  refine ⟨hTraceL.trans hTraceR, ?_, ?_, ?_⟩
  · rw [hValR, hValL]
    linarith only [(profile i).value_add I.1.2.1 ordered]
  · rw [hTraceL.addedCuts_trans hTraceR, hCutsL, hCutsR]
  · rw [hTraceL.addedEvals_trans hTraceR, hEvalsL, hEvalsR]

def halfMark {n : ℕ} (i : Agent n) (I : Interval) : IntervalProgram n Point :=
  (readInterval i I).bind fun mass =>
    if 0 < mass then clippedTargetMark i I (mass / 2) else .done I.1

theorem halfMark_spec {n : ℕ} (i : Agent n) (I : Interval)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (ordered : I.1 ≤ I.2.1) (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (halfMark i I).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
      (profile i).value I.1 result.1 = (profile i).value I.1 I.2.1 / 2 ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧
      AddedEvals h result.2 ≤ 4 := by
  let A := (readInterval i I).run oracle h
  obtain ⟨hTrace, hValue, hCuts, hEvals⟩ :=
    readInterval_spec i I profile oracle legal h ordered knownL knownR
  change PrefixTrace profile h A.2 at hTrace
  change A.1 = (profile i).value I.1 I.2.1 at hValue
  change AddedCuts h A.2 = 0 at hCuts
  change AddedEvals h A.2 = 2 at hEvals
  dsimp only
  rw [halfMark, IntervalProgram.run_bind]
  change let result := ((if 0 < A.1 then clippedTargetMark i I (A.1 / 2) else
      .done I.1).run oracle A.2)
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
    (profile i).value I.1 result.1 = (profile i).value I.1 I.2.1 / 2 ∧
    BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 ≤ 4
  by_cases hp : 0 < A.1
  · dsimp only
    rw [ite_eq_left hp]
    obtain ⟨hNext, hAt, hMark, hKnown, hc, he⟩ :=
      clippedTargetMark_spec i I (A.1 / 2) profile oracle legal A.2 ordered
        (hTrace.preservesKnown knownL) (hTrace.preservesKnown knownR) (by positivity)
    rw [min_eq_left (by rw [← hValue]; linarith only [hp])] at hMark
    refine ⟨hTrace.trans hNext, hAt, hMark.trans (congrArg (fun m : ℝ => m / 2) hValue),
      hKnown, ?_, ?_⟩
    · rw [hTrace.addedCuts_trans hNext, hCuts, zero_add]
      exact hc
    · rw [hTrace.addedEvals_trans hNext, hEvals]
      omega
  · dsimp only
    rw [ite_eq_right hp]
    simp only [IntervalProgram.run]
    have hz : (profile i).value I.1 I.2.1 = 0 :=
      le_antisymm (hValue ▸ not_lt.mp hp) ((profile i).value_nonneg _ _)
    exact ⟨hTrace, ⟨le_rfl, ordered⟩, by simp [hz], hTrace.preservesKnown knownL,
      hCuts.le.trans (by decide), hEvals.le.trans (by decide)⟩

structure HalfSplit (n : ℕ) where
  left : Finset (Agent n)
  right : Finset (Agent n)
  atPoint : Point

private def RankedHalf {n : ℕ} (roster : Finset (Agent n)) (marks : Agent n → Point)
    (s : HalfSplit n) : Prop :=
  Disjoint s.left s.right ∧ s.left ∪ s.right = roster ∧
    s.left.card = roster.card / 2 ∧ s.right.card = roster.card - roster.card / 2 ∧
    Fallback.RankedSplit .cake marks s.left s.right s.atPoint

private theorem rankedHalf_exists {n : ℕ} (roster : Finset (Agent n)) (h : 2 ≤ roster.card)
    (marks : Agent n → Point) : ∃ s, RankedHalf roster marks s := by
  obtain ⟨l, r, x, hlr, hu, hl, hr, hx⟩ := Fallback.rankedSplit_exists .cake roster marks h
  exact ⟨⟨l, r, x⟩, hlr, hu, hl, hr, hx⟩

def splitAtHalfMarks {n : ℕ} (roster : Finset (Agent n)) (h : 2 ≤ roster.card)
    (I : Interval) : IntervalProgram n (HalfSplit n) :=
  (IntervalProgram.queryAgents (fun i => halfMark i I) (roster.sort (· ≤ ·)) (fun _ => I.1)).bind
    fun marks => .done (Classical.choose (rankedHalf_exists roster h marks))

theorem splitAtHalfMarks_spec {n : ℕ} (roster : Finset (Agent n)) (hRoster : 2 ≤ roster.card)
    (I : Interval) (b : ℕ) (hSize : roster.card = 2 * b) (target : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (history : RobertsonWebb.History (Agent n))
    (ordered : I.1 ≤ I.2.1) (knownL : BoundaryKnown history I.1)
    (knownR : BoundaryKnown history I.2.1)
    (feasible : TargetFeasible .cake profile roster I target) :
    let result := (splitAtHalfMarks roster hRoster I).run oracle history
    PrefixTrace profile history result.2 ∧ result.1.atPoint ∈ Icc I.1 I.2.1 ∧
      BoundaryKnown result.2 result.1.atPoint ∧
      Disjoint result.1.left result.1.right ∧ result.1.left ∪ result.1.right = roster ∧
      result.1.left.card = b ∧ result.1.right.card = b ∧
      TargetFeasible .cake profile result.1.left (Fallback.splitInterval I result.1.atPoint).1 target ∧
      TargetFeasible .cake profile result.1.right (Fallback.splitInterval I result.1.atPoint).2 target ∧
      AddedCuts history result.2 ≤ roster.card ∧ AddedEvals history result.2 ≤ 4 * roster.card := by
  classical
  let agents := roster.sort (· ≤ ·)
  let Q := IntervalProgram.queryAgents (fun i => halfMark i I) agents (fun _ => I.1)
  let A := Q.run oracle history
  let check (i : Agent n) (p : Point) (h : RobertsonWebb.History (Agent n)) :=
    p ∈ Icc I.1 I.2.1 ∧ (profile i).value I.1 p = (profile i).value I.1 I.2.1 / 2 ∧ BoundaryKnown h p
  let ready (h : RobertsonWebb.History (Agent n)) := BoundaryKnown h I.1 ∧ BoundaryKnown h I.2.1
  have hQuery (i : Agent n) (_ : i ∈ agents) (h : RobertsonWebb.History (Agent n)) (hh : ready h) :
      let result := (halfMark i I).run oracle h
      PrefixTrace profile h result.2 ∧ check i result.1 result.2 ∧
        AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 ≤ 4 := by
    obtain ⟨hTrace, hPos, hValue, hKnown, hCut, hEval⟩ :=
      halfMark_spec i I profile oracle legal h ordered hh.1 hh.2
    exact ⟨hTrace, ⟨hPos, hValue, hKnown⟩, hCut, hEval⟩
  obtain ⟨hTrace, hMarks, _, hC, hE⟩ := IntervalProgram.queryAgents_spec oracle
    (fun i => halfMark i I) check 1 4 agents ready
    (fun _ _ t r => ⟨t.preservesKnown r.1, t.preservesKnown r.2⟩)
    (fun _ _ _ _ t c => ⟨c.1, c.2.1, t.preservesKnown c.2.2⟩)
    hQuery (fun _ => I.1) history ⟨knownL, knownR⟩
  have hMark (i : Agent n) (hi : i ∈ roster) : check i (A.1 i) A.2 :=
    hMarks i (by simpa [agents] using hi)
  have hLen : agents.length = roster.card := Finset.length_sort _
  let S := Classical.choose (rankedHalf_exists roster hRoster A.1)
  obtain ⟨hDisj, hUnion, hLeft, hRight, hRank⟩ :=
    Classical.choose_spec (rankedHalf_exists roster hRoster A.1)
  change Disjoint S.left S.right at hDisj
  change S.left ∪ S.right = roster at hUnion
  have hSubL : S.left ⊆ roster := fun i hi => hUnion ▸ Finset.mem_union_left _ hi
  have hSubR : S.right ⊆ roster := fun i hi => hUnion ▸ Finset.mem_union_right _ hi
  have hLSize : S.left.card = b := by change S.left.card = roster.card / 2 at hLeft; omega
  have hRSize : S.right.card = b := by change S.right.card = roster.card - roster.card / 2 at hRight; omega
  obtain ⟨⟨j, hj, hxj⟩, hRankL, hRankR⟩ := hRank
  change S.atPoint = A.1 j at hxj
  have hx : S.atPoint ∈ Icc I.1 I.2.1 := hxj ▸ (hMark j (hSubL hj)).1
  have hKnown : BoundaryKnown A.2 S.atPoint := hxj ▸ (hMark j (hSubL hj)).2.2
  have hS : (roster.card : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hSize
  dsimp only
  rw [splitAtHalfMarks, IntervalProgram.run_bind]
  simp only [IntervalProgram.run]
  refine ⟨hTrace, hx, hKnown, hDisj, hUnion, hLSize, hRSize, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hOrd : A.1 i ≤ S.atPoint := hRankL i hi
    have hMassL := (profile i).value_mono (innerLeft := I.1) le_rfl hOrd
    rw [(hMark i (hSubL hi)).2.1] at hMassL
    have hf : (roster.card : ℝ) * target ≤ (profile i).value I.1 I.2.1 := feasible i (hSubL hi)
    change (S.left.card : ℝ) * target ≤ (profile i).value I.1 S.atPoint
    rw [hLSize]
    rw [hS] at hf
    linarith only [hf, hMassL]
  · intro i hi
    have hOrd : S.atPoint ≤ A.1 i := hRankR i hi
    have hMassR := (profile i).value_mono (innerLeft := I.1) le_rfl hOrd
    rw [(hMark i (hSubR hi)).2.1] at hMassR
    have hf : (roster.card : ℝ) * target ≤ (profile i).value I.1 I.2.1 := feasible i (hSubR hi)
    have hadd := (profile i).value_add hx.1 hx.2
    change (S.right.card : ℝ) * target ≤ (profile i).value S.atPoint I.2.1
    rw [hRSize]
    rw [hS] at hf
    linarith only [hf, hMassR, hadd]
  · simpa only [hLen, Nat.mul_one] using hC
  · simpa only [hLen, Nat.mul_comm] using hE

end FairDivision.Cake
