import CutEvalTradeoff.Statements
import FairDivision.Cake.Algorithms.PrefixMarks
import FairDivision.Cake.Protocol.BoundarySearch
import CutEvalTradeoff.Upper.IntervalProgramReplay

/-! Qualifying-group search, admitting or replacing one waiting agent, and
completion for approximate cake proportionality. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set

structure CakeBucket (n : ℕ) where
  right : Point
  roster : Finset (Agent n)

namespace CakeBucket

def interval {n : ℕ} (a : Point) (bucket : CakeBucket n) : Interval :=
  (a, bucket.right, true, true)

def occupied {n : ℕ} : List (CakeBucket n) → Finset (Agent n)
  | [] => ∅
  | bucket :: rest => bucket.roster ∪ occupied rest

def qualifying {n : ℕ} (target : ℝ) (profile : NormalizedProfile n)
    (a : Point) (bucket : CakeBucket n) : Finset (Agent n) := by
  classical
  exact bucket.roster.filter fun i =>
    ((bucket.roster.card : ℝ) + 1) * target ≤ (profile i).value a bucket.right

def potential {n : ℕ} (b : ℕ) (target : ℝ) (profile : NormalizedProfile n) :
    Point → List (CakeBucket n) → ℕ
  | _, [] => 0
  | a, bucket :: rest =>
    2 * b * bucket.roster.card + (qualifying target profile a bucket).card +
      potential b target profile bucket.right rest

def Sane {n : ℕ} (b : ℕ) (target : ℝ) (profile : NormalizedProfile n)
    (h : DetHistory n) (z : Point) : Point → List (CakeBucket n) → Prop
  | a, [] => a = z
  | a, bucket :: rest =>
    a ≤ bucket.right ∧ BoundaryKnown h bucket.right ∧
      bucket.roster.card < 2 * b ∧ Disjoint bucket.roster (occupied rest) ∧
      TargetFeasible .cake profile bucket.roster (interval a bucket) target ∧
      Sane b target profile h z bucket.right rest

def LargeGroups {n : ℕ} (b : ℕ) (buckets : List (CakeBucket n)) : Prop :=
  1 < buckets.length → ∀ bucket ∈ buckets, b ≤ bucket.roster.card

def admit {n : ℕ} (b : ℕ) (target : ℝ) (i : Agent n) (a : Point)
    (bucket : CakeBucket n) : IntervalProgram n (List (CakeBucket n)) := by
  classical
  exact (IntervalProgram.queryAgents
    (fun j => readInterval j (interval a bucket)) (bucket.roster.sort (· ≤ ·))
    (fun _ => 0)).bind fun masses =>
      let bad := bucket.roster.filter fun j =>
        masses j < ((bucket.roster.card : ℝ) + 1) * target
      if hBad : bad.Nonempty then
        .done [⟨bucket.right, insert i (bucket.roster.erase (bad.min' hBad))⟩]
      else
        let enlarged := insert i bucket.roster
        if enlarged.card = 2 * b then
          if hSize : 2 ≤ enlarged.card then
            (splitAtHalfMarks enlarged hSize (interval a bucket)).bind fun split =>
              .done [⟨split.atPoint, split.left⟩, ⟨bucket.right, split.right⟩]
          else .done [⟨bucket.right, enlarged⟩]
        else .done [⟨bucket.right, enlarged⟩]

theorem admit_spec {n : ℕ} (b : ℕ) (hb : 0 < b) (target : ℝ) (hTarget : 0 < target)
    (i : Agent n) (a : Point) (bucket : CakeBucket n) (notMember : i ∉ bucket.roster)
    (profile : NormalizedProfile n)
    (qualifies : ((bucket.roster.card : ℝ) + 1) * target ≤ (profile i).value a bucket.right)
    (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (history : DetHistory n) (knownL : BoundaryKnown history a)
    (valid : Sane b target profile history bucket.right a [bucket]) :
    let result := (admit b target i a bucket).run oracle history
    PrefixTrace profile history result.2 ∧ result.1 ≠ [] ∧
      Sane b target profile result.2 bucket.right a result.1 ∧
      occupied result.1 ⊆ insert i bucket.roster ∧
      potential b target profile a [bucket] < potential b target profile a result.1 ∧
      (∀ cell ∈ result.1, b ≤ bucket.roster.card ∨ 1 < result.1.length → b ≤ cell.roster.card) ∧
      AddedCuts history result.2 ≤ 2 * b * (result.1.length - 1) ∧
      AddedEvals history result.2 ≤ 12 * b := by
  classical
  have hSpan : a ≤ bucket.right := valid.1
  have hRight : BoundaryKnown history bucket.right := valid.2.1
  have hOldSize : bucket.roster.card < 2 * b := valid.2.2.1
  have hOldFeasible :
      TargetFeasible .cake profile bucket.roster (interval a bucket) target := valid.2.2.2.2.1
  let agents := bucket.roster.sort (· ≤ ·)
  let check (j : Agent n) (v : ℝ) (_ : DetHistory n) := v = (profile j).value a bucket.right
  let ready (h : DetHistory n) := BoundaryKnown h a ∧ BoundaryKnown h bucket.right
  let Q := IntervalProgram.queryAgents (fun j => readInterval j (interval a bucket)) agents (fun _ => 0)
  let A := Q.run oracle history
  have hQuery (j : Agent n) (_ : j ∈ agents) (h : DetHistory n) (hh : ready h) :
      let result := (readInterval j (interval a bucket)).run oracle h
      PrefixTrace profile h result.2 ∧ check j result.1 result.2 ∧
        AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ 2 := by
    obtain ⟨ht, hv, hc, he⟩ :=
      readInterval_spec j (interval a bucket) profile oracle legal h hSpan hh.1 hh.2
    exact ⟨ht, hv, hc.le, he.le⟩
  obtain ⟨hTrace, hObserved, _, hCuts, hEvals⟩ := IntervalProgram.queryAgents_spec oracle
    (fun j => readInterval j (interval a bucket)) check 0 2 agents ready
    (fun _ _ ht hh => ⟨ht.preservesKnown hh.1, ht.preservesKnown hh.2⟩)
    (fun _ _ _ _ _ hc => hc) hQuery (fun _ => 0) history ⟨knownL, hRight⟩
  change PrefixTrace profile history A.2 at hTrace
  have hMass (j : Agent n) (hj : j ∈ bucket.roster) :
      A.1 j = (profile j).value a bucket.right := hObserved j (by simpa [agents] using hj)
  have hC : AddedCuts history A.2 = 0 := Nat.eq_zero_of_le_zero (by simpa using hCuts)
  have hE : AddedEvals history A.2 ≤ 2 * bucket.roster.card := by simpa [agents, mul_comm] using hEvals
  have hKnownR := hTrace.preservesKnown hRight
  have hKnownL := hTrace.preservesKnown knownL
  let bad := bucket.roster.filter fun j => A.1 j < ((bucket.roster.card : ℝ) + 1) * target
  let enlarged := insert i bucket.roster
  have hEnlarged : enlarged.card = bucket.roster.card + 1 :=
    Finset.card_insert_of_notMem notMember
  have hEnlargedR : (enlarged.card : ℝ) = (bucket.roster.card : ℝ) + 1 := by exact_mod_cast hEnlarged
  have hOldQBound : (qualifying target profile a bucket).card ≤ bucket.roster.card :=
    Finset.card_filter_le _ _
  have hWaitingFits : (bucket.roster.card : ℝ) * target ≤ (profile i).value a bucket.right :=
    (mul_le_mul_of_nonneg_right (by linarith) hTarget.le).trans qualifies
  have hOldPotential : potential b target profile a [bucket] <
      2 * b * (bucket.roster.card + 1) := by
    simp only [potential, Nat.add_zero]
    rw [Nat.mul_succ]
    omega
  dsimp only
  unfold admit
  rw [IntervalProgram.run_bind]
  by_cases hBad : bad.Nonempty
  · let removed := bad.min' hBad
    let updated := insert i (bucket.roster.erase removed)
    let cell : CakeBucket n := ⟨bucket.right, updated⟩
    have hRemoved := Finset.mem_filter.mp (Finset.min'_mem bad hBad)
    have hOld : removed ∈ bucket.roster := hRemoved.1
    have hOldIns : removed ≠ i := fun he => notMember (he ▸ hOld)
    have hErase : (bucket.roster.erase removed).card + 1 = bucket.roster.card :=
      Finset.card_erase_add_one hOld
    have hCard : updated.card = bucket.roster.card := by
      unfold updated
      rw [Finset.card_insert_of_notMem (fun hi => notMember (Finset.mem_of_mem_erase hi)), hErase]
    have hUnqualified : removed ∉ qualifying target profile a bucket := by
      intro hm
      have hn := (Finset.mem_filter.mp hm).2
      have hlt := hRemoved.2
      rw [hMass removed hOld] at hlt
      exact hlt.not_ge hn
    have hOldFilter : i ∉ qualifying target profile a bucket :=
      fun h => notMember (Finset.mem_filter.mp h).1
    have hQ : qualifying target profile a cell = insert i (qualifying target profile a bucket) := by
      ext j
      by_cases hj : j = i
      · subst j
        have hQual : ((cell.roster.card : ℝ) + 1) * target ≤ (profile i).value a cell.right := by
          change ((updated.card : ℝ) + 1) * target ≤ _
          rw [hCard]
          exact qualifies
        simp [qualifying, cell, updated, hCard, qualifies]
      · by_cases hj' : j = removed
        · have hL : j ∉ qualifying target profile a cell := by
            intro hm
            have hR := (Finset.mem_filter.mp hm).1
            have : j ∈ insert i (bucket.roster.erase removed) := hR
            rcases Finset.mem_insert.mp this with he | he
            · exact hj he
            · exact (Finset.mem_erase.mp he).1 hj'
          have hR : j ∉ insert i (qualifying target profile a bucket) := by
            have hh : j ∉ qualifying target profile a bucket := hj' ▸ hUnqualified
            simp only [Finset.mem_insert, hj, false_or]
            exact hh
          simp [hL, hR]
        · simp [qualifying, cell, updated, hCard, hj, hj']
    have hQCard : (qualifying target profile a cell).card =
        (qualifying target profile a bucket).card + 1 := by
      rw [hQ, Finset.card_insert_of_notMem hOldFilter]
    have hFeasible :
        TargetFeasible .cake profile cell.roster (interval a cell) target := by
      intro j hj
      change (updated.card : ℝ) * target ≤ (profile j).value a bucket.right
      rw [hCard]
      have hMem : j ∈ insert i (bucket.roster.erase removed) := hj
      rcases Finset.mem_insert.mp hMem with rfl | hj
      · exact hWaitingFits
      · exact hOldFeasible j (Finset.mem_of_mem_erase hj)
    have hSane : Sane b target profile A.2 bucket.right a [cell] :=
      ⟨hSpan, hKnownR, by simpa [cell, hCard] using hOldSize, by simp [occupied], hFeasible, rfl⟩
    have hSub : occupied [cell] ⊆ enlarged := by
      simp only [occupied, Finset.union_empty]
      intro j hj
      have hMem : j ∈ insert i (bucket.roster.erase removed) := hj
      rcases Finset.mem_insert.mp hMem with he | he
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase he))
    rw [show bad = bucket.roster.filter
      (fun j => A.1 j < ((bucket.roster.card : ℝ) + 1) * target) from rfl] at hBad
    rw [dite_eq_left hBad]
    change _ ∧ _ ∧ Sane b target profile A.2 bucket.right a [cell] ∧
      occupied [cell] ⊆ enlarged ∧
      potential b target profile a [bucket] < potential b target profile a [cell] ∧
      (∀ g ∈ [cell], b ≤ bucket.roster.card ∨ 1 < [cell].length → b ≤ g.roster.card) ∧ _ ∧ _
    refine ⟨hTrace, List.cons_ne_nil _ _, hSane, hSub, ?_, ?_, ?_, ?_⟩
    · simp only [potential, Nat.add_zero, hQCard]
      have he : cell.roster.card = bucket.roster.card := hCard
      rw [he]
      omega
    · intro g hg hh
      have he : g = cell := List.mem_singleton.mp hg
      subst g
      simpa [cell, hCard] using hh
    · rw [show AddedCuts history
          ((IntervalProgram.done [cell]).run oracle A.2).2 = 0 from hC]
      exact Nat.zero_le _
    · exact hE.trans (by omega)
  · have hFeasible : TargetFeasible .cake profile enlarged (interval a bucket) target := by
      intro j hj
      change (enlarged.card : ℝ) * target ≤ (profile j).value a bucket.right
      rw [hEnlargedR]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact qualifies
      · by_contra! hlt
        exact hBad ⟨j, Finset.mem_filter.mpr ⟨hj, by rw [hMass j hj]; exact hlt⟩⟩
    rw [dite_eq_right hBad]
    by_cases hSplit : enlarged.card = 2 * b
    · have hSize : 2 ≤ enlarged.card := by omega
      rw [ite_eq_left hSplit, dite_eq_left hSize, IntervalProgram.run_bind]
      let B := (splitAtHalfMarks enlarged hSize (interval a bucket)).run oracle A.2
      obtain ⟨hTraceB, hx, hKx, hDisj, hUnion, hL, hR, hFeasL, hFeasR, hCB, hEB⟩ :=
        splitAtHalfMarks_spec enlarged hSize (interval a bucket) b hSplit target
          profile oracle legal A.2 hSpan hKnownL hKnownR hFeasible
      change PrefixTrace profile A.2 B.2 at hTraceB
      change B.1.left.card = b at hL
      change B.1.right.card = b at hR
      change B.1.left ∪ B.1.right = enlarged at hUnion
      change AddedEvals A.2 B.2 ≤ 4 * enlarged.card at hEB
      let left : CakeBucket n := ⟨B.1.atPoint, B.1.left⟩
      let right : CakeBucket n := ⟨bucket.right, B.1.right⟩
      change PrefixTrace profile history B.2 ∧ [left, right] ≠ [] ∧
        Sane b target profile B.2 bucket.right a [left, right] ∧
        occupied [left, right] ⊆ enlarged ∧
        potential b target profile a [bucket] < potential b target profile a [left, right] ∧
        (∀ g ∈ [left, right], b ≤ bucket.roster.card ∨ 1 < [left, right].length →
          b ≤ g.roster.card) ∧
        AddedCuts history B.2 ≤ 2 * b * ([left, right].length - 1) ∧
        AddedEvals history B.2 ≤ 12 * b
      refine ⟨hTrace.trans hTraceB, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change a ≤ B.1.atPoint ∧ BoundaryKnown B.2 B.1.atPoint ∧
          B.1.left.card < 2 * b ∧ Disjoint B.1.left (occupied [right]) ∧
          TargetFeasible .cake profile B.1.left (interval a left) target ∧
          Sane b target profile B.2 bucket.right B.1.atPoint [right]
        refine ⟨hx.1, hKx, by omega, ?_, hFeasL, hx.2, hTraceB.preservesKnown hKnownR,
          ?_, by simp [occupied], hFeasR, rfl⟩
        · simpa [occupied, right] using hDisj
        · change B.1.right.card < 2 * b
          omega
      · simp only [occupied, Finset.union_empty]
        change B.1.left ∪ B.1.right ⊆ enlarged
        rw [hUnion]
      · have hpotential : 2 * b * (bucket.roster.card + 1) ≤
            potential b target profile a [left, right] := by
          change B.1.left.card = b at hL
          change B.1.right.card = b at hR
          change enlarged.card = 2 * b at hSplit
          simp only [potential, left, right, hL, hR, Nat.add_zero]
          have he : bucket.roster.card + 1 = b + b := by omega
          rw [he, Nat.mul_add]
          omega
        exact hOldPotential.trans_le hpotential
      · intro g hg _
        rcases List.mem_cons.mp hg with rfl | hTail
        · exact hL.ge
        · have he : g = right := List.mem_singleton.mp hTail
          subst g
          exact hR.ge
      · rw [hTrace.addedCuts_trans hTraceB, hC, zero_add]
        simpa [hSplit] using hCB
      · rw [hTrace.addedEvals_trans hTraceB]
        omega
    · rw [ite_eq_right hSplit]
      let cell : CakeBucket n := ⟨bucket.right, enlarged⟩
      have hCeil : enlarged.card < 2 * b := by omega
      have hSane : Sane b target profile A.2 bucket.right a [cell] :=
        ⟨hSpan, hKnownR, hCeil, by simp [occupied], hFeasible, rfl⟩
      change PrefixTrace profile history A.2 ∧ [cell] ≠ [] ∧
        Sane b target profile A.2 bucket.right a [cell] ∧ occupied [cell] ⊆ enlarged ∧
        potential b target profile a [bucket] < potential b target profile a [cell] ∧
        (∀ g ∈ [cell], b ≤ bucket.roster.card ∨ 1 < [cell].length → b ≤ g.roster.card) ∧
        AddedCuts history A.2 ≤ 2 * b * ([cell].length - 1) ∧
        AddedEvals history A.2 ≤ 12 * b
      refine ⟨hTrace, List.cons_ne_nil _ _, hSane, by simp [occupied, cell], ?_, ?_,
        hC.le.trans (Nat.zero_le _), hE.trans (by omega)⟩
      · apply hOldPotential.trans_le
        simp [potential, cell, hEnlarged]
      · intro g hg hh
        have he : g = cell := List.mem_singleton.mp hg
        subst g
        have hSize := hh.resolve_right (by simp)
        change b ≤ enlarged.card
        omega


def boundary {n : ℕ} (a : Point) : List (CakeBucket n) → ℕ → Point
  | _, 0 => a
  | [], _ + 1 => a
  | cell :: rest, j + 1 => boundary cell.right rest j

def threshold {n : ℕ} (target : ℝ) (groups : List (CakeBucket n)) (j : ℕ) : ℝ :=
  ((groups.take j).map (fun g => ((g.roster.card : ℝ) + 1) * target)).sum

def select {n : ℕ} (i : Agent n) (target : ℝ) (a : Point)
    (groups : List (CakeBucket n)) : IntervalProgram n ℕ :=
  signSearchOn
    (fun j => (IntervalProgram.evalPrefix i (boundary a groups j)).bind fun f =>
      .done (f - threshold target groups j))
    (Nat.clog 2 groups.length) 0 groups.length

theorem sane_persistent {n : ℕ} {profile : NormalizedProfile n}
    {h g : DetHistory n} (trace : PrefixTrace profile h g) (b : ℕ) (target : ℝ)
    (z a : Point) (groups : List (CakeBucket n))
    (valid : Sane b target profile h z a groups) : Sane b target profile g z a groups := by
  induction groups generalizing a with
  | nil => exact valid
  | cons cell rest ih =>
    obtain ⟨hL, known, hSize, hDisj, hFeas, hTail⟩ := valid
    exact ⟨hL, trace.preservesKnown known, hSize, hDisj, hFeas, ih cell.right hTail⟩

theorem boundary_known {n : ℕ} {profile : NormalizedProfile n}
    {h : DetHistory n} {b : ℕ} {target : ℝ} {z a : Point} {groups : List (CakeBucket n)}
    (valid : Sane b target profile h z a groups) (known : BoundaryKnown h a) (j : ℕ) :
    BoundaryKnown h (boundary a groups j) := by
  induction groups generalizing a j with
  | nil => cases j <;> exact known
  | cons cell rest ih =>
    cases j with
    | zero => exact known
    | succ k => exact ih valid.2.2.2.2.2 valid.2.1 k

theorem boundary_end {n : ℕ} {profile : NormalizedProfile n}
    {h : DetHistory n} {b : ℕ} {target : ℝ} {z a : Point} {groups : List (CakeBucket n)}
    (valid : Sane b target profile h z a groups) : boundary a groups groups.length = z := by
  induction groups generalizing a with
  | nil => exact valid
  | cons cell rest ih => exact ih valid.2.2.2.2.2

theorem threshold_end {n : ℕ} {profile : NormalizedProfile n}
    {h : DetHistory n} {b : ℕ} {target : ℝ} {z a : Point} {groups : List (CakeBucket n)}
    (valid : Sane b target profile h z a groups) :
    threshold target groups groups.length = ((occupied groups).card + groups.length : ℕ) *
      target := by
  induction groups generalizing a with
  | nil => simp [threshold, occupied]
  | cons cell rest ih =>
    have hCard := Finset.card_union_of_disjoint valid.2.2.2.1
    have hTail := ih valid.2.2.2.2.2
    have h : threshold target (cell :: rest) (cell :: rest).length =
        ((cell.roster.card : ℝ) + 1) * target + threshold target rest rest.length := by
      simp [threshold]
    rw [h, hTail]
    simp only [occupied, hCard, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

def QualifiesAt {n : ℕ} (i : Agent n) (profile : NormalizedProfile n) (target : ℝ) :
    Point → List (CakeBucket n) → ℕ → Prop
  | _, [], _ => False
  | a, bucket :: _, 0 =>
    ((bucket.roster.card : ℝ) + 1) * target ≤ (profile i).value a bucket.right
  | _, bucket :: rest, j + 1 => QualifiesAt i profile target bucket.right rest j

private theorem qualifies_of_gap {n : ℕ} (i : Agent n) (profile : NormalizedProfile n)
    {h : DetHistory n} {b : ℕ} {target : ℝ} {z a : Point}
    {groups : List (CakeBucket n)} {j : ℕ} (hj : j < groups.length)
    (valid : Sane b target profile h z a groups)
    (hGap : threshold target groups (j + 1) - threshold target groups j ≤
      (profile i).value 0 (boundary a groups (j + 1)) -
        (profile i).value 0 (boundary a groups j)) :
    QualifiesAt i profile target a groups j := by
  induction groups generalizing a j with
  | nil => simp at hj
  | cons cell rest ih =>
    cases j with
    | zero =>
      simp only [threshold, List.take_zero, List.map_nil, List.sum_nil, List.take_succ_cons,
        List.map_cons, List.sum_cons, add_zero, sub_zero, boundary] at hGap
      change ((cell.roster.card : ℝ) + 1) * target ≤ (profile i).value a cell.right
      linarith only [hGap, (profile i).value_add a.2.1 valid.1]
    | succ j =>
      apply ih (by simpa using hj) valid.2.2.2.2.2
      simp only [boundary, threshold, List.take_succ_cons, List.map_cons, List.sum_cons] at hGap
      unfold threshold
      linarith only [hGap]

theorem select_spec {n : ℕ} (i : Agent n) (target : ℝ) (groups : List (CakeBucket n))
    (hGroups : groups ≠ []) (b : ℕ) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (h : DetHistory n) (valid : Sane b target profile h 1 0 groups)
    (hTotal : threshold target groups groups.length ≤ 1) :
    let result := (select i target 0 groups).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 < groups.length ∧
      QualifiesAt i profile target 0 groups result.1 ∧
      AddedCuts h result.2 ≤ 0 ∧ AddedEvals h result.2 ≤ Nat.clog 2 groups.length := by
  let actual (j : ℕ) := (profile i).value 0 (boundary 0 groups j) - threshold target groups j
  let query (j : ℕ) : IntervalProgram n ℝ :=
    (IntervalProgram.evalPrefix i (boundary 0 groups j)).bind fun f =>
      .done (f - threshold target groups j)
  let admit (g : DetHistory n) := Sane b target profile g 1 0 groups
  have hPrefix (j : ℕ) (_ : 0 ≤ j) (_ : j ≤ groups.length) (g : DetHistory n) (hg : admit g) :
      let result := (query j).run oracle g
      PrefixTrace profile g result.2 ∧ result.1 = actual j ∧
        AddedCuts g result.2 ≤ 0 ∧ AddedEvals g result.2 ≤ 1 := by
    obtain ⟨hTrace, hValue, hCuts, hEvals⟩ :=
      IntervalProgram.evalPrefix_spec profile oracle legal g i (boundary 0 groups j)
        (boundary_known hg (Or.inl rfl) j)
    dsimp [query]
    rw [IntervalProgram.run_bind]
    simp only [IntervalProgram.run]
    exact ⟨hTrace, congrArg (fun a : ℝ => a - threshold target groups j) hValue, hCuts.le, hEvals.le⟩
  have hLo : actual 0 ≤ 0 := by simp [actual, threshold, boundary]
  have hHi : 0 ≤ actual groups.length := by
    unfold actual
    rw [boundary_end valid]
    change 0 ≤ (profile i).value 0 1 - threshold target groups groups.length
    rw [Valuation.value_cake]
    exact sub_nonneg.mpr hTotal
  obtain ⟨hTrace, _, hIndex, hNeg, hPos, hCuts, hEvals⟩ :=
    signSearchOn_spec query profile oracle 0 groups.length (Nat.clog 2 groups.length)
      (by cases groups <;> simp_all)
      (by simpa using Nat.le_pow_clog (b := 2) (by decide) groups.length)
      actual hLo hHi admit (fun g g' t hg => sane_persistent t b target 1 0 groups hg)
      hPrefix h valid
  refine ⟨hTrace, hIndex, ?_, hCuts, hEvals⟩
  apply qualifies_of_gap i profile hIndex valid
  dsimp [actual] at hNeg hPos
  linarith only [hNeg, hPos]

def admitAt {n : ℕ} (b : ℕ) (target : ℝ) (i : Agent n) :
    Point → List (CakeBucket n) → ℕ → IntervalProgram n (List (CakeBucket n))
  | _, [], _ => .done []
  | a, cell :: rest, 0 =>
    (admit b target i a cell).bind fun cells => .done (cells ++ rest)
  | _, cell :: rest, j + 1 =>
    (admitAt b target i cell.right rest j).bind fun cells => .done (cell :: cells)

theorem occupied_append {n : ℕ} (a b : List (CakeBucket n)) :
    occupied (a ++ b) = occupied a ∪ occupied b := by
  induction a with
  | nil => simp [occupied]
  | cons g gs ih => simp [occupied, ih, Finset.union_assoc]

theorem sane_append {n : ℕ} {b : ℕ} {target : ℝ} {profile : NormalizedProfile n}
    {h : DetHistory n} {a m z : Point} {L R : List (CakeBucket n)}
    (hL : Sane b target profile h m a L) (hR : Sane b target profile h z m R)
    (hDisj : Disjoint (occupied L) (occupied R)) : Sane b target profile h z a (L ++ R) := by
  induction L generalizing a with
  | nil =>
    have he : a = m := hL
    simpa only [List.nil_append, he] using hR
  | cons c L ih =>
    obtain ⟨order, known, size, disj, hShare, hTail⟩ := hL
    have hDisj' : Disjoint (c.roster ∪ occupied L) (occupied R) := hDisj
    have hc := Finset.disjoint_union_left.mp hDisj'
    have hRest := ih hTail hc.2
    have hD : Disjoint c.roster (occupied (L ++ R)) := by
      rw [occupied_append]
      exact Finset.disjoint_union_right.mpr ⟨disj, hc.1⟩
    exact ⟨order, known, size, hD, hShare, hRest⟩

theorem potential_append {n : ℕ} {b : ℕ} {target : ℝ} {profile : NormalizedProfile n}
    {h : DetHistory n} {a m : Point} {L : List (CakeBucket n)}
    (hL : Sane b target profile h m a L) (R : List (CakeBucket n)) :
    potential b target profile a (L ++ R) =
      potential b target profile a L + potential b target profile m R := by
  induction L generalizing a with
  | nil =>
    have he : a = m := hL
    simp [potential, he]
  | cons c L ih =>
    simp only [List.cons_append, potential, ih hL.2.2.2.2.2, Nat.add_assoc]

def Mature {n : ℕ} (b : ℕ) (groups : List (CakeBucket n)) : Prop :=
  ∀ g ∈ groups, b ≤ g.roster.card

theorem admitAt_spec {n : ℕ} (b : ℕ) (hb : 0 < b) (target : ℝ) (ht : 0 < target)
    (i : Agent n) (a z : Point) (groups : List (CakeBucket n))
    (j : ℕ) (hIndex : j < groups.length) (hWait : i ∉ occupied groups)
    (profile : NormalizedProfile n) (hQual : QualifiesAt i profile target a groups j)
    (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (h : DetHistory n) (known : BoundaryKnown h a) (valid : Sane b target profile h z a groups) :
    let result := (admitAt b target i a groups j).run oracle h
    PrefixTrace profile h result.2 ∧ Sane b target profile result.2 z a result.1 ∧
      groups.length ≤ result.1.length ∧
      occupied result.1 ⊆ insert i (occupied groups) ∧
      potential b target profile a groups < potential b target profile a result.1 ∧
      (Mature b groups → Mature b result.1) ∧
      (LargeGroups b groups → LargeGroups b result.1) ∧
      AddedCuts h result.2 ≤ 2 * b * (result.1.length - groups.length) ∧
      AddedEvals h result.2 ≤ 12 * b := by
  classical
  induction groups generalizing a j h with
  | nil => simp at hIndex
  | cons cell rest ih =>
    obtain ⟨hm, hKnown, hSize, hDisj, hShare, tail⟩ := valid
    have hiNot : i ∉ cell.roster := fun hM => hWait (Finset.mem_union_left _ hM)
    have hiNot' : i ∉ occupied rest := fun hM => hWait (Finset.mem_union_right _ hM)
    cases j with
    | zero =>
      have single : Sane b target profile h cell.right a [cell] :=
        ⟨hm, hKnown, hSize, by simp [occupied], hShare, rfl⟩
      let A := (admit b target i a cell).run oracle h
      obtain ⟨hTrace, hNonempty, hSane, hSub, hPot, hNewSize, hCuts, hEvals⟩ :=
        admit_spec b hb target ht i a cell hiNot profile hQual oracle legal h known single
      change PrefixTrace profile h A.2 at hTrace
      change AddedCuts h A.2 ≤ 2 * b * (A.1.length - 1) at hCuts
      change AddedEvals h A.2 ≤ 12 * b at hEvals
      change Sane b target profile A.2 cell.right a A.1 at hSane
      have hTail := sane_persistent hTrace b target z cell.right rest tail
      have hJoinedDisj : Disjoint (occupied A.1) (occupied rest) := by
        apply Finset.disjoint_left.mpr
        intro j hj hk
        rcases Finset.mem_insert.mp (hSub hj) with he | he
        · exact hiNot' (he ▸ hk)
        · exact Finset.disjoint_left.mp hDisj he hk
      dsimp only
      rw [admitAt, IntervalProgram.run_bind]
      simp only [IntervalProgram.run]
      refine ⟨hTrace, sane_append hSane hTail hJoinedDisj, ?_, ?_, ?_, ?_, ?_, ?_, hEvals⟩
      · change A.1 ≠ [] at hNonempty
        have hPos : 0 < A.1.length := by
          cases he : A.1 with
          | nil => exact (hNonempty he).elim
          | cons => simp
        change (cell :: rest).length ≤ (A.1 ++ rest).length
        simp only [List.length_cons, List.length_append]
        omega
      · rw [occupied_append, occupied]
        intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · rcases Finset.mem_insert.mp (hSub hj) with he | ho
          · exact Finset.mem_insert.mpr (Or.inl he)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ ho))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ hj))
      · have hOld := potential_append single rest
        change potential b target profile a (cell :: rest) =
          potential b target profile a [cell] + potential b target profile cell.right rest at hOld
        have hNew := potential_append hSane rest
        rw [hOld, hNew]
        exact Nat.add_lt_add_right hPot _
      · intro hOld g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact hNewSize g hg (Or.inl (hOld cell (List.mem_cons_self ..)))
        · exact hOld g (List.mem_cons_of_mem _ hg)
      · intro hLarge hLength g hg
        by_cases hl : 1 < (cell :: rest).length
        · have hOld := hLarge hl
          rcases List.mem_append.mp hg with hg | hg
          · exact hNewSize g hg (Or.inl (hOld cell (List.mem_cons_self ..)))
          · exact hOld g (List.mem_cons_of_mem _ hg)
        · have hr : rest = [] := by cases rest <;> simp_all
          subst rest
          simp only [List.append_nil] at hLength hg
          exact hNewSize g hg (Or.inr hLength)
      · change AddedCuts h A.2 ≤ 2 * b * ((A.1 ++ rest).length - (cell :: rest).length)
        simpa only [List.length_cons, List.length_append,
          show A.1.length + rest.length - (rest.length + 1) = A.1.length - 1 by omega] using hCuts
    | succ j =>
      have hj : j < rest.length := by simpa using hIndex
      let A := (admitAt b target i cell.right rest j).run oracle h
      obtain ⟨hTrace, hSane, hLength, hSub, hPot, hMature, _, hCuts, hEvals⟩ :=
        ih cell.right j hj hiNot' hQual h hKnown tail
      change PrefixTrace profile h A.2 at hTrace
      change rest.length ≤ A.1.length at hLength
      change AddedCuts h A.2 ≤ 2 * b * (A.1.length - rest.length) at hCuts
      have hDisj' : Disjoint cell.roster (occupied A.1) := by
        refine Finset.disjoint_left.mpr fun j hj hk => ?_
        rcases Finset.mem_insert.mp (hSub hk) with he | hk
        · exact hiNot (he ▸ hj)
        · exact Finset.disjoint_left.mp hDisj hj hk
      dsimp only
      rw [admitAt, IntervalProgram.run_bind]
      simp only [IntervalProgram.run]
      refine ⟨hTrace, ⟨hm, hTrace.preservesKnown hKnown, hSize, hDisj', hShare, hSane⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, hEvals⟩
      · change (cell :: rest).length ≤ (cell :: A.1).length
        simpa only [List.length_cons] using Nat.succ_le_succ hLength
      · simp only [occupied]
        intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_left _ hj))
        · rcases Finset.mem_insert.mp (hSub hj) with he | he
          · exact Finset.mem_insert.mpr (Or.inl he)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union_right _ he))
      · simp only [potential]
        exact Nat.add_lt_add_left hPot _
      · intro hAll g hg
        rcases List.mem_cons.mp hg with he | hg
        · rw [he]
          exact hAll cell (List.mem_cons_self ..)
        · exact hMature (fun j hj => hAll j (List.mem_cons_of_mem _ hj)) g hg
      · intro hLarge _ g hg
        have hOld : 1 < (cell :: rest).length := by simp only [List.length_cons]; omega
        rcases List.mem_cons.mp hg with he | hg
        · rw [he]
          exact hLarge hOld cell (List.mem_cons_self ..)
        · exact hMature (fun j hj => hLarge hOld j (List.mem_cons_of_mem _ hj)) g hg
      · simpa only [List.length_cons, Nat.add_sub_add_right] using hCuts

theorem mature_card {n : ℕ} {b : ℕ} {target : ℝ} {profile : NormalizedProfile n}
    {h : DetHistory n} {z a : Point} {groups : List (CakeBucket n)}
    (valid : Sane b target profile h z a groups) (mature : Mature b groups) :
    b * groups.length ≤ (occupied groups).card := by
  induction groups generalizing a with
  | nil => simp [occupied]
  | cons g rest ih =>
    have hDisj : Disjoint g.roster (occupied rest) := valid.2.2.2.1
    have hHead := mature g (List.mem_cons_self ..)
    have hTail := ih valid.2.2.2.2.2 (fun g hg => mature g (List.mem_cons_of_mem _ hg))
    simp only [occupied, Finset.card_union_of_disjoint hDisj, List.length_cons, Nat.mul_succ]
    omega

theorem occupied_card_le {n : ℕ} (groups : List (CakeBucket n)) :
    (occupied groups).card ≤ n := by
  have h := Finset.card_le_card (Finset.subset_univ (occupied groups))
  simpa using h

theorem potential_le {n : ℕ} {b : ℕ} {target : ℝ} {profile : NormalizedProfile n}
    {h : DetHistory n} {z a : Point} {groups : List (CakeBucket n)}
    (valid : Sane b target profile h z a groups) :
    potential b target profile a groups ≤ (2 * b + 1) * (occupied groups).card := by
  induction groups generalizing a with
  | nil => simp [potential, occupied]
  | cons g rest ih =>
    have hDisj : Disjoint g.roster (occupied rest) := valid.2.2.2.1
    have hTail := ih valid.2.2.2.2.2
    have hQ : (qualifying target profile a g).card ≤ g.roster.card := Finset.card_filter_le _ _
    simp only [potential, occupied, Finset.card_union_of_disjoint hDisj, Nat.mul_add, Nat.add_mul,
      Nat.one_mul] at *
    omega

theorem groupCount_le {n : ℕ} (hn : 0 < n) {b : ℕ} (hb : 0 < b)
    {target : ℝ} {profile : NormalizedProfile n} {h : DetHistory n} {z a : Point}
    {groups : List (CakeBucket n)} (valid : Sane b target profile h z a groups)
    (large : LargeGroups b groups) : groups.length ≤ n := by
  by_cases hLarge : 1 < groups.length
  · have hCard := mature_card valid (large hLarge)
    exact (by simpa using Nat.mul_le_mul_right groups.length (Nat.succ_le_of_lt hb) :
      groups.length ≤ b * groups.length).trans (hCard.trans (occupied_card_le groups))
  · omega

theorem group_cut_count {n : ℕ} {b : ℕ} {target : ℝ} {profile : NormalizedProfile n}
    {h : DetHistory n} {z a : Point}
    {groups : List (CakeBucket n)} (valid : Sane b target profile h z a groups)
    (large : LargeGroups b groups) : 2 * b * (groups.length - 1) ≤ 2 * n := by
  by_cases hLarge : 1 < groups.length
  · have hBound := (mature_card valid (large hLarge)).trans (occupied_card_le groups)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2
      ((Nat.mul_le_mul_left b (Nat.sub_le _ _)).trans hBound)
  · have hZero : groups.length - 1 = 0 := by omega
    simp [hZero]

theorem threshold_budget {n : ℕ} {b : ℕ} (hb : 0 < b) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hSlack : ((b : ℝ) + 1) * (1 - ε) ≤ b)
    {profile : NormalizedProfile n} {h : DetHistory n}
    {groups : List (CakeBucket n)}
    (valid : Sane b ((1 - ε) / n) profile h 1 0 groups)
    (large : LargeGroups b groups) (hUnfilled : (occupied groups).card < n) :
    threshold ((1 - ε) / n) groups groups.length ≤ 1 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hPos : 0 ≤ (1 - ε) := (sub_pos.mpr hε₁).le
  have hLeOne : 1 - ε ≤ 1 := by linarith only [hε₀]
  rw [threshold_end valid, ← mul_div_assoc]
  apply (div_le_iff₀ hnR).mpr
  rw [one_mul]
  by_cases hLarge : 1 < groups.length
  · have hCard := mature_card valid (large hLarge)
    have hMany : (b : ℝ) * (groups.length : ℝ) ≤ (occupied groups).card := by exact_mod_cast hCard
    have hSlot : (occupied groups).card ≤ n := occupied_card_le groups
    have hSlotR : ((occupied groups).card : ℝ) ≤ n := by exact_mod_cast hSlot
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    apply (mul_le_mul_iff_right₀ hbR).mp
    have hStep : (b : ℝ) * ((occupied groups).card + groups.length : ℕ) ≤
        (b + 1 : ℝ) * (n : ℝ) := by
      rw [Nat.cast_add]
      have h := mul_le_mul_of_nonneg_left hSlotR (show 0 ≤ (b + 1 : ℝ) by positivity)
      linarith only [hMany, h]
    calc
      _ = ((b : ℝ) * ((occupied groups).card + groups.length : ℕ)) * (1 - ε) := by ring
      _ ≤ ((b + 1 : ℝ) * (n : ℝ)) * (1 - ε) := mul_le_mul_of_nonneg_right hStep hPos
      _ = (n : ℝ) * ((b + 1 : ℝ) * (1 - ε)) := by ring
      _ ≤ (n : ℝ) * b := mul_le_mul_of_nonneg_left hSlack hnR.le
      _ = _ := by ring
  · have hCount : (occupied groups).card + groups.length ≤ n := by omega
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hLeOne).trans (by exact_mod_cast hCount)

def enroll {n : ℕ} (b : ℕ) (target : ℝ) :
    ℕ → List (CakeBucket n) → IntervalProgram n (List (CakeBucket n))
  | 0, groups => .done groups
  | fuel + 1, groups => by
    classical
    let waiting := Finset.univ \ occupied groups
    exact if h : waiting.Nonempty then
      let i := waiting.min' h
      (select i target 0 groups).bind fun j =>
        (admitAt b target i 0 groups j).bind (enroll b target fuel)
    else .done groups

theorem enroll_spec {n : ℕ} (b : ℕ) (hb : 0 < b) (hn : 0 < n)
    (target : ℝ) (ht : 0 < target) (profile : NormalizedProfile n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (cap : ∀ (h : DetHistory n) (gs : List (CakeBucket n)),
      Sane b target profile h 1 0 gs → LargeGroups b gs → (occupied gs).card < n →
        threshold target gs gs.length ≤ 1)
    (fuel : ℕ) (groups : List (CakeBucket n)) (hGroups : groups ≠ [])
    (h : DetHistory n) (valid : Sane b target profile h 1 0 groups)
    (large : LargeGroups b groups) :
    let result := (enroll b target fuel groups).run oracle h
    PrefixTrace profile h result.2 ∧ Sane b target profile result.2 1 0 result.1 ∧
      groups.length ≤ result.1.length ∧ LargeGroups b result.1 ∧
      (occupied result.1 = Finset.univ ∨
        potential b target profile 0 groups + fuel ≤ potential b target profile 0 result.1) ∧
      AddedCuts h result.2 ≤ 2 * b * (result.1.length - groups.length) ∧
      AddedEvals h result.2 ≤ fuel * (Nat.clog 2 n + 12 * b) := by
  classical
  induction fuel generalizing groups h with
  | zero =>
    simp only [enroll, IntervalProgram.run, AddedCuts, AddedEvals,
      Nat.sub_self, zero_mul, mul_zero, Nat.add_zero]
    exact ⟨.nil _, valid, le_rfl, large, Or.inr le_rfl, le_rfl, le_rfl⟩
  | succ fuel ih =>
    let waiting := Finset.univ \ occupied groups
    dsimp only
    rw [enroll]
    by_cases hWait : waiting.Nonempty
    · rw [dite_eq_left hWait]
      let i := waiting.min' hWait
      have hi := (Finset.mem_sdiff.mp (Finset.min'_mem waiting hWait)).2
      have hUnfilled : (occupied groups).card < n := by
        have hNe : occupied groups ≠ Finset.univ := by
          intro he
          exact hi (he ▸ Finset.mem_univ i)
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hNe⟩)
      let A := (select i target 0 groups).run oracle h
      obtain ⟨hTrace, hIndex, hQ, hCut, hEval⟩ :=
        select_spec i target groups hGroups b profile oracle legal h valid
          (cap h groups valid large hUnfilled)
      change PrefixTrace profile h A.2 at hTrace
      change AddedCuts h A.2 ≤ 0 at hCut
      change AddedEvals h A.2 ≤ Nat.clog 2 groups.length at hEval
      let B := (admitAt b target i 0 groups A.1).run oracle A.2
      obtain ⟨hTraceB, hValidB, hMore, _, hPot, _, hLarge, hCutB, hEvalB⟩ :=
        admitAt_spec b hb target ht i 0 1 groups A.1 hIndex hi profile hQ oracle legal A.2
          (Or.inl rfl) (sane_persistent hTrace b target 1 0 groups valid)
      change PrefixTrace profile A.2 B.2 at hTraceB
      change groups.length ≤ B.1.length at hMore
      change AddedCuts A.2 B.2 ≤ 2 * b * (B.1.length - groups.length) at hCutB
      change AddedEvals A.2 B.2 ≤ 12 * b at hEvalB
      have hGroupsB : B.1 ≠ [] := by
        intro he
        rw [he] at hMore
        exact hGroups (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hMore))
      let F := (enroll b target fuel B.1).run oracle B.2
      obtain ⟨hTraceF, hValidF, hMoreF, hLargeF, hDone, hCutF, hEvalF⟩ :=
        ih B.1 hGroupsB B.2 hValidB (hLarge large)
      change PrefixTrace profile B.2 F.2 at hTraceF
      change B.1.length ≤ F.1.length at hMoreF
      change AddedCuts B.2 F.2 ≤ 2 * b * (F.1.length - B.1.length) at hCutF
      change AddedEvals B.2 F.2 ≤ fuel * (Nat.clog 2 n + 12 * b) at hEvalF
      rw [IntervalProgram.run_bind, IntervalProgram.run_bind]
      change PrefixTrace profile h F.2 ∧ Sane b target profile F.2 1 0 F.1 ∧
        groups.length ≤ F.1.length ∧ LargeGroups b F.1 ∧
        (occupied F.1 = Finset.univ ∨
          potential b target profile 0 groups + (fuel + 1) ≤ potential b target profile 0 F.1) ∧
        AddedCuts h F.2 ≤ 2 * b * (F.1.length - groups.length) ∧
        AddedEvals h F.2 ≤ (fuel + 1) * (Nat.clog 2 n + 12 * b)
      refine ⟨hTrace.trans (hTraceB.trans hTraceF), hValidF, hMore.trans hMoreF, hLargeF, ?_, ?_, ?_⟩
      · rcases hDone with hDone | hPotF
        · exact Or.inl hDone
        · show _ ∨ _
          refine Or.inr ?_
          change potential b target profile 0 groups < potential b target profile 0 B.1 at hPot
          change potential b target profile 0 B.1 + fuel ≤ potential b target profile 0 F.1 at hPotF
          omega
      · rw [hTrace.addedCuts_trans (hTraceB.trans hTraceF), hTraceB.addedCuts_trans hTraceF,
          Nat.eq_zero_of_le_zero hCut, zero_add]
        calc
          _ ≤ 2 * b * (B.1.length - groups.length) + 2 * b * (F.1.length - B.1.length) :=
            Nat.add_le_add hCutB hCutF
          _ = _ := by
            rw [← Nat.mul_add]
            congr 1
            omega
      · rw [hTrace.addedEvals_trans (hTraceB.trans hTraceF), hTraceB.addedEvals_trans hTraceF]
        have hEval' := hEval.trans (Nat.clog_mono_right 2 (groupCount_le hn hb valid large))
        rw [Nat.succ_mul]
        omega
    · rw [dite_eq_right hWait]
      have hFull : occupied groups = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        by_contra! hi
        exact hWait ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      simp only [IntervalProgram.run, AddedCuts, AddedEvals, Nat.sub_self, mul_zero]
      exact ⟨.nil _, valid, le_rfl, large, Or.inl hFull, le_rfl, Nat.zero_le _⟩

def completeLayout {n : ℕ} (target : ℝ) :
    Interval → List (CakeBucket n) → IntervalProgram n (Division n)
  | _, [] => .done ⟨0, Fin.elim0⟩
  | I, [cell] => completeTarget .cake cell.roster I target
  | I, cell :: next :: rest =>
    let parts := Fallback.splitInterval I cell.right
    (completeTarget .cake cell.roster parts.1 target).bind fun left =>
      (completeLayout target parts.2 (next :: rest)).bind fun right =>
        .done (Concatenation.append left right)

theorem completeLayout_spec {n : ℕ} (b : ℕ) (target : ℝ) (ht : 0 < target)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n)) (legal : oracle.Valid profile)
    (I : Interval) (groups : List (CakeBucket n)) (hGroups : groups ≠ [])
    (hNonempty : ∀ cell ∈ groups, cell.roster.Nonempty)
    (h : DetHistory n) (valid : Sane b target profile h I.2.1 I.1 groups)
    (knownL : BoundaryKnown h I.1) (knownR : BoundaryKnown h I.2.1) :
    let result := (completeLayout target I groups).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision (occupied groups) I result.1 ∧
      TargetMet .cake profile (occupied groups) result.1 target ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      AddedCuts h result.2 ≤ 2 * b * (occupied groups).card ∧
      AddedEvals h result.2 ≤ 4 * b * (occupied groups).card := by
  classical
  induction groups generalizing I h with
  | nil => exact (hGroups rfl).elim
  | cons cell rest ih =>
    obtain ⟨hL, hCutKnown, hSize, hDisj, hShare, hTail⟩ := valid
    have hCell := hNonempty cell (List.mem_cons_self ..)
    have hFit : cell.roster.card ^ 2 ≤ 2 * b * cell.roster.card := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hSize.le
    have hFitE : 2 * cell.roster.card ^ 2 ≤ 4 * b * cell.roster.card := by
      calc
        _ ≤ 2 * (2 * b * cell.roster.card) := Nat.mul_le_mul_left 2 hFit
        _ = _ := by ring
    cases rest with
    | nil =>
      have hx : cell.right = I.2.1 := hTail
      have hShare' : TargetFeasible .cake profile cell.roster I target := by
        intro i hi
        have h := hShare i hi
        change (cell.roster.card : ℝ) * target ≤ (profile i).value I.1 cell.right at h
        rwa [hx] at h
      obtain ⟨hTrace, hLocal, hFair, hEnds, hCuts, hEvals⟩ :=
        completeTarget_spec .cake cell.roster I target profile oracle legal h
          (hL.trans_eq hx) hCell ht hShare' knownL knownR
      simp only [completeLayout, occupied, Finset.union_empty]
      exact ⟨hTrace, hLocal, hFair, hEnds, hCuts.trans hFit, hEvals.trans hFitE⟩
    | cons next rest =>
      let tail := next :: rest
      have hOrder (a z : Point) (gs : List (CakeBucket n))
          (ht : Sane b target profile h z a gs) : a ≤ z := by
        induction gs generalizing a with
        | nil =>
          have he : a = z := ht
          exact he.le
        | cons g gs hInd => exact ht.1.trans (hInd g.right ht.2.2.2.2.2)
      have hDiv : cell.right ∈ Icc I.1 I.2.1 := ⟨hL, hOrder _ _ _ hTail⟩
      let L := (Fallback.splitInterval I cell.right).1
      let R := (Fallback.splitInterval I cell.right).2
      let A := (completeTarget .cake cell.roster L target).run oracle h
      obtain ⟨hTrace, hLocal, hFair, hEnds, hCuts, hEvals⟩ :=
        completeTarget_spec .cake cell.roster L target profile oracle legal h
          hL hCell ht hShare knownL hCutKnown
      change PrefixTrace profile h A.2 at hTrace
      let B := (completeLayout target R tail).run oracle A.2
      obtain ⟨hTraceB, hLocalB, hFairB, hEndsB, hCutsB, hEvalsB⟩ :=
        ih R (List.cons_ne_nil _ _) (fun g hg => hNonempty g (List.mem_cons_of_mem _ hg)) A.2
          (sane_persistent hTrace b target I.2.1 cell.right tail hTail)
          (hTrace.preservesKnown hCutKnown) (hTrace.preservesKnown knownR)
      change PrefixTrace profile A.2 B.2 at hTraceB
      have hSep := Fallback.splitInterval_spec I cell.right hDiv
      let Q := Concatenation.append A.1 B.1
      dsimp only
      rw [completeLayout, IntervalProgram.run_bind, IntervalProgram.run_bind]
      simp only [IntervalProgram.run]
      change PrefixTrace profile h B.2 ∧ LocalDivision (cell.roster ∪ occupied tail) I Q ∧
        TargetMet .cake profile (cell.roster ∪ occupied tail) Q target ∧
        (∀ j : Fin Q.1, BoundaryKnown B.2 (Q.2 j).2.1 ∧ BoundaryKnown B.2 (Q.2 j).2.2.1) ∧
        AddedCuts h B.2 ≤ 2 * b * (cell.roster ∪ occupied tail).card ∧
        AddedEvals h B.2 ≤ 4 * b * (cell.roster ∪ occupied tail).card
      refine ⟨hTrace.trans hTraceB, LocalDivision.append hLocal hLocalB hDisj hSep.1 hSep.2.1,
        ?_, ?_, ?_, ?_⟩
      · intro j hj
        change target ≤ (cakeProfile profile j).measure.real (Q.piece j)
        have hPiece : Q.piece j = A.1.piece j ∪ B.1.piece j := LocalDivision.append_piece _ _ _
        rcases Finset.mem_union.mp hj with ha | hb
        · rw [hPiece, LocalDivision.piece_empty_off_roster hLocalB
            (Finset.disjoint_left.mp hDisj ha), union_empty]
          exact hFair j ha
        · rw [hPiece, LocalDivision.piece_empty_off_roster hLocal
            (fun hh => Finset.disjoint_left.mp hDisj hh hb), empty_union]
          exact hFairB j hb
      · intro j
        induction j using Fin.addCases with
        | left j =>
          have ha := hEnds j
          change BoundaryKnown A.2 (A.1.2 j).2.1 ∧ BoundaryKnown A.2 (A.1.2 j).2.2.1 at ha
          have he : Q.2 (Fin.castAdd B.1.1 j) = A.1.2 j := Fin.append_left _ _ _
          rw [he]
          exact ⟨hTraceB.preservesKnown ha.1, hTraceB.preservesKnown ha.2⟩
        | right j =>
          have he : Q.2 (Fin.natAdd A.1.1 j) = B.1.2 j := Fin.append_right _ _ _
          rw [he]
          exact hEndsB j
      · rw [hTrace.addedCuts_trans hTraceB, Finset.card_union_of_disjoint hDisj, Nat.mul_add]
        exact Nat.add_le_add (hCuts.trans hFit) hCutsB
      · rw [hTrace.addedEvals_trans hTraceB, Finset.card_union_of_disjoint hDisj, Nat.mul_add]
        exact Nat.add_le_add (hEvals.trans hFitE) hEvalsB

end CakeBucket

def approximateCakeProgram (n bias : ℕ) (ε : ℝ) : IntervalProgram n (Division n) :=
  let target := (1 - ε) / (n : ℝ)
  (CakeBucket.enroll bias target ((2 * bias + 1) * n) [⟨1, ∅⟩]).bind
    (CakeBucket.completeLayout target (0, 1, true, true))

private theorem clog_le_two_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * (Real.log n / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  have hd : 1 ≤ Real.log n / Real.log 2 := (le_div_iff₀ hlog2).mpr (by simpa using hlog)
  by_cases hC : Nat.clog 2 n = 0
  · rw [hC, Nat.cast_zero]
    linarith only [hd]
  have hNat : 1 < n := by omega
  have hPow : (2 : ℕ) ^ (Nat.clog 2 n - 1) < n :=
    Nat.pow_pred_clog_lt_self (b := 2) (by decide) hNat
  have hPowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ n := by exact_mod_cast hPow.le
  have hScaled := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.clog 2 n - 1)) hPowR
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 n), Nat.cast_one] at hScaled
  have hd' := (le_div_iff₀ hlog2).mpr hScaled
  linarith only [hd, hd']

theorem approximate_cake_upper (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ApproximateUpper .cake ε := by
  classical
  let b : ℕ := ⌈1 / ε⌉₊
  have hCeil : 1 / ε ≤ (b : ℝ) := Nat.le_ceil _
  have hbR : 0 < (b : ℝ) := (div_pos (by norm_num) hε).trans_le hCeil
  have hb : 0 < b := by exact_mod_cast hbR
  have hSlack : ((b : ℝ) + 1) * (1 - ε) ≤ b := by
    have h := (div_le_iff₀ hε).mp hCeil
    linarith only [h, hε]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e : ℝ := (((2 * (b : ℝ) + 1) * (12 * (b : ℝ) + 2)) + 4 * (b : ℝ)) / Real.log 2
  refine ⟨2 + 2 * (b : ℝ), e, by positivity, by dsimp [e]; positivity, fun n hn => ?_⟩
  let t := (1 - ε) / (n : ℝ)
  let budget := (2 * b + 1) * n
  let I : Interval := (0, 1, true, true)
  let start : List (CakeBucket n) := [⟨1, ∅⟩]
  have hn₀ : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have ht : 0 < t := div_pos (sub_pos.mpr hε') hnR
  apply IntervalProgram.detUpper_of_spec (approximateCakeProgram n b ε)
    (fun _ => True) .cake ε true ((2 + 2 * (b : ℝ)) * n) (e * nLogN n)
  intro profile _ policy hPolicy
  let oracle := detOracle profile policy
  have hOracle : oracle.Valid profile := detOracle_valid profile policy hPolicy
  have hSane : CakeBucket.Sane b t profile [] 1 0 start := by
    refine ⟨zero_le_one, Or.inr (Or.inl rfl), by change 0 < 2 * b; omega,
      by simp [CakeBucket.occupied], ?_, rfl⟩
    intro i hi
    simp at hi
  have hLarge : CakeBucket.LargeGroups b start := by
    intro hm
    simp [start] at hm
  let A := (CakeBucket.enroll b t budget start).run oracle []
  obtain ⟨hTrace, hValid, hLength, hLargeA, hEnd, hCuts, hEvals⟩ :=
    CakeBucket.enroll_spec b hb hn₀ t ht profile oracle hOracle
      (fun _ _ valid large hUnfilled => CakeBucket.threshold_budget hb ε hε.le hε' hSlack
        valid large hUnfilled)
      budget start (List.cons_ne_nil _ _) [] hSane hLarge
  have hFull : CakeBucket.occupied A.1 = Finset.univ := by
    rcases hEnd with hEnd | hEnd
    · exact hEnd
    · by_contra hMissing
      have hSmaller : (CakeBucket.occupied A.1).card < n := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ _, hMissing⟩)
      have hMax := CakeBucket.potential_le hValid
      have hStart : CakeBucket.potential b t profile 0 start = 0 := by
        simp [start, CakeBucket.potential, CakeBucket.qualifying]
      rw [hStart, zero_add] at hEnd
      have hSmall := Nat.mul_lt_mul_of_pos_left hSmaller (by positivity : 0 < 2 * b + 1)
      exact hSmall.not_ge (hEnd.trans hMax)
  have hLen : 1 ≤ A.1.length := hLength
  have hGroups : A.1 ≠ [] := by intro he; rw [he, List.length_nil] at hLen; omega
  have hEach : ∀ cell ∈ A.1, (cell.roster).Nonempty := by
    intro cell hCell
    by_cases hMany : 1 < A.1.length
    · exact Finset.card_pos.mp (hb.trans_le (hLargeA hMany cell hCell))
    · obtain ⟨single, hSingle⟩ := List.length_eq_one_iff.mp (by omega : A.1.length = 1)
      have he : cell = single := by simpa [hSingle] using hCell
      have hAll : single.roster = Finset.univ := by
        simpa only [hSingle, CakeBucket.occupied, Finset.union_empty] using hFull
      rw [he, hAll]
      exact ⟨⟨0, hn₀⟩, Finset.mem_univ _⟩
  let B := (CakeBucket.completeLayout t I A.1).run oracle A.2
  obtain ⟨hTraceB, hLocal, hShare, hEnds, hCutsB, hEvalsB⟩ :=
    CakeBucket.completeLayout_spec b t ht profile oracle hOracle I A.1 hGroups hEach A.2 hValid
      (Or.inl rfl) (Or.inr (Or.inl rfl))
  change PrefixTrace profile [] A.2 at hTrace
  change PrefixTrace profile A.2 B.2 at hTraceB
  have hComplete : B.1.Complete := by
    intro x
    exact hLocal.2.2 x ⟨x.2.1, x.2.2⟩
  have hFair : ApproxProportional ε B.1 .cake profile := by
    intro i
    exact hShare i (hFull.symm ▸ Finset.mem_univ i)
  have hCutA : AddedCuts [] A.2 ≤ 2 * n := hCuts.trans (CakeBucket.group_cut_count hValid hLargeA)
  have hCard : (CakeBucket.occupied A.1).card = n := by simp [hFull]
  have hCutB : AddedCuts A.2 B.2 ≤ 2 * b * n := by simpa only [hCard] using hCutsB
  have hEvalsB' : AddedEvals A.2 B.2 ≤ 4 * b * n := by simpa only [hCard] using hEvalsB
  have hEvalA : AddedEvals [] A.2 ≤ (2 * b + 1) * n * (Nat.clog 2 n + 12 * b) := hEvals
  dsimp only
  unfold approximateCakeProgram
  rw [IntervalProgram.run_bind]
  refine ⟨hTrace.trans hTraceB, hComplete, hFair, fun _ => hLocal.1, hEnds, ?_, ?_⟩
  · change (AddedCuts [] B.2 : ℝ) ≤ (2 + 2 * (b : ℝ)) * n
    rw [hTrace.addedCuts_trans hTraceB]
    have h := Nat.add_le_add hCutA hCutB
    push_cast
    exact_mod_cast (show AddedCuts [] A.2 + AddedCuts A.2 B.2 ≤ (2 + 2 * b) * n by
      rw [Nat.add_mul]
      exact h)
  · change (AddedEvals [] B.2 : ℝ) ≤ e * nLogN n
    rw [hTrace.addedEvals_trans hTraceB]
    have h := Nat.add_le_add hEvalA hEvalsB'
    have h' : (AddedEvals [] A.2 : ℝ) + AddedEvals A.2 B.2 ≤
        (2 * (b : ℝ) + 1) * n * ((Nat.clog 2 n : ℝ) + 12 * (b : ℝ)) + 4 * (b : ℝ) * n := by
      exact_mod_cast h
    let L := Real.log n / Real.log 2
    have hL : 1 ≤ L := (le_div_iff₀ hlog2).mpr (by
      have hR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      simpa only [one_mul] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR)
    have hLog : (Nat.clog 2 n : ℝ) ≤ 2 * L := clog_le_two_log n hn
    have hBC : 0 ≤ (12 * (b : ℝ)) := by positivity
    have hsum : (Nat.clog 2 n : ℝ) + 12 * (b : ℝ) ≤ (12 * (b : ℝ) + 2) * L := by
      linarith only [hLog, mul_le_mul_of_nonneg_left hL hBC]
    have hComp : 4 * (b : ℝ) * n ≤ (4 * (b : ℝ) * n) * L :=
      le_mul_of_one_le_right (by positivity) hL
    push_cast
    calc
      _ ≤ (2 * (b : ℝ) + 1) * n * ((Nat.clog 2 n : ℝ) + 12 * (b : ℝ)) + 4 * (b : ℝ) * n := h'
      _ ≤ (2 * (b : ℝ) + 1) * n * ((12 * (b : ℝ) + 2) * L) + (4 * (b : ℝ) * n) * L :=
        add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hComp
      _ = e * nLogN n := by unfold e L nLogN; ring

end CutEvalTradeoff.Upper
