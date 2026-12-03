import FairDivision.Cake.Geometry.LocalDivision
import FairDivision.Cake.Algorithms.EvenPazInterval
import FairDivision.Cake.Geometry.PieceMass
import FairDivision.Cake.Protocol.IntervalProgram

/-! Bounded-roster completions for fixed common target shares. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake

open FairDivision.Cake MeasureTheory Set

/-- A common target can sustain the given roster on an interval. -/
def TargetFeasible {n : ℕ} (kind : Kind) (profile : RobertsonWebb.Profile (Agent n))
    (roster : Finset (Agent n)) (I : Interval) (target : ℝ) : Prop :=
  ∀ i ∈ roster,
    match kind with
    | .cake => (roster.card : ℝ) * target ≤ (profile i).value I.1 I.2.1
    | .burntCake => (profile i).value I.1 I.2.1 ≤ (roster.card : ℝ) * target

/-- A common target for each piece of the completed roster. -/
def TargetMet {n : ℕ} (kind : Kind) (profile : RobertsonWebb.Profile (Agent n))
    (roster : Finset (Agent n)) (D : Division n) (target : ℝ) : Prop :=
  ∀ i ∈ roster,
    match kind with
    | .cake => target ≤ ((profile i).toCakeMeasure).measure.real (D.piece i)
    | .burntCake => ((profile i).toCakeMeasure).measure.real (D.piece i) ≤ target

/-- A prefix whose mass is the requested amount capped by the local mass. -/
def clippedTargetMark {n : ℕ} (i : Agent n) (I : Interval) (target : ℝ) :
    IntervalProgram n Point :=
  (IntervalProgram.evalPrefix i I.1).bind fun a =>
    (IntervalProgram.evalPrefix i I.2.1).bind fun b =>
      if target < b - a then
        (IntervalProgram.cutPrefix i (a + target)).bind fun answer =>
          .done (answer.getD I.2.1)
      else .done I.2.1

theorem clippedTargetMark_spec {n : ℕ} (i : Agent n) (I : Interval) (target : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (hOracle : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hI : I.1 ≤ I.2.1) (hL : BoundaryKnown h I.1) (hR : BoundaryKnown h I.2.1)
    (hTarget : 0 < target) :
    let result := (clippedTargetMark i I target).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
      (profile i).value I.1 result.1 = min target ((profile i).value I.1 I.2.1) ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧
      AddedEvals h result.2 ≤ 2 := by
  let left := I.1
  let right := I.2.1
  let L := (IntervalProgram.evalPrefix i left).run oracle h
  let R := (IntervalProgram.evalPrefix i right).run oracle L.2
  obtain ⟨hTraceL, hValL, hCutL, hEvalL⟩ :=
    IntervalProgram.evalPrefix_spec profile oracle hOracle h i left hL
  obtain ⟨hTraceR, hValR, hCutR, hEvalR⟩ :=
    IntervalProgram.evalPrefix_spec profile oracle hOracle L.2 i right (hTraceL.preservesKnown hR)
  change PrefixTrace profile h L.2 at hTraceL
  change PrefixTrace profile L.2 R.2 at hTraceR
  have hBoth := hTraceL.trans hTraceR
  have hC : AddedCuts h R.2 = 0 := by rw [hTraceL.addedCuts_trans hTraceR, hCutL, hCutR]
  have hE : AddedEvals h R.2 = 2 := by rw [hTraceL.addedEvals_trans hTraceR, hEvalL, hEvalR]
  have hValL' : L.1 = (profile i).value 0 left := hValL
  have hValR' : R.1 = (profile i).value 0 right := hValR
  have hMass : R.1 - L.1 = (profile i).value left right := by
    rw [hValR', hValL']
    linarith only [(profile i).value_add left.2.1 hI]
  dsimp only
  unfold clippedTargetMark
  rw [IntervalProgram.run_bind, IntervalProgram.run_bind]
  change let result := (if target < R.1 - L.1 then
      (IntervalProgram.cutPrefix i (L.1 + target)).bind (fun answer => .done (answer.getD right))
    else .done right).run oracle R.2
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc left right ∧
      (profile i).value left result.1 = min target ((profile i).value left right) ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 ≤ 1 ∧ AddedEvals h result.2 ≤ 2
  by_cases hlt : target < R.1 - L.1
  · dsimp only
    rw [ite_eq_left hlt, IntervalProgram.run_bind]
    let amount := L.1 + target
    have hAmount₀ : 0 ≤ amount := by
      dsimp [amount]
      rw [hValL']
      exact add_nonneg ((profile i).value_nonneg _ _) hTarget.le
    have hAmountR : amount < (profile i).value 0 right := by
      change L.1 + target < _
      rw [← hValR']
      linarith only [hlt]
    have hAmount₁ : amount ≤ (profile i).value 0 1 :=
      hAmountR.le.trans ((profile i).value_mono le_rfl right.2.2)
    have hFeasible := (RobertsonWebb.Query.cut_feasible_iff profile i 0 amount).mpr
      ⟨hAmount₀, hAmount₁⟩
    obtain ⟨hTraceM, hCutM, hEvalM, x, hAns, hKnown, hAnswer⟩ :=
      IntervalProgram.cutPrefix_spec profile oracle hOracle R.2 i amount hFeasible
    let M := (IntervalProgram.cutPrefix i amount).run oracle R.2
    change PrefixTrace profile R.2 M.2 at hTraceM
    change M.1 = some x at hAns
    change PrefixTrace profile h M.2 ∧ M.1.getD right ∈ Icc left right ∧
      (profile i).value left (M.1.getD right) = min target ((profile i).value left right) ∧
      BoundaryKnown M.2 (M.1.getD right) ∧ AddedCuts h M.2 ≤ 1 ∧ AddedEvals h M.2 ≤ 2
    rw [hAns]
    simp only [Option.getD_some]
    have hx : (profile i).value 0 x = amount := hAnswer.2
    have hxL : left ≤ x := by
      by_contra! hPast
      have hm := (profile i).value_mono (innerLeft := 0) le_rfl hPast.le
      change (profile i).value 0 x ≤ (profile i).value 0 left at hm
      rw [hx, ← hValL'] at hm
      change L.1 + target ≤ L.1 at hm
      linarith only [hm, hTarget]
    have hxR : x ≤ right := by
      by_contra! hPast
      have hm := (profile i).value_mono (innerLeft := 0) le_rfl hPast.le
      change (profile i).value 0 right ≤ (profile i).value 0 x at hm
      rw [hx] at hm
      exact hAmountR.not_ge hm
    refine ⟨hBoth.trans hTraceM, ⟨hxL, hxR⟩, ?_, hKnown, ?_, ?_⟩
    · rw [min_eq_left (hMass ▸ hlt.le)]
      have hv := (profile i).value_add left.2.1 hxL
      rw [hx, ← hValL'] at hv
      change L.1 + (profile i).value left x = L.1 + target at hv
      linarith only [hv]
    · rw [hBoth.addedCuts_trans hTraceM, hC, hCutM]
    · rw [hBoth.addedEvals_trans hTraceM, hE, hEvalM]
  · dsimp only
    rw [ite_eq_right hlt]
    simp only [IntervalProgram.run]
    exact ⟨hBoth, ⟨hI, le_rfl⟩, (min_eq_right (hMass ▸ not_lt.mp hlt)).symm,
      hBoth.preservesKnown hR, hC.le.trans (by norm_num), hE.le⟩

private def PreferredMark {n : ℕ} (kind : Kind) (marks : Agent n → Point) (i j : Agent n) : Prop :=
  match kind with
  | .cake => marks i ≤ marks j
  | .burntCake => marks j ≤ marks i

private theorem exists_preferredMark {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (h : roster.Nonempty) (marks : Agent n → Point) :
    ∃ i ∈ roster, ∀ j ∈ roster, PreferredMark kind marks i j := by
  classical
  let S := roster.image marks
  have hS : S.Nonempty := h.image marks
  cases kind with
  | cake =>
    obtain ⟨i, hi, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    exact ⟨i, hi, fun j hj => hmin.le.trans (Finset.min'_le S _ (Finset.mem_image_of_mem _ hj))⟩
  | burntCake =>
    obtain ⟨i, hi, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    exact ⟨i, hi, fun j hj => (Finset.le_max' S _ (Finset.mem_image_of_mem _ hj)).trans hmax.ge⟩

private def preferredOwner {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (h : roster.Nonempty) (marks : Agent n → Point) : Agent n :=
  Classical.choose (exists_preferredMark kind roster h marks)

private theorem preferredOwner_spec {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (h : roster.Nonempty) (marks : Agent n → Point) :
    preferredOwner kind roster h marks ∈ roster ∧
      ∀ j ∈ roster, PreferredMark kind marks (preferredOwner kind roster h marks) j :=
  Classical.choose_spec (exists_preferredMark kind roster h marks)

private def completeTargetOn {n : ℕ} (kind : Kind) (target : ℝ) :
    ℕ → Finset (Agent n) → Interval → IntervalProgram n (Division n)
  | 0, _, _ => .done ⟨0, Fin.elim0⟩
  | fuel + 1, roster, I => by
    classical
    exact if h : roster.Nonempty then
      if roster.card = 1 then .done (LocalDivision.singleton (roster.min' h) I)
      else
        (IntervalProgram.queryAgents (fun i => clippedTargetMark i I target)
          (roster.sort (· ≤ ·)) (fun _ => I.1)).bind fun marks =>
            let i := preferredOwner kind roster h marks
            let split := Fallback.splitInterval I (marks i)
            (completeTargetOn kind target fuel (roster.erase i) split.2).bind fun rest =>
              .done (Concatenation.append (LocalDivision.singleton i split.1) rest)
    else .done ⟨0, Fin.elim0⟩

/-- Finish a bounded group by repeatedly taking an extremal clipped mark. -/
def completeTarget {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (I : Interval) (target : ℝ) : IntervalProgram n (Division n) :=
  completeTargetOn kind target roster.card roster I

private theorem interval_mass_eq_value {n : ℕ} (profile : RobertsonWebb.Profile (Agent n))
    (i : Agent n) (I : Interval) :
    ((profile i).toCakeMeasure).measure.real I.points = (profile i).value I.1 I.2.1 := by
  rw [Valuation.value_coe_eq_eval]
  exact PieceMass.interval_measure_eval I _

private theorem completeTargetOn_spec {n : ℕ} (kind : Kind) (target : ℝ)
    (hTarget : 0 < target) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (hOracle : oracle.Valid profile)
    (fuel : ℕ) (roster : Finset (Agent n)) (hFuel : roster.card ≤ fuel)
    (hRoster : roster.Nonempty) (I : Interval) (hI : I.1 ≤ I.2.1)
    (hFeasible : TargetFeasible kind profile roster I target)
    (h : RobertsonWebb.History (Agent n)) (hL : BoundaryKnown h I.1) (hR : BoundaryKnown h I.2.1) :
    let result := (completeTargetOn kind target fuel roster I).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision roster I result.1 ∧
      TargetMet kind profile roster result.1 target ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      AddedCuts h result.2 ≤ roster.card ^ 2 ∧ AddedEvals h result.2 ≤ 2 * roster.card ^ 2 := by
  classical
  induction fuel generalizing roster I h with
  | zero =>
    have hNonzero := Finset.card_pos.mpr hRoster
    omega
  | succ fuel ih =>
    have hNonzero := Finset.card_pos.mpr hRoster
    by_cases hOne : roster.card = 1
    · let owner := roster.min' hRoster
      have hOwner : owner ∈ roster := Finset.min'_mem roster hRoster
      have hSingleton : roster = {owner} :=
        (Finset.card_eq_one.mp hOne).elim fun k hk => by
          have he : owner = k := by simpa [hk] using hOwner
          simpa [he] using hk
      dsimp only
      rw [completeTargetOn.eq_2, dite_eq_left hRoster, ite_eq_left hOne]
      simp only [IntervalProgram.run]
      have hLocal := Eq.mp
        (congrArg (fun r => LocalDivision r I (LocalDivision.singleton owner I)) hSingleton.symm)
        (LocalDivision.singleton_spec owner I)
      refine ⟨.nil _, hLocal, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have he : i = owner := by simpa [hSingleton] using hi
        subst i
        have hf := hFeasible owner hOwner
        rw [LocalDivision.singleton_piece, ite_eq_left rfl, interval_mass_eq_value]
        cases kind <;> simpa [hOne] using hf
      · intro _
        exact ⟨hL, hR⟩
      · simp [AddedCuts]
      · simp [AddedEvals]
    · let agents := roster.sort (· ≤ ·)
      let check (i : Agent n) (x : Point) (g : RobertsonWebb.History (Agent n)) :=
        x ∈ Icc I.1 I.2.1 ∧ (profile i).value I.1 x = min target ((profile i).value I.1 I.2.1) ∧
          BoundaryKnown g x
      let start (g : RobertsonWebb.History (Agent n)) := BoundaryKnown g I.1 ∧ BoundaryKnown g I.2.1
      let Q := IntervalProgram.queryAgents (fun i => clippedTargetMark i I target) agents (fun _ => I.1)
      let A := Q.run oracle h
      have hQuery (i : Agent n) (_ : i ∈ agents) (g : RobertsonWebb.History (Agent n)) (hg : start g) :
          let r := (clippedTargetMark i I target).run oracle g
          PrefixTrace profile g r.2 ∧ check i r.1 r.2 ∧
            AddedCuts g r.2 ≤ 1 ∧ AddedEvals g r.2 ≤ 2 := by
        obtain ⟨ht, hm, hv, hk, hC, hE⟩ :=
          clippedTargetMark_spec i I target profile oracle hOracle g hI hg.1 hg.2 hTarget
        exact ⟨ht, ⟨hm, hv, hk⟩, hC, hE⟩
      obtain ⟨hTrace, hMarks, _, hC, hE⟩ := IntervalProgram.queryAgents_spec oracle
        (fun i => clippedTargetMark i I target) check 1 2 agents start
        (fun _ _ hg hs => ⟨hg.preservesKnown hs.1, hg.preservesKnown hs.2⟩)
        (fun _ _ _ _ hg hc => ⟨hc.1, hc.2.1, hg.preservesKnown hc.2.2⟩)
        hQuery (fun _ => I.1) h ⟨hL, hR⟩
      change PrefixTrace profile h A.2 at hTrace
      change AddedCuts h A.2 ≤ _ at hC
      change AddedEvals h A.2 ≤ _ at hE
      have hLen : agents.length = roster.card := Finset.length_sort _
      let owner := preferredOwner kind roster hRoster A.1
      obtain ⟨hOwner, hOpt⟩ := preferredOwner_spec kind roster hRoster A.1
      let x := A.1 owner
      have hMark (i : Agent n) (hi : i ∈ roster) : check i (A.1 i) A.2 :=
        hMarks i (by simpa [agents] using hi)
      have hX : x ∈ Icc I.1 I.2.1 := (hMark owner hOwner).1
      have hKx : BoundaryKnown A.2 x := (hMark owner hOwner).2.2
      let L := (Fallback.splitInterval I x).1
      let R := (Fallback.splitInterval I x).2
      let remaining := roster.erase owner
      have hRem : remaining.card + 1 = roster.card := Finset.card_erase_add_one hOwner
      have hRemPos : remaining.Nonempty := Finset.card_pos.mp (by omega)
      have hRemFuel : remaining.card ≤ fuel := by omega
      have hTargetLeft :
          TargetMet kind profile {owner} (LocalDivision.singleton owner L) target := by
        intro j hj
        have he : j = owner := by simpa using hj
        subst j
        rw [LocalDivision.singleton_piece, ite_eq_left rfl, interval_mass_eq_value]
        cases kind with
        | cake =>
          change target ≤ (profile owner).value I.1 x
          rw [(hMark owner hOwner).2.1]
          have hf := hFeasible owner hOwner
          have hKR : (1 : ℝ) ≤ roster.card := by exact_mod_cast hNonzero
          have h := mul_le_mul_of_nonneg_right hKR hTarget.le
          exact le_min le_rfl (by linarith only [hf, h])
        | burntCake =>
          change (profile owner).value I.1 x ≤ target
          rw [(hMark owner hOwner).2.1]
          exact min_le_left _ _
      have hRemaining : TargetFeasible kind profile remaining R target := by
        intro j hj
        obtain ⟨_, hj'⟩ := Finset.mem_erase.mp hj
        have hWhole := hFeasible j hj'
        obtain ⟨hjX, hjV, _⟩ := hMark j hj'
        have hSum := (profile j).value_add hX.1 hX.2
        have hCards : (remaining.card : ℝ) + 1 = roster.card := by exact_mod_cast hRem
        have hCards' := congrArg (fun u : ℝ => u * target) hCards
        cases kind with
        | cake =>
          have hOrd : x ≤ A.1 j := hOpt j hj'
          have hConsumed : (profile j).value I.1 x ≤ target :=
            ((profile j).value_mono le_rfl hOrd).trans (hjV ▸ min_le_left _ _)
          change (remaining.card : ℝ) * target ≤ (profile j).value x I.2.1
          change (roster.card : ℝ) * target ≤ (profile j).value I.1 I.2.1 at hWhole
          nlinarith only [hConsumed, hSum, hWhole, hCards']
        | burntCake =>
          have hOrd : A.1 j ≤ x := hOpt j hj'
          have hConsumed : min target ((profile j).value I.1 I.2.1) ≤ (profile j).value I.1 x :=
            (hjV.symm ▸ (profile j).value_mono le_rfl hOrd)
          change (profile j).value x I.2.1 ≤ (remaining.card : ℝ) * target
          change (profile j).value I.1 I.2.1 ≤ (roster.card : ℝ) * target at hWhole
          by_cases hd : target ≤ (profile j).value I.1 I.2.1
          · rw [min_eq_left hd] at hConsumed
            nlinarith only [hConsumed, hSum, hWhole, hCards']
          · rw [min_eq_right (not_le.mp hd).le] at hConsumed
            have hCost : (profile j).value x I.2.1 ≤ 0 := by linarith only [hConsumed, hSum]
            exact hCost.trans (mul_nonneg (Nat.cast_nonneg _) hTarget.le)
      let B := (completeTargetOn kind target fuel remaining R).run oracle A.2
      obtain ⟨hTraceB, hLocalB, hFairB, hEndsB, hCutB, hEvalB⟩ :=
        ih remaining hRemFuel hRemPos R hX.2 hRemaining A.2 hKx (hTrace.preservesKnown hR)
      change PrefixTrace profile A.2 B.2 at hTraceB
      have hLeft := LocalDivision.singleton_spec owner L
      have hSplit := Fallback.splitInterval_spec I x hX
      have hUnion : {owner} ∪ remaining = roster := by
        change insert owner (roster.erase owner) = roster
        exact Finset.insert_erase hOwner
      have hDisj : Disjoint ({owner} : Finset (Agent n)) remaining := by simp [remaining]
      have hLocal := LocalDivision.append hLeft hLocalB hDisj hSplit.1 hSplit.2.1
      dsimp only
      rw [completeTargetOn.eq_2, dite_eq_left hRoster, ite_eq_right hOne, IntervalProgram.run_bind,
        IntervalProgram.run_bind]
      change PrefixTrace profile h B.2 ∧
        LocalDivision roster I (Concatenation.append (LocalDivision.singleton owner L) B.1) ∧
        TargetMet kind profile roster (Concatenation.append (LocalDivision.singleton owner L) B.1)
          target ∧ _ ∧ AddedCuts h B.2 ≤ roster.card ^ 2 ∧ AddedEvals h B.2 ≤ 2 * roster.card ^ 2
      refine ⟨hTrace.trans hTraceB, hUnion ▸ hLocal, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have he := LocalDivision.append_piece (LocalDivision.singleton owner L) B.1 j
        by_cases ho : j = owner
        · subst j
          have hEmpty := LocalDivision.piece_empty_off_roster hLocalB (by simp [remaining] :
            owner ∉ remaining)
          have hUse := hTargetLeft owner (by simp)
          rw [hEmpty, union_empty] at he
          cases kind <;> simpa only [he] using hUse
        · have hLeftEmpty := LocalDivision.piece_empty_off_roster hLeft (by simpa using ho)
          have hUse := hFairB j (Finset.mem_erase.mpr ⟨ho, hj⟩)
          rw [hLeftEmpty, empty_union] at he
          cases kind <;> simpa only [he] using hUse
      · let Q := Concatenation.append (LocalDivision.singleton owner L) B.1
        change ∀ j : Fin Q.1, BoundaryKnown B.2 (Q.2 j).2.1 ∧ BoundaryKnown B.2 (Q.2 j).2.2.1
        intro j
        change Fin (1 + B.1.1) at j
        induction j using Fin.addCases with
        | left j =>
          have hKnown : BoundaryKnown B.2 I.1 ∧ BoundaryKnown B.2 x :=
            ⟨(hTrace.trans hTraceB).preservesKnown hL, hTraceB.preservesKnown hKx⟩
          simpa [Q, Concatenation.append, LocalDivision.singleton, L, Fallback.splitInterval] using hKnown
        | right j =>
          have he := Fin.append_right (m := 1) (LocalDivision.singleton owner L).2 B.1.2 j
          change Q.2 (Fin.natAdd 1 j) = B.1.2 j at he
          rw [he]
          exact hEndsB j
      · rw [hTrace.addedCuts_trans hTraceB]
        rw [hLen, Nat.mul_one] at hC
        nlinarith only [hC, hCutB, hRem]
      · rw [hTrace.addedEvals_trans hTraceB]
        rw [hLen] at hE
        nlinarith only [hE, hEvalB, hRem]

theorem completeTarget_spec {n : ℕ} (kind : Kind) (roster : Finset (Agent n))
    (I : Interval) (target : ℝ) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (hOracle : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (hI : I.1 ≤ I.2.1) (hRoster : roster.Nonempty) (hTarget : 0 < target)
    (hFeasible : TargetFeasible kind profile roster I target)
    (hL : BoundaryKnown h I.1) (hR : BoundaryKnown h I.2.1) :
    let result := (completeTarget kind roster I target).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision roster I result.1 ∧
      TargetMet kind profile roster result.1 target ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      AddedCuts h result.2 ≤ roster.card ^ 2 ∧ AddedEvals h result.2 ≤ 2 * roster.card ^ 2 :=
  completeTargetOn_spec kind target hTarget profile oracle hOracle roster.card roster le_rfl
    hRoster I hI hFeasible h hL hR

end FairDivision.Cake
