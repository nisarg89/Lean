import CutEvalTradeoff.Upper.BurntPhase

/-! Assign the set-aside cells and splice the recursive allocations. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set

def renderRouting {n : ℕ} (finish : BurntCell n → IntervalProgram n (Division n)) :
    BurntLayout n → List (Agent n) → IntervalProgram n (Division n)
  | .kept c, _ => finish c
  | .setAside c, owner :: _ => .done (LocalDivision.singleton owner c.interval)
  | .setAside _, [] => .done ⟨0, Fin.elim0⟩
  | .branch _ _ L R, reserved =>
    (renderRouting finish L (reserved.take L.asideCount)).bind fun DL =>
      (renderRouting finish R (reserved.drop L.asideCount)).bind fun DR =>
        .done (Concatenation.append DL DR)

theorem renderRouting_spec {n : ℕ} (finish : BurntCell n → IntervalProgram n (Division n))
    (reserved : Finset (Agent n)) (threshold : ℕ) (asideCap keepCap globalTarget : ℝ)
    (hCap : asideCap ≤ globalTarget) (hTarget : 0 ≤ globalTarget)
    (cutRate evalRate : ℝ) (hCutRate : 0 ≤ cutRate) (hEvalRate : 0 ≤ evalRate)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (hFinish : ∀ (job : BurntCell n) (h : DetHistory n),
      job.Valid profile h → job.roster.card ≤ threshold → job.allowance ≤ keepCap →
      let result := (finish job).run oracle h
      PrefixTrace profile h result.2 ∧ LocalDivision job.roster job.interval result.1 ∧
        TargetMet .burntCake profile job.roster result.1 globalTarget ∧
        (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
          BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
        (AddedCuts h result.2 : ℝ) ≤ cutRate * job.roster.card ∧
        (AddedEvals h result.2 : ℝ) ≤ evalRate * job.roster.card)
    (tree : BurntLayout n) (assigned : List (Agent n)) (hLen : assigned.length = tree.asideCount)
    (hNoDup : assigned.Nodup) (hSubset : assigned.toFinset ⊆ reserved)
    (hDisjoint : Disjoint tree.cell.roster assigned.toFinset)
    (h : DetHistory n) (valid : tree.Valid profile h reserved threshold asideCap keepCap) :
    let result := (renderRouting finish tree assigned).run oracle h
    PrefixTrace profile h result.2 ∧
      LocalDivision (tree.cell.roster ∪ assigned.toFinset) tree.cell.interval result.1 ∧
      TargetMet .burntCake profile (tree.cell.roster ∪ assigned.toFinset) result.1 globalTarget ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      (AddedCuts h result.2 : ℝ) ≤ cutRate * tree.cell.roster.card ∧
      (AddedEvals h result.2 : ℝ) ≤ evalRate * tree.cell.roster.card := by
  classical
  induction tree generalizing assigned h with
  | kept c =>
    have he : assigned = [] := List.length_eq_zero_iff.mp hLen
    subst assigned
    obtain ⟨hc, hSize, hKeep⟩ := valid
    simpa only [renderRouting, BurntLayout.cell, List.toFinset_nil, Finset.union_empty] using
      hFinish c h hc hSize hKeep
  | setAside c =>
    cases assigned with
    | nil => simp [BurntLayout.asideCount] at hLen
    | cons i tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (by
        have hh : tail.length + 1 = 1 := hLen
        omega)
      subst tail
      obtain ⟨hJob, hSize, hCost⟩ := valid
      have hi : i ∈ reserved := hSubset (by simp)
      have hiCost : (profile i).value c.interval.1 c.interval.2.1 ≤ globalTarget :=
        (Finset.single_le_sum (fun j _ => (profile j).value_nonneg _ _) hi).trans
          (hCost.trans hCap)
      have hLocal0 := LocalDivision.singleton_spec i c.interval
      have hLocal : LocalDivision (c.roster ∪ {i}) c.interval
          (LocalDivision.singleton i c.interval) := by
        refine ⟨hLocal0.1, fun j => ⟨Finset.mem_union_right _ (hLocal0.2.1 j).1,
          (hLocal0.2.1 j).2⟩, hLocal0.2.2⟩
      simp only [renderRouting, BurntLayout.cell, IntervalProgram.run, List.toFinset_cons,
        List.toFinset_nil,
        AddedCuts, AddedEvals, Nat.sub_self, Nat.cast_zero]
      refine ⟨.nil _, hLocal, ?_, fun _ => ⟨hJob.2.2.2.1, hJob.2.2.2.2.1⟩,
        mul_nonneg hCutRate (Nat.cast_nonneg _), mul_nonneg hEvalRate (Nat.cast_nonneg _)⟩
      intro j _
      by_cases he : j = i
      · subst j
        change (cakeProfile profile i).measure.real ((LocalDivision.singleton i c.interval).piece i) ≤
          globalTarget
        rw [LocalDivision.singleton_piece, ite_eq_left rfl, PieceMass.interval_measure_eval]
        rw [Valuation.value_coe_eq_eval] at hiCost
        exact hiCost
      · change (cakeProfile profile j).measure.real ((LocalDivision.singleton i c.interval).piece j) ≤
          globalTarget
        rw [LocalDivision.singleton_piece, ite_eq_right (Ne.symm he), measureReal_empty]
        exact hTarget
  | branch c x L R ihL ihR =>
    obtain ⟨hc, hx, hxKnown, hLI, hRI, hDisj, hUnion, hValidL, hValidR⟩ := valid
    let a := assigned.take L.asideCount
    let b := assigned.drop L.asideCount
    have hAB : a ++ b = assigned := List.take_append_drop ..
    have hAL : a.length = L.asideCount := by
      have hLen' : assigned.length = L.asideCount + R.asideCount := hLen
      simp only [a, List.length_take]
      omega
    have hBR : b.length = R.asideCount := by
      have hLen' : assigned.length = L.asideCount + R.asideCount := hLen
      simp only [b, List.length_drop]
      omega
    have hA : a.toFinset ⊆ assigned.toFinset := by
      rw [← hAB, List.toFinset_append]
      exact Finset.subset_union_left
    have hB : b.toFinset ⊆ assigned.toFinset := by
      rw [← hAB, List.toFinset_append]
      exact Finset.subset_union_right
    have hNoDup' : (a ++ b).Nodup := hAB ▸ hNoDup
    obtain ⟨hADist, hBDist, hABD⟩ := List.nodup_append.mp hNoDup'
    have hABDisj : Disjoint a.toFinset b.toFinset := by
      refine Finset.disjoint_left.mpr fun j hj hj' => ?_
      exact hABD j (List.mem_toFinset.mp hj) j (List.mem_toFinset.mp hj') rfl
    have hLSub : L.cell.roster ⊆ c.roster := fun j hj => hUnion ▸ Finset.mem_union_left _ hj
    have hRSub : R.cell.roster ⊆ c.roster := fun j hj => hUnion ▸ Finset.mem_union_right _ hj
    have hParentDisj : Disjoint c.roster assigned.toFinset := hDisjoint
    have hDisjL : Disjoint L.cell.roster a.toFinset := hParentDisj.mono hLSub hA
    have hDisjR : Disjoint R.cell.roster b.toFinset := hParentDisj.mono hRSub hB
    have hMemL : a.toFinset ⊆ reserved := hA.trans hSubset
    have hMemR : b.toFinset ⊆ reserved := hB.trans hSubset
    let C := (renderRouting finish L a).run oracle h
    obtain ⟨hTraceL, hLocalL, hShareL, hEndsL, hCutsL, hEvalsL⟩ :=
      ihL a hAL hADist hMemL hDisjL h hValidL
    change PrefixTrace profile h C.2 at hTraceL
    let E := (renderRouting finish R b).run oracle C.2
    obtain ⟨hTraceR, hLocalR, hShareR, hEndsR, hCutsR, hEvalsR⟩ :=
      ihR b hBR hBDist hMemR hDisjR C.2 (hValidR.preserves hTraceL)
    change PrefixTrace profile C.2 E.2 at hTraceR
    have hGeom := Fallback.splitInterval_spec c.interval x hx
    have hSep : Disjoint L.cell.interval.points R.cell.interval.points := by rw [hLI, hRI]; exact hGeom.1
    have hCover : L.cell.interval.points ∪ R.cell.interval.points = c.interval.points := by
      rw [hLI, hRI]
      exact hGeom.2.1
    have hSeparate :
        Disjoint (L.cell.roster ∪ a.toFinset) (R.cell.roster ∪ b.toFinset) := by
      apply Finset.disjoint_union_left.mpr
      refine ⟨Finset.disjoint_union_right.mpr ⟨hDisj, hParentDisj.mono hLSub hB⟩, ?_⟩
      exact Finset.disjoint_union_right.mpr ⟨(hParentDisj.mono hRSub hA).symm, hABDisj⟩
    have hU : (L.cell.roster ∪ a.toFinset) ∪ (R.cell.roster ∪ b.toFinset) =
        c.roster ∪ assigned.toFinset := by
      calc
        _ = (L.cell.roster ∪ R.cell.roster) ∪ (a.toFinset ∪ b.toFinset) := by ac_rfl
        _ = _ := by rw [hUnion, ← List.toFinset_append, hAB]
    have hRoster : L.cell.roster.card + R.cell.roster.card = c.roster.card := by
      rw [← Finset.card_union_of_disjoint hDisj, hUnion]
    let D := Concatenation.append C.1 E.1
    dsimp only
    rw [renderRouting, IntervalProgram.run_bind, IntervalProgram.run_bind]
    simp only [IntervalProgram.run, BurntLayout.cell]
    change PrefixTrace profile h E.2 ∧ LocalDivision (c.roster ∪ assigned.toFinset) c.interval D ∧
      TargetMet .burntCake profile (c.roster ∪ assigned.toFinset) D globalTarget ∧
      (∀ j : Fin D.1, BoundaryKnown E.2 (D.2 j).2.1 ∧ BoundaryKnown E.2 (D.2 j).2.2.1) ∧
      (AddedCuts h E.2 : ℝ) ≤ cutRate * c.roster.card ∧
      (AddedEvals h E.2 : ℝ) ≤ evalRate * c.roster.card
    refine ⟨hTraceL.trans hTraceR, ?_, ?_, ?_, ?_, ?_⟩
    · have hh := LocalDivision.append hLocalL hLocalR hSeparate hSep hCover
      rwa [hU] at hh
    · intro j hj
      rw [← hU] at hj
      have hP : D.piece j = C.1.piece j ∪ E.1.piece j := LocalDivision.append_piece _ _ _
      change (cakeProfile profile j).measure.real (D.piece j) ≤ globalTarget
      rcases Finset.mem_union.mp hj with hL | hR
      · rw [hP, LocalDivision.piece_empty_off_roster hLocalR
          (Finset.disjoint_left.mp hSeparate hL), union_empty]
        exact hShareL j hL
      · rw [hP, LocalDivision.piece_empty_off_roster hLocalL
          (fun hl => Finset.disjoint_left.mp hSeparate hl hR), empty_union]
        exact hShareR j hR
    · intro j
      induction j using Fin.addCases with
      | left j =>
        have hu := hEndsL j
        change BoundaryKnown C.2 (C.1.2 j).2.1 ∧ BoundaryKnown C.2 (C.1.2 j).2.2.1 at hu
        have he : D.2 (Fin.castAdd E.1.1 j) = C.1.2 j := Fin.append_left _ _ _
        rw [he]
        exact ⟨hTraceR.preservesKnown hu.1, hTraceR.preservesKnown hu.2⟩
      | right j =>
        have he : D.2 (Fin.natAdd C.1.1 j) = E.1.2 j := Fin.append_right _ _ _
        rw [he]
        exact hEndsR j
    · rw [hTraceL.addedCuts_trans hTraceR, Nat.cast_add, ← hRoster, Nat.cast_add, mul_add]
      exact add_le_add hCutsL hCutsR
    · rw [hTraceL.addedEvals_trans hTraceR, Nat.cast_add, ← hRoster, Nat.cast_add, mul_add]
      exact add_le_add hEvalsL hEvalsR


end CutEvalTradeoff.Upper
