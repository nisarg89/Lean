import CutEvalTradeoff.Upper.BurntRender
import CutEvalTradeoff.Upper.BurntSchedule

/-! Recursive construction of the approximate burnt-cake controller. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set BurntBudget

private def reservationList {n : ℕ} (roster : Finset (Agent n)) : List (Agent n) :=
  (roster.sort (· ≤ ·)).take (reserve roster.card)

private def routedJob {n : ℕ} (B : ℕ) (goal : ℝ)
    (roster : Finset (Agent n)) (I : Interval) : BurntCell n := by
  classical
  let routed := roster \ (reservationList roster).toFinset
  exact ⟨I, routed, (roster.card : ℝ) * scheduledAllowance B goal roster.card / (routed.card : ℝ)⟩

private def burntOn {n : ℕ} (B : ℕ) (goal : ℝ) :
    ℕ → Finset (Agent n) → Interval → IntervalProgram n (Division n)
  | 0, _, _ => .done ⟨0, Fin.elim0⟩
  | fuel + 1, roster, I =>
    if exponent roster.card ≤ B then
      completeTarget .burntCake roster I (scheduledAllowance B goal roster.card)
    else
      let reserved := reservationList roster
      (routeCells reserved.toFinset (threshold roster.card) (depth roster.card)
        (routedJob B goal roster I)).bind fun layout =>
          renderRouting (fun c => burntOn B goal fuel c.roster c.interval) layout
            (reserved.take layout.asideCount)

def approximateBurntProgram (n B : ℕ) (ε : ℝ) : IntervalProgram n (Division n) :=
  burntOn B ((1 + ε) / n) n Finset.univ (0, 1, true, true)

private theorem reservationList_spec {n : ℕ} (roster : Finset (Agent n))
    (large : 2 ≤ exponent roster.card) :
    (reservationList roster).Nodup ∧
      (reservationList roster).length = reserve roster.card ∧
      (reservationList roster).toFinset.card = reserve roster.card ∧
      (reservationList roster).toFinset ⊆ roster := by
  classical
  have hCapacity := (parameters roster.card large).2.2.2
  have hLen : (reservationList roster).length = reserve roster.card := by
    simp only [reservationList, List.length_take, Finset.length_sort]
    omega
  have hNoDup : (reservationList roster).Nodup := (Finset.sort_nodup _ _).take
  refine ⟨hNoDup, hLen, (List.toFinset_card_of_nodup hNoDup).trans hLen, ?_⟩
  intro i hi
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))

private theorem routedJob_ready {n : ℕ} (B : ℕ) (goal : ℝ) (hGoal : 0 < goal)
    (roster : Finset (Agent n)) (large : 2 ≤ exponent roster.card)
    (I : Interval) (hI : I.1 ≤ I.2.1)
    (profile : NormalizedProfile n) (h : DetHistory n)
    (hL : BoundaryKnown h I.1) (hR : BoundaryKnown h I.2.1)
    (hGoalProfile : TargetFeasible .burntCake profile roster I
      (scheduledAllowance B goal roster.card)) :
    let job := routedJob B goal roster I
    job.Valid profile h ∧ job.roster.card = roster.card - reserve roster.card ∧
      job.roster ⊆ roster ∧ Disjoint job.roster (reservationList roster).toFinset := by
  classical
  let job := routedJob B goal roster I
  let reserves := (reservationList roster).toFinset
  have hRes := reservationList_spec roster large
  have hCard : job.roster.card = roster.card - reserve roster.card := by
    change (roster \ reserves).card = _
    rw [Finset.card_sdiff_of_subset hRes.2.2.2, hRes.2.2.1]
  have hSub : job.roster ⊆ roster := Finset.sdiff_subset
  have hDisj : Disjoint job.roster reserves := Finset.disjoint_sdiff.symm
  have hCapacity := (parameters roster.card large).2.2.2
  have hReserved := (parameters roster.card large).2.1
  have hCount : 0 < job.roster.card := by omega
  have hCountR : (0 : ℝ) < job.roster.card := by exact_mod_cast hCount
  have hRostR : (0 : ℝ) < roster.card := by exact_mod_cast (show 0 < roster.card by omega)
  have hAllowance : 0 < job.allowance :=
    div_pos (mul_pos hRostR (allowance_pos B goal hGoal roster.card)) hCountR
  refine ⟨⟨hI, Finset.card_pos.mp hCount, hAllowance, hL, hR, ?_⟩, hCard, hSub, hDisj⟩
  intro i hi
  have hf := hGoalProfile i (hSub hi)
  change (profile i).value I.1 I.2.1 ≤ (job.roster.card : ℝ) *
    ((roster.card : ℝ) * scheduledAllowance B goal roster.card / (job.roster.card : ℝ))
  have he : (job.roster.card : ℝ) *
      ((roster.card : ℝ) * scheduledAllowance B goal roster.card / (job.roster.card : ℝ)) =
      (roster.card : ℝ) * scheduledAllowance B goal roster.card := by
    rw [mul_comm, div_mul_cancel₀ _ hCountR.ne']
  rwa [he]

private theorem final_roster_extension {n : ℕ} {R S : Finset (Agent n)}
    (hRS : R ⊆ S) {I : Interval} {D : Division n}
    (hLocal : LocalDivision R I D) (profile : NormalizedProfile n)
    (goal : ℝ) (hGoal : 0 ≤ goal) (hShares : TargetMet .burntCake profile R D goal) :
    LocalDivision S I D ∧ TargetMet .burntCake profile S D goal := by
  refine ⟨⟨hLocal.1, fun j => ⟨hRS (hLocal.2.1 j).1, (hLocal.2.1 j).2⟩, hLocal.2.2⟩, ?_⟩
  intro i hi
  by_cases hr : i ∈ R
  · exact hShares i hr
  · change (cakeProfile profile i).measure.real (D.piece i) ≤ goal
    rw [LocalDivision.piece_empty_off_roster hLocal hr, measureReal_empty]
    exact hGoal

private theorem burntOn_spec {n : ℕ} (B : ℕ) (hB : 2 ≤ B) (goal : ℝ) (hGoal : 0 < goal)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (fuel : ℕ) (roster : Finset (Agent n))
    (hFuel : roster.card ≤ fuel) (hRoster : roster.Nonempty)
    (I : Interval) (hOrder : I.1 ≤ I.2.1)
    (feasible : TargetFeasible .burntCake profile roster I (scheduledAllowance B goal roster.card))
    (h : DetHistory n) (hLeft : BoundaryKnown h I.1) (hRight : BoundaryKnown h I.2.1) :
    let result := (burntOn B goal fuel roster I).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision roster I result.1 ∧
      TargetMet .burntCake profile roster result.1 goal ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      (AddedCuts h result.2 : ℝ) ≤ scheduledCuts B roster.card * roster.card ∧
      (AddedEvals h result.2 : ℝ) ≤ scheduledEvals B roster.card * roster.card := by
  classical
  induction fuel generalizing roster I h with
  | zero =>
    have hp := Finset.card_pos.mpr hRoster
    omega
  | succ fuel ih =>
    let k := roster.card
    let allow := scheduledAllowance B goal k
    have hAllow : 0 < allow := allowance_pos B goal hGoal k
    have hGoalBound : allow ≤ goal := allowance_le_goal B goal hGoal.le k
    dsimp only
    rw [burntOn.eq_2]
    by_cases small : exponent k ≤ B
    · rw [ite_eq_left small]
      obtain ⟨hTrace, hLocal, hTarget, hEnds, hCuts, hEvals⟩ :=
        completeTarget_spec .burntCake roster I allow profile oracle legal h hOrder hRoster
          hAllow feasible hLeft hRight
      obtain ⟨hCutRate, hEvalRate⟩ := small_budget small
      refine ⟨hTrace, hLocal, fun i hi => (hTarget i hi).trans hGoalBound, hEnds, ?_, ?_⟩
      · have hUpper : (k : ℝ) ^ 2 ≤ scheduledCuts B k * k := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hCutRate (Nat.cast_nonneg k)
        exact (by exact_mod_cast hCuts : (_ : ℝ) ≤ (k : ℝ) ^ 2).trans hUpper
      · have hUpper : 2 * (k : ℝ) ^ 2 ≤ scheduledEvals B k * k := by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hEvalRate (Nat.cast_nonneg k)
        exact (by exact_mod_cast hEvals : (_ : ℝ) ≤ 2 * (k : ℝ) ^ 2).trans hUpper
    · have active : B < exponent k := not_le.mp small
      rw [ite_eq_right small, IntervalProgram.run_bind]
      have hLarge : 2 ≤ exponent k := hB.trans active.le
      let H := threshold k
      let r := reserve k
      let stageDepth := depth k
      let selected := reservationList roster
      let reserved := selected.toFinset
      let job := routedJob B goal roster I
      obtain ⟨hPosH, _, _, _⟩ := parameters k hLarge
      obtain ⟨hRank, hListLen, hResCard, hResSub⟩ := reservationList_spec roster hLarge
      obtain ⟨hJob, hJobCard, hJobSub, hJobDisjoint⟩ :=
        routedJob_ready B goal hGoal roster hLarge I hOrder profile h hLeft hRight feasible
      let cap := allow * Real.exp (64 * dyadic (exponent k))
      have hReserveMass : reserveCost profile reserved I ≤ (r : ℝ) * k * allow := by
        unfold reserveCost
        calc
          _ ≤ ∑ j ∈ reserved, (k : ℝ) * allow :=
            Finset.sum_le_sum (fun j hj => feasible j (hResSub hj))
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            change ((reservationList roster).toFinset.card : ℝ) * ((k : ℝ) * allow) = _
            rw [hResCard, mul_assoc]
      have hW : (3 / 4 : ℝ) ^ stageDepth * reserveCost profile reserved job.interval ≤ allow := by
        have hp := reserve_decay k hLarge
        change (3 / 4 : ℝ) ^ stageDepth * (r : ℝ) * (k : ℝ) ≤ 1 at hp
        change (3 / 4 : ℝ) ^ stageDepth * reserveCost profile reserved I ≤ allow
        calc
          _ ≤ (3 / 4 : ℝ) ^ stageDepth * ((r : ℝ) * k * allow) :=
            mul_le_mul_of_nonneg_left hReserveMass (by positivity)
          _ = ((3 / 4 : ℝ) ^ stageDepth * (r : ℝ) * k) * allow := by ring
          _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hAllow.le
      have hPhaseAllow : (1 + 1 / (H : ℝ)) ^ stageDepth * job.allowance ≤ cap := by
        change (1 + 1 / (H : ℝ)) ^ stageDepth *
          ((k : ℝ) * allow / (job.roster.card : ℝ)) ≤ cap
        rw [hJobCard]
        calc
          _ = ((1 + 1 / (H : ℝ)) ^ stageDepth * ((k : ℝ) / (k - r : ℕ))) * allow := by ring
          _ ≤ Real.exp (64 / (2 : ℝ) ^ exponent k) * allow :=
            mul_le_mul_of_nonneg_right (phase_multiplier k hLarge) hAllow.le
          _ = _ := by unfold cap dyadic; rw [mul_one_div, mul_comm]
      let A := (routeCells reserved H stageDepth job).run oracle h
      obtain ⟨hTraceA, hRoot, hTree, hAsideNum, hCutsA, hEvalsA⟩ :=
        routeCells_spec reserved H hPosH stageDepth job allow cap hAllow.le profile oracle legal
          h hJob hW hPhaseAllow
      change PrefixTrace profile h A.2 at hTraceA
      change A.1.cell = job at hRoot
      change (H + 1) * A.1.asideCount ≤ job.roster.card at hAsideNum
      have hjk : job.roster.card ≤ k := Finset.card_le_card hJobSub
      have hAside : A.1.asideCount ≤ r := by
        have h : A.1.asideCount ≤ k / H := by
          apply (Nat.le_div_iff_mul_le hPosH).mpr
          calc
            _ ≤ (H + 1) * A.1.asideCount := by
              rw [mul_comm A.1.asideCount H]
              exact Nat.mul_le_mul_right _ (Nat.le_succ _)
            _ ≤ k := hAsideNum.trans hjk
        exact h.trans (Nat.le_succ _)
      let owners := selected.take A.1.asideCount
      have hOwners : owners.length = A.1.asideCount := by
        change (selected.take A.1.asideCount).length = _
        rw [List.length_take, hListLen, min_eq_left hAside]
      have hOwnersD : owners.Nodup := hRank.take
      have hOwnersSub : owners.toFinset ⊆ reserved := by
        intro i hi
        exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi))
      have hOwnersDisj : Disjoint A.1.cell.roster owners.toFinset := by
        rw [hRoot]
        exact hJobDisjoint.mono_right hOwnersSub
      have hKeepOne := kept_budget hB active (show 0 < 1 by decide)
        (show 1 ≤ H by omega) goal hGoal
      have hContinue (cell : BurntCell n) (g : DetHistory n)
          (hc : cell.Valid profile g) (hSmall : cell.roster.card ≤ H) (hCap : cell.allowance ≤ cap) :
          let result := (burntOn B goal fuel cell.roster cell.interval).run oracle g
          PrefixTrace profile g result.2 ∧ LocalDivision cell.roster cell.interval result.1 ∧
            TargetMet .burntCake profile cell.roster result.1 goal ∧
            (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
              BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
            (AddedCuts g result.2 : ℝ) ≤ keptCuts B k * cell.roster.card ∧
            (AddedEvals g result.2 : ℝ) ≤ keptEvals B k * cell.roster.card := by
        have hCellPos := Finset.card_pos.mpr hc.2.1
        obtain ⟨hNextAllowance, hNextCuts, hNextEvals, _, _, hNextSize⟩ :=
          kept_budget hB active hCellPos hSmall goal hGoal
        have hFit : TargetFeasible .burntCake profile cell.roster cell.interval
            (scheduledAllowance B goal cell.roster.card) := by
          intro i hi
          exact (hc.2.2.2.2.2 i hi).trans (mul_le_mul_of_nonneg_left
            (hCap.trans hNextAllowance) (Nat.cast_nonneg _))
        have hfuel : cell.roster.card ≤ fuel := by change k ≤ fuel + 1 at hFuel; omega
        obtain ⟨ht, hl, hf, he, hCuts, hEvals⟩ := ih cell.roster hfuel hc.2.1 cell.interval
          hc.1 hFit g hc.2.2.2.1 hc.2.2.2.2.1
        refine ⟨ht, hl, hf, he, ?_, ?_⟩
        · exact hCuts.trans (mul_le_mul_of_nonneg_right hNextCuts (Nat.cast_nonneg _))
        · exact hEvals.trans (mul_le_mul_of_nonneg_right hNextEvals (Nat.cast_nonneg _))
      let finish := fun cell : BurntCell n => burntOn B goal fuel cell.roster cell.interval
      let F := (renderRouting finish A.1 owners).run oracle A.2
      obtain ⟨hTraceF, hLocalF, hTargetF, hEndsF, hCF, hEF⟩ :=
        renderRouting_spec finish reserved H allow cap goal hGoalBound hGoal.le
          (keptCuts B k) (keptEvals B k) hKeepOne.2.2.2.1 hKeepOne.2.2.2.2.1
          profile oracle hContinue A.1 owners hOwners hOwnersD hOwnersSub hOwnersDisj A.2 hTree
      change PrefixTrace profile A.2 F.2 at hTraceF
      rw [hRoot] at hLocalF hTargetF hCF hEF
      have hRS : job.roster ∪ owners.toFinset ⊆ roster := by
        exact Finset.union_subset hJobSub (hOwnersSub.trans hResSub)
      obtain ⟨hLocal, hTarget⟩ :=
        final_roster_extension hRS hLocalF profile goal hGoal.le hTargetF
      have hQC : job.roster.card / H ≤ k / H := Nat.div_le_div_right hjk
      have hCutNat : AddedCuts h A.2 ≤ stageDepth * r * (k / H) :=
        hCutsA.trans (by rw [hResCard]; exact Nat.mul_le_mul_left _ hQC)
      have hEvalNat :
          AddedEvals h A.2 ≤ stageDepth * (6 * r * (k / H) + 4 * k) :=
        hEvalsA.trans (by
          rw [hResCard]
          exact Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.mul_le_mul_left _ hQC) (Nat.mul_le_mul_left 4 hjk)))
      have hStageC : (AddedCuts h A.2 : ℝ) ≤ 512 * (k : ℝ) * dyadic (exponent k) := by
        have h := (by exact_mod_cast hCutNat :
          (AddedCuts h A.2 : ℝ) ≤ ((stageDepth * r * (k / H) : ℕ) : ℝ))
        simpa only [dyadic, mul_one_div] using h.trans (phase_cut_cost k hLarge)
      have hStageE : (AddedEvals h A.2 : ℝ) ≤ 320 * (k : ℝ) * ((exponent k : ℝ) + 1) := by
        exact_mod_cast hEvalNat.trans (phase_eval_cost k hLarge)
      have hjR : (job.roster.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hCF' : (AddedCuts A.2 F.2 : ℝ) ≤ keptCuts B k * k :=
        hCF.trans (mul_le_mul_of_nonneg_left hjR hKeepOne.2.2.2.1)
      have hEF' : (AddedEvals A.2 F.2 : ℝ) ≤ keptEvals B k * k :=
        hEF.trans (mul_le_mul_of_nonneg_left hjR hKeepOne.2.2.2.2.1)
      obtain ⟨hSumC, hSumE⟩ := combine_budget hB active
      refine ⟨hTraceA.trans hTraceF, hLocal, hTarget, hEndsF, ?_, ?_⟩
      · change (AddedCuts h F.2 : ℝ) ≤ scheduledCuts B k * k
        rw [hTraceA.addedCuts_trans hTraceF, Nat.cast_add]
        exact (add_le_add hStageC hCF').trans hSumC
      · change (AddedEvals h F.2 : ℝ) ≤ scheduledEvals B k * k
        rw [hTraceA.addedEvals_trans hTraceF, Nat.cast_add]
        exact (add_le_add hStageE hEF').trans hSumE


theorem approximate_burnt_upper (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ApproximateUpper .burntCake ε := by
  classical
  obtain ⟨B, hB, hExp⟩ := exists_cutoff ε hε hε'
  obtain ⟨C, E, hC, hE, hRate⟩ := linear_cuts_log_evals B
  refine ⟨C, E, hC, hE, fun n hn => ?_⟩
  have hnPos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
  let goal := (1 + ε) / (n : ℝ)
  have hGoal : 0 < goal := div_pos (by linarith only [hε]) hnR
  let I : Interval := (0, 1, true, true)
  let roster : Finset (Agent n) := Finset.univ
  have hCard : roster.card = n := by simp [roster]
  have hRoster : roster.Nonempty := ⟨⟨0, hnPos⟩, Finset.mem_univ _⟩
  apply IntervalProgram.detUpper_of_spec (approximateBurntProgram n B ε)
    (fun _ => True) .burntCake ε true (C * n) (E * nLogN n)
  intro profile _ policy hPolicy
  let oracle := detOracle profile policy
  have hOracle : oracle.Valid profile := detOracle_valid profile policy hPolicy
  have hFeasible : TargetFeasible .burntCake profile roster I (scheduledAllowance B goal roster.card) := by
    intro i _
    change (profile i).value 0 1 ≤ (roster.card : ℝ) * scheduledAllowance B goal roster.card
    rw [Valuation.value_cake, hCard, mul_comm]
    exact (div_le_iff₀ hnR).mp (initial_allowance B n hnPos ε hε hExp)
  let result := (burntOn B goal n roster I).run oracle []
  obtain ⟨hTrace, hLocal, hTarget, hEnds, hCuts, hEvals⟩ :=
    burntOn_spec B hB goal hGoal profile oracle hOracle n roster hCard.le hRoster I zero_le_one
      hFeasible [] (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hComplete : result.1.Complete := fun x => hLocal.2.2 x ⟨x.2.1, x.2.2⟩
  have hFair : ApproxProportional ε result.1 .burntCake profile := fun i =>
    hTarget i (Finset.mem_univ _)
  refine ⟨hTrace, hComplete, hFair, fun _ => hLocal.1, hEnds, ?_, ?_⟩
  · rw [hCard] at hCuts
    exact hCuts.trans (hRate n hn).1
  · rw [hCard] at hEvals
    exact hEvals.trans (hRate n hn).2

end CutEvalTradeoff.Upper
