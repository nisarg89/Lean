import RandomizedProportionalCake.Upper.RoundAcceptance

/-! Terminal decoding for the physical burnt-cake trial. -/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.BurntTrialModel

open FairDivision.Cake

open MeasureTheory Set
open RoundAcceptance (AcceptedFrame TrialFamily TrialInput RosterCode Feasible FrameValid readRoster
  decodeFrame measurable_decodeFrame decodeFrame_spec acceptanceCode selectTest selectTest_certified)
open scoped Classical ENNReal

set_option maxHeartbeats 900000 in
-- Only the explicit frame parameter is read by the physical probe threshold.
theorem probeStep_setA {k b : ℕ} (cfg : BurntListStage.Config k) (a : ℝ)
    (z : TrialReplay.ProbeFrame k b cfg.cap × TrialReplay.ProbeWork k b) :
    TrialReplay.probeStep { cfg with a := a } z = TrialReplay.probeStep cfg z := by
  rfl

theorem probeSweep_setA {k b : ℕ} (cfg : BurntListStage.Config k) (a : ℝ) (fuel : ℕ)
    (z : TrialReplay.ProbeFrame k b cfg.cap × TrialReplay.ProbeWork k b) :
    TrialReplay.probeSweep { cfg with a := a } fuel z = TrialReplay.probeSweep cfg fuel z := by
  induction fuel generalizing z with
  | zero => rfl
  | succ fuel ih =>
    simp only [TrialReplay.probeSweep, probeStep_setA]
    cases he : TrialReplay.probeStep cfg z with
    | inl _ => rfl
    | inr rest =>
      cases rest with
      | inl _ => rfl
      | inr tail =>
        cases tail with
        | inl state => exact ih (z.1, state)
        | inr done => rfl

/-- The analytical configuration's weight field can be set to the input lower bound. -/
theorem burntProbeAt_setA {k : ℕ} (cfg : BurntListStage.Config k) (a a' : ℝ)
    (m entry : ℕ) (h : History k) :
    TrialReplay.burntProbeAt { cfg with a := a' } a m entry h =
      TrialReplay.burntProbeAt cfg a m entry h := by
  let z := TrialReplay.burntProbeArguments cfg m ((a,entry),h)
  change TrialReplay.probeSweep { cfg with a := a' } (cfg.cap + 1)
    (z.2, TrialReplay.burntInitialState z.1) =
    TrialReplay.probeSweep cfg (cfg.cap + 1) (z.2, TrialReplay.burntInitialState z.1)
  exact probeSweep_setA cfg a' (cfg.cap + 1) (z.2, TrialReplay.burntInitialState z.1)

theorem burntCandidate_setA {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point)
    (a a' : ℝ) (m entry budget : ℕ) (h : History k) (i : Agent k) :
    TrialReplay.burntCandidate { cfg with a := a' } prob coin a m entry budget h i =
      TrialReplay.burntCandidate cfg prob coin a m entry budget h i := by
  unfold TrialReplay.burntCandidate
  rw [burntProbeAt_setA]
  rfl

theorem burntObservation_setA {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point)
    (a a' : ℝ) (m entry budget : ℕ) :
    TrialReplay.burntObservation { cfg with a := a' } prob coin a m entry budget =
      TrialReplay.burntObservation cfg prob coin a m entry budget := by
  unfold TrialReplay.burntObservation
  congr 1
  funext h
  unfold TrialReplay.burntTrialNext TrialReplay.burntTrialAfterFront
  rw [burntProbeAt_setA]
  rfl

abbrev DecoderInput (k : ℕ) := (TrialInput k × History k) × History k

def probeSucceeded {k b : ℕ} : TrialReplay.ProbeSweepResult k b → Bool
  | .inr (.inr _) => true
  | _ => false

theorem measurable_probeSucceeded {k b : ℕ} : Measurable (@probeSucceeded k b) :=
  measurable_const.sumElim (measurable_const.sumElim measurable_const)

private abbrev DecodeFields (k m : ℕ) :=
  (Fin m → Point) × (Rounding.Amounts k × (RosterCode k (m + 1) × Bool))

private def decodeFields {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point)
    (m budget : ℕ) (z : DecoderInput k) : DecodeFields k m :=
  (TrialReplay.observedGridCuts m z.1.2.1 z.2, z.1.1.1,
    TrialReplay.burntCandidate cfg prob coin z.1.1.2 m z.1.2.1 budget z.2,
    probeSucceeded (TrialReplay.burntProbeAt cfg z.1.1.2 m z.1.2.1 z.2))

set_option maxHeartbeats 1000000 in
-- Read each of the grid, weights, roster, and probe flag from its measured projection.
private theorem measurable_decodeFields {k : ℕ} (cfg : BurntListStage.Config k) (prob coin : Point)
    (m budget : ℕ) : Measurable (decodeFields cfg prob coin m budget) := by
  let X := DecoderInput k
  have hentry : Measurable (fun z : X => z.1.2.1) :=
    TrialReplay.measurable_historyLength.comp measurable_fst.snd
  have ha : Measurable (fun z : X => z.1.1.2) := measurable_fst.fst.snd
  have hw : Measurable (fun z : X => z.1.1.1) := measurable_fst.fst.fst
  have hg : Measurable (fun z : X => TrialReplay.observedGridCuts m z.1.2.1 z.2) :=
    (TrialReplay.measurable_observedGridCuts m).comp (hentry.prodMk measurable_snd)
  let req (z : X) : (ℝ × ℕ) × History k := ((z.1.1.2,z.1.2.1),z.2)
  have hreq : Measurable req := (ha.prodMk hentry).prodMk measurable_snd
  let row (z : X) (i : Agent k) := TrialReplay.burntCandidate cfg prob coin z.1.1.2 m z.1.2.1 budget z.2 i
  have hrow (i : Agent k) : Measurable (fun z : X => row z i) := by
    let f (z : (ℝ × ℕ) × History k) :=
      TrialReplay.burntCandidate cfg prob coin z.1.1 m z.1.2 budget z.2 i
    change Measurable (f ∘ req)
    exact (TrialReplay.measurable_burntCandidate cfg prob coin m budget i).comp hreq
  have hr : Measurable row := measurable_pi_iff.mpr hrow
  have hflag : Measurable (fun z : X => probeSucceeded (TrialReplay.burntProbeAt cfg z.1.1.2 m z.1.2.1 z.2)) := by
    let f (z : (ℝ × ℕ) × History k) := TrialReplay.burntProbeAt cfg z.1.1 m z.1.2 z.2
    change Measurable (probeSucceeded ∘ f ∘ req)
    exact measurable_probeSucceeded.comp ((TrialReplay.measurable_burntProbeAt cfg m).comp hreq)
  change Measurable (fun z : X => (TrialReplay.observedGridCuts m z.1.2.1 z.2, z.1.1.1, row z,
    probeSucceeded (TrialReplay.burntProbeAt cfg z.1.1.2 m z.1.2.1 z.2)))
  exact hg.prodMk (hw.prodMk (hr.prodMk hflag))

private def decodeFromFields {k m : ℕ} (p : Parameters.RoundParameters) (z : DecodeFields k m) :
    Unit ⊕ AcceptedFrame k (m + 1) :=
  if GridStage.GoodRaw z.1 ∧ z.2.2.2 = true then
    decodeFrame p .burntCake z.2.1 (GridCells.grid z.1) z.2.2.1
  else .inl ()

private theorem measurable_decodeFromFields {k m : ℕ} (p : Parameters.RoundParameters) :
    Measurable (decodeFromFields (k := k) (m := m) p) := by
  let X := DecodeFields k m
  have hOKGrid : MeasurableSet {z : X | GridStage.GoodRaw z.1} :=
    TrialReplay.measurableSet_goodRaw.preimage measurable_fst
  have hOKProbe : MeasurableSet {z : X | z.2.2.2 = true} :=
    measurableSet_eq_fun measurable_snd.snd.snd measurable_const
  have hw : Measurable (fun z : X => z.2.1) := measurable_snd.fst
  have hG : Measurable (fun z : X => GridCells.grid z.1) := GridCells.measurable_grid.comp measurable_fst
  have hR : Measurable (fun z : X => z.2.2.1) := measurable_snd.snd.fst
  exact Measurable.ite (hOKGrid.inter hOKProbe)
    (measurable_decodeFrame p .burntCake hw hG hR) measurable_const

/-- Accept only a nondegenerate grid with a completed, successful probe sweep. -/
def burntTrialDecode {k : ℕ} (p : Parameters.RoundParameters) (cfg : BurntListStage.Config k)
    (prob coin : Point) (m budget : ℕ) : DecoderInput k → Unit ⊕ AcceptedFrame k (m + 1) :=
  decodeFromFields p ∘ decodeFields cfg prob coin m budget

theorem measurable_burntTrialDecode {k : ℕ} (p : Parameters.RoundParameters)
    (cfg : BurntListStage.Config k) (prob coin : Point) (m budget : ℕ) :
    Measurable (burntTrialDecode p cfg prob coin m budget) :=
  (measurable_decodeFromFields p).comp (measurable_decodeFields cfg prob coin m budget)

def burntTrialFamily {k : ℕ} (p : Parameters.RoundParameters) (cfg : BurntListStage.Config k)
    (prob coin : Point) (m budget steps gap : ℕ) : TrialFamily k (m + 1) where
  protocol z := TrialReplay.burntObservation cfg prob coin z.1.2 m z.2.1 budget
  measurable_next := by
    let X := DecoderInput k
    have hentry : Measurable (fun z : X => z.1.2.1) :=
      TrialReplay.measurable_historyLength.comp measurable_fst.snd
    have ha : Measurable (fun z : X => z.1.1.2) := measurable_fst.fst.snd
    let req (z : X) : (ℝ × ℕ) × History k := ((z.1.1.2,z.1.2.1),z.2)
    have hreq : Measurable req := (ha.prodMk hentry).prodMk measurable_snd
    exact (TrialReplay.measurable_burntTrialNext cfg prob coin m budget).comp hreq
  decode := burntTrialDecode p cfg prob coin m budget
  measurable_decode := measurable_burntTrialDecode p cfg prob coin m budget
  steps := steps
  gap := gap

theorem burntTrialFamily_protocol {k : ℕ} (p : Parameters.RoundParameters)
    (cfg : BurntListStage.Config k) (prob coin : Point) (m budget steps gap : ℕ)
    (x : TrialInput k) (entry : History k) :
    ((burntTrialFamily p cfg prob coin m budget steps gap).protocol (x,entry)) =
      TrialReplay.burntObservation { cfg with a := x.2 } prob coin x.2 m entry.1 budget :=
  (burntObservation_setA cfg prob coin x.2 x.2 m entry.1 budget).symm

theorem burntTrialDecode_frame_valid {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (cfg : BurntListStage.Config k) (prob coin : Point) (budget : ℕ) (x : TrialInput k)
    (hw : TrialTest.WeightsValid x.1 x.2) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (entry H : History k) (raw : Fin m → Point)
    (hraw : TrialReplay.observedGridCuts m entry.1 H = raw)
    (hcut : ∀ t, GridCells.grid raw t ≠ 0 → GridCells.grid raw t ≠ 1 → H.HasCut (GridCells.grid raw t))
    (htruth : ∀ i j v, (readRoster
      (TrialReplay.burntCandidate cfg prob coin x.2 m entry.1 budget H)).read i =
      some (j, v) → v = (TrialReplay.gridMassTable profile raw hn).mass i j)
    (A : AcceptedFrame k (m + 1)) (hA : burntTrialDecode p cfg prob coin m budget ((x,entry),H) = .inr A) :
    FrameValid p .burntCake x profile H A := by
  let r := TrialReplay.burntCandidate cfg prob coin x.2 m entry.1 budget H
  let ok := probeSucceeded (TrialReplay.burntProbeAt cfg x.2 m entry.1 H)
  change (if GridStage.GoodRaw (TrialReplay.observedGridCuts m entry.1 H) ∧ ok = true then
    decodeFrame p .burntCake x.1 (GridCells.grid (TrialReplay.observedGridCuts m entry.1 H)) r
    else .inl ()) = .inr A at hA
  rw [hraw] at hA
  by_cases hg : GridStage.GoodRaw raw ∧ ok = true
  · rw [ite_eq_left hg] at hA
    obtain ⟨hG, hr, hT⟩ := decodeFrame_spec p hp .burntCake x hw _ _ A hA
    unfold FrameValid
    rw [hG, hr]
    refine ⟨TrialReplay.sampledGrid_valid raw hg.1, hcut, ?_, hT⟩
    intro i j v hv
    rw [TrialReplay.grid_cell_points_eq_ownedCell]
    exact htruth i j v hv
  · simp only [hg, ite_false, reduceCtorEq] at hA

theorem burntTrialDecode_accepts_if_Feasible {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (cfg : BurntListStage.Config k) (prob coin : Point) (budget : ℕ) (x : TrialInput k)
    (hw : TrialTest.WeightsValid x.1 x.2) (entry H : History k)
    (hg : GridStage.GoodRaw (TrialReplay.observedGridCuts m entry.1 H))
    (spent : ℕ) (retained : TrialReplay.RepairData k (m + 1))
    (hprobe : TrialReplay.burntProbeAt cfg x.2 m entry.1 H = .inr (.inr (spent,retained)))
    (hf : Feasible p .burntCake x.1
      (readRoster (TrialReplay.burntCandidate cfg prob coin x.2 m entry.1 budget H))) :
    ∃ A, burntTrialDecode p cfg prob coin m budget ((x,entry),H) = .inr A := by
  let raw := TrialReplay.observedGridCuts m entry.1 H
  let r := TrialReplay.burntCandidate cfg prob coin x.2 m entry.1 budget H
  have htest := (selectTest_certified p hp .burntCake x.1 x.2 hw (readRoster r)).2 hf
  have hgate : GridStage.GoodRaw raw ∧ probeSucceeded (TrialReplay.burntProbeAt cfg x.2 m entry.1 H) = true :=
    ⟨hg, by rw [hprobe]; rfl⟩
  change ∃ A, (if GridStage.GoodRaw raw ∧ probeSucceeded (TrialReplay.burntProbeAt cfg x.2 m entry.1 H) = true then
      decodeFrame p .burntCake x.1 (GridCells.grid raw) r else .inl ()) = .inr A
  rw [ite_eq_left hgate]
  cases he : selectTest p .burntCake x.1 (readRoster r) with
  | none => simp [he] at htest
  | some w => exact ⟨(GridCells.grid raw,r,w.caps,w.amounts), by simp [decodeFrame, he, acceptanceCode]⟩

theorem burntTrialDecode_rejects_of_blocked {k : ℕ} (p : Parameters.RoundParameters)
    (cfg : BurntListStage.Config k) (prob coin : Point) (m budget : ℕ) (z : DecoderInput k)
    (hbad : probeSucceeded (TrialReplay.burntProbeAt cfg z.1.1.2 m z.1.2.1 z.2) = false) :
    burntTrialDecode p cfg prob coin m budget z = .inl () := by
  simp only [burntTrialDecode, Function.comp_apply, decodeFromFields, decodeFields, hbad,
    Bool.false_eq_true, and_false, ite_false]

end RandomizedProportionalCake.Upper.BurntTrialModel
