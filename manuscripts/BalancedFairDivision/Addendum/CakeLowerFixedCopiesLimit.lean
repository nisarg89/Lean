import BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-!
# Fixed-copy realization of an infinite ordinary transcript

The stage data describe one already selected run. In particular, a stage must validate
its actual newest reply and record its endpoints, not choose a replacement reply.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerFixedCopiesLimit

open CakeQueryModel CakeAdversaryAssembly CakeRigidMeasureLedger Filter
open FairDivision.Cake.CumulativeLimits (Normalized SlopeBounds)

/-- A canonical fixed-copy limit for tracked histories. The histories may
already have been reindexed from another agent labelling. -/
theorem exists_fixed_profile_of_tracked_histories (fixed : FixedCopies) {lower upper : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (stage : ℕ → LocalCdfs)
    (fc : ∀ step row, Continuous (stage step row))
    (fm : ∀ step row, Monotone (stage step row))
    (fn : ∀ step row, Normalized (stage step row))
    (slopes : ∀ step row, SlopeBounds lower upper (stage step row))
    (history : ℕ → History RigidAgent) (recorded : ℕ → Row → Point → ℝ → Prop)
    (atStage : ∀ step row point value, recorded step row point value → stage step row point = value)
    (stagesExtend : ∀ step row point value, recorded step row point value →
      recorded (step + 1) row point value)
    (tracked : ∀ step, ∀ entry ∈ history step,
      records (fun agent point _ => fixed.tracks (recorded step) agent point) entry.1 entry.2)
    (legal : ∀ step, Legal (fixed.profile (stage step) (fc step) (fm step) (fn step))
      (history step)) :
    ∃ (cumulative : LocalCdfs) (hc : ∀ row, Continuous (cumulative row))
      (hm : ∀ row, Monotone (cumulative row)) (hn : ∀ row, Normalized (cumulative row)),
      (∀ row, SlopeBounds lower upper (cumulative row)) ∧
      (∀ step row point value, recorded step row point value → cumulative row point = value) ∧
      ∀ step, Legal (fixed.profile cumulative hc hm hn) (history step) := by
  have stable : ∀ step row point value, recorded step row point value →
      ∀ᶠ later in atTop, stage later row point = value := by
    intro step row point value member
    refine (eventually_ge_atTop step).mono fun later hle => atStage later row point value ?_
    induction later, hle using Nat.le_induction with
    | base => exact member
    | succ later _ ih => exact stagesExtend later row point value ih
  obtain ⟨_, cumulative, props, kept, _, _⟩ :=
    fixed.exists_limit_realization hlower hupper stage fc fn slopes history recorded atStage stable
      tracked legal
  have hc (row : Row) := (props row).1
  have hm (row : Row) : Monotone (cumulative row) := by
    intro left right hle
    exact sub_nonneg.mp ((mul_nonneg hlower.le (sub_nonneg.mpr hle)).trans ((props row).2.2 hle).1)
  have hn (row : Row) := (props row).2.1
  -- Retain the canonical fixed-copy profile, including its unchanged auxiliary agents.
  refine ⟨cumulative, hc, hm, hn, fun row => (props row).2.2, kept, fun step => ?_⟩
  exact fixed.legal_of_tracked (fc step) (fm step) (fn step) hc hm hn
    (fun row point value member =>
      ⟨atStage step row point value member, kept step row point value member⟩)
    (tracked step) (legal step)

variable {Output : Type*}

structure Branch (protocol : Protocol RigidAgent Output) (script : Oracle RigidAgent)
    (fixed : FixedCopies) (lower upper : ℝ) where
  history : ℕ → History RigidAgent
  active : ∀ step, protocol.run script step = .inl (history step)
  stage : ℕ → LocalCdfs
  continuous : ∀ step row, Continuous (stage step row)
  monotone : ∀ step row, Monotone (stage step row)
  normalized : ∀ step row, Normalized (stage step row)
  slopes : ∀ step row, SlopeBounds lower upper (stage step row)
  recorded : ℕ → Row → Point → ℝ → Prop
  atStage : ∀ step row point value, recorded step row point value → stage step row point = value
  stagesExtend : ∀ step row point value, recorded step row point value →
    recorded (step + 1) row point value
  tracksNext : ∀ step query, protocol (history step) = .inl query →
    records (fun agent point _ => fixed.tracks (recorded (step + 1)) agent point)
      query (script (history step) query)
  validNext : ∀ step query, protocol (history step) = .inl query →
    query.Valid
      (fixed.profile (stage (step + 1)) (continuous (step + 1))
        (monotone (step + 1)) (normalized (step + 1)))
      (script (history step) query)

namespace Branch

variable {protocol : Protocol RigidAgent Output} {script : Oracle RigidAgent}
  {fixed : FixedCopies} {lower upper : ℝ}

private theorem history_succ (branch : Branch protocol script fixed lower upper) (step : ℕ) :
    ∃ query, protocol (branch.history step) = .inl query ∧
      branch.history (step + 1) =
        ⟨query, script (branch.history step) query⟩ :: branch.history step := by
  have next := branch.active (step + 1)
  cases issued : protocol (branch.history step) with
  | inr output => simp [Protocol.run, branch.active step, Protocol.advance, issued] at next
  | inl query =>
    refine ⟨query, rfl, ?_⟩
    simpa [Protocol.run, branch.active step, Protocol.advance, issued] using next.symm

private theorem track_extend (branch : Branch protocol script fixed lower upper) (step : ℕ)
    {agent : RigidAgent} {point : Point} (h : fixed.tracks (branch.recorded step) agent point) :
    fixed.tracks (branch.recorded (step + 1)) agent point := by
  rcases agent with ⟨copy, row | aux⟩
  · obtain ⟨value, member⟩ := h
    exact ⟨value, branch.stagesExtend step _ _ value member⟩
  · exact h

private theorem records_extend (branch : Branch protocol script fixed lower upper) (step : ℕ)
    (query : Query RigidAgent) (reply : query.Reply)
    (tracked : records (fun agent point _ => fixed.tracks (branch.recorded step) agent point)
      query reply) :
    records (fun agent point _ => fixed.tracks (branch.recorded (step + 1)) agent point)
      query reply := by
  have lift (agent : RigidAgent) (point : Point)
      (h : ∃ _ : ℝ, fixed.tracks (branch.recorded step) agent point) :
      ∃ _ : ℝ, fixed.tracks (branch.recorded (step + 1)) agent point := by
    obtain ⟨value, member⟩ := h
    exact ⟨value, branch.track_extend step member⟩
  cases query with
  | eval agent left right ordered => exact ⟨lift _ _ tracked.1, lift _ _ tracked.2⟩
  | cut agent left amount =>
    exact ⟨lift _ _ tracked.1, fun right eq => lift _ _ (tracked.2 right eq)⟩

private theorem tracked_all (branch : Branch protocol script fixed lower upper) (step : ℕ) :
    ∀ entry ∈ branch.history step,
      records (fun agent point _ => fixed.tracks (branch.recorded step) agent point) entry.1 entry.2 := by
  induction step with
  | zero =>
    have empty : branch.history 0 = [] := (Sum.inl.inj (branch.active 0)).symm
    simp [empty]
  | succ step ih =>
    obtain ⟨query, issued, next⟩ := branch.history_succ step
    rw [next]
    intro entry member
    rcases List.mem_cons.mp member with rfl | old
    · exact branch.tracksNext step query issued
    · exact branch.records_extend step entry.1 entry.2 (ih entry old)

private theorem legal_all (branch : Branch protocol script fixed lower upper) (step : ℕ) :
    Legal (fixed.profile (branch.stage step) (branch.continuous step)
      (branch.monotone step) (branch.normalized step)) (branch.history step) := by
  induction step with
  | zero =>
    have empty : branch.history 0 = [] := (Sum.inl.inj (branch.active 0)).symm
    simp [Legal, empty]
  | succ step ih =>
    obtain ⟨query, issued, next⟩ := branch.history_succ step
    have keep : ∀ row point value, branch.recorded step row point value →
        branch.stage step row point = value ∧ branch.stage (step + 1) row point = value := by
      intro row point value member
      exact ⟨branch.atStage step row point value member,
        branch.atStage (step + 1) row point value
          (branch.stagesExtend step row point value member)⟩
    have oldLegal := fixed.legal_of_tracked (branch.continuous step) (branch.monotone step)
      (branch.normalized step) (branch.continuous (step + 1)) (branch.monotone (step + 1))
      (branch.normalized (step + 1)) keep (branch.tracked_all step) ih
    rw [next]
    intro entry member
    rcases List.mem_cons.mp member with rfl | old
    · exact branch.validNext step query issued
    · exact oldLegal entry old

/-- The same fixed-copy limit retains every local record and validates every reply
on the original run, including the original inverse coordinate of a feasible Cut. -/
theorem exists_legal_profile (branch : Branch protocol script fixed lower upper)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ (cumulative : LocalCdfs) (hc : ∀ row, Continuous (cumulative row))
      (hm : ∀ row, Monotone (cumulative row)) (hn : ∀ row, Normalized (cumulative row)),
      (∀ row, SlopeBounds lower upper (cumulative row)) ∧
      (∀ step row point value, branch.recorded step row point value → cumulative row point = value) ∧
      ∀ step history, protocol.run script step = .inl history →
        Legal (fixed.profile cumulative hc hm hn) history := by
  obtain ⟨cumulative, hc, hm, hn, slopes, kept, legal⟩ :=
    exists_fixed_profile_of_tracked_histories fixed hlower hupper branch.stage branch.continuous
      branch.monotone branch.normalized branch.slopes branch.history branch.recorded
      branch.atStage branch.stagesExtend branch.tracked_all branch.legal_all
  refine ⟨cumulative, hc, hm, hn, slopes, kept, ?_⟩
  intro step history active
  rw [← Sum.inl.inj ((branch.active step).symm.trans active)]
  exact legal step

/-- Legal replay alone suffices for the infinite-run contradiction, without any
extra realization condition on a private ledger. -/
theorem nontermination (branch : Branch protocol script fixed lower upper)
    (hlower : 0 < lower) (hupper : 0 ≤ upper) :
    ∃ profile oracle, oracle.Valid profile ∧
      ∀ step output, ¬ protocol.HaltsAt oracle step output := by
  obtain ⟨cumulative, hc, hm, hn, _, _, legal⟩ := branch.exists_legal_profile hlower hupper
  let profile := fixed.profile cumulative hc hm hn
  refine ⟨profile, _, completeOracle_valid profile script, ?_⟩
  intro step output halted
  have replay := replay_of_legal protocol profile script (branch.active step)
    (legal step (branch.history step) (branch.active step))
  simp [Protocol.HaltsAt, replay] at halted

end Branch

/-- A concrete ledger that recognizes the retained data gets the stronger
`RealizesRun` premise of `LedgerAdversary.not_terminates_and_correct`. -/
theorem realizesRun {protocol : Protocol RigidAgent Output}
    {acceptable : Profile RigidAgent → Output → Prop}
    (adversary : LedgerAdversary protocol acceptable) {fixed : FixedCopies} {lower upper : ℝ}
    (branch : Branch protocol adversary.script fixed lower upper)
    (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (recognizes : ∀ step (ledger : adversary.Ledger (branch.history step)),
      adversary.ledgerAt (branch.history step) = some ledger →
      ∀ (cumulative : LocalCdfs) (hc : ∀ row, Continuous (cumulative row))
        (hm : ∀ row, Monotone (cumulative row)) (hn : ∀ row, Normalized (cumulative row)),
        (∀ row point value, branch.recorded step row point value → cumulative row point = value) →
        Legal (fixed.profile cumulative hc hm hn) (branch.history step) →
        adversary.realizes ledger (fixed.profile cumulative hc hm hn)) :
    ∃ profile, adversary.RealizesRun profile := by
  obtain ⟨cumulative, hc, hm, hn, _, kept, legal⟩ := branch.exists_legal_profile hlower hupper
  refine ⟨fixed.profile cumulative hc hm hn, ?_⟩
  intro step history active
  have same := Sum.inl.inj ((branch.active step).symm.trans active)
  subst history
  obtain ⟨ledger, found⟩ := adversary.ledgerAt_of_run (branch.active step)
  exact ⟨ledger, found, recognizes step ledger found cumulative hc hm hn (kept step)
    (legal step _ (branch.active step))⟩


end FairDivision.BF.Addendum.CakeLowerFixedCopiesLimit
