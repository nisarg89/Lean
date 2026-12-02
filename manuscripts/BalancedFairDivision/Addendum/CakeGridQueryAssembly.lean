import BalancedFairDivision.Addendum.CakeQueryModel
import BalancedFairDivision.Addendum.CakeGridTransport

/-! Assemble the cut-replacement phase after an interpolation candidate has been computed. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeGridQueryAssembly

open CakeQueryModel CakeGridTransport Set
open scoped BigOperators

def cakeStart : Point := ⟨0, le_rfl, zero_le_one⟩

noncomputable def recordedCut {Agent : Type*} (target : ℝ) : History Agent → Point
  | [] => cakeStart
  | ⟨.cut _ _ amount, some point⟩ :: tail =>
    if amount = target then point else recordedCut target tail
  | _ :: tail => recordedCut target tail

noncomputable def cutProtocol {Agent Output : Type*} (agent : Agent) (schedule : List ℝ)
    (finish : (ℝ → Point) → Output) : Protocol Agent Output := fun history =>
  match schedule[history.length]? with
  | some target => .inl (.cut agent cakeStart target)
  | none => .inr (finish (fun target => recordedCut target history))

theorem cutProtocol_progress {Agent Output : Type*} (agent : Agent) (schedule : List ℝ)
    (finish : (ℝ → Point) → Output) {profile : Profile Agent} {oracle : Oracle Agent}
    (hvalid : oracle.Valid profile)
    (hfeasible : ∀ target ∈ schedule, ∃ point, IsCut profile agent cakeStart target point)
    (steps : ℕ) (hsteps : steps ≤ schedule.length) :
    ∃ history : History Agent, (cutProtocol agent schedule finish).run oracle steps = .inl history ∧
      history.length = steps ∧ ∀ index (hin : index < steps),
        let target := schedule[index]'(hin.trans_le hsteps)
        IsCut profile agent cakeStart target (recordedCut target history) := by
  induction steps with
  | zero => exact ⟨[], rfl, rfl, fun index hin => (Nat.not_lt_zero index hin).elim⟩
  | succ steps ih =>
    have hindex : steps < schedule.length := hsteps
    obtain ⟨history, hrun, hlength, hrecorded⟩ := ih hindex.le
    let target := schedule[steps]
    let query : Query Agent := .cut agent cakeStart target
    have hreply := hvalid history query
    cases hanswer : (oracle history query : Option Point) with
    | none =>
      rw [hanswer] at hreply
      exact (hreply (hfeasible target (List.getElem_mem hindex))).elim
    | some point =>
      rw [hanswer] at hreply
      change IsCut profile agent cakeStart target point at hreply
      refine ⟨⟨query, some point⟩ :: history, ?_, by simp [hlength], ?_⟩
      · rw [Protocol.run, hrun]
        simp only [Protocol.advance, cutProtocol, hlength, List.getElem?_eq_getElem hindex]
        change Sum.inl (⟨query, oracle history query⟩ :: history) = _
        rw [hanswer]
      · intro index hin
        dsimp only
        change IsCut profile agent cakeStart schedule[index] (recordedCut schedule[index]
          (⟨.cut agent cakeStart target, some point⟩ :: history))
        by_cases heq : target = schedule[index]
        · simpa [recordedCut, heq] using hreply
        · have hne : index ≠ steps := by
            intro heqIndex
            subst index
            exact heq rfl
          have hlt : index < steps := by omega
          simpa [recordedCut, heq] using hrecorded index hlt

theorem cutProtocol_halts {Agent Output : Type*} (agent : Agent) (schedule : List ℝ)
    (finish : (ℝ → Point) → Output) {profile : Profile Agent} {oracle : Oracle Agent}
    (hvalid : oracle.Valid profile)
    (hfeasible : ∀ target ∈ schedule, ∃ point, IsCut profile agent cakeStart target point) :
    ∃ reply : ℝ → Point,
      (cutProtocol agent schedule finish).HaltsAt oracle (schedule.length + 1) (finish reply) ∧
        ∀ target ∈ schedule, IsCut profile agent cakeStart target (reply target) := by
  obtain ⟨history, hrun, hlength, hrecorded⟩ :=
    cutProtocol_progress agent schedule finish hvalid hfeasible schedule.length le_rfl
  refine ⟨fun target => recordedCut target history, ?_, ?_⟩
  · unfold Protocol.HaltsAt
    rw [Protocol.run, hrun]
    simp [Protocol.advance, cutProtocol, hlength]
  · intro target hmem
    obtain ⟨index, hin, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact hrecorded index hin

structure GridPlan (ι κ : Type*) where
  original : ι → Point
  cell : ι → κ
  lower : κ → Point
  upper : κ → Point
  interpolated : ℝ → ℝ
  internal : Finset ι

namespace GridPlan

variable {ι κ : Type*} (plan : GridPlan ι κ)

def target (index : ι) : ℝ := plan.interpolated (plan.original index)

def StrictTarget (index : ι) : Prop :=
  plan.interpolated (plan.lower (plan.cell index)) < plan.target index ∧
    plan.target index < plan.interpolated (plan.upper (plan.cell index))

def Requests (index : ι) : Prop := index ∈ plan.internal ∧ plan.StrictTarget index

noncomputable def schedule : List ℝ := by
  classical
  exact ((plan.internal.filter plan.StrictTarget).image plan.target).toList

theorem mem_schedule {amount : ℝ} : amount ∈ plan.schedule ↔
    ∃ index, plan.Requests index ∧ plan.target index = amount := by
  classical
  simp only [schedule, Finset.mem_toList, Finset.mem_image, Finset.mem_filter, Requests]

theorem schedule_nodup : plan.schedule.Nodup := by
  classical
  exact Finset.nodup_toList _

theorem schedule_length_le : plan.schedule.length ≤ plan.internal.card := by
  classical
  rw [schedule, Finset.length_toList]
  exact Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

noncomputable def replace (reply : ℝ → Point) (index : ι) : Point := by
  classical
  exact if plan.Requests index then reply (plan.target index) else plan.original index

theorem replace_eq_of_target_eq (reply : ℝ → Point) {first second : ι}
    (hfirst : plan.Requests first) (hsecond : plan.Requests second)
    (heq : plan.target first = plan.target second) :
    plan.replace reply first = plan.replace reply second := by
  classical
  simp [replace, hfirst, hsecond, heq]

theorem replace_eq_of_not_internal (reply : ℝ → Point) {index : ι}
    (hindex : index ∉ plan.internal) : plan.replace reply index = plan.original index := by
  classical
  simp [replace, Requests, hindex]

variable [Preorder ι] [LinearOrder κ]

/-- The interpolation data needed by the protocol, without importing its construction. -/
structure Valid (valuation : Valuation) : Prop where
  original_mono : Monotone plan.original
  cell_mono : Monotone plan.cell
  separated : ∀ ⦃first second⦄, first < second → plan.upper first ≤ plan.lower second
  interpolated_mono : Monotone plan.interpolated
  in_cell : ∀ index, (plan.original index : ℝ) ∈
    Icc (plan.lower (plan.cell index) : ℝ) (plan.upper (plan.cell index) : ℝ)
  lower_match : ∀ cell, valuation.value 0 (plan.lower cell) = plan.interpolated (plan.lower cell)
  upper_match : ∀ cell, valuation.value 0 (plan.upper cell) = plan.interpolated (plan.upper cell)
  fixed_geometry : ∀ index, ¬ plan.Requests index →
    plan.original index = plan.lower (plan.cell index) ∨
    plan.original index = plan.upper (plan.cell index) ∨
    plan.interpolated (plan.lower (plan.cell index)) = plan.interpolated (plan.upper (plan.cell index))

private theorem requests_of_strict {valuation : Valuation} (hv : plan.Valid valuation)
    {index : ι} (hstrict : plan.StrictTarget index) : plan.Requests index := by
  by_contra hfixed
  rcases hv.fixed_geometry index hfixed with hlower | hupper | hflat
  · exact (lt_irrefl _) (by simpa only [target, hlower] using hstrict.1)
  · exact (lt_irrefl _) (by simpa only [target, hupper] using hstrict.2)
  · exact (hstrict.1.trans hstrict.2).ne hflat

private theorem cumulative_mono (valuation : Valuation) : Monotone (valuation.value 0) :=
  fun _ _ horder => valuation.value_mono le_rfl horder

theorem schedule_feasible {Agent : Type*} (profile : Profile Agent) (agent : Agent)
    (hv : plan.Valid (profile agent)) {amount : ℝ} (hmem : amount ∈ plan.schedule) :
    ∃ point, IsCut profile agent cakeStart amount point := by
  obtain ⟨index, hrequest, rfl⟩ := plan.mem_schedule.mp hmem
  apply (Query.cut_feasible_iff profile agent cakeStart (plan.target index)).mpr
  change 0 ≤ plan.target index ∧ plan.target index ≤ (profile agent).value 0 1
  obtain ⟨hlower, hupper⟩ := hrequest.2
  rw [← hv.lower_match] at hlower
  rw [← hv.upper_match] at hupper
  exact ⟨((profile agent).value_nonneg _ _).trans hlower.le,
    hupper.le.trans (cumulative_mono (profile agent) (plan.upper (plan.cell index)).property.2)⟩

theorem replacement_spec {valuation : Valuation} (hv : plan.Valid valuation)
    (reply : ℝ → Point) (hreply : ∀ amount ∈ plan.schedule, valuation.value 0 (reply amount) = amount) :
    let after := plan.replace reply
    (∀ index, (after index : ℝ) ∈ Icc (plan.lower (plan.cell index) : ℝ)
      (plan.upper (plan.cell index) : ℝ)) ∧
    (∀ index, valuation.value 0 (after index) = plan.target index) ∧ Monotone after := by
  classical
  dsimp only
  have cumulative := cumulative_mono valuation
  have each (index : ι) :
      (plan.replace reply index : ℝ) ∈ Icc (plan.lower (plan.cell index) : ℝ)
        (plan.upper (plan.cell index) : ℝ) ∧
      valuation.value 0 (plan.replace reply index) = plan.target index := by
    by_cases hrequest : plan.Requests index
    · have hmatch := hreply (plan.target index) (plan.mem_schedule.mpr ⟨index, hrequest, rfl⟩)
      obtain ⟨hlower, hupper⟩ := hrequest.2
      rw [← hv.lower_match] at hlower
      rw [← hv.upper_match] at hupper
      have hinside := mem_Ioo_of_cumulative_match cumulative hlower hupper hmatch
      simpa only [replace, ite_eq_left hrequest] using
        And.intro (show (reply (plan.target index) : ℝ) ∈ Icc _ _ from ⟨hinside.1.le, hinside.2.le⟩)
          hmatch
    · simp only [replace, ite_eq_right hrequest]
      refine ⟨hv.in_cell index, ?_⟩
      rcases hv.fixed_geometry index hrequest with hlower | hupper | hflat
      · simpa only [target, hlower] using hv.lower_match (plan.cell index)
      · simpa only [target, hupper] using hv.upper_match (plan.cell index)
      · exact cumulative_match_on_flat_cell hv.interpolated_mono cumulative (hv.in_cell index)
          (hv.lower_match _) (hv.upper_match _) hflat
  refine ⟨fun index => (each index).1, fun index => (each index).2, ?_⟩
  change Monotone (fun index => (plan.replace reply index : ℝ))
  apply monotone_matched_cuts hv.cell_mono (fun _ _ hlt => hv.separated hlt)
    (fun _ => cumulative.monotoneOn _) (fun index => (each index).1) (fun index => (each index).2)
  · intro first second horder _
    exact hv.interpolated_mono (hv.original_mono horder)
  · intro first second horder hcell htarget
    by_cases hfirst : plan.Requests first
    · have hsecond := plan.requests_of_strict hv (index := second) (by
        simpa only [StrictTarget, ← hcell, ← htarget] using hfirst.2)
      exact le_of_eq (congrArg Subtype.val (plan.replace_eq_of_target_eq reply hfirst hsecond htarget))
    · have hsecond : ¬ plan.Requests second := fun hrequest =>
        hfirst (plan.requests_of_strict hv (index := first) (by
          simpa only [StrictTarget, hcell, htarget] using hrequest.2))
      simpa only [replace, ite_eq_right hfirst, ite_eq_right hsecond] using
        (show (plan.original first : ℝ) ≤ plan.original second from hv.original_mono horder)

noncomputable def protocol {Agent : Type*} (agent : Agent) : Protocol Agent (ι → Point) :=
  cutProtocol agent plan.schedule plan.replace

/-- Every valid run uses at most one cut query per internal cut, preserves cut
order, and gives the original two-interval candidate's common value. -/
theorem protocol_correct {Agent Piece : Type*} (agent : Agent) (pieces : Agent → Finset Piece)
    (left right : Piece → ι) (hordered : ∀ piece, left piece ≤ right piece)
    (htwo : ∀ owner, (pieces owner).card ≤ 2) (commonValue : ℝ)
    (hequal : ∀ owner, (∑ piece ∈ pieces owner,
      (plan.target (right piece) - plan.target (left piece))) = commonValue)
    {profile : Profile Agent} {oracle : Oracle Agent} (hvalid : oracle.Valid profile)
    (hv : plan.Valid (profile agent)) :
    ∃ queries reply,
      queries ≤ plan.internal.card ∧
      (plan.protocol agent).HaltsAt oracle (queries + 1) (plan.replace reply) ∧
      Monotone (plan.replace reply) ∧
      (∀ index, (plan.replace reply index : ℝ) ∈ Icc (plan.lower (plan.cell index) : ℝ)
        (plan.upper (plan.cell index) : ℝ)) ∧
      ∀ owner, (pieces owner).card ≤ 2 ∧
        (∑ piece ∈ pieces owner, (profile agent).value
          (plan.replace reply (left piece)) (plan.replace reply (right piece))) = commonValue := by
  obtain ⟨reply, hhalts, hreply⟩ := cutProtocol_halts agent plan.schedule plan.replace hvalid
    (fun _ hmem => plan.schedule_feasible profile agent hv hmem)
  obtain ⟨hmem, hmatch, hmono⟩ := plan.replacement_spec hv reply (fun amount hin =>
    (hreply amount hin).2)
  refine ⟨plan.schedule.length, reply, plan.schedule_length_le, hhalts, hmono, hmem, ?_⟩
  intro owner
  refine ⟨htwo owner, (Finset.sum_congr rfl fun piece _ => ?_).trans (hequal owner)⟩
  rw [← hmatch (right piece), ← hmatch (left piece)]
  have hadd := (profile agent).value_add (plan.replace reply (left piece)).property.1
    (show (plan.replace reply (left piece) : ℝ) ≤ plan.replace reply (right piece) from
      hmono (hordered piece))
  linarith

end GridPlan


end FairDivision.BF.Addendum.CakeGridQueryAssembly
