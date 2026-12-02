import BalancedFairDivision.Addendum.CakeAdversaryAssembly
import BalancedFairDivision.Addendum.CakePerturbation
import BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-! Finite ledger initialization and responses to ordinary cake queries. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeRigidLedgerStep

open CakeQueryModel CakeAdversaryAssembly
open CakeRigidMeasureLedger CakePerturbation
open FairDivision.Cake.CumulativeLimits (Normalized)

abbrev FiniteLedger {Agent : Type*}
    (recorded : Agent → Point → ℝ → Prop) (history : History Agent) : Prop :=
  ∀ entry ∈ history,
    CakeRigidMeasureLedger.records recorded entry.1 entry.2

theorem initial_ledger {Agent : Type*}
    (recorded : Agent → Point → ℝ → Prop) : FiniteLedger recorded [] := by
  simp [FiniteLedger]

theorem extend_eval_ledger {Agent : Type*}
    (recorded : Agent → Point → ℝ → Prop) {history : History Agent}
    (ledger : FiniteLedger recorded history) (agent : Agent)
    (left right : Point) (ordered : left ≤ right) (reply : ℝ)
    (left_recorded : ∃ value, recorded agent left value)
    (right_recorded : ∃ value, recorded agent right value) :
    FiniteLedger recorded (⟨.eval agent left right ordered, reply⟩ :: history) := by
  intro entry member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨left_recorded, right_recorded⟩
  · exact ledger entry member

theorem extend_cut_ledger {Agent : Type*}
    (recorded : Agent → Point → ℝ → Prop) {history : History Agent}
    (ledger : FiniteLedger recorded history) (agent : Agent) (left : Point)
    (amount : ℝ) (reply : Option Point)
    (left_recorded : ∃ value, recorded agent left value)
    (right_recorded : ∀ right, reply = some right → ∃ value, recorded agent right value) :
    FiniteLedger recorded (⟨.cut agent left amount, reply⟩ :: history) := by
  intro entry member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨left_recorded, right_recorded⟩
  · exact ledger entry member

theorem valid_of_ledger_step {Agent : Type*} {first second : Profile Agent}
    {recorded : Agent → Point → ℝ → Prop}
    (agrees : ∀ agent point value, recorded agent point value →
      (first agent).value 0 point = value ∧ (second agent).value 0 point = value)
    (query : Query Agent) (reply : query.Reply)
    (tracked : CakeRigidMeasureLedger.records recorded query reply)
    (valid : query.Valid first reply) : query.Valid second reply :=
  CakeRigidMeasureLedger.valid_of_recorded
    (first := first) (second := second) (recorded := recorded)
    agrees query reply tracked valid

def endpoints {Agent : Type*} (query : Query Agent) : query.Reply → List (Agent × Point) :=
  match query with
  | .eval agent left right _ => fun _ => [(agent, left), (agent, right)]
  | .cut agent left _ => fun reply => (agent, left) :: (reply.map (agent, ·)).toList

theorem records_iff_endpoints_recorded {Agent : Type*}
    (recorded : Agent → Point → ℝ → Prop) (query : Query Agent) (reply : query.Reply) :
    CakeRigidMeasureLedger.records recorded query reply ↔
      ∀ endpoint ∈ endpoints query reply, ∃ value, recorded endpoint.1 endpoint.2 value := by
  cases query with
  | eval agent left right ordered => simp [CakeRigidMeasureLedger.records, endpoints]
  | cut agent left amount => cases reply <;>
      simp [CakeRigidMeasureLedger.records, endpoints]

theorem records_mono {Agent : Type*} {recorded extended : Agent → Point → ℝ → Prop}
    (subset : ∀ agent point value, recorded agent point value → extended agent point value)
    (query : Query Agent) (reply : query.Reply)
    (tracked : CakeRigidMeasureLedger.records recorded query reply) :
    CakeRigidMeasureLedger.records extended query reply := by
  apply (records_iff_endpoints_recorded extended query reply).2
  intro endpoint member
  obtain ⟨value, recordedValue⟩ :=
    (records_iff_endpoints_recorded recorded query reply).1 tracked endpoint member
  exact ⟨value, subset endpoint.1 endpoint.2 value recordedValue⟩

theorem eval_endpoints_mem {Agent : Type*} (agent : Agent) (left right : Point)
    (ordered : left ≤ right) (reply : (Query.eval agent left right ordered).Reply) :
    (agent, left) ∈ endpoints (.eval agent left right ordered) reply ∧
      (agent, right) ∈ endpoints (.eval agent left right ordered) reply := by
  constructor
  · change (agent, left) ∈ [(agent, left), (agent, right)]
    exact List.Mem.head _
  · change (agent, right) ∈ [(agent, left), (agent, right)]
    apply List.Mem.tail
    exact List.Mem.head _

theorem valid_of_endpoints {Agent : Type*} {first second : Profile Agent}
    (query : Query Agent) (reply : query.Reply)
    (agree : ∀ pair ∈ endpoints query reply,
      (first pair.1).value 0 pair.2 = (second pair.1).value 0 pair.2)
    (valid : query.Valid first reply) : query.Valid second reply := by
  have interval {agent : Agent} {left right : Point} (ordered : left ≤ right)
      (start : (first agent).value 0 left = (second agent).value 0 left)
      (finish : (first agent).value 0 right = (second agent).value 0 right) :
      (first agent).value left right = (second agent).value left right := by
    linarith [(first agent).value_add left.property.1 ordered,
      (second agent).value_add left.property.1 ordered]
  cases query with
  | eval agent left right ordered =>
    obtain ⟨left_mem, right_mem⟩ := eval_endpoints_mem agent left right ordered reply
    exact valid.trans (interval ordered (agree (agent, left) left_mem)
      (agree (agent, right) right_mem))
  | cut agent left amount =>
    have start := agree (agent, left) (by simp [endpoints])
    cases reply with
    | none =>
      change ¬ ∃ right, IsCut first agent left amount right at valid
      change ¬ ∃ right, IsCut second agent left amount right
      rw [Query.cut_feasible_iff] at valid ⊢
      have same := interval (right := (1 : Point)) left.property.2 start (by simp)
      exact same ▸ valid
    | some right =>
      exact ⟨valid.1, (interval valid.1 start
        (agree (agent, right) (by simp [endpoints]))).symm.trans valid.2⟩

/-- Every pair of recorded local knots satisfies the strict perturbation bounds. -/
def StrictKnots (lower upper : ℝ) (recorded : Row → Point → ℝ → Prop) : Prop :=
  ∀ row left leftValue right rightValue, recorded row left leftValue →
    recorded row right rightValue → left < right →
      CakePerturbation.StrictSegment lower upper (left : ℝ) (right : ℝ) leftValue rightValue

end FairDivision.BF.Addendum.CakeRigidLedgerStep

namespace FairDivision.BF.Addendum.CakeRigidMeasureLedger.FixedCopies

open CakeQueryModel CakeRigidMeasureLedger CakePerturbation
open FairDivision.Cake.CumulativeLimits (Normalized)
open FairDivision.BF.Addendum.CakeRigidLedgerStep

/-- Add the local values at exactly the moving-agent endpoints emitted by a reply.
For an infeasible Cut, `endpoints` contains only the left endpoint. -/
def recordedAfterReply (fixed : FixedCopies)
    (recorded : Row → Point → ℝ → Prop) (f : LocalCdfs)
    (query : Query RigidAgent) (reply : query.Reply) : Row → Point → ℝ → Prop :=
  fun row point value => recorded row point value ∨
    ∃ physical, ((row.1, Sum.inl row.2), physical) ∈ endpoints query reply ∧
      (fixed.block row.1).coordinate row.1 physical = point ∧ f row point = value

theorem tracks_mono (fixed : FixedCopies)
    {recorded extended : Row → Point → ℝ → Prop}
    (subset : ∀ row point value, recorded row point value → extended row point value)
    (agent : RigidAgent) (point : Point) :
    fixed.tracks recorded agent point → fixed.tracks extended agent point := by
  rcases agent with ⟨copy, agent⟩
  cases agent with
  | inl row =>
    intro tracked
    change (∃ value, recorded (copy, row) ((fixed.block copy).coordinate copy point) value) at tracked
    obtain ⟨value, tracked⟩ := tracked
    exact ⟨value, subset (copy, row) _ value tracked⟩
  | inr auxiliary => change True → True; exact fun _ => trivial

theorem recordedAfterReply_of_endpoint (fixed : FixedCopies)
    (recorded : Row → Point → ℝ → Prop) (f : LocalCdfs)
    (query : Query RigidAgent) (reply : query.Reply) (row : Row) (physical : Point)
    (member : ((row.1, Sum.inl row.2), physical) ∈ endpoints query reply) :
    ∃ value, fixed.recordedAfterReply recorded f query reply row
      ((fixed.block row.1).coordinate row.1 physical) value := by
  refine ⟨f row ((fixed.block row.1).coordinate row.1 physical), Or.inr ?_⟩
  exact ⟨physical, member, rfl, rfl⟩

theorem records_after_reply (fixed : FixedCopies)
    (recorded : Row → Point → ℝ → Prop) (f : LocalCdfs)
    (query : Query RigidAgent) (reply : query.Reply) :
    CakeRigidMeasureLedger.records
      (fun agent point _ => fixed.tracks (fixed.recordedAfterReply recorded f query reply) agent point)
      query reply := by
  apply (records_iff_endpoints_recorded _ query reply).2
  intro endpoint member
  rcases endpoint with ⟨⟨copy, agent⟩, physical⟩
  cases agent with
  | inl row =>
    refine ⟨0, ?_⟩
    change ∃ value, fixed.recordedAfterReply recorded f query reply (copy, row)
      ((fixed.block copy).coordinate copy physical) value
    exact fixed.recordedAfterReply_of_endpoint recorded f query reply (copy, row) physical member
  | inr auxiliary => exact ⟨0, by simp [FixedCopies.tracks]⟩

theorem recordedAfterReply_value (fixed : FixedCopies)
    (recorded : Row → Point → ℝ → Prop) (f : LocalCdfs)
    (query : Query RigidAgent) (reply : query.Reply)
    (agrees : ∀ row point value, recorded row point value → f row point = value) :
    ∀ row point value, fixed.recordedAfterReply recorded f query reply row point value →
      f row point = value := by
  intro row point value tracked
  rcases tracked with tracked | ⟨physical, member, rfl, rfl⟩
  · exact agrees row point value tracked
  · rfl

theorem strictKnots_after_reply (fixed : FixedCopies)
    (recorded : Row → Point → ℝ → Prop) (f : LocalCdfs)
    (query : Query RigidAgent) (reply : query.Reply) {lower upper : ℝ}
    (agrees : ∀ row point value, recorded row point value → f row point = value)
    (strict : ∀ row (left right : Point), left < right →
      CakePerturbation.StrictSegment lower upper (left : ℝ) (right : ℝ)
        (f row left) (f row right)) :
    StrictKnots lower upper (fixed.recordedAfterReply recorded f query reply) := by
  intro row left leftValue right rightValue leftTracked rightTracked ordered
  have leftValue' := fixed.recordedAfterReply_value recorded f query reply agrees
    row left leftValue leftTracked
  have rightValue' := fixed.recordedAfterReply_value recorded f query reply agrees
    row right rightValue rightTracked
  simpa [leftValue', rightValue'] using strict row left right ordered

theorem profile_cumulative_eq (fixed : FixedCopies)
    {f g : LocalCdfs}
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row))
    (gc : ∀ row, Continuous (g row)) (gm : ∀ row, Monotone (g row))
    (gnorm : ∀ row, Normalized (g row))
    (copy : Fin 2) (row : Fin 4) (point : Point)
    (same : f (copy, row) ((fixed.block copy).coordinate copy point) =
      g (copy, row) ((fixed.block copy).coordinate copy point)) :
    (fixed.profile f fc fm fnorm (copy, .inl row)).value 0 point =
      (fixed.profile g gc gm gnorm (copy, .inl row)).value 0 point := by
  rw [fixed.profile_cumulative, fixed.profile_cumulative]
  simp [FixedCopies.cdf, CakeRigidMeasureLedger.HBlock.cdf, same]

theorem profile_eq_at_reply_endpoints (fixed : FixedCopies)
    {f g : LocalCdfs}
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row))
    (gc : ∀ row, Continuous (g row)) (gm : ∀ row, Monotone (g row))
    (gnorm : ∀ row, Normalized (g row))
    (query : Query RigidAgent) (reply : query.Reply)
    (agrees : ∀ row physical,
      ((row.1, Sum.inl row.2), physical) ∈ endpoints query reply →
        f row ((fixed.block row.1).coordinate row.1 physical) =
          g row ((fixed.block row.1).coordinate row.1 physical)) :
    ∀ pair ∈ endpoints query reply,
      (fixed.profile f fc fm fnorm pair.1).value 0 pair.2 =
        (fixed.profile g gc gm gnorm pair.1).value 0 pair.2 := by
  intro ⟨agent, physical⟩ member
  rcases agent with ⟨copy, agent⟩
  cases agent with
  | inl row =>
    exact fixed.profile_cumulative_eq fc fm fnorm gc gm gnorm copy row physical
      (agrees (copy, row) physical (by simpa using member))
  | inr auxiliary => rfl

end FairDivision.BF.Addendum.CakeRigidMeasureLedger.FixedCopies

namespace FairDivision.BF.Addendum.CakeRigidLedgerStep

open CakeQueryModel CakeAdversaryAssembly
open CakeRigidMeasureLedger CakePerturbation
open FairDivision.Cake.CumulativeLimits (Normalized)

/-- A valid ordinary reply extends the fixed-copy ledger, preserves prior-history
legality, transfers the reply to any profile agreeing at the new knots, and keeps
all strict local knot constraints. Output rejection remains an assembly-level step. -/
theorem fixed_copy_reply_transition (fixed : FixedCopies)
    {f g : LocalCdfs}
    (fc : ∀ row, Continuous (f row)) (fm : ∀ row, Monotone (f row))
    (fnorm : ∀ row, Normalized (f row))
    (gc : ∀ row, Continuous (g row)) (gm : ∀ row, Monotone (g row))
    (gnorm : ∀ row, Normalized (g row))
    (recorded : Row → Point → ℝ → Prop) {history : History RigidAgent}
    (ledger : FiniteLedger (fun agent point _ => fixed.tracks recorded agent point) history)
    (legal : CakeAdversaryAssembly.Legal (fixed.profile f fc fm fnorm) history)
    (agrees : ∀ row point value, recorded row point value →
      f row point = value ∧ g row point = value)
    (query : Query RigidAgent) (reply : query.Reply)
    (valid : query.Valid (fixed.profile f fc fm fnorm) reply)
    (freshAgree : ∀ row physical,
      ((row.1, Sum.inl row.2), physical) ∈ endpoints query reply →
        f row ((fixed.block row.1).coordinate row.1 physical) =
          g row ((fixed.block row.1).coordinate row.1 physical))
    {lower upper : ℝ}
    (strict : ∀ row (left right : Point), left < right →
      CakePerturbation.StrictSegment lower upper (left : ℝ) (right : ℝ)
        (f row left) (f row right)) :
    FiniteLedger
        (fun agent point _ => fixed.tracks
          (fixed.recordedAfterReply recorded f query reply) agent point)
        (⟨query, reply⟩ :: history) ∧
      CakeAdversaryAssembly.Legal (fixed.profile g gc gm gnorm) (⟨query, reply⟩ :: history) ∧
      StrictKnots lower upper (fixed.recordedAfterReply recorded f query reply) := by
  let after := fixed.recordedAfterReply recorded f query reply
  have oldSubset : ∀ row point value, recorded row point value → after row point value := by
    intro row point value member
    exact Or.inl member
  have trackSubset := fixed.tracks_mono oldSubset
  have oldTracked : ∀ entry ∈ history,
      CakeRigidMeasureLedger.records
        (fun agent point _ => fixed.tracks after agent point) entry.1 entry.2 := by
    intro entry member
    exact records_mono
      (recorded := fun agent point _ => fixed.tracks recorded agent point)
      (extended := fun agent point _ => fixed.tracks after agent point)
      (fun agent point value tracked => trackSubset agent point tracked)
      entry.1 entry.2 (ledger entry member)
  have replyTracked := fixed.records_after_reply recorded f query reply
  have ledgerAfter : FiniteLedger (fun agent point _ => fixed.tracks after agent point)
      (⟨query, reply⟩ :: history) := by
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact replyTracked
    · exact oldTracked entry member
  have agreesAfter : ∀ row point value, after row point value →
      f row point = value ∧ g row point = value := by
    intro row point value tracked
    rcases tracked with old | ⟨physical, member, rfl, rfl⟩
    · exact agrees row point value old
    · exact ⟨rfl, (freshAgree row physical member).symm⟩
  have legalAfter := fixed.legal_of_tracked fc fm fnorm gc gm gnorm agreesAfter
    oldTracked legal
  have validAfter := valid_of_endpoints query reply
    (fixed.profile_eq_at_reply_endpoints fc fm fnorm gc gm gnorm query reply freshAgree) valid
  have legalExtended : CakeAdversaryAssembly.Legal (fixed.profile g gc gm gnorm)
      (⟨query, reply⟩ :: history) := by
    intro entry member
    rcases List.mem_cons.mp member with rfl | member
    · exact validAfter
    · exact legalAfter entry member
  have sourceAgrees : ∀ row point value, recorded row point value → f row point = value :=
    fun row point value tracked => (agrees row point value tracked).1
  exact ⟨ledgerAfter, legalExtended,
    fixed.strictKnots_after_reply recorded f query reply sourceAgrees strict⟩


end FairDivision.BF.Addendum.CakeRigidLedgerStep
