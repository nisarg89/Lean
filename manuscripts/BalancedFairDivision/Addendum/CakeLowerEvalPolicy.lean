import BalancedFairDivision.Addendum.CakeLowerReplyBridge
import BalancedFairDivision.Addendum.CakeRigidBlocks

/-! Eval in “Answering the queries”: derive each perturbation grid from finite
tracked coordinates and the hidden cuts. `exists_displaced_realization` uses
`exists_ledger_move`; `fixed_copy_reply_transition` updates the same history. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerEvalPolicy

open Set CakeQueryModel CakePerturbation CakeRigidMeasureLedger CakeRigidLedgerStep
open CakeLowerReplyBridge
open CakeRigidBlocks (bandMass)
open FairDivision.Cake.CumulativeLimits (leftEndpoint rightEndpoint)

private abbrev interior (cut : Fin 3) : Fin 5 := cut.succ.castSucc

/-- In addition to legality and strict slopes, carry a finite support for the
recorded coordinates and keep those coordinates off the interior hidden cuts. -/
structure HiddenState {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
    (ledger : Ledger fixed lower upper history) where
  support : Finset (Row × Point)
  covers : ∀ row point value, ledger.recorded row point value → (row, point) ∈ support
  hidden : Fin 2 → Fin 5 → Point
  starts : ∀ copy, hidden copy 0 = leftEndpoint
  ends : ∀ copy, hidden copy 4 = rightEndpoint
  ordered : ∀ copy, StrictMono (hidden copy)
  favorites : ∀ copy, FavoriteMasses bandMass
    (pieceMass fun row cut => ledger.stage.cdf (copy, row) (hidden copy cut))
  separate : ∀ copy row point, ((copy, row), point) ∈ support →
    ∀ cut : Fin 3, hidden copy cut.succ.castSucc ≠ point

variable {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
  {ledger : Ledger fixed lower upper history}

/-- Use the canonical hidden knot when the point is hidden, and the current
recorded coordinate-value pair otherwise. -/
noncomputable def knot (data : HiddenState ledger) (copy : Fin 2) (row : Fin 4)
    (point : Point) : Knot := by
  classical
  exact if h : ∃ cut, data.hidden copy cut = point then .hidden row (Classical.choose h)
    else .recorded point (ledger.stage.cdf (copy, row) point)

theorem knot_hidden (data : HiddenState ledger) (copy : Fin 2) (row : Fin 4)
    (cut : Fin 5) : knot data copy row (data.hidden copy cut) = .hidden row cut := by
  classical
  let h : ∃ i, data.hidden copy i = data.hidden copy cut := ⟨cut, rfl⟩
  unfold knot
  rw [dite_eq_left h]
  exact congrArg (Knot.hidden row) ((data.ordered copy).injective (Classical.choose_spec h))

theorem knot_position (data : HiddenState ledger) (copy : Fin 2) (row : Fin 4)
    (point : Point) : (knot data copy row point).position
      (fun cut => data.hidden copy cut)
      (fun row cut => ledger.stage.cdf (copy, row) (data.hidden copy cut)) =
      ((point : ℝ), ledger.stage.cdf (copy, row) point) := by
  classical
  unfold knot
  split
  · rename_i h
    simp only [Knot.position, Classical.choose_spec h]
  · rfl

private def horizontal (_ : Fin 5) : ℝ := 1
private def vertical (_ : Fin 4) : ℝ := 0

private theorem interior_or_boundary (cut : Fin 5) :
    cut = 0 ∨ cut = 4 ∨ ∃ i : Fin 3, interior i = cut := by
  fin_cases cut
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)
  · exact Or.inr (Or.inl rfl)

private theorem knot_fixed (data : HiddenState ledger) (copy : Fin 2) (row : Fin 4)
    (point : Point) (mem : ((copy, row), point) ∈ data.support) (t : ℝ) :
    (knot data copy row point).move (fun cut => data.hidden copy cut)
      (fun row cut => ledger.stage.cdf (copy, row) (data.hidden copy cut)) horizontal vertical t =
      ((point : ℝ), ledger.stage.cdf (copy, row) point) := by
  classical
  unfold knot
  split
  · rename_i h
    have he := Classical.choose_spec h
    rcases interior_or_boundary (Classical.choose h) with hc | hc | ⟨cut, hc⟩
    · rw [hc] at he
      simp [Knot.move, Knot.position, Knot.velocity, hc, he, vertical]
    · rw [hc] at he
      simp [Knot.move, Knot.position, Knot.velocity, hc, he, vertical]
    · exact (data.separate copy row point mem cut
        ((congrArg (data.hidden copy) hc).trans he)).elim
  · simp [Knot.move, Knot.position, Knot.velocity]

private structure CopyMove (data : HiddenState ledger) (copy : Fin 2) (left right : Point) where
  f : Fin 4 → ℝ → ℝ
  hidden : Fin 5 → Point
  starts : hidden 0 = leftEndpoint
  ends : hidden 4 = rightEndpoint
  ordered : StrictMono hidden
  fits : ∀ row, Continuous (f row) ∧ StrictMono (f row) ∧ f row 0 = 0 ∧ f row 1 = 1 ∧
    ∀ x y, x < y → StrictSegment lower upper x y (f row x) (f row y)
  favorites : FavoriteMasses bandMass (pieceMass fun row cut => f row (hidden cut))
  keeps : ∀ row point, ((copy, row), point) ∈ data.support →
    f row point = ledger.stage.cdf (copy, row) point
  separate : ∀ row point, ((copy, row), point) ∈ data.support →
    ∀ cut : Fin 3, hidden (interior cut) ≠ point
  avoids : ∀ cut : Fin 3,
    hidden (interior cut) ≠ (fixed.block copy).coordinate copy left ∧
    hidden (interior cut) ≠ (fixed.block copy).coordinate copy right

private theorem interior_ne_boundary (cut : Fin 3) :
    ¬ (interior cut = 0 ∨ interior cut = 4) := by
  fin_cases cut <;> decide

private theorem move_copy (data : HiddenState ledger) (copy : Fin 2)
    (left right : Point) (hlo : 0 < lower) (hhi : lower < upper) :
    Nonempty (CopyMove data copy left right) := by
  classical
  let Index := Fin 5 ⊕ ↥data.support
  let Target := Bool ⊕ ↥data.support
  have : Finite Index := by dsimp [Index]; infer_instance
  have : Finite Target := by dsimp [Target]; infer_instance
  let point (row : Fin 4) : Index → Point
    | .inl cut => data.hidden copy cut
    | .inr entry => if entry.val.1 = (copy, row) then entry.val.2 else data.hidden copy 0
  let grid (row : Fin 4) (index : Index) := knot data copy row (point row index)
  let x (cut : Fin 5) : ℝ := data.hidden copy cut
  let y (row : Fin 4) (cut : Fin 5) := ledger.stage.cdf (copy, row) (data.hidden copy cut)
  let target : Target → Point
    | .inl b => (fixed.block copy).coordinate copy (if b then right else left)
    | .inr entry => entry.val.2
  have pos (row : Fin 4) (i : Index) : (grid row i).position x y =
      ((point row i : ℝ), ledger.stage.cdf (copy, row) (point row i)) :=
    knot_position data copy row (point row i)
  obtain ⟨t, _, _, _, haway, f, fits, hfit⟩ :=
    exists_displaced_realization (Index := Index) (Avoid := Fin 3 × Target)
      hlo hhi (zero_lt_one : (0 : ℝ) < 1) x y horizontal vertical grid Sum.inl
      (fun row cut => knot_hidden data copy row cut)
      (congrArg Subtype.val (data.starts copy)) (congrArg Subtype.val (data.ends copy))
      (fun row => by simpa only [y, data.starts] using (ledger.stage.normalized (copy, row)).1)
      (fun row => by simpa only [y, data.ends] using (ledger.stage.normalized (copy, row)).2)
      (fun row i => by rw [pos]; exact (point row i).property)
      (fun row i j h => by
        rw [pos, pos] at h
        exact congrArg (knot data copy row) (Subtype.ext h))
      (fun row i j h => by
        rw [pos, pos] at h ⊢
        exact ledger.strict (copy, row) (point row i) (point row j) h)
      (data.favorites copy) (fun p => .hidden 0 (interior p.1)) (fun _ => false)
      (fun p => (target p.2 : ℝ))
      (fun p => by
        change (if interior p.1 = 0 ∨ interior p.1 = 4 then (0 : ℝ)
          else horizontal (interior p.1)) ≠ 0
        rw [ite_eq_right (interior_ne_boundary p.1)]
        exact one_ne_zero)
  let moved (cut : Fin 5) : ℝ :=
    ((Knot.hidden 0 cut).move x y horizontal vertical t).1
  have hiddenFit (row : Fin 4) (cut : Fin 5) : moved cut ∈ Icc (0 : ℝ) 1 ∧
      f row (moved cut) = y row cut := by
    have hk := hfit row (Sum.inl cut)
    have eqKnot : grid row (Sum.inl cut) = .hidden row cut := knot_hidden data copy row cut
    rw [eqKnot] at hk
    simpa [moved, Knot.move, Knot.position, Knot.velocity, vertical] using hk
  let hidden (cut : Fin 5) : Point := ⟨moved cut, (hiddenFit 0 cut).1⟩
  have noTarget (cut : Fin 3) (p : Target) : hidden (interior cut) ≠ target p := by
    intro he
    exact (haway (cut, p)) (congrArg Subtype.val he)
  refine ⟨⟨f, hidden, ?_, ?_, ?_, fits, ?_, ?_, ?_, ?_⟩⟩
  · apply Subtype.ext
    simpa [hidden, moved, Knot.move, Knot.position, Knot.velocity, x] using
      congrArg Subtype.val (data.starts copy)
  · apply Subtype.ext
    simpa [hidden, moved, Knot.move, Knot.position, Knot.velocity, x] using
      congrArg Subtype.val (data.ends copy)
  · intro i j hij
    have hy : y 0 i < y 0 j := by
      have hx : data.hidden copy i < data.hidden copy j := data.ordered copy hij
      have hs := ledger.strict (copy, 0) _ _ hx
      exact sub_pos.mp ((mul_pos hlo (sub_pos.mpr hs.1)).trans hs.2.1)
    change moved i < moved j
    exact (fits 0).2.1.lt_iff_lt.mp (by rwa [(hiddenFit 0 i).2, (hiddenFit 0 j).2])
  · have masses : (pieceMass fun row cut => f row (hidden cut)) = pieceMass y := by
      funext row piece
      exact congrArg₂ (· - ·) (hiddenFit row piece.succ).2 (hiddenFit row piece.castSucc).2
    rw [masses]
    exact data.favorites copy
  · intro row p hp
    have hk := hfit row (Sum.inr ⟨((copy, row), p), hp⟩)
    have eqKnot : grid row (Sum.inr ⟨((copy, row), p), hp⟩) = knot data copy row p := by
      simp [grid, point]
    rw [eqKnot, knot_fixed data copy row p hp t] at hk
    exact hk.2
  · intro row p hp cut
    exact noTarget cut (.inr ⟨((copy, row), p), hp⟩)
  · exact fun cut => ⟨noTarget cut (.inl false), noTarget cut (.inl true)⟩

/-- The Eval reply is the difference of global cumulative values after moving
both copies. Its successor still has a finite, hidden-cut-free ledger. -/
structure EvalResult (ledger : Ledger fixed lower upper history) (agent : Fin 16)
    (left right : Point) (ordered : left ≤ right) where
  reply : ℝ
  next : Ledger fixed lower upper (⟨.eval agent left right ordered, reply⟩ :: history)
  hiddenState : HiddenState next
  computes : reply = (profile16 (next.stage.profile fixed) agent).value 0 right -
    (profile16 (next.stage.profile fixed) agent).value 0 left
  recorded_eq : next.recorded = fixed.recordedAfterReply ledger.recorded next.stage.cdf
    (rigidQuery (.eval agent left right ordered)) (rigidReply reply)
  avoids : ∀ copy (cut : Fin 3),
    let point := physical copy (fixed.block copy).left (fixed.block copy).right
      (hiddenState.hidden copy cut.succ.castSucc)
    point ≠ (left : ℝ) ∧ point ≠ (right : ℝ)

private noncomputable def evalSupport (fixed : FixedCopies) (agent : RigidAgent)
    (left right : Point) : Finset (Row × Point) := by
  classical
  exact match agent.2 with
  | .inl row => {((agent.1, row), (fixed.block agent.1).coordinate agent.1 left),
      ((agent.1, row), (fixed.block agent.1).coordinate agent.1 right)}
  | .inr _ => ∅

private theorem mem_evalSupport {agent : RigidAgent} {row : Row} {left right physical : Point}
    (hagent : (row.1, Sum.inl row.2) = agent) (hphysical : physical = left ∨ physical = right) :
    (row, (fixed.block row.1).coordinate row.1 physical) ∈ evalSupport fixed agent left right := by
  classical
  subst agent
  rcases row with ⟨copy, r⟩
  rcases hphysical with rfl | rfl <;> simp [evalSupport]

private theorem evalSupport_cases {agent : RigidAgent} {row : Row} {left right p : Point}
    (h : (row, p) ∈ evalSupport fixed agent left right) :
    p = (fixed.block row.1).coordinate row.1 left ∨
    p = (fixed.block row.1).coordinate row.1 right := by
  classical
  rcases agent with ⟨copy, r | r⟩
  · have hh : (row, p) = ((copy, r), (fixed.block copy).coordinate copy left) ∨
        (row, p) = ((copy, r), (fixed.block copy).coordinate copy right) := by
      simpa [evalSupport] using h
    rcases hh with he | he
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      exact Or.inl rfl
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      exact Or.inr rfl
  · simp [evalSupport] at h

theorem exists_eval_response_mono (ledger : Ledger fixed lower upper history)
    (data : HiddenState ledger) (hlo : 0 < lower) (hhi : lower < upper)
    (agent : Fin 16) (left right : Point) (ordered : left ≤ right) :
    ∃ result : EvalResult ledger agent left right ordered,
      data.support ⊆ result.hiddenState.support := by
  classical
  let moved (copy : Fin 2) := Classical.choice (move_copy data copy left right hlo hhi)
  let stage : Stage :=
    ⟨fun row point => (moved row.1).f row.2 point,
      fun row => ((moved row.1).fits row.2).1.comp continuous_subtype_val,
      fun row _ _ h => ((moved row.1).fits row.2).2.1.monotone h,
      fun row => ⟨((moved row.1).fits row.2).2.2.1, ((moved row.1).fits row.2).2.2.2.1⟩⟩
  have keeps : stage.agrees ledger.recorded := fun row point value h =>
    ((moved row.1).keeps row.2 point (data.covers row point value h)).trans
      (ledger.agrees row point value h)
  have strict : stage.strict lower upper :=
    fun row x y h => ((moved row.1).fits row.2).2.2.2.2 x y h
  have legal := fixed.legal_of_tracked ledger.stage.continuous ledger.stage.monotone
    ledger.stage.normalized stage.continuous stage.monotone stage.normalized
    (fun row point value h => ⟨ledger.agrees row point value h, keeps row point value h⟩)
    ledger.tracked ledger.legal
  let query := Query.eval agent left right ordered
  let valuation := profile16 (stage.profile fixed) agent
  let reply : query.Reply := valuation.value 0 right - valuation.value 0 left
  have valid : query.Valid (profile16 (stage.profile fixed)) reply := by
    change valuation.value 0 right - valuation.value 0 left = valuation.value left right
    linarith only [valuation.value_add left.property.1 ordered]
  let recorded := fixed.recordedAfterReply ledger.recorded stage.cdf
    (rigidQuery query) (rigidReply reply)
  have step := fixed_copy_reply_transition fixed stage.continuous stage.monotone stage.normalized
    stage.continuous stage.monotone stage.normalized ledger.recorded ledger.tracked legal
    (fun row point value h => ⟨keeps row point value h, keeps row point value h⟩)
    (rigidQuery query) (rigidReply reply) ((valid_rigid_iff _ _ _).2 valid)
    (fun _ _ _ => rfl) strict
  let next : Ledger fixed lower upper (⟨query, reply⟩ :: history) :=
    ⟨stage, recorded, fixed.recordedAfterReply_value _ _ _ _ keeps, strict, step.1, step.2.1⟩
  let support := data.support ∪ evalSupport fixed (agentEquiv.symm agent) left right
  have cover : ∀ row point value, next.recorded row point value → (row, point) ∈ support := by
    intro row point value h
    apply Finset.mem_union.mpr
    change recorded row point value at h
    rcases h with old | ⟨physical, member, rfl, _⟩
    · exact Or.inl (data.covers row point value old)
    · right
      change ((row.1, Sum.inl row.2), physical) ∈
        [(agentEquiv.symm agent, left), (agentEquiv.symm agent, right)] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h
      · exact mem_evalSupport (congrArg Prod.fst h) (Or.inl (congrArg Prod.snd h))
      · exact mem_evalSupport (congrArg Prod.fst h) (Or.inr (congrArg Prod.snd h))
  let nextData : HiddenState next := by
    refine ⟨support, cover, (fun copy => (moved copy).hidden), (fun copy => (moved copy).starts),
      (fun copy => (moved copy).ends), (fun copy => (moved copy).ordered),
      (fun copy => (moved copy).favorites), ?_⟩
    intro copy row p hp cut
    rcases Finset.mem_union.mp hp with old | fresh
    · exact (moved copy).separate row p old cut
    · rcases evalSupport_cases fresh with h | h
      · simpa only [h] using ((moved copy).avoids cut).1
      · simpa only [h] using ((moved copy).avoids cut).2
  refine ⟨⟨reply, next, nextData, rfl, rfl, fun copy cut => ?_⟩, ?_⟩
  · exact ⟨(fixed.block copy).physical_ne_of_coordinate_ne copy _ ((moved copy).avoids cut).1,
      (fixed.block copy).physical_ne_of_coordinate_ne copy _ ((moved copy).avoids cut).2⟩
  · intro p hp
    exact Finset.mem_union.mpr (Or.inl hp)

theorem exists_eval_response (ledger : Ledger fixed lower upper history)
    (data : HiddenState ledger) (hlo : 0 < lower) (hhi : lower < upper)
    (agent : Fin 16) (left right : Point) (ordered : left ≤ right) :
    Nonempty (EvalResult ledger agent left right ordered) :=
  let ⟨result, _⟩ := exists_eval_response_mono ledger data hlo hhi agent left right ordered
  ⟨result⟩

theorem EvalResult.preserves {agent : Fin 16} {left right : Point} {ordered : left ≤ right}
    (result : EvalResult ledger agent left right ordered) {profile : Profile (Fin 16)}
    (realized : result.next.realizes profile) :
    ledger.realizes profile ∧ (Query.eval agent left right ordered).Valid profile result.reply := by
  obtain ⟨stage, agrees, rfl⟩ := realized
  have legal := fixed.legal_of_tracked result.next.stage.continuous result.next.stage.monotone
    result.next.stage.normalized stage.continuous stage.monotone stage.normalized
    (fun row point value h => ⟨result.next.agrees row point value h, agrees row point value h⟩)
    result.next.tracked result.next.legal
  refine ⟨⟨stage, ?_, rfl⟩, (valid_rigid_iff _ _ _).1 ?_⟩
  · intro row point value h
    apply agrees row point value
    rw [result.recorded_eq]
    exact Or.inl h
  · exact legal (rigidEntry ⟨Query.eval agent left right ordered, result.reply⟩) List.mem_cons_self


end FairDivision.BF.Addendum.CakeLowerEvalPolicy
