import BalancedFairDivision.Addendum.CakeQueryLowerDisplace
import BalancedFairDivision.Addendum.CakeLowerLocalH
import BalancedFairDivision.Addendum.CakeLowerResponseAssembly
import BalancedFairDivision.Addendum.CakeLowerPrefixRetention

/-!
At a finite halt, displace both local H grids off the same physical output. The
five-target `CakeQueryLowerDisplace.displace_output_endpoints` uses the same
finite-avoidance primitive as this all-slot version. The fixed-copy history
transfer keeps all previous replies valid. The response state's finite support
supplies both grids via the Eval policy's canonical knot adapter. Local
extraction from acceptable outputs is separate.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerDisplacedOutput

open Set Filter CakeQueryModel CakePerturbation CakeRigidMeasureLedger CakeLowerReplyBridge
open CakeAdversaryAssembly (Legal)
open CakeLowerEvalPolicy (HiddenState knot knot_hidden knot_position)
open CakeLowerLocalH (Slot pieceValue LocalExtraction)
open CakeLowerPrefixRetention (OrderedSlots exists_orderedSlots)
open CakeLowerResponseAssembly (State)
open CakeQueryLowerHeadline (Division Acceptable IsTwoIntervalUnion not_acceptable_of_not_two_connected)
open CakeRigidBlocks (bandMass)
open FairDivision.Cake.CumulativeLimits (leftEndpoint rightEndpoint)
open scoped Topology

/-- A finite grid for one copy, with genuinely fixed knots for every interior record.
Boundary records can instead be represented by the normalized hidden boundary knots. -/
structure CopyGrid (Index : Type*) (recorded : Fin 4 → Point → ℝ → Prop)
    (lower upper : ℝ) where
  abscissa : Fin 5 → ℝ
  ordinate : Fin 4 → Fin 5 → ℝ
  horizontal : Fin 5 → ℝ
  vertical : Fin 4 → ℝ
  grid : Fin 4 → Index → Knot
  hidden : Fin 5 → Index
  hidden_eq : ∀ row cut, grid row (hidden cut) = .hidden row cut
  firstX : abscissa 0 = 0
  lastX : abscissa 4 = 1
  firstY : ∀ row, ordinate row 0 = 0
  lastY : ∀ row, ordinate row 4 = 1
  ordered : StrictMono abscissa
  inRange : ∀ row index, ((grid row index).position abscissa ordinate).1 ∈ Icc (0 : ℝ) 1
  distinct : ∀ row i j, ((grid row i).position abscissa ordinate).1 =
    ((grid row j).position abscissa ordinate).1 → grid row i = grid row j
  strict : ∀ row i j, ((grid row i).position abscissa ordinate).1 <
    ((grid row j).position abscissa ordinate).1 →
    StrictSegment lower upper ((grid row i).position abscissa ordinate).1
      ((grid row j).position abscissa ordinate).1 ((grid row i).position abscissa ordinate).2
      ((grid row j).position abscissa ordinate).2
  favorites : FavoriteMasses bandMass (pieceMass ordinate)
  moving : ∀ cut : Fin 3, horizontal cut.succ.castSucc ≠ 0
  covers : ∀ row (point : Point) value, recorded row point value →
    0 < (point : ℝ) → (point : ℝ) < 1 → ∃ index, grid row index = .recorded (point : ℝ) value

/-- Index the hidden cuts and the committed finite support together. -/
abbrev GridIndex {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
    {ledger : Ledger fixed lower upper history} (data : HiddenState ledger) :=
  Fin 5 ⊕ ↥data.support

/-- The Eval policy's canonical knots form the halt grid. Every recorded interior
coordinate is present as a fixed knot with exactly its committed value. -/
noncomputable def copyGrid {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
    {ledger : Ledger fixed lower upper history} (data : HiddenState ledger) (copy : Fin 2) :
    CopyGrid (GridIndex data) (fun row => ledger.recorded (copy, row)) lower upper := by
  classical
  let point (row : Fin 4) : GridIndex data → Point
    | .inl cut => data.hidden copy cut
    | .inr entry => if entry.val.1 = (copy, row) then entry.val.2 else data.hidden copy 0
  let grid (row : Fin 4) (index : GridIndex data) := knot data copy row (point row index)
  let x (cut : Fin 5) : ℝ := data.hidden copy cut
  let y (row : Fin 4) (cut : Fin 5) := ledger.stage.cdf (copy, row) (data.hidden copy cut)
  have pos (row : Fin 4) (i : GridIndex data) : (grid row i).position x y =
      ((point row i : ℝ), ledger.stage.cdf (copy, row) (point row i)) :=
    knot_position data copy row (point row i)
  refine
    { abscissa := x
      ordinate := y
      horizontal := fun _ => 1
      vertical := fun _ => 0
      grid := grid
      hidden := Sum.inl
      hidden_eq := fun row cut => knot_hidden data copy row cut
      firstX := congrArg Subtype.val (data.starts copy)
      lastX := congrArg Subtype.val (data.ends copy)
      firstY := fun row => by
        simpa only [y, data.starts] using (ledger.stage.normalized (copy, row)).1
      lastY := fun row => by
        simpa only [y, data.ends] using (ledger.stage.normalized (copy, row)).2
      ordered := fun _ _ h => data.ordered copy h
      inRange := fun row i => by rw [pos]; exact (point row i).property
      distinct := ?_
      strict := ?_
      favorites := data.favorites copy
      moving := fun _ => one_ne_zero
      covers := ?_ }
  · intro row i j h
    rw [pos, pos] at h
    exact congrArg (knot data copy row) (Subtype.ext h)
  · intro row i j h
    rw [pos, pos] at h ⊢
    exact ledger.strict (copy, row) (point row i) (point row j) h
  · intro row p value hrecord hp0 hp1
    have mem := data.covers (copy, row) p value hrecord
    let idx : GridIndex data := .inr ⟨((copy, row), p), mem⟩
    have hpL : p ≠ leftEndpoint := fun h => hp0.ne' (congrArg Subtype.val h)
    have hpR : p ≠ rightEndpoint := fun h => hp1.ne (congrArg Subtype.val h)
    have notHidden : ¬ ∃ cut, data.hidden copy cut = p := by
      rintro ⟨cut, hcut⟩
      fin_cases cut
      · exact hpL (hcut.symm.trans (data.starts copy))
      · exact data.separate copy row p mem 0 hcut
      · exact data.separate copy row p mem 1 hcut
      · exact data.separate copy row p mem 2 hcut
      · exact hpR (hcut.symm.trans (data.ends copy))
    refine ⟨idx, ?_⟩
    have atPoint : point row idx = p := by simp [point, idx]
    change knot data copy row (point row idx) = _
    rw [atPoint, knot, dite_eq_right notHidden, ledger.agrees (copy, row) p value hrecord]

private def movedCut {Index : Type*} {recorded : Fin 4 → Point → ℝ → Prop}
    {lower upper : ℝ} (data : CopyGrid Index recorded lower upper)
    (parameter : ℝ) (cut : Fin 5) : ℝ :=
  ((Knot.hidden 0 cut).move data.abscissa data.ordinate data.horizontal data.vertical parameter).1

private theorem interior_ne_boundary (cut : Fin 3) :
    ¬ (cut.succ.castSucc = 0 ∨ cut.succ.castSucc = 4) := by
  fin_cases cut <;> decide

private theorem movedCut_order_near_zero {Index : Type*}
    {recorded : Fin 4 → Point → ℝ → Prop} {lower upper : ℝ}
    (data : CopyGrid Index recorded lower upper) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ), StrictMono (movedCut data parameter) := by
  have hc (cut : Fin 5) : Continuous (fun t => movedCut data t cut) := by
    change Continuous (fun t : ℝ => data.abscissa cut + t *
      (if cut = 0 ∨ cut = 4 then 0 else data.horizontal cut))
    fun_prop
  have zero (cut : Fin 5) : movedCut data 0 cut = data.abscissa cut := by
    simp [movedCut, Knot.move, Knot.position]
  change ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin 5, i < j → movedCut data t i < movedCut data t j
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i < j
  · have h : ∀ᶠ t in 𝓝 (0 : ℝ), movedCut data t i < movedCut data t j :=
      IsOpen.mem_nhds (isOpen_lt (hc i) (hc j)) (by
        show movedCut data 0 i < movedCut data 0 j
        rw [zero, zero]
        exact data.ordered hij)
    exact h.mono fun _ ht _ => ht
  · exact Filter.Eventually.of_forall fun _ h => (hij h).elim

private structure DisplacedCopy (recorded : Fin 4 → Point → ℝ → Prop) (lower upper : ℝ)
    (block : HBlock) (copy : Fin 2) (left right : Slot → ℝ) where
  hidden : Fin 5 → ℝ
  cumulative : Fin 4 → ℝ → ℝ
  hidden0 : hidden 0 = 0
  hidden4 : hidden 4 = 1
  ordered : StrictMono hidden
  favorites : FavoriteMasses bandMass (pieceValue cumulative hidden)
  fits : ∀ row, Continuous (cumulative row) ∧ StrictMono (cumulative row) ∧
    cumulative row 0 = 0 ∧ cumulative row 1 = 1 ∧
    ∀ x y, x < y → StrictSegment lower upper x y (cumulative row x) (cumulative row y)
  keepsInterior : ∀ row (point : Point) value, recorded row point value →
    0 < (point : ℝ) → (point : ℝ) < 1 → cumulative row point = value
  avoids : ∀ (cut : Fin 3) s, physical copy block.left block.right (hidden cut.succ.castSucc) ≠ left s ∧
    physical copy block.left block.right (hidden cut.succ.castSucc) ≠ right s

private theorem displace_copy {Index : Type*} [Finite Index]
    {recorded : Fin 4 → Point → ℝ → Prop} {lower upper : ℝ}
    (data : CopyGrid Index recorded lower upper) (hlo : 0 < lower) (hhi : lower < upper)
    (block : HBlock) (copy : Fin 2) (left right : Slot → ℝ) :
    Nonempty (DisplacedCopy recorded lower upper block copy left right) := by
  classical
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (movedCut_order_near_zero data)
  let Endpoint := Slot ⊕ Slot
  let endpoint : Endpoint → ℝ := Sum.elim left right
  let forbidden (e : Endpoint) : Point := block.coordinate copy (endpoint e)
  obtain ⟨t, ht, hsmall, hfav, haway, f, hfit, hknots⟩ :=
    exists_displaced_realization (Avoid := Fin 3 × Endpoint) hlo hhi hradius
      data.abscissa data.ordinate data.horizontal data.vertical data.grid data.hidden
      data.hidden_eq data.firstX data.lastX data.firstY data.lastY data.inRange data.distinct
      data.strict data.favorites (fun p => .hidden 0 p.1.succ.castSucc) (fun _ => false)
      (fun p => (forbidden p.2 : ℝ)) (fun p => by
        simp only [Knot.velocity, Bool.false_eq_true, ite_false,
          ite_eq_right (interior_ne_boundary p.1)]
        exact data.moving p.1)
  have htball : t ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact hsmall
  have hiddenFit (row : Fin 4) (cut : Fin 5) :
      movedCut data t cut ∈ Icc (0 : ℝ) 1 ∧
      f row (movedCut data t cut) = moveOrdinates data.ordinate data.vertical t row cut := by
    have hk := hknots row (data.hidden cut)
    dsimp only at hk
    rw [data.hidden_eq] at hk
    simpa [movedCut, Knot.move, Knot.position, Knot.velocity, moveOrdinates, mul_assoc] using hk
  have masses : pieceValue f (movedCut data t) = pieceMass (moveOrdinates data.ordinate data.vertical t) := by
    funext row piece
    simp only [pieceValue, pieceMass, (hiddenFit row piece.succ).2,
      (hiddenFit row piece.castSucc).2]
  have avoids (cut : Fin 3) (e : Endpoint) :
      physical copy block.left block.right (movedCut data t cut.succ.castSucc) ≠ endpoint e := by
    apply block.physical_ne_of_coordinate_ne copy
      ⟨movedCut data t cut.succ.castSucc, (hiddenFit 0 cut.succ.castSucc).1⟩
    intro he
    have he' : movedCut data t cut.succ.castSucc = (forbidden e : ℝ) :=
      congrArg (fun p : Point => (p : ℝ)) he
    have hne : movedCut data t cut.succ.castSucc ≠ (forbidden e : ℝ) := by
      simpa only [movedCut, Bool.false_eq_true, ite_false] using haway (cut, e)
    exact hne he'
  refine ⟨⟨movedCut data t, f, ?_, ?_, hball htball, ?_, hfit, ?_, ?_⟩⟩
  · simp [movedCut, Knot.move, Knot.position, Knot.velocity, data.firstX]
  · simp [movedCut, Knot.move, Knot.position, Knot.velocity, data.lastX]
  · rw [masses]; exact hfav
  · intro row point value hrecord hp0 hp1
    obtain ⟨index, hindex⟩ := data.covers row point value hrecord hp0 hp1
    have hk := hknots row index
    dsimp only at hk
    rw [hindex] at hk
    simpa [Knot.move, Knot.position, Knot.velocity] using hk.2
  · exact fun cut s => ⟨avoids cut (.inl s), avoids cut (.inr s)⟩

private theorem density_of_strict {f : ℝ → ℝ} {lower upper : ℝ}
    (hlo : 1 - 1 / 100 ≤ lower) (hhi : upper ≤ 1 + 1 / 100)
    (strict : ∀ x y, x < y → StrictSegment lower upper x y (f x) (f y)) (x y : ℝ) :
    |f x - f y - (x - y)| ≤ (1 / 100) * |x - y| := by
  have forward (x y : ℝ) (h : y < x) : |f x - f y - (x - y)| ≤ (1 / 100) * |x - y| := by
    have hpos := sub_pos.mpr h
    have lo := (mul_le_mul_of_nonneg_right hlo hpos.le).trans (strict y x h).2.1.le
    have hi := (strict y x h).2.2.le.trans (mul_le_mul_of_nonneg_right hhi hpos.le)
    rw [abs_of_pos hpos, abs_le]
    exact ⟨by linarith only [lo], by linarith only [hi]⟩
  rcases lt_trichotomy y x with h | rfl | h
  · exact forward x y h
  · simp
  · rw [show f x - f y - (x - y) = -(f y - f x - (y - x)) by ring, abs_neg, abs_sub_comm x y]
    exact forward y x h

/-- The same displaced profile supplies the raw local CDFs in both orientations,
realizes the prior ledger, and supplies all numerical premises of local rigidity. -/
structure OutputRealization {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}
    (ledger : Ledger fixed lower upper history) (left right : Slot → ℝ) where
  stage : Stage
  keeps : stage.agrees ledger.recorded
  strict : stage.strict lower upper
  legal : Legal (profile16 (stage.profile fixed)) history
  hidden : Fin 2 → Fin 5 → ℝ
  cumulative : Fin 2 → Fin 4 → ℝ → ℝ
  cumulative_on_unit : ∀ copy row (point : Point), cumulative copy row point = stage.cdf (copy, row) point
  hidden0 : ∀ copy, hidden copy 0 = 0
  hidden4 : ∀ copy, hidden copy 4 = 1
  ordered : ∀ copy, StrictMono (hidden copy)
  favorites : ∀ copy, FavoriteMasses bandMass (pieceValue (cumulative copy) (hidden copy))
  density : ∀ copy row x y, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
    |cumulative copy row x - cumulative copy row y - (x - y)| ≤ (1 / 100) * |x - y|
  avoids : ∀ copy (cut : Fin 3) s,
    physical copy (fixed.block copy).left (fixed.block copy).right (hidden copy cut.succ.castSucc) ≠ left s ∧
    physical copy (fixed.block copy).left (fixed.block copy).right (hidden copy cut.succ.castSucc) ≠ right s

theorem exists_output_realization {Index : Type*} [Finite Index] {fixed : FixedCopies}
    {lower upper : ℝ} {history : History (Fin 16)} (ledger : Ledger fixed lower upper history)
    (data : ∀ copy, CopyGrid Index (fun row => ledger.recorded (copy, row)) lower upper)
    (hlo : 1 - 1 / 100 ≤ lower) (hhi : upper ≤ 1 + 1 / 100) (hstrict : lower < upper)
    (left right : Slot → ℝ) : Nonempty (OutputRealization ledger left right) := by
  have hlo' : 0 < lower := lt_of_lt_of_le (by norm_num) hlo
  let moved (copy : Fin 2) := Classical.choice
    (displace_copy (data copy) hlo' hstrict (fixed.block copy) copy left right)
  let stage : Stage :=
    ⟨fun row point => (moved row.1).cumulative row.2 point,
      fun row => ((moved row.1).fits row.2).1.comp continuous_subtype_val,
      fun row _ _ h => ((moved row.1).fits row.2).2.1.monotone h,
      fun row => ⟨((moved row.1).fits row.2).2.2.1, ((moved row.1).fits row.2).2.2.2.1⟩⟩
  have keeps : stage.agrees ledger.recorded := by
    intro row point value hrecord
    have old := ledger.agrees row point value hrecord
    change ledger.stage.cdf row point = value at old
    change (moved row.1).cumulative row.2 point = value
    rcases lt_or_eq_of_le point.property.1 with h0 | h0
    · rcases lt_or_eq_of_le point.property.2 with h1 | h1
      · exact (moved row.1).keepsInterior row.2 point value hrecord h0 h1
      · have hp : point = FairDivision.Cake.CumulativeLimits.rightEndpoint := Subtype.ext h1
        rw [hp, (ledger.stage.normalized row).2] at old
        rw [old.symm, h1]
        exact ((moved row.1).fits row.2).2.2.2.1
    · have hp : point = FairDivision.Cake.CumulativeLimits.leftEndpoint := Subtype.ext h0.symm
      rw [hp, (ledger.stage.normalized row).1] at old
      rw [old.symm, ← h0]
      exact ((moved row.1).fits row.2).2.2.1
  have rigidLegal : Legal (stage.profile fixed) (rigidHistory history) :=
    fixed.legal_of_tracked ledger.stage.continuous ledger.stage.monotone ledger.stage.normalized
      stage.continuous stage.monotone stage.normalized
      (fun row point value h => ⟨ledger.agrees row point value h, keeps row point value h⟩)
      ledger.tracked ledger.legal
  have legal : Legal (profile16 (stage.profile fixed)) history := by
    intro entry member
    exact (valid_rigid_iff _ entry.1 entry.2).mp
      (rigidLegal (rigidEntry entry) (List.mem_map.mpr ⟨entry, member, rfl⟩))
  exact ⟨⟨stage, keeps, (fun row x y h => ((moved row.1).fits row.2).2.2.2.2 x y h), legal,
    (fun copy => (moved copy).hidden), (fun copy => (moved copy).cumulative), (fun _ _ _ => rfl),
    (fun copy => (moved copy).hidden0), (fun copy => (moved copy).hidden4),
    (fun copy => (moved copy).ordered), (fun copy => (moved copy).favorites),
    (fun copy row x y _ _ => density_of_strict hlo hhi ((moved copy).fits row).2.2.2.2 x y),
    (fun copy => (moved copy).avoids)⟩⟩

theorem OutputRealization.realizes {fixed : FixedCopies} {lower upper : ℝ}
    {history : History (Fin 16)} {ledger : Ledger fixed lower upper history} {left right : Slot → ℝ}
    (output : OutputRealization ledger left right) : ledger.realizes (profile16 (output.stage.profile fixed)) :=
  ⟨output.stage, output.keeps, rfl⟩

/-- The only remaining premise at this interface is extraction for this very profile
and these same output slots. -/
theorem OutputRealization.not_acceptable_of_extraction {fixed : FixedCopies} {lower upper : ℝ}
    {history : History (Fin 16)} {ledger : Ledger fixed lower upper history} {left right : Slot → ℝ}
    (output : OutputRealization ledger left right) {ε : ℝ} {division : Division 16}
    (extract : CakeQueryLowerHeadline.Acceptable ε (profile16 (output.stage.profile fixed)) division →
      ∃ copy : Fin 2, Nonempty (CakeLowerLocalH.LocalExtraction
        (profile16 (output.stage.profile fixed)) division left right
        (physical copy (fixed.block copy).left (fixed.block copy).right) (output.cumulative copy))) :
    ¬ CakeQueryLowerHeadline.Acceptable ε (profile16 (output.stage.profile fixed)) division :=
  CakeLowerLocalH.not_acceptable_of_two_copy_extraction extract output.hidden0 output.hidden4
    output.ordered output.favorites output.density (fun copy s => output.avoids copy 0 s)

/-- Displace both H copies for the given slots at an actual response state. The
returned profile realizes that state and is legal for its entire history. -/
theorem exists_ordered_output_realization {fixed : FixedCopies} {lower upper : ℝ}
    {history : History (Fin 16)} (state : State fixed lower upper history)
    (hlo : 1 - 1 / 100 ≤ lower) (hhi : upper ≤ 1 + 1 / 100) (hstrict : lower < upper)
    {division : Division 16} (slots : OrderedSlots division) :
    ∃ moved : OutputRealization state.ledger slots.left slots.right,
      state.realizes (profile16 (moved.stage.profile fixed)) := by
  let _ : Finite (GridIndex state.hidden) := by unfold GridIndex; infer_instance
  obtain ⟨moved⟩ := exists_output_realization state.ledger (copyGrid state.hidden)
    hlo hhi hstrict slots.left slots.right
  exact ⟨moved, moved.realizes⟩

/-- Halt rejection at the actual slope bounds, conditional only on extracting a
local H partition for the accepted displaced profile and these same slots. -/
theorem rejects_of_local_extraction {fixed : FixedCopies} {ε : ℝ}
    {history : History (Fin 16)} (state : State fixed (1 - 1 / 100) (1 + 1 / 100) history)
    (division : Division 16)
    (extract : ∀ (slots : OrderedSlots division)
      (moved : OutputRealization state.ledger slots.left slots.right),
      Acceptable ε (profile16 (moved.stage.profile fixed)) division →
        ∃ copy : Fin 2, Nonempty (LocalExtraction (profile16 (moved.stage.profile fixed))
          division slots.left slots.right
          (physical copy (fixed.block copy).left (fixed.block copy).right) (moved.cumulative copy))) :
    ∃ profile, state.realizes profile ∧ ¬ Acceptable ε profile division := by
  classical
  by_cases two : ∀ i, IsTwoIntervalUnion (division i)
  · obtain ⟨slots⟩ := exists_orderedSlots two
    obtain ⟨moved, realized⟩ := exists_ordered_output_realization state le_rfl le_rfl
      (by norm_num) slots
    exact ⟨_, realized, moved.not_acceptable_of_extraction (extract slots moved)⟩
  · exact ⟨_, ⟨state.ledger.stage, state.ledger.agrees, rfl⟩,
      not_acceptable_of_not_two_connected two⟩


end FairDivision.BF.Addendum.CakeLowerDisplacedOutput
