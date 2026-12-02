import Mathlib.Tactic

/-!
Finite perturbation for “Answering the queries” in the cake lower bound.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakePerturbation

open Filter Set
open scoped BigOperators Topology

/-- The four mass directions in the manuscript, with zero-based row indices. -/
def massDirection : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1, 0, -2], ![1, 0, 0, -1], ![2, 0, -1, -1], ![1, 0, -2, 1]]

/-- Changes in the cumulative values at the five cuts. -/
def ordinateDirection : Fin 4 → Fin 5 → ℝ :=
  ![![0, 1, 2, 2, 0], ![0, 1, 1, 1, 0], ![0, 2, 2, 1, 0], ![0, 1, 1, -1, 0]]

theorem ordinateDirection_spec :
    (∀ row, ordinateDirection row 0 = 0 ∧ ordinateDirection row 4 = 0) ∧
    (∀ row piece, ordinateDirection row piece.succ -
      ordinateDirection row piece.castSucc = massDirection row piece) ∧
    (∀ row cut, cut ≠ 0 → cut ≠ 4 → ordinateDirection row cut ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro row
    fin_cases row <;> norm_num [ordinateDirection]
  · intro row piece
    fin_cases row <;> fin_cases piece <;> norm_num [ordinateDirection, massDirection]
  · intro row cut
    fin_cases row <;> fin_cases cut <;> norm_num [ordinateDirection]

theorem massDirection_spec :
    (∀ row, ∑ piece, massDirection row piece = 0) ∧
    (∀ row, massDirection row row = massDirection row (row + 1)) ∧
    massDirection 1 1 = 0 ∧ massDirection 1 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row
    fin_cases row <;> norm_num [massDirection, Fin.sum_univ_succ]
  · intro row
    fin_cases row <;> norm_num [massDirection]
  · norm_num [massDirection]
  · norm_num [massDirection]

/-- The two strict slope bounds, written without division. -/
def StrictSegment (lower upper leftX rightX leftY rightY : ℝ) : Prop :=
  leftX < rightX ∧ lower * (rightX - leftX) < rightY - leftY ∧
    rightY - leftY < upper * (rightX - leftX)

private theorem eventually_lt_at_zero {left right : ℝ → ℝ}
    (hleft : Continuous left) (hright : Continuous right) (hlt : left 0 < right 0) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ), left parameter < right parameter :=
  IsOpen.mem_nhds (isOpen_lt hleft hright) hlt

/-- Finitely many segments retain their strict slope bounds under arbitrary affine
motions of their endpoints. A recorded coordinate-value pair has both velocities zero. -/
theorem eventually_strictSegments {ι : Type*} [Finite ι] {lower upper : ℝ}
    (leftX rightX leftY rightY dxLeft dxRight dyLeft dyRight : ι → ℝ)
    (h : ∀ segment, StrictSegment lower upper
      (leftX segment) (rightX segment) (leftY segment) (rightY segment)) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ segment, StrictSegment lower upper
      (leftX segment + parameter * dxLeft segment) (rightX segment + parameter * dxRight segment)
      (leftY segment + parameter * dyLeft segment) (rightY segment + parameter * dyRight segment) := by
  apply Filter.eventually_all.mpr
  intro segment
  obtain ⟨horder, hlower, hupper⟩ := h segment
  have affine (base speed : ℝ) : Continuous (fun parameter : ℝ => base + parameter * speed) := by
    fun_prop
  have order := eventually_lt_at_zero (affine (leftX segment) (dxLeft segment))
    (affine (rightX segment) (dxRight segment)) (by simpa using horder)
  have hx := (affine (rightX segment) (dxRight segment)).sub (affine (leftX segment) (dxLeft segment))
  have hy := (affine (rightY segment) (dyRight segment)).sub (affine (leftY segment) (dyLeft segment))
  have low := eventually_lt_at_zero (continuous_const.mul hx) hy (by simpa using hlower)
  have high := eventually_lt_at_zero hy (continuous_const.mul hx) (by simpa using hupper)
  filter_upwards [order, low, high] with parameter ho hl hu using ⟨ho, hl, hu⟩

def pieceMass (ordinate : Fin 4 → Fin 5 → ℝ) (row piece : Fin 4) : ℝ :=
  ordinate row piece.succ - ordinate row piece.castSucc

def FavoriteMasses (target : ℝ) (mass : Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ row, mass row row = mass row (row + 1)) ∧
  mass 1 1 = target ∧ mass 1 2 = target ∧
  ∀ row other, other ≠ row → other ≠ row + 1 → mass row other < mass row row

/-- Each row can be moved with its own speed, independently of the others. -/
def moveOrdinates (ordinate : Fin 4 → Fin 5 → ℝ) (speed : Fin 4 → ℝ)
    (parameter : ℝ) (row : Fin 4) (cut : Fin 5) : ℝ :=
  ordinate row cut + parameter * speed row * ordinateDirection row cut

/-- Endpoints (and hence normalization) are fixed, and the favorite gaps stay strict
for sufficiently small moves. The ties and the second row's target hold exactly. -/
theorem eventually_favoriteMasses {target : ℝ} (ordinate : Fin 4 → Fin 5 → ℝ)
    (speed : Fin 4 → ℝ) (h : FavoriteMasses target (pieceMass ordinate)) :
    ∀ᶠ parameter in 𝓝 (0 : ℝ),
      (∀ row, moveOrdinates ordinate speed parameter row 0 = ordinate row 0 ∧
        moveOrdinates ordinate speed parameter row 4 = ordinate row 4) ∧
      FavoriteMasses target (pieceMass (moveOrdinates ordinate speed parameter)) := by
  have hmass (parameter : ℝ) (row piece : Fin 4) :
      pieceMass (moveOrdinates ordinate speed parameter) row piece =
        pieceMass ordinate row piece + parameter * speed row * massDirection row piece := by
    rw [← ordinateDirection_spec.2.1 row piece]
    unfold pieceMass moveOrdinates
    ring
  have gaps : ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ row other,
      other ≠ row → other ≠ row + 1 →
      pieceMass (moveOrdinates ordinate speed parameter) row other <
        pieceMass (moveOrdinates ordinate speed parameter) row row := by
    apply Filter.eventually_all.mpr
    intro row
    apply Filter.eventually_all.mpr
    intro other
    by_cases hfirst : other = row
    · simp [hfirst]
    by_cases hsecond : other = row + 1
    · simp [hsecond]
    have hcontinuous (piece : Fin 4) :
        Continuous (fun parameter : ℝ =>
          pieceMass ordinate row piece + parameter * speed row * massDirection row piece) := by
      fun_prop
    filter_upwards [eventually_lt_at_zero (hcontinuous other) (hcontinuous row)
      (by simpa using h.2.2.2 row other hfirst hsecond)] with parameter hgap
    simpa only [hmass] using fun (_ : other ≠ row) (_ : other ≠ row + 1) => hgap
  filter_upwards [gaps] with parameter hgap
  refine ⟨fun row => ?_, fun row => ?_, ?_, ?_, hgap⟩
  · simp [moveOrdinates, (ordinateDirection_spec.1 row).1, (ordinateDirection_spec.1 row).2]
  · rw [hmass, hmass, h.1 row, massDirection_spec.2.1 row]
  · simp [hmass, massDirection_spec.2.2.1, h.2.1]
  · simp [hmass, massDirection_spec.2.2.2, h.2.2.1]

/-- Inside any given neighborhood of zero, finitely many moving coordinates with
nonzero velocities can all avoid their specified targets. Use horizontal velocities
for Eval or output endpoints, and a nonzero row speed for an inverse query. -/
theorem exists_small_avoiding {ι : Type*} [Finite ι] (base speed target : ι → ℝ)
    (hspeed : ∀ index, speed index ≠ 0) {allowed : ℝ → Prop}
    (hallowed : ∀ᶠ parameter in 𝓝 (0 : ℝ), allowed parameter)
    {limit : ℝ} (hlimit : 0 < limit) :
    ∃ parameter, 0 < parameter ∧ parameter < limit ∧ allowed parameter ∧
      ∀ index, base index + parameter * speed index ≠ target index := by
  have avoid : ∀ᶠ parameter in 𝓝 (0 : ℝ), ∀ index,
      parameter ≠ 0 → base index + parameter * speed index ≠ target index := by
    apply Filter.eventually_all.mpr
    intro index
    by_cases hequal : base index = target index
    · filter_upwards with parameter hparameter heq
      exact mul_ne_zero hparameter (hspeed index) (by linarith)
    have haffine : Continuous (fun parameter : ℝ => base index + parameter * speed index) := by
      fun_prop
    have hopen : IsOpen {value : ℝ | value ≠ target index} := isOpen_ne
    have hne : ∀ᶠ parameter in 𝓝 (0 : ℝ), base index + parameter * speed index ≠ target index :=
      IsOpen.mem_nhds (hopen.preimage haffine) (by simpa using hequal)
    exact hne.mono fun _ hne _ => hne
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (hallowed.and avoid)
  let parameter := min radius limit / 2
  have hpos : 0 < parameter := half_pos (lt_min hradius hlimit)
  have hsmall : parameter < min radius limit := half_lt_self (lt_min hradius hlimit)
  have hmem : parameter ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hsmall.trans_le (min_le_left _ _)
  exact ⟨parameter, hpos, hsmall.trans_le (min_le_right _ _),
    (hball hmem).1, fun index => (hball hmem).2 index hpos.ne'⟩

inductive Knot where
  | hidden (row : Fin 4) (cut : Fin 5)
  | recorded (point value : ℝ)

def Knot.position (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ) : Knot → ℝ × ℝ
  | .hidden row cut => (abscissa cut, ordinate row cut)
  | .recorded point value => (point, value)

def Knot.velocity (horizontal : Fin 5 → ℝ) (vertical : Fin 4 → ℝ) : Knot → ℝ × ℝ
  | .hidden row cut => (if cut = 0 ∨ cut = 4 then 0 else horizontal cut,
      vertical row * ordinateDirection row cut)
  | .recorded _ _ => (0, 0)

def Knot.move (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ)
    (horizontal : Fin 5 → ℝ) (vertical : Fin 4 → ℝ) (parameter : ℝ) (knot : Knot) : ℝ × ℝ :=
  let base := knot.position abscissa ordinate
  let speed := knot.velocity horizontal vertical
  (base.1 + parameter * speed.1, base.2 + parameter * speed.2)

private def queryCoordinate (inverse : Bool) (point : ℝ × ℝ) : ℝ :=
  if inverse then point.2 else point.1

/-- A finite ledger of strict segments admits arbitrarily small moves keeping all of
them strict and fixing every recorded pair. Use `inverse = true` to exclude an
ordinate target and `false` to exclude an abscissa. The input segment list can be
the adjacent pairs of any sorted interpolation grid, separately for each row. -/
theorem exists_ledger_move {ι κ : Type*} [Finite ι] [Finite κ]
    {lower upper target limit : ℝ} (hlimit : 0 < limit)
    (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ)
    (horizontal : Fin 5 → ℝ) (vertical : Fin 4 → ℝ)
    (left right : ι → Knot) (avoid : κ → Knot) (inverse : κ → Bool) (forbidden : κ → ℝ)
    (hsegments : ∀ index, StrictSegment lower upper
      ((left index).position abscissa ordinate).1 ((right index).position abscissa ordinate).1
      ((left index).position abscissa ordinate).2 ((right index).position abscissa ordinate).2)
    (hfavorites : FavoriteMasses target (pieceMass ordinate))
    (havoid : ∀ index, (if inverse index then ((avoid index).velocity horizontal vertical).2
      else ((avoid index).velocity horizontal vertical).1) ≠ 0) :
    ∃ parameter, 0 < parameter ∧ parameter < limit ∧
      FavoriteMasses target (pieceMass (moveOrdinates ordinate vertical parameter)) ∧
      (∀ index, StrictSegment lower upper
        ((left index).move abscissa ordinate horizontal vertical parameter).1
        ((right index).move abscissa ordinate horizontal vertical parameter).1
        ((left index).move abscissa ordinate horizontal vertical parameter).2
        ((right index).move abscissa ordinate horizontal vertical parameter).2) ∧
      (∀ index, (if inverse index then ((avoid index).move abscissa ordinate horizontal vertical parameter).2
        else ((avoid index).move abscissa ordinate horizontal vertical parameter).1) ≠ forbidden index) := by
  let base (knot : Knot) := knot.position abscissa ordinate
  let speed (knot : Knot) := knot.velocity horizontal vertical
  have hkeep := eventually_strictSegments
    (fun index => (base (left index)).1) (fun index => (base (right index)).1)
    (fun index => (base (left index)).2) (fun index => (base (right index)).2)
    (fun index => (speed (left index)).1) (fun index => (speed (right index)).1)
    (fun index => (speed (left index)).2) (fun index => (speed (right index)).2) hsegments
  obtain ⟨parameter, hpos, hsmall, ⟨hmass, hstrict⟩, haway⟩ := exists_small_avoiding
    (fun index => queryCoordinate (inverse index) (base (avoid index)))
    (fun index => queryCoordinate (inverse index) (speed (avoid index))) forbidden havoid
    ((eventually_favoriteMasses ordinate vertical hfavorites).and hkeep) hlimit
  refine ⟨parameter, hpos, hsmall, hmass.2, hstrict, fun index => ?_⟩
  have haway' := haway index
  cases haxis : inverse index <;>
    simpa [Knot.move, queryCoordinate, base, speed, haxis] using haway'

private theorem split_segment {lower upper leftX rightX leftY rightY weight : ℝ}
    (h : StrictSegment lower upper leftX rightX leftY rightY)
    (hpos : 0 < weight) (hsmall : weight < 1) :
    let point := leftX + weight * (rightX - leftX)
    let value := leftY + weight * (rightY - leftY)
    StrictSegment lower upper leftX point leftY value ∧
      StrictSegment lower upper point rightX value rightY := by
  obtain ⟨horder, hlower, hupper⟩ := h
  have hrest : 0 < 1 - weight := sub_pos.mpr hsmall
  dsimp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · nlinarith [mul_pos hpos (sub_pos.mpr horder)]
  · nlinarith [mul_lt_mul_of_pos_left hlower hpos]
  · nlinarith [mul_lt_mul_of_pos_left hupper hpos]
  · nlinarith [mul_pos hrest (sub_pos.mpr horder)]
  · nlinarith [mul_lt_mul_of_pos_left hlower hrest]
  · nlinarith [mul_lt_mul_of_pos_left hupper hrest]

/-- Eval inside a bracketing segment can add a recorded pair without changing either
of its slopes. At an existing knot one simply returns its recorded ordinate. -/
theorem eval_insert {lower upper leftX rightX leftY rightY point : ℝ}
    (h : StrictSegment lower upper leftX rightX leftY rightY)
    (hleft : leftX < point) (hright : point < rightX) :
    ∃ value, StrictSegment lower upper leftX point leftY value ∧
      StrictSegment lower upper point rightX value rightY := by
  have hwidth : 0 < rightX - leftX := sub_pos.mpr h.1
  let weight := (point - leftX) / (rightX - leftX)
  have hpos : 0 < weight := div_pos (sub_pos.mpr hleft) hwidth
  have hsmall : weight < 1 := (div_lt_one hwidth).mpr (sub_lt_sub_right hright _)
  have hx : leftX + weight * (rightX - leftX) = point := by
    dsimp [weight]
    rw [div_mul_cancel₀ _ hwidth.ne']
    ring
  exact ⟨_, hx ▸ split_segment h hpos hsmall⟩

/-- The symmetric insertion for inverse queries, with positive ordinates along the
segment. The returned point is strictly between the two old knots. -/
theorem inverse_insert {lower upper leftX rightX leftY rightY value : ℝ}
    (h : StrictSegment lower upper leftX rightX leftY rightY)
    (hleft : leftY < value) (hright : value < rightY) :
    ∃ point, StrictSegment lower upper leftX point leftY value ∧
      StrictSegment lower upper point rightX value rightY := by
  have hheight : 0 < rightY - leftY := sub_pos.mpr (hleft.trans hright)
  let weight := (value - leftY) / (rightY - leftY)
  have hpos : 0 < weight := div_pos (sub_pos.mpr hleft) hheight
  have hsmall : weight < 1 := (div_lt_one hheight).mpr (sub_lt_sub_right hright _)
  have hy : leftY + weight * (rightY - leftY) = value := by
    dsimp [weight]
    rw [div_mul_cancel₀ _ hheight.ne']
    ring
  exact ⟨_, hy ▸ split_segment h hpos hsmall⟩


end FairDivision.BF.Addendum.CakePerturbation
