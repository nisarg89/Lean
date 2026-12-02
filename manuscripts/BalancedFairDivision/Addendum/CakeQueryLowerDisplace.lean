import BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-!
Output-endpoint displacement for the rigid cake lower bound. After a protocol
outputs a division, the interior hidden cuts of every moving row are moved off
all of its endpoints, while the favorite ties, every recorded knot, and the strict
local slope bounds are preserved. This specializes
`CakeRigidMeasureLedger.exists_displaced_realization`.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryLowerDisplace

open CakePerturbation CakeRigidMeasureLedger

/-- Every interior hidden cut of every row can be moved off every output endpoint
by a small parameter, keeping the whole finite ledger realizable. -/
theorem displace_output_endpoints {Index : Type*} [Finite Index]
    {lower upper target limit : ℝ} (hlo : 0 < lower) (hhi : lower < upper) (hlimit : 0 < limit)
    (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ)
    (horizontal : Fin 5 → ℝ) (vertical : Fin 4 → ℝ)
    (grid : Fin 4 → Index → Knot) (hidden : Fin 5 → Index)
    (hhidden : ∀ row cut, grid row (hidden cut) = .hidden row cut)
    (firstX : abscissa 0 = 0) (lastX : abscissa 4 = 1)
    (firstY : ∀ row, ordinate row 0 = 0) (lastY : ∀ row, ordinate row 4 = 1)
    (inRange : ∀ row index, ((grid row index).position abscissa ordinate).1 ∈ Set.Icc (0 : ℝ) 1)
    (distinct : ∀ row first second,
      ((grid row first).position abscissa ordinate).1 =
        ((grid row second).position abscissa ordinate).1 → grid row first = grid row second)
    (strict : ∀ row first second,
      ((grid row first).position abscissa ordinate).1 <
        ((grid row second).position abscissa ordinate).1 →
      StrictSegment lower upper ((grid row first).position abscissa ordinate).1
        ((grid row second).position abscissa ordinate).1
        ((grid row first).position abscissa ordinate).2
        ((grid row second).position abscissa ordinate).2)
    (favorites : FavoriteMasses target (pieceMass ordinate))
    (hinterior : ∀ cut : Fin 3, horizontal cut.succ.castSucc ≠ 0)
    (outputs : Fin 5 → ℝ) :
    ∃ parameter, 0 < parameter ∧ parameter < limit ∧
      FavoriteMasses target (pieceMass (moveOrdinates ordinate vertical parameter)) ∧
      (∀ (row : Fin 4) (cut : Fin 3) (endpoint : Fin 5),
        ((Knot.hidden row cut.succ.castSucc).move abscissa ordinate horizontal vertical
          parameter).1 ≠ outputs endpoint) ∧
      ∃ f : Fin 4 → ℝ → ℝ,
        (∀ row, Continuous (f row) ∧ StrictMono (f row) ∧ f row 0 = 0 ∧ f row 1 = 1 ∧
          ∀ left right, left < right → StrictSegment lower upper left right (f row left) (f row right)) ∧
        ∀ row index, let point := (grid row index).move abscissa ordinate horizontal vertical parameter
          point.1 ∈ Set.Icc (0 : ℝ) 1 ∧ f row point.1 = point.2 := by
  have interior (cut : Fin 3) : ¬ (cut.succ.castSucc = 0 ∨ cut.succ.castSucc = 4) := by
    fin_cases cut <;> decide
  obtain ⟨parameter, hpos, hsmall, hfav, haway, realization⟩ :=
    exists_displaced_realization (Avoid := Fin 4 × Fin 3 × Fin 5) hlo hhi hlimit abscissa ordinate
      horizontal vertical grid hidden hhidden firstX lastX firstY lastY inRange distinct strict
      favorites
      (fun p => .hidden p.1 p.2.1.succ.castSucc) (fun _ => false) (fun p => outputs p.2.2)
      (fun p => by
        simp only [Knot.velocity, Bool.false_eq_true, ite_false]
        rw [ite_eq_right_iff.mpr (fun h => (interior _ h).elim)]
        exact hinterior _)
  refine ⟨parameter, hpos, hsmall, hfav, fun row cut endpoint => ?_, realization⟩
  simpa [Knot.move, Knot.position, Knot.velocity] using haway (row, cut, endpoint)


end FairDivision.BF.Addendum.CakeQueryLowerDisplace
