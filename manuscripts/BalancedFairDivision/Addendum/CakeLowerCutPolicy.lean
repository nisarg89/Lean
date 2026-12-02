import BalancedFairDivision.Addendum.CakeRigidMeasureLedger

/-!
Local inverse step of the rigid lower bound. Once the start ordinate is
recorded and the local cumulative target is fixed, only the queried row's
hidden ordinates need move. In particular the inverse never records any of the
three interior hidden abscissas. Physical routing and transcript preservation
are separate from this local step.
-/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerCutPolicy

open Set CakePerturbation CakeRigidMeasureLedger

/-- Find the unique inverse on `[0,1]` after a vertical-only perturbation.
Boundary records are represented by normalization; all explicit recorded pairs
remain unchanged. -/
theorem exists_inverse_avoiding_hidden {Index : Type*} [Finite Index]
    {lower upper favorite limit queryTarget start startValue : ℝ}
    (hlo : 0 < lower) (hhi : lower < upper) (hlimit : 0 < limit)
    (abscissa : Fin 5 → ℝ) (ordinate : Fin 4 → Fin 5 → ℝ)
    (grid : Fin 4 → Index → Knot) (hidden : Fin 5 → Index)
    (hhidden : ∀ r cut, grid r (hidden cut) = .hidden r cut)
    (firstX : abscissa 0 = 0) (lastX : abscissa 4 = 1)
    (firstY : ∀ r, ordinate r 0 = 0) (lastY : ∀ r, ordinate r 4 = 1)
    (inRange : ∀ r i, ((grid r i).position abscissa ordinate).1 ∈ Icc (0 : ℝ) 1)
    (distinct : ∀ r i j,
      ((grid r i).position abscissa ordinate).1 = ((grid r j).position abscissa ordinate).1 →
        grid r i = grid r j)
    (strict : ∀ r i j,
      ((grid r i).position abscissa ordinate).1 < ((grid r j).position abscissa ordinate).1 →
        StrictSegment lower upper ((grid r i).position abscissa ordinate).1
          ((grid r j).position abscissa ordinate).1 ((grid r i).position abscissa ordinate).2
          ((grid r j).position abscissa ordinate).2)
    (favorites : FavoriteMasses favorite (pieceMass ordinate))
    (row : Fin 4) (hqueryTarget : queryTarget ∈ Icc (0 : ℝ) 1)
    (hstart : (start = 0 ∧ startValue = 0) ∨ (start = 1 ∧ startValue = 1) ∨
      ∃ i, grid row i = .recorded start startValue) :
    ∃ f : Fin 4 → ℝ → ℝ,
      (∀ r, Continuous (f r) ∧ StrictMono (f r) ∧ f r 0 = 0 ∧ f r 1 = 1 ∧
        ∀ x y, x < y → StrictSegment lower upper x y (f r x) (f r y)) ∧
      FavoriteMasses favorite (pieceMass (fun r cut => f r (abscissa cut))) ∧
      (∀ r i x y, grid r i = .recorded x y → f r x = y) ∧
      (∀ r, r ≠ row → ∀ cut, f r (abscissa cut) = ordinate r cut) ∧
      f row start = startValue ∧
      (∀ cut, cut ≠ 0 → cut ≠ 4 → f row (abscissa cut) ≠ queryTarget) ∧
      ∃! x, x ∈ Icc (0 : ℝ) 1 ∧ f row x = queryTarget ∧
        ∀ cut, cut ≠ 0 → cut ≠ 4 → x ≠ abscissa cut := by
  let vertical (r : Fin 4) : ℝ := if r = row then 1 else 0
  let Interior := {cut : Fin 5 // cut ≠ 0 ∧ cut ≠ 4}
  obtain ⟨t, _, _, hfav, haway, f, hfit, hknots⟩ :=
    exists_displaced_realization (Avoid := Interior) hlo hhi hlimit abscissa ordinate
      (fun _ => 0) vertical grid hidden hhidden firstX lastX firstY lastY inRange distinct strict
      favorites (fun cut => .hidden row cut.val) (fun _ => true) (fun _ => queryTarget)
      (fun cut => by
        simpa [Knot.velocity, vertical] using
          ordinateDirection_spec.2.2 row cut.val cut.property.1 cut.property.2)
  have hiddenFits (r : Fin 4) (cut : Fin 5) :
      f r (abscissa cut) = moveOrdinates ordinate vertical t r cut := by
    have fit := (hknots r (hidden cut)).2
    simpa [hhidden, Knot.move, Knot.position, Knot.velocity, moveOrdinates, mul_assoc] using fit
  have keep (r : Fin 4) (i : Index) (x y : ℝ) (hr : grid r i = .recorded x y) :
      f r x = y := by
    simpa [hr, Knot.move, Knot.position, Knot.velocity] using (hknots r i).2
  have startFits : f row start = startValue := by
    rcases hstart with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi⟩
    · exact (hfit row).2.2.1
    · exact (hfit row).2.2.2.1
    · exact keep row i _ _ hi
  have avoids (cut : Fin 5) (h0 : cut ≠ 0) (h4 : cut ≠ 4) :
      f row (abscissa cut) ≠ queryTarget := by
    rw [hiddenFits]
    simpa [Knot.move, Knot.position, Knot.velocity, moveOrdinates, mul_assoc] using
      haway (show Interior from ⟨cut, h0, h4⟩)
  have hit : queryTarget ∈ f row '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) (hfit row).1.continuousOn
      (by simpa only [(hfit row).2.2.1, (hfit row).2.2.2.1] using hqueryTarget)
  obtain ⟨point, hp, hval⟩ := hit
  refine ⟨f, hfit, ?_, keep, ?_, startFits, avoids, point, ⟨hp, hval, ?_⟩, ?_⟩
  · rw [show (fun r cut => f r (abscissa cut)) = moveOrdinates ordinate vertical t from
        funext fun r => funext (hiddenFits r)]
    exact hfav
  · intro r hr cut
    simp [hiddenFits, moveOrdinates, vertical, hr]
  · intro cut h0 h4 heq
    exact avoids cut h0 h4 (heq ▸ hval)
  · intro other ho
    exact (hfit row).2.1.injective (ho.2.1.trans hval.symm)


end FairDivision.BF.Addendum.CakeLowerCutPolicy
