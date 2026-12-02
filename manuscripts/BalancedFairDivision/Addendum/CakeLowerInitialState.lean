import BalancedFairDivision.Addendum.CakeLowerEvalPolicy
import BalancedFairDivision.Addendum.CakeForcedCuts

/-! The quarter-grid initial state in the addendum's “Answering the queries”. -/

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerInitialState

open CakeQueryModel CakePerturbation CakeRigidMeasureLedger CakeLowerReplyBridge
open CakeLowerEvalPolicy (HiddenState)
open CakeForcedCuts (Favorite)
open CakeRigidBlocks (bandMass)
open FairDivision.Cake.CumulativeLimits (Normalized leftEndpoint rightEndpoint)

private noncomputable def abscissa (cut : Fin 5) : ℝ := (cut.val : ℝ) / 4

noncomputable def initialHiddenPoint (cut : Fin 5) : Point :=
  ⟨abscissa cut, by
    have h : (cut.val : ℝ) ≤ 4 := by exact_mod_cast (show cut.val ≤ 4 by omega)
    exact ⟨by unfold abscissa; positivity, by unfold abscissa; linarith⟩⟩

private theorem abscissa_mono : StrictMono abscissa := by
  intro a b h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

private theorem initialHiddenPoint_ordered : StrictMono initialHiddenPoint :=
  fun _ _ h => abscissa_mono h

private theorem initialHiddenPoint_start : initialHiddenPoint 0 = leftEndpoint := by
  apply Subtype.ext
  norm_num [initialHiddenPoint, abscissa, leftEndpoint]

private theorem initialHiddenPoint_end : initialHiddenPoint 4 = rightEndpoint := by
  apply Subtype.ext
  norm_num [initialHiddenPoint, abscissa, rightEndpoint]

private noncomputable def ordinate : Fin 4 → Fin 5 → ℝ :=
  ![![0, bandMass, 2 * bandMass, 1 / 2 + bandMass, 1],
    ![0, 1 / 2 - bandMass, 1 / 2, 1 / 2 + bandMass, 1],
    ![0, 1 / 2 - bandMass, 1 - 2 * bandMass, 1 - bandMass, 1],
    ![0, bandMass, 1 / 2, 1 - bandMass, 1]]

private theorem ordinate_mass (row piece : Fin 4) : pieceMass ordinate row piece =
    if Favorite row piece then bandMass else 1 / 2 - bandMass := by
  classical
  fin_cases row <;> fin_cases piece <;>
    norm_num [pieceMass, ordinate, bandMass, Favorite, Fin.reduceAdd]

private theorem grid_strict (row : Fin 4) (a b : Fin 5) (h : abscissa a < abscissa b) :
    StrictSegment (1 - 1 / 100) (1 + 1 / 100) (abscissa a) (abscissa b)
      (ordinate row a) (ordinate row b) := by
  fin_cases a <;> fin_cases b <;> norm_num [abscissa] at h
  all_goals fin_cases row <;> norm_num [StrictSegment, abscissa, ordinate, bandMass]

private theorem existsCdf (row : Fin 4) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ cut, f (abscissa cut) = ordinate row cut) ∧
      ∀ x y, x < y → StrictSegment (1 - 1 / 100) (1 + 1 / 100) x y (f x) (f y) :=
  finite_fit (by norm_num) abscissa (ordinate row) 0
    (fun _ _ h => congrArg (ordinate row) (abscissa_mono.injective h)) (grid_strict row)

private noncomputable def cdf (row : Fin 4) : ℝ → ℝ := (existsCdf row).choose

private theorem cdf_fits (row : Fin 4) (cut : Fin 5) : cdf row (abscissa cut) = ordinate row cut :=
  (existsCdf row).choose_spec.2.1 cut

private theorem cdf_strict (row : Fin 4) {x y : ℝ} (h : x < y) :
    StrictSegment (1 - 1 / 100) (1 + 1 / 100) x y (cdf row x) (cdf row y) :=
  (existsCdf row).choose_spec.2.2 x y h

private noncomputable def stage : Stage where
  cdf row x := cdf row.2 x
  continuous row := (existsCdf row.2).choose_spec.1.comp continuous_subtype_val
  monotone row := StrictMono.monotone (fun x y h => by
    have hs := (cdf_strict row.2 h).2.1
    have hp : 0 < (1 - 1 / 100 : ℝ) * ((y : ℝ) - x) :=
      mul_pos (by norm_num) (sub_pos.mpr h)
    exact sub_pos.mp (hp.trans hs))
  normalized row := by
    unfold Normalized
    rw [← initialHiddenPoint_start, ← initialHiddenPoint_end]
    rcases row with ⟨_, row⟩
    change cdf row (abscissa 0) = 0 ∧ cdf row (abscissa 4) = 1
    rw [cdf_fits, cdf_fits]
    fin_cases row <;> simp [ordinate]

/-- The two copies occupy exactly the prefix of length `(1/16 - ε)/2`. -/
noncomputable def fixedCopies {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) : FixedCopies :=
  FixedCopies.prefix (extent := (1 / 16 - ε) / 2) (by linarith) (by linarith)

/-- An actual stage with strict slope bounds and no recorded answers. -/
noncomputable def initialLedger {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    Ledger (fixedCopies hε hsmall) (1 - 1 / 100) (1 + 1 / 100) [] :=
  CakeLowerReplyBridge.initial (fixedCopies hε hsmall) stage (fun row _ _ h => cdf_strict row.2 h)

/-- The fitted CDFs give mass `t` to both favorite cells and `1/2 - t` to the others. -/
theorem initialLedger_mass {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16)
    (copy : Fin 2) (row piece : Fin 4) :
    pieceMass (fun r cut => (initialLedger hε hsmall).stage.cdf (copy, r) (initialHiddenPoint cut))
        row piece = (if Favorite row piece then bandMass else 1 / 2 - bandMass) := by
  classical
  change cdf row (abscissa piece.succ) - cdf row (abscissa piece.castSucc) = _
  rw [cdf_fits, cdf_fits]
  exact ordinate_mass row piece

/-- At the empty history every interior hidden cut is unrecorded, and the
manuscript's cyclic favorite ties and strict gaps hold in both copies. -/
noncomputable def initialHiddenState {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    HiddenState (initialLedger hε hsmall) where
  support := ∅
  covers _ _ _ h := h.elim
  hidden _ := initialHiddenPoint
  starts _ := initialHiddenPoint_start
  ends _ := initialHiddenPoint_end
  ordered _ := initialHiddenPoint_ordered
  favorites copy := by
    classical
    constructor
    · intro row
      simp [initialLedger_mass, Favorite]
    · refine ⟨?_, ?_, ?_⟩
      · simp [initialLedger_mass, Favorite]
      · norm_num [initialLedger_mass, Favorite, Fin.reduceAdd]
      · intro row other hrow hnext
        norm_num [initialLedger_mass, Favorite, hrow, hnext, bandMass]
  separate _ _ _ h := (Finset.notMem_empty _ h).elim

end FairDivision.BF.Addendum.CakeLowerInitialState
