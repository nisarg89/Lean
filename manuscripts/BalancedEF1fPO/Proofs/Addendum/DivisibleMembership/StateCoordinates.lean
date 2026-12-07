import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SimplexMap

/-! Coordinate order and affine box scaling for the simultaneous assignment map. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

abbrev StateCoordinate (N : ℕ) :=
  (Fin N × Fin N) ⊕ (Fin N ⊕ (Fin N ⊕ Fin N))

abbrev stateDimension (N : ℕ) : ℕ :=
  N * N + (N + (N + N))

def stateCode (N : ℕ) : StateCoordinate N ≃ Fin (stateDimension N) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def coordinateValue {N : ℕ} (s : State N) : StateCoordinate N → ℝ
  | .inl (i, g) => s.allocation i g
  | .inr (.inl i) => s.rowPrice i
  | .inr (.inr (.inl g)) => s.columnPrice g
  | .inr (.inr (.inr i)) => s.weight i

def coordinateLow {N : ℕ} (δ P : ℝ) : StateCoordinate N → ℝ
  | .inl _ => 0
  | .inr (.inl _) | .inr (.inr (.inl _)) => -P
  | .inr (.inr (.inr _)) => δ

def coordinateHigh {N : ℕ} (P : ℝ) : StateCoordinate N → ℝ
  | .inl _ => 2
  | .inr (.inl _) | .inr (.inr (.inl _)) => P
  | .inr (.inr (.inr _)) => 1

def coordinatesInBox {N : ℕ} (δ P : ℝ) (s : State N) : Prop :=
  ∀ i, coordinateLow δ P i ≤ coordinateValue s i ∧
    coordinateValue s i ≤ coordinateHigh P i

def stateOfCoordinates {N : ℕ} (f : StateCoordinate N → ℝ) : State N where
  allocation i g := f (.inl (i,g))
  rowPrice i := f (.inr (.inl i))
  columnPrice g := f (.inr (.inr (.inl g)))
  weight i := f (.inr (.inr (.inr i)))

noncomputable def stateToUnit {N : ℕ} (δ P : ℝ) (s : State N) :
    Fin (stateDimension N) → ℝ :=
  fun j =>
    let i := (stateCode N).symm j
    (coordinateValue s i - coordinateLow δ P i) /
      (coordinateHigh P i - coordinateLow δ P i)

noncomputable def unitToState {N : ℕ} (δ P : ℝ) (x : Fin (stateDimension N) → ℝ) :
    State N :=
  stateOfCoordinates fun i =>
    coordinateLow δ P i + (coordinateHigh P i - coordinateLow δ P i) * x (stateCode N i)

noncomputable def unitUpdate {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P : ℝ)
    (x : Fin (stateDimension N) → ℝ) : Fin (stateDimension N) → ℝ :=
  stateToUnit δ P (update v δ P (unitToState δ P x))

private theorem positive_width {N : ℕ} (δ P : ℝ) (hδ : δ < 1) (hP : 0 < P)
    (i : StateCoordinate N) : 0 < coordinateHigh P i - coordinateLow δ P i := by
  rcases i with ⟨i, g⟩ | (i | (g | i)) <;>
    simp only [coordinateHigh, coordinateLow] <;> linarith

theorem unitToState_stateToUnit {N : ℕ} (δ P : ℝ) (hδ : δ < 1) (hP : 0 < P)
    (s : State N) : unitToState δ P (stateToUnit δ P s) = s := by
  have hfun : (fun i : StateCoordinate N =>
      coordinateLow δ P i + (coordinateHigh P i - coordinateLow δ P i) *
        stateToUnit δ P s (stateCode N i)) = coordinateValue s := by
    funext i
    simp only [stateToUnit, Equiv.symm_apply_apply]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (positive_width δ P hδ hP i).ne']
    ring
  change stateOfCoordinates _ = s
  rw [hfun]
  cases s
  rfl

theorem update_in_box {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P : ℝ)
    (hδ : δ ≤ 1) (hP : 0 ≤ P) (s : State N) : coordinatesInBox δ P (update v δ P s) := by
  have band (lo hi x : ℝ) (h : lo ≤ hi) : lo ≤ clip lo hi x ∧ clip lo hi x ≤ hi :=
    ⟨le_min h (le_max_left _ _), min_le_left _ _⟩
  intro i
  rcases i with ⟨i, g⟩ | (i | (g | i))
  · exact band 0 2 _ (by norm_num)
  · exact band (-P) P _ (by linarith)
  · exact band (-P) P _ (by linarith)
  · exact band δ 1 _ hδ

theorem unitUpdate_in_box {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P : ℝ)
    (hδ : δ < 1) (hP : 0 < P) (x : Fin (stateDimension N) → ℝ) :
    InUnitBox (unitUpdate v δ P x) := by
  intro j
  let i := (stateCode N).symm j
  let s := update v δ P (unitToState δ P x)
  have h := update_in_box v δ P hδ.le hP.le (unitToState δ P x) i
  have hwidth := positive_width δ P hδ hP i
  change 0 ≤ (coordinateValue s i - coordinateLow δ P i) /
    (coordinateHigh P i - coordinateLow δ P i) ∧ _
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) hwidth.le, (div_le_iff₀ hwidth).mpr ?_⟩
  linarith only [h.2]

theorem unit_fixed_point_projects {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P : ℝ)
    (hδ : δ < 1) (hP : 0 < P) (x : Fin (stateDimension N) → ℝ)
    (hx : unitUpdate v δ P x = x) : update v δ P (unitToState δ P x) = unitToState δ P x := by
  have h := congrArg (unitToState δ P) hx
  rwa [unitUpdate, unitToState_stateToUnit δ P hδ hP] at h

end FairDivision.FE.MixedManna.DivisibleMembership
