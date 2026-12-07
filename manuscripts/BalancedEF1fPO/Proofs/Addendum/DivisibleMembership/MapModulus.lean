import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.StateCoordinates
import Mathlib.Algebra.Order.Group.MinMax

/-! Coordinatewise moduli of the valuation-dependent update and simplex lift. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.DivisibleMembership

def CoordinateClose {ι : Type*} (x y : ι → ℝ) (radius : ℝ) : Prop :=
  ∀ i, |x i - y i| ≤ radius

def stateModulus (N : ℕ) (C : ℝ) : ℝ :=
  3 + C + (N : ℝ) + 4 * (N : ℝ) ^ 2 * C

theorem clip_nonexpansive (lo hi x y : ℝ) :
    |clip lo hi x - clip lo hi y| ≤ |x - y| := by
  have hlo : |max lo x - max lo y| ≤ |x - y| := by
    simpa using abs_max_sub_max_le_max lo x lo y
  have hhi : |min hi (max lo x) - min hi (max lo y)| ≤ |max lo x - max lo y| := by
    simpa using abs_min_sub_min_le_max hi (max lo x) hi (max lo y)
  exact hhi.trans hlo

private theorem sum_difference_bound {N : ℕ} (f g : Fin N → ℝ) (r : ℝ)
    (h : CoordinateClose f g r) : |(∑ i, f i) - ∑ i, g i| ≤ (N : ℝ) * r := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)))

private theorem absolute_add_difference (w x y z : ℝ) :
    |(w + x) - (y + z)| ≤ |w - y| + |x - z| := by
  rw [show w + x - (y + z) = (w - y) + (x - z) by ring]
  exact abs_add_le _ _

private theorem absolute_sub_difference (w x y z : ℝ) :
    |(w - x) - (y - z)| ≤ |w - y| + |x - z| := by
  rw [show w - x - (y - z) = (w - y) - (x - z) by ring]
  exact abs_sub _ _

private theorem min_scale_bound {N : ℕ} (δ P : ℝ) (hδ : δ ≤ 1 / 2) (hP : 1 ≤ P)
    (i : StateCoordinate N) :
    1 / 2 ≤ coordinateHigh P i - coordinateLow δ P i := by
  rcases i with ⟨i, g⟩ | (i | (g | i)) <;>
    simp only [coordinateHigh, coordinateLow] <;> linarith

private theorem max_scale_bound {N : ℕ} (δ P : ℝ) (hδ : 0 ≤ δ) (hP : 1 ≤ P)
    (i : StateCoordinate N) :
    coordinateHigh P i - coordinateLow δ P i ≤ 2 * P := by
  rcases i with ⟨i, g⟩ | (i | (g | i)) <;>
    simp only [coordinateHigh, coordinateLow] <;> linarith

private theorem toState_bound {N : ℕ} {δ P η : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) (hP : 1 ≤ P)
    (x y : Fin (stateDimension N) → ℝ) (hclose : CoordinateClose x y η) (hη : 0 ≤ η) :
    CoordinateClose (coordinateValue (unitToState δ P x)) (coordinateValue (unitToState δ P y))
      (2 * P * η) := by
  intro i
  have he (x : Fin (stateDimension N) → ℝ) :
      coordinateValue (unitToState δ P x) i =
        coordinateLow δ P i + (coordinateHigh P i - coordinateLow δ P i) * x (stateCode N i) := by
    rcases i with ⟨i, g⟩ | (i | (g | i)) <;> rfl
  let d := coordinateHigh P i - coordinateLow δ P i
  have hd : 0 ≤ d := by linarith only [min_scale_bound δ P hδ' hP i]
  rw [he, he, show coordinateLow δ P i + d * x (stateCode N i) -
    (coordinateLow δ P i + d * y (stateCode N i)) =
      d * (x (stateCode N i) - y (stateCode N i)) by ring, abs_mul, abs_of_nonneg hd]
  exact (mul_le_mul_of_nonneg_left (hclose (stateCode N i)) hd).trans
    (mul_le_mul_of_nonneg_right (max_scale_bound δ P hδ hP i) hη)

private theorem toUnit_bound {N : ℕ} {δ P η : ℝ} (hδ : δ ≤ 1 / 2) (hP : 1 ≤ P)
    (x y : State N) (hclose : CoordinateClose (coordinateValue x) (coordinateValue y) η)
    (hη : 0 ≤ η) : CoordinateClose (stateToUnit δ P x) (stateToUnit δ P y) (2 * η) := by
  intro j
  let i := (stateCode N).symm j
  let d := coordinateHigh P i - coordinateLow δ P i
  have hd : 0 < d := by linarith only [min_scale_bound δ P hδ hP i]
  change |(coordinateValue x i - coordinateLow δ P i) / d -
    (coordinateValue y i - coordinateLow δ P i) / d| ≤ _
  rw [← sub_div, show coordinateValue x i - coordinateLow δ P i -
    (coordinateValue y i - coordinateLow δ P i) = coordinateValue x i - coordinateValue y i by ring,
    abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr ((hclose i).trans (by
    have h := mul_le_mul_of_nonneg_right (min_scale_bound δ P hδ hP i) hη
    dsimp [d]
    nlinarith only [h]))

private theorem decode_close {d : ℕ} {η : ℝ} (x y : Fin (d + 1) → ℝ)
    (h : CoordinateClose x y η) : CoordinateClose (decodeBox x) (decodeBox y) ((d : ℝ) * η) := by
  intro i
  apply (clip_nonexpansive 0 1 _ _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left (h i.castSucc) (Nat.cast_nonneg d)

theorem state_update_modulus {N : ℕ} (v : Fin N → Fin N → ℝ) (δ P C η : ℝ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hb : ∀ i g, |v i g| ≤ C) (x y : State N)
    (hclose : CoordinateClose (coordinateValue x) (coordinateValue y) η) :
    CoordinateClose (coordinateValue (update v δ P x)) (coordinateValue (update v δ P y))
      (stateModulus N C * η) := by
  have hx (i g : Fin N) : |x.allocation i g - y.allocation i g| ≤ η := hclose (.inl (i,g))
  have hr (i : Fin N) : |x.rowPrice i - y.rowPrice i| ≤ η := hclose (.inr (.inl i))
  have hp (g : Fin N) : |x.columnPrice g - y.columnPrice g| ≤ η := hclose (.inr (.inr (.inl g)))
  have hw (i : Fin N) : |x.weight i - y.weight i| ≤ η := hclose (.inr (.inr (.inr i)))
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNC : 0 ≤ (N : ℝ) ^ 2 * C := mul_nonneg (sq_nonneg _) hC
  have weighted (i g : Fin N) :
      |x.weight i * v i g - y.weight i * v i g| ≤ C * η := by
    rw [← sub_mul, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hb i g) hη)
  have xweighted (i j g : Fin N) :
      |x.allocation j g * v i g - y.allocation j g * v i g| ≤ C * η := by
    rw [← sub_mul, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hx j g) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hb i g) hη)
  have val (i j : Fin N) :
      |Hardness.crossValue v x.allocation i j - Hardness.crossValue v y.allocation i j| ≤
        (N : ℝ) * (C * η) :=
    sum_difference_bound _ _ _ (xweighted i j)
  have flow (i j : Fin N) :
      |envyFlow v x.allocation i j - envyFlow v y.allocation i j| ≤
        2 * ((N : ℝ) * (C * η)) := by
    let a := Hardness.crossValue v x.allocation i j
    let b := Hardness.crossValue v x.allocation i i
    let c := Hardness.crossValue v y.allocation i j
    let d := Hardness.crossValue v y.allocation i i
    have h0 : |max (0 : ℝ) (a - b) - max 0 (c - d)| ≤ |(a - b) - (c - d)| := by
      simpa using abs_max_sub_max_le_max (0 : ℝ) (a - b) 0 (c - d)
    have h1 : |a - c| ≤ (N : ℝ) * (C * η) := val i j
    have h2 : |b - d| ≤ (N : ℝ) * (C * η) := val i i
    exact h0.trans ((absolute_sub_difference a b c d).trans (by linarith only [h1, h2]))
  intro j
  rcases j with ⟨i,g⟩ | (i | (g | i))
  · change |clip 0 2 _ - clip 0 2 _| ≤ _
    apply (clip_nonexpansive 0 2 _ _).trans
    apply (absolute_sub_difference _ _ _ _).trans
    have h0 := absolute_sub_difference
      (x.allocation i g + x.weight i * v i g) (x.rowPrice i)
      (y.allocation i g + y.weight i * v i g) (y.rowPrice i)
    have h1 := absolute_add_difference (x.allocation i g) (x.weight i * v i g)
      (y.allocation i g) (y.weight i * v i g)
    have hK : 3 + C ≤ stateModulus N C := by unfold stateModulus; linarith only [hN, hNC]
    exact (by linarith only [h0, h1, hx i g, weighted i g, hr i, hp g] :
      |(x.allocation i g + x.weight i * v i g - x.rowPrice i) -
        (y.allocation i g + y.weight i * v i g - y.rowPrice i)| +
          |x.columnPrice g - y.columnPrice g| ≤ (3 + C) * η).trans
      (mul_le_mul_of_nonneg_right hK hη)
  · change |clip (-P) P _ - clip (-P) P _| ≤ _
    apply (clip_nonexpansive (-P) P _ _).trans
    simp only [sub_sub_sub_cancel_right]
    have hbound := sum_difference_bound (x.allocation i) (y.allocation i) η (hx i)
    have hK : 1 + (N : ℝ) ≤ stateModulus N C := by unfold stateModulus; linarith only [hC, hNC]
    exact ((absolute_add_difference _ _ _ _).trans (by
      linarith only [hr i, hbound] : _ ≤ (1 + (N : ℝ)) * η)).trans
      (mul_le_mul_of_nonneg_right hK hη)
  · change |clip (-P) P _ - clip (-P) P _| ≤ _
    apply (clip_nonexpansive (-P) P _ _).trans
    simp only [sub_sub_sub_cancel_right]
    have hbound := sum_difference_bound (fun i => x.allocation i g) (fun i => y.allocation i g)
      η (fun i => hx i g)
    have hK : 1 + (N : ℝ) ≤ stateModulus N C := by unfold stateModulus; linarith only [hC, hNC]
    exact ((absolute_add_difference _ _ _ _).trans (by
      linarith only [hp g, hbound] : _ ≤ (1 + (N : ℝ)) * η)).trans
      (mul_le_mul_of_nonneg_right hK hη)
  · change |clip δ 1 _ - clip δ 1 _| ≤ _
    apply (clip_nonexpansive δ 1 _ _).trans
    let e := 2 * ((N : ℝ) * (C * η))
    have hout := sum_difference_bound (envyFlow v x.allocation i) (envyFlow v y.allocation i)
      e (flow i)
    have hin := sum_difference_bound (fun j => envyFlow v x.allocation j i)
      (fun j => envyFlow v y.allocation j i) e (fun j => flow j i)
    apply (absolute_sub_difference _ _ _ _).trans
    have h1 := absolute_add_difference (x.weight i) (∑ j, envyFlow v x.allocation i j)
      (y.weight i) (∑ j, envyFlow v y.allocation i j)
    have h2 : |x.weight i + (∑ j, envyFlow v x.allocation i j) -
        (y.weight i + ∑ j, envyFlow v y.allocation i j)| ≤ η + (N : ℝ) * e := by
      linarith only [h1, hw i, hout]
    have hK : η + (N : ℝ) * e + (N : ℝ) * e ≤ stateModulus N C * η := by
      have hp := mul_nonneg (show 0 ≤ 2 + C + (N : ℝ) by linarith) hη
      dsimp [e, stateModulus]
      nlinarith only [hp]
    exact (add_le_add h2 hin).trans hK

private theorem encode_close {d : ℕ} (hd : 0 < d) {η : ℝ} (x y : Fin d → ℝ)
    (h : CoordinateClose x y η) (hη : 0 ≤ η) : CoordinateClose (encodeBox x) (encodeBox y) η := by
  have hD : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have each (i : Fin d) : |x i / (d : ℝ) - y i / (d : ℝ)| ≤ η / (d : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (h i) hD.le
  have hsum := sum_difference_bound (fun i => x i / (d : ℝ)) (fun i => y i / (d : ℝ))
    (η / (d : ℝ)) each
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [encodeBox, Fin.lastCases_last, sub_sub_sub_cancel_left]
    rw [abs_sub_comm]
    simpa only [← mul_div_assoc, mul_comm (d : ℝ) η, mul_div_cancel_right₀ _ hD.ne'] using hsum
  · simp only [encodeBox, Fin.lastCases_castSucc]
    exact (each i).trans (div_le_self hη hD1)

theorem inducedMap_modulus {N : ℕ} (hN : 0 < N)
    (v : Fin N → Fin N → ℝ) (δ P C η : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hP : 1 ≤ P) (hC : 0 ≤ C) (hη : 0 ≤ η) (hb : ∀ i g, |v i g| ≤ C)
    (x y : Fin (stateDimension N + 1) → ℝ) (hclose : CoordinateClose x y η) :
    CoordinateClose (inducedSimplexMap (unitUpdate v δ P) x)
      (inducedSimplexMap (unitUpdate v δ P) y)
      (((stateDimension N : ℕ) : ℝ) * (4 * P * stateModulus N C) * η) := by
  let d := stateDimension N
  have hd : 0 < d := by dsimp [d, stateDimension]; positivity
  let X := unitToState δ P (decodeBox x)
  let Y := unitToState δ P (decodeBox y)
  let r := 2 * P * ((d : ℝ) * η)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hxy : CoordinateClose (coordinateValue X) (coordinateValue Y) r :=
    toState_bound hδ hδ' hP _ _ (decode_close x y hclose) (by positivity)
  have hOut := state_update_modulus v δ P C r hC hr hb X Y hxy
  have hM : 0 ≤ stateModulus N C := by unfold stateModulus; positivity
  have hUnit := toUnit_bound hδ' hP (update v δ P X) (update v δ P Y) hOut (mul_nonneg hM hr)
  have hResult := encode_close hd _ _ hUnit (by positivity)
  intro i
  have hh := hResult i
  change |inducedSimplexMap (unitUpdate v δ P) x i -
    inducedSimplexMap (unitUpdate v δ P) y i| ≤ _ at hh
  exact hh.trans_eq (by dsimp [r, d]; ring)

theorem state_residual_of_simplex_residual {N : ℕ} (hN : 0 < N)
    (v : Fin N → Fin N → ℝ) (δ P η : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hP : 1 ≤ P) (hη : 0 ≤ η) (x : Fin (stateDimension N + 1) → ℝ)
    (hclose : CoordinateClose (inducedSimplexMap (unitUpdate v δ P) x) x η) :
    let s := unitToState δ P (decodeBox x)
    CoordinateClose (coordinateValue (update v δ P s)) (coordinateValue s)
      (2 * P * ((stateDimension N : ℕ) : ℝ) * η) := by
  let d := stateDimension N
  have hd : 0 < d := by dsimp [d, stateDimension]; positivity
  have hP' : 0 < P := by linarith
  have hδ'' : δ < 1 := by linarith
  let x' := inducedSimplexMap (unitUpdate v δ P) x
  let s := unitToState δ P (decodeBox x)
  have hfixed : unitToState δ P (decodeBox x') = update v δ P s := by
    dsimp [x', inducedSimplexMap]
    rw [decode_encode_box hd _ (unitUpdate_in_box v δ P hδ'' hP' _), unitUpdate,
      unitToState_stateToUnit δ P hδ'' hP']
  have h := toState_bound hδ hδ' hP _ _ (decode_close x' x hclose) (by positivity)
  rw [hfixed] at h
  change CoordinateClose (coordinateValue (update v δ P s)) (coordinateValue s) _
  intro i
  exact (h i).trans_eq (by ring)

end FairDivision.FE.MixedManna.DivisibleMembership
