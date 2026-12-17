import Algorithms.SC.Oracle.Repair
import Lax109476Proofs.EllipsoidTermination
import Lax109476Proofs.EllipsoidStateSize
import Lax109476Proofs.RationalSeparation
import Lax109476Proofs.RationalSizeBounds

/-! S9. Rounded central-cut search with an early callback output.
The loop bound uses only public parameters of the short system. -/
noncomputable section

namespace SantaClaus.Oracle

open Lax109476Proofs.EllipsoidCenter Lax109476Proofs.EllipsoidPrecision
open Lax109476Proofs.EllipsoidIteration Lax109476Proofs.EllipsoidSequence
open scoped Matrix

def projectPoint {d : ℕ} (x : Point (d + 2)) : Point d :=
  fun i => x (Fin.castAdd 2 i)

def padPoint {d : ℕ} (x : Point d) : Point (d + 2) :=
  Fin.addCases x (fun _ => 0)

def padRow {d : ℕ} (row : ShortRow d) : ShortRow (d + 2) where
  coeff := Fin.addCases row.coeff (fun _ => 0)
  rhs := row.rhs

theorem padRow_bounded {d : ℕ} {row : ShortRow d} {magnitude : ℕ}
    (h : row.Bounded magnitude) : (padRow row).Bounded magnitude := by
  refine ⟨h.1, fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [padRow] using h.2 j
  · simp [padRow]

theorem padRow_value {d : ℕ} (row : ShortRow d) (x : Point (d + 2)) :
    (padRow row).value x = row.value (projectPoint x) := by
  rw [ShortRow.value, Fin.sum_univ_add]
  simp [padRow, ShortRow.value, projectPoint]

def padSystem {d : ℕ} (sys : ShortSystem d) : ShortSystem (d + 2) where
  box := sys.box
  bound := sys.magnitude
  rows := {row | ∃ r, sys.ValidRow r ∧ row = padRow r}
  rows_short := by
    intro row h
    obtain ⟨r, hr, rfl⟩ := h
    exact padRow_bounded (sys.validRow_short hr)

-- uses: padRow_value ShortSystem.feasible_box
theorem padSystem_feasible {d : ℕ} {sys : ShortSystem d} {x : Point d}
    (h : sys.Feasible x) : (padSystem sys).Feasible (padPoint x) := by
  intro row hrow
  rcases hrow with ⟨original, horiginal, rfl⟩ | ⟨i, upper, rfl⟩
  · have hpoint : projectPoint (padPoint x) = x := by
      funext j
      simp [projectPoint, padPoint]
    change (padRow original).value (padPoint x) ≤ (original.rhs : ℚ)
    rw [padRow_value, hpoint]
    exact h original horiginal
  · have hbox : |padPoint x i| ≤ (sys.box : ℚ) := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [padPoint] using ShortSystem.feasible_box h j
      · simp [padPoint]
    have hbox' := abs_le.mp hbox
    cases upper
    · simp [ShortRow.Holds, ShortRow.value, boxRow, padSystem, ite_mul]
      linarith only [hbox'.1]
    · simpa [ShortRow.Holds, ShortRow.value, boxRow, padSystem, ite_mul] using hbox'.2

def padDecision {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) : Decision (padSystem sys) Output :=
  fun x => match callback (projectPoint x) with
  | .output out => .output out
  | .cut row h hr => .cut (padRow row) (Or.inl ⟨row, h, rfl⟩) (by
      change (row.rhs : ℚ) < (padRow row).value x
      rwa [padRow_value])

def ellipsoidScale {d : ℕ} (sys : ShortSystem d) : ℕ :=
  2 * (d + 1) * (sys.box + 1)

def radiusBits {d : ℕ} (sys : ShortSystem d) : ℕ :=
  (repairDenominator sys * (d + 1) * sys.magnitude * ellipsoidScale sys).size

def searchSteps {d : ℕ} (sys : ShortSystem d) : ℕ :=
  thresholdSteps (d + 2) (radiusBits (padSystem sys))

def liftToReal {d : ℕ} (x : Point d) : Fin d → ℝ := fun i => (x i : ℝ)

-- uses: ShortSystem.validRow_short ShortSystem.feasible_box repairEps_pos
theorem normalized_feasibleBall {d : ℕ} {sys : ShortSystem d} {x : Point d}
    (hx : sys.Feasible x) (e : Fin d → ℝ)
    (he : e ⬝ᵥ e ≤ (((2 : ℝ) ^ radiusBits sys)⁻¹) ^ 2) :
    let z : Fin d → ℝ := fun i => liftToReal x i / ellipsoidScale sys
    (z + e) ⬝ᵥ (z + e) ≤ 1 ∧
      sys.Thickened (fun i => (ellipsoidScale sys : ℝ) * (z + e) i) := by
  let R : ℝ := ellipsoidScale sys
  let N : ℝ := (d : ℝ) + 1
  let M : ℝ := sys.magnitude
  let D := repairDenominator sys
  let ε : ℝ := repairEps sys
  let p := D * (d + 1) * sys.magnitude * ellipsoidScale sys
  let z : Fin d → ℝ := fun i => (x i : ℝ) / R
  have hD : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro hz
    change repairDenominator sys = 0 at hz
    have hp := repairEps_pos sys
    simp [repairEps, hz] at hp
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 < R := by dsimp [R, ellipsoidScale]; positivity
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact_mod_cast (show 1 ≤ sys.magnitude from le_max_left 1 _)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hεform : ε = 1 / (D : ℝ) := by simp [ε, D, repairEps]
  have hε : 0 < ε := by rw [hεform]; positivity
  have hεone : ε ≤ 1 := by
    rw [hεform]
    exact (div_le_one hDreal).mpr (by exact_mod_cast hD)
  have hp_form : (p : ℝ) = (D : ℝ) * N * M * R := by simp [p, N, M, R]
  have hp : (0 : ℝ) < (p : ℝ) := by rw [hp_form]; positivity
  have hp2 : (p : ℝ) ≤ 2 ^ radiusBits sys := by
    change (p : ℝ) ≤ 2 ^ p.size
    exact_mod_cast (Nat.lt_size_self p).le
  have he_coord (i : Fin d) : |e i| ≤ 1 / ((2 : ℝ) ^ radiusBits sys) := by
    have hi : e i ^ 2 ≤ e ⬝ᵥ e := by
      rw [pow_two]
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (e j)) (Finset.mem_univ i)
    apply abs_le_of_sq_le_sq _ (by positivity)
    simpa only [one_div] using hi.trans he
  have hpert (i : Fin d) : |R * e i| ≤ ε / (N * M) := by
    calc
      |R * e i| = R * |e i| := by rw [abs_mul, abs_of_pos hR]
      _ ≤ R * (1 / ((2 : ℝ) ^ radiusBits sys)) := mul_le_mul_of_nonneg_left (he_coord i) hR.le
      _ ≤ R * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hp hp2) hR.le
      _ = _ := by rw [hp_form, hεform]; field_simp [hN.ne', hR.ne', hMpos.ne', hDreal.ne']
  have hNmul : 1 ≤ N * M := by
    have : 1 ≤ N := by dsimp [N]; linarith only [Nat.cast_nonneg (α := ℝ) d]
    exact one_le_mul_of_one_le_of_one_le this hM
  have hpert₁ (i : Fin d) : |R * e i| ≤ 1 :=
    (hpert i).trans ((div_le_self hε.le hNmul).trans hεone)
  have hscaled (i : Fin d) : R * (z + e) i = (x i : ℝ) + R * e i := by
    change R * ((x i : ℝ) / R + e i) = _
    rw [mul_add, show R * ((x i : ℝ) / R) = (x i : ℝ) by field_simp]
  have hRform : R = 2 * N * ((sys.box : ℝ) + 1) := by simp [R, ellipsoidScale, N]
  have hNge : (d : ℝ) ≤ N := by dsimp [N]; linarith
  have hNone : 1 ≤ N := by dsimp [N]; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hzbound (i : Fin d) : |(z + e) i| ≤ 1 / N := by
    have hx' : |(x i : ℝ)| ≤ (sys.box : ℝ) := by exact_mod_cast ShortSystem.feasible_box hx i
    have hscaled' : R * |(z + e) i| ≤ (sys.box : ℝ) + 1 := by
      rw [← abs_of_pos hR, ← abs_mul, hscaled]
      exact (abs_add_le _ _).trans (add_le_add hx' (hpert₁ i))
    have hbox : 0 < (sys.box : ℝ) + 1 := by positivity
    calc
      _ ≤ ((sys.box : ℝ) + 1) / R := (le_div_iff₀ hR).mpr (by rwa [mul_comm])
      _ = 1 / (2 * N) := by rw [hRform]; field_simp [hN.ne', hbox.ne']
      _ ≤ _ := one_div_le_one_div_of_le hN (by linarith only [hN])
  change (z + e) ⬝ᵥ (z + e) ≤ 1 ∧ sys.Thickened (fun i => R * (z + e) i)
  constructor
  · change (∑ i, (z + e) i * (z + e) i) ≤ 1
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℝ) / N := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hzbound i
        have hone := hi.trans ((div_le_one hN).mpr hNone)
        rw [← pow_two, ← sq_abs]
        nlinarith only [mul_le_mul_of_nonneg_left hone (abs_nonneg ((z + e) i)), hi]
      _ = (d : ℝ) / N := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hN).mpr hNge
  · intro row hrow
    have hrowR : row.realValue (fun i => (x i : ℝ)) ≤ (row.rhs : ℝ) := by
      have hcast : (row.value x : ℝ) = row.realValue (fun i => (x i : ℝ)) := by
        simp [ShortRow.value, ShortRow.realValue]
      rw [← hcast]
      have hq : row.value x ≤ (row.rhs : ℚ) := hx row hrow
      exact_mod_cast hq
    have hshift : (∑ i, (row.coeff i : ℝ) * (R * e i)) ≤ ε := by
      calc
        _ ≤ ∑ _ : Fin d, M * (ε / (N * M)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hcoeff : |(row.coeff i : ℝ)| ≤ M := by
            have hi : ((row.coeff i).natAbs : ℝ) ≤ M := by
              dsimp only [M]
              exact_mod_cast (sys.validRow_short hrow).2 i
            simpa only [Nat.cast_natAbs, Int.cast_abs] using hi
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul hcoeff (hpert i) (abs_nonneg _) hMpos.le
        _ = ((d : ℝ) / N) * ε := by
          simp [nsmul_eq_mul]
          field_simp [hN.ne', hMpos.ne']
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right ((div_le_one hN).mpr hNge) hε.le
    have hdecomp : row.realValue (fun i => R * (z + e) i) =
        row.realValue (fun i => (x i : ℝ)) + ∑ i, (row.coeff i : ℝ) * (R * e i) := by
      simp only [ShortRow.realValue, hscaled, mul_add, Finset.sum_add_distrib]
    rw [hdecomp]
    exact add_le_add hrowR hshift

abbrev EllipsoidState (d : ℕ) := Matrix (Fin d) (Fin d) ℚ × Point d

def ellipsoidStep {d : ℕ} (step : ℕ) (state : EllipsoidState d) (row : ShortRow d) :
    EllipsoidState d :=
  let a : Point d := fun i => (row.coeff i : ℚ)
  let grid := gridDenominator (2 * step + 2) (2 * d + 4) d
  (roundedStepShape d state.1 a grid (stepAccuracy d), roundedCenter d state.1 a state.2 grid)

def ellipsoidLoop {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) :
    ℕ → ℕ → EllipsoidState d → Option Output × List (Point d)
  | 0, _, _ => (none, [])
  | fuel + 1, step, state =>
    let z : Point d := fun i => (ellipsoidScale sys : ℚ) * state.2 i
    let report := repairCenter callback z
    match report.1 with
    | .output out => (some out, report.2)
    | .infeasible | .exhausted => (none, report.2)
    | .centralCut row =>
      let later := ellipsoidLoop callback fuel (step + 1) (ellipsoidStep step state row)
      (later.1, report.2 ++ later.2)

def rawSearch {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) : Option Output × List (Point d) :=
  let result := ellipsoidLoop (padDecision callback) (searchSteps sys) 0 (1, 0)
  (result.1, result.2.map projectPoint)

private def unitRow (d : ℕ) : ShortRow d where
  coeff i := if i.val = 0 then 1 else 0
  rhs := 0

private def selectedRow {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (state : EllipsoidState d) : ShortRow d :=
  let z : Point d := fun i => (ellipsoidScale sys : ℚ) * state.2 i
  match (repairCenter callback z).1 with
  | .centralCut row => row
  | _ => unitRow d

/-- Complete the trajectory with unit normals after the real loop stops.
The completion is used only in the termination argument. -/
private def trajectory {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) : ℕ → EllipsoidState d
  | 0 => (1, 0)
  | k + 1 =>
    let state := trajectory callback k
    ellipsoidStep k state (selectedRow callback state)

private def trajectoryNormal {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) : Point d :=
  fun i => ((selectedRow callback (trajectory callback k)).coeff i : ℚ)

private theorem selectedRow_nonzero {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (hd : 0 < d) (callback : Decision sys Output) (state : EllipsoidState d) :
    (selectedRow callback state).coeff ≠ 0 := by
  let z : Point d := fun i => (ellipsoidScale sys : ℚ) * state.2 i
  have hunit : (unitRow d).coeff ≠ 0 := by
    intro he
    have hz := congrFun he (⟨0, hd⟩ : Fin d)
    simp [unitRow] at hz
  have hvalid := (repairCenter_spec callback z).2
  cases hstop : (repairCenter callback z).1 with
  | centralCut row =>
    rw [hstop] at hvalid
    simpa only [selectedRow, z, hstop] using hvalid.2.1
  | output _ | infeasible | exhausted => simpa only [selectedRow, z, hstop] using hunit

private theorem trajectory_eq_sequences {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) :
    trajectory callback k =
      (shapes d (trajectoryNormal callback) k, centers d (trajectoryNormal callback) 0 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hshape : (trajectory callback k).1 = shapes d (trajectoryNormal callback) k :=
      congrArg Prod.fst ih
    have hcenter : (trajectory callback k).2 = centers d (trajectoryNormal callback) 0 k :=
      congrArg Prod.snd ih
    simp only [trajectory, ellipsoidStep, shapes, centers, ← hshape, ← hcenter]
    rfl

private theorem trajectory_retain {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (hfeas : ∃ x, sys.Feasible x)
    (y : Fin d → ℝ) (hy : sys.Thickened y) (fuel start : ℕ)
    (hnone : (ellipsoidLoop callback fuel start (trajectory callback start)).1 = none)
    (k : ℕ) (hstart : start ≤ k) (hk : k < start + fuel) :
    (selectedRow callback (trajectory callback k)).CentralContains
      (fun i => (ellipsoidScale sys : ℚ) * (trajectory callback k).2 i) y := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    let z : Point d := fun i => (ellipsoidScale sys : ℚ) * (trajectory callback start).2 i
    have hvalid := (repairCenter_spec callback z).2
    cases hstop : (repairCenter callback z).1 with
    | output out => simp [ellipsoidLoop, z, hstop] at hnone
    | infeasible =>
      rw [hstop] at hvalid
      exact (hvalid hfeas).elim
    | exhausted =>
      rw [hstop] at hvalid
      exact hvalid.elim
    | centralCut row =>
      by_cases hfirst : k = start
      · subst k
        rw [hstop] at hvalid
        simpa only [selectedRow, z, hstop] using hvalid.2.2 y hy
      · have hnext : (ellipsoidLoop callback fuel (start + 1)
            (trajectory callback (start + 1))).1 = none := by
          simpa [ellipsoidLoop, trajectory, selectedRow, z, hstop] using hnone
        exact ih (start + 1) hnext (by omega) (by omega)

-- uses: padSystem_feasible normalized_feasibleBall repairCenter_spec Lax109476Proofs.EllipsoidTermination.cannot_retain_ball
theorem rawSearch_none_infeasible {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (h : (rawSearch callback).1 = none) :
    ¬ ∃ x, sys.Feasible x := by
  rintro ⟨x, hx⟩
  let padded := padSystem sys
  let decidePadded := padDecision callback
  let w := padPoint x
  let R : ℝ := ellipsoidScale padded
  let z : Fin (d + 2) → ℝ := fun i => (w i : ℝ) / R
  let a := trajectoryNormal decidePadded
  have hw : padded.Feasible w := padSystem_feasible hx
  have hR : 0 < R := by dsimp [R, ellipsoidScale]; positivity
  have ha (k : ℕ) : 1 ≤ Lax109476.RationalCertificates.realVector (a k) ⬝ᵥ
      Lax109476.RationalCertificates.realVector (a k) := by
    let row := selectedRow decidePadded (trajectory decidePadded k)
    have hn := selectedRow_nonzero (by omega : 0 < d + 2) decidePadded (trajectory decidePadded k)
    change 1 ≤ (fun i => ((row.coeff i : ℚ) : ℝ)) ⬝ᵥ (fun i => ((row.coeff i : ℚ) : ℝ))
    simpa only [Rat.cast_intCast]
      using Lax109476Proofs.RationalSeparation.integer_normal_norm row.coeff hn
  have hzero : Lax109476.RationalCertificates.realVector (0 : Point (d + 2)) = 0 := by
    funext i
    change ((0 : ℚ) : ℝ) = 0
    exact Rat.cast_zero
  have hball := Lax109476Proofs.EllipsoidTermination.cannot_retain_ball (d + 2)
    (by omega) a ha 0 z (radiusBits padded) (by
      intro e he
      simpa only [hzero, sub_zero, z, R, liftToReal] using
        (normalized_feasibleBall hw e he).1)
  apply hball
  intro k hk e he
  have hthick : padded.Thickened (fun i => R * (z + e) i) :=
    (normalized_feasibleBall hw e he).2
  have hnone : (ellipsoidLoop decidePadded (searchSteps sys) 0 (trajectory decidePadded 0)).1 = none := h
  have hcut := trajectory_retain decidePadded ⟨w, hw⟩ _ hthick (searchSteps sys) 0 hnone
    k (Nat.zero_le k) (by simpa only [searchSteps, Nat.zero_add, padded] using hk)
  have hcenter := congrArg Prod.snd (trajectory_eq_sequences decidePadded k)
  have hcen : (trajectory decidePadded k).2 = centers (d + 2) a 0 k := hcenter
  rw [← hcen]
  apply nonpos_of_mul_nonpos_left _ hR
  let row := selectedRow decidePadded (trajectory decidePadded k)
  calc
    _ = ∑ i, (row.coeff i : ℝ) * (R * (z + e) i -
        (((ellipsoidScale padded : ℚ) * (trajectory decidePadded k).2 i : ℚ) : ℝ)) := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((row.coeff i : ℚ) : ℝ) * ((z + e) i - ((trajectory decidePadded k).2 i : ℝ)) * R = _
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, ← show (ellipsoidScale padded : ℝ) = R from rfl]
      ring
    _ ≤ 0 := hcut

def boundedSearch {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) : SearchResult sys Output × List (Point d) :=
  let report := rawSearch callback
  let answer : SearchResult sys Output := match h : report.1 with
    | some out => .output out
    | none => .infeasible (rawSearch_none_infeasible callback h)
  (answer, report.2)

-- uses: repairCenter_spec
theorem boundedSearch_callback_count {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) :
    (boundedSearch callback).2.length ≤ searchSteps sys * (d + 3) := by
  have hloop {dimension : ℕ} {system : ShortSystem dimension}
      (decide : Decision system Output) (fuel : ℕ) (k : ℕ) (state : EllipsoidState dimension) :
      (ellipsoidLoop decide fuel k state).2.length ≤ fuel * (dimension + 1) := by
    induction fuel generalizing k state with
    | zero => simp [ellipsoidLoop]
    | succ fuel ih =>
      let z : Point dimension := fun i => (ellipsoidScale system : ℚ) * state.2 i
      have hsize := (repairCenter_spec decide z).1
      dsimp only [z] at hsize
      cases hstop : (repairCenter decide z).1 with
      | output _ | infeasible | exhausted =>
        simp only [ellipsoidLoop, z, hstop, Nat.succ_mul]
        exact hsize.trans (Nat.le_add_left _ _)
      | centralCut row =>
        simp only [ellipsoidLoop, z, hstop, List.length_append, Nat.succ_mul]
        have hnext := ih (k + 1) (ellipsoidStep k state row)
        omega
  change (rawSearch callback).2.length ≤ _
  simpa only [rawSearch, List.length_map] using
    hloop (padDecision callback) (searchSteps sys) 0 (1, 0)

-- uses: repairCenter_spec
theorem boundedSearch_output_probe {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (out : Output)
    (h : (boundedSearch callback).1 = .output out) :
    ∃ x ∈ (boundedSearch callback).2, callback x = .output out := by
  have hloop {dimension : ℕ} {system : ShortSystem dimension}
      (decide : Decision system Output) (fuel : ℕ) (k : ℕ) (state : EllipsoidState dimension)
      (hfound : (ellipsoidLoop decide fuel k state).1 = some out) :
      ∃ x ∈ (ellipsoidLoop decide fuel k state).2, decide x = .output out := by
    induction fuel generalizing k state with
    | zero => simp [ellipsoidLoop] at hfound
    | succ fuel ih =>
      let z : Point dimension := fun i => (ellipsoidScale system : ℚ) * state.2 i
      have hspec := (repairCenter_spec decide z).2
      cases hstop : (repairCenter decide z).1 with
      | output found =>
        have hsame : found = out := by simpa [ellipsoidLoop, z, hstop] using hfound
        subst found
        rw [hstop] at hspec
        simpa [ellipsoidLoop, z, hstop] using hspec
      | infeasible | exhausted => simp [ellipsoidLoop, z, hstop] at hfound
      | centralCut row =>
        have hnext : (ellipsoidLoop decide fuel (k + 1) (ellipsoidStep k state row)).1 = some out := by
          simpa [ellipsoidLoop, z, hstop] using hfound
        obtain ⟨x, hx, houtput⟩ := ih (k + 1) (ellipsoidStep k state row) hnext
        exact ⟨x, by simp [ellipsoidLoop, z, hstop, hx], houtput⟩
  have hraw : (rawSearch callback).1 = some out := by
    unfold boundedSearch at h
    dsimp only at h
    split at h
    · rename_i found hfound
      cases h
      exact hfound
    · cases h
  obtain ⟨x, hx, hout⟩ := hloop (padDecision callback) (searchSteps sys) 0 (1, 0) hraw
  refine ⟨projectPoint x, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
  cases hc : callback (projectPoint x) with
  | output found => simpa [padDecision, hc] using hout
  | cut row hv hh => simp [padDecision, hc] at hout

private theorem ellipsoidLoop_probeRound {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (fuel start : ℕ) {x : Point d}
    (hx : x ∈ (ellipsoidLoop callback fuel start (trajectory callback start)).2) :
    ∃ k, start ≤ k ∧ k < start + fuel ∧
      x ∈ (repairCenter callback (fun i => (ellipsoidScale sys : ℚ) * (trajectory callback k).2 i)).2 := by
  induction fuel generalizing start with
  | zero => simp [ellipsoidLoop] at hx
  | succ fuel ih =>
    let z : Point d := fun i => (ellipsoidScale sys : ℚ) * (trajectory callback start).2 i
    cases hstop : (repairCenter callback z).1 with
    | output _ | infeasible | exhausted =>
      exact ⟨start, le_rfl, by omega, by simpa only [ellipsoidLoop, z, hstop] using hx⟩
    | centralCut row =>
      simp only [ellipsoidLoop, z, hstop, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨start, le_rfl, by omega, hx⟩
      · have hnext : x ∈ (ellipsoidLoop callback fuel (start + 1) (trajectory callback (start + 1))).2 := by
          simpa only [trajectory, selectedRow, z, hstop] using hx
        obtain ⟨k, hstart, hfinish, hk⟩ := ih (start + 1) hnext
        exact ⟨k, by omega, by omega, hk⟩

private theorem shortPublicSize_eq {d : ℕ} (sys : ShortSystem d) :
    sys.publicSize = 2 * d + 1 + (2 * sys.box.size + 1 + (2 * sys.bound.size + 1)) + 1 := by
  simp [ShortSystem.publicSize, ShortSystem.publicWord, pack, frame, natBits, Nat.size_eq_bits_len]
  omega

private theorem shortPublic_bits {d : ℕ} (sys : ShortSystem d) :
    1 ≤ sys.publicSize ∧ d ≤ sys.publicSize ∧ sys.box.size ≤ sys.publicSize ∧
      sys.magnitude.size ≤ sys.publicSize := by
  have hsize := shortPublicSize_eq sys
  refine ⟨by omega, by omega, by omega, ?_⟩
  unfold ShortSystem.magnitude
  rw [max_def, max_def]
  have hone : (1 : ℕ).size = 1 := by decide
  split_ifs <;> omega

private theorem padded_publicSize {d : ℕ} (sys : ShortSystem d) :
    (padSystem sys).publicSize ≤ 10 * sys.publicSize := by
  obtain ⟨hpos, hdim, hbox, hmag⟩ := shortPublic_bits sys
  rw [shortPublicSize_eq]
  change 2 * (d + 2) + 1 + (2 * sys.box.size + 1 + (2 * sys.magnitude.size + 1)) + 1 ≤ _
  have hsize := shortPublicSize_eq sys
  omega

open Lax109476Proofs.RationalSizeBounds in
private theorem ellipsoidScale_bits {d : ℕ} (sys : ShortSystem d) :
    (ellipsoidScale sys).size ≤ 2 * sys.publicSize + 4 := by
  obtain ⟨_, hdim, hbox, _⟩ := shortPublic_bits sys
  have hd := size_add_one_le d
  have hB := size_add_one_le sys.box
  have ha := size_mul_le 2 (d + 1)
  have hb := size_mul_le (2 * (d + 1)) (sys.box + 1)
  have hd' := (size_le_self d).trans hdim
  have ht : (2 : ℕ).size = 2 := by decide
  unfold ellipsoidScale
  omega

open Lax109476Proofs.RationalSizeBounds in
private theorem radiusBits_bound {d : ℕ} (sys : ShortSystem d) :
    radiusBits sys ≤ 100 * sys.publicSize ^ 3 := by
  let s := sys.publicSize
  let M := sys.magnitude
  let D := gramBound sys
  let K := repairGrowth sys
  obtain ⟨hs, hd, _, hM⟩ := shortPublic_bits sys
  change M.size ≤ s at hM
  have hdBits := (size_le_self d).trans hd
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow (by decide) _
  have hs23 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs (by decide : 2 ≤ 3)
  have h1s2 := hs.trans hs2
  have hcap : (d * M ^ 2).size ≤ 3 * s + 1 := by
    have ha := size_mul_le d (M ^ 2)
    have hb := size_pow_le M 2
    omega
  have hD : D.size ≤ 7 * s ^ 2 := by
    have ha := size_mul_le d.factorial ((d * M ^ 2) ^ d)
    have hb := size_factorial_le d
    have hc := size_pow_le (d * M ^ 2) d
    have hdx : d * d.size ≤ s * s := Nat.mul_le_mul hd hdBits
    have hdy : d * (d * M ^ 2).size ≤ s * (3 * s + 1) := Nat.mul_le_mul hd hcap
    change (d.factorial * (d * M ^ 2) ^ d).size ≤ _
    nlinarith only [ha, hb, hc, hdx, hdy, hs2, h1s2]
  have hK : K.size ≤ 15 * s ^ 2 := by
    have ha := size_add_one_le (d ^ 3 * M ^ 2 * D)
    have hb := size_mul_le (d ^ 3 * M ^ 2) D
    have hc := size_mul_le (d ^ 3) (M ^ 2)
    have hp := (size_pow_le d 3).trans (by omega : 3 * d.size + 1 ≤ 3 * s + 1)
    have hq := (size_pow_le M 2).trans (by omega : 2 * M.size + 1 ≤ 2 * s + 1)
    change (1 + d ^ 3 * M ^ 2 * D).size ≤ _
    rw [Nat.add_comm]
    nlinarith only [ha, hb, hc, hp, hq, hD, hs2, h1s2]
  have hKpow : (K ^ (d + 1)).size ≤ (s + 1) * (15 * s ^ 2) + 1 :=
    (size_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hK) 1)
  have hDpow : (D ^ d).size ≤ s * (7 * s ^ 2) + 1 :=
    (size_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul hd hD) 1)
  have hcentre : (1 + d * D).size ≤ s + 7 * s ^ 2 + 1 := by
    rw [Nat.add_comm]
    have ha := size_add_one_le (d * D)
    have hb := size_mul_le d D
    omega
  have hden : (repairDenominator sys).size ≤ 50 * s ^ 3 := by
    change (2 * K ^ (d + 1) * (1 + d * D) * D ^ d).size ≤ _
    have ha := size_mul_le 2 (K ^ (d + 1))
    have hb := size_mul_le (2 * K ^ (d + 1)) (1 + d * D)
    have hc := size_mul_le (2 * K ^ (d + 1) * (1 + d * D)) (D ^ d)
    have htwo : (2 : ℕ).size = 2 := by decide
    nlinarith only [ha, hb, hc, htwo, hKpow, hDpow, hcentre, hs2, hs23, h1s2]
  have hscale := ellipsoidScale_bits sys
  have hdplus := size_add_one_le d
  unfold radiusBits
  have ha := size_mul_le (repairDenominator sys) (d + 1)
  have hb := size_mul_le (repairDenominator sys * (d + 1)) sys.magnitude
  have hc := size_mul_le (repairDenominator sys * (d + 1) * sys.magnitude) (ellipsoidScale sys)
  nlinarith only [ha, hb, hc, hden, hscale, hdplus, hdBits, hM, hs2, hs23, h1s2]

private theorem pointWord_length_eq {d : ℕ} (x : Point d) :
    (pointWord x).length = ∑ i : Fin d, (2 * (ratBits (x i)).length + 1) := by
  simp only [pointWord, tab, pack, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [frame]
  omega

private theorem projectPoint_word_length {d : ℕ} (x : Point (d + 2)) :
    (pointWord (projectPoint x)).length ≤ (pointWord x).length := by
  rw [pointWord_length_eq, pointWord_length_eq, Fin.sum_univ_add]
  exact Nat.le_add_right _ _

open Lax109476.RationalCertificates Lax109476.RationalEncoding Lax759944.BinaryWordEncoding in
private theorem scaledTrajectoryCenter_bits {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (hd : 2 ≤ d) (callback : Decision sys Output) (k : ℕ) :
    (pointWord (fun i => (ellipsoidScale sys : ℚ) * (trajectory callback k).2 i)).length ≤
      d * (8 * ((ellipsoidScale sys).size + (60 + 6 * k + 14 * d)) + 19) := by
  let a := trajectoryNormal callback
  have ha (k : ℕ) : 1 ≤ realVector (a k) ⬝ᵥ realVector (a k) := by
    let row := selectedRow callback (trajectory callback k)
    have hn := selectedRow_nonzero (by omega : 0 < d) callback (trajectory callback k)
    change 1 ≤ (fun i => ((row.coeff i : ℚ) : ℝ)) ⬝ᵥ (fun i => ((row.coeff i : ℚ) : ℝ))
    simpa only [Rat.cast_intCast] using Lax109476Proofs.RationalSeparation.integer_normal_norm row.coeff hn
  have hcenter : (trajectory callback k).2 = centers d a 0 k :=
    congrArg Prod.snd (trajectory_eq_sequences callback k)
  have hcenterHeight (i : Fin d) : EF1FPO.V5RamSize.Height (60 + 6 * k + 14 * d)
      ((trajectory callback k).2 i) := by
    rw [hcenter]
    let q := centers d a 0 k i
    have hsize := Lax109476Proofs.EllipsoidStateSize.centers_encoding_size d hd a ha k i
    have hfields := (Lax109476Proofs.EncodingSize.rational_size_bounds q).2
    dsimp only [q] at hfields
    exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hRHeight : EF1FPO.V5RamSize.Height (ellipsoidScale sys).size (ellipsoidScale sys : ℚ) := by
    let R := ellipsoidScale sys
    have hp : 0 < (2 : ℕ) ^ R.size := by positivity
    exact ⟨by simpa using (Nat.lt_size_self R).le, by simpa using Nat.succ_le_of_lt hp⟩
  rw [pointWord_length_eq]
  calc
    _ ≤ ∑ _ : Fin d, (8 * ((ellipsoidScale sys).size + (60 + 6 * k + 14 * d)) + 19) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := ratBitsBoundOfHeight (hRHeight.mul (hcenterHeight i))
      omega
    _ = _ := by simp

private theorem searchSteps_bound {d : ℕ} (sys : ShortSystem d) :
    searchSteps sys ≤ 1000000000 * sys.publicSize ^ 5 := by
  let s := sys.publicSize
  obtain ⟨hs, hd, _, _⟩ := shortPublic_bits sys
  have hd₂ : d + 2 ≤ 3 * s := by omega
  have hd₃ : d + 3 ≤ 4 * s := by omega
  have hs₄ : 1 ≤ s ^ 4 := one_le_pow₀ hs
  have hbits : radiusBits (padSystem sys) ≤ 100000 * s ^ 3 := by
    calc
      _ ≤ 100 * (padSystem sys).publicSize ^ 3 := radiusBits_bound (padSystem sys)
      _ ≤ 100 * (10 * s) ^ 3 := by
        gcongr
        exact padded_publicSize sys
      _ = _ := by ring
  calc
    searchSteps sys = 4 * (d + 3) * (radiusBits (padSystem sys) * (d + 2) + 1) := by
      unfold searchSteps thresholdSteps
      rfl
    _ ≤ 4 * (4 * s) * ((100000 * s ^ 3) * (3 * s) + s ^ 4) := by gcongr
    _ ≤ _ := by nlinarith only [show 0 ≤ s ^ 5 from Nat.zero_le _]

-- uses: repairCenter_pointBound Lax109476Proofs.EllipsoidStateSize.centers_encoding_size
theorem boundedSearch_resourceBounds :
    ∃ C k : ℕ, ∀ {d : ℕ} {sys : ShortSystem d} {Output : Type}
      (callback : Decision sys Output),
      searchSteps sys * (d + 3) ≤ C * sys.publicSize ^ k ∧
      ∀ x ∈ (boundedSearch callback).2, (pointWord x).length ≤ C * sys.publicSize ^ k := by
  obtain ⟨A, q, hrepair⟩ := repairCenter_pointBound
  let B : ℕ := 300000000011
  let C := A * B ^ q + 4000000000
  let E := 6 * q + 6
  refine ⟨C, E, ?_⟩
  intro d sys Output callback
  let s := sys.publicSize
  let padded := padSystem sys
  let cb := padDecision callback
  obtain ⟨hs, hd, _, _⟩ := shortPublic_bits sys
  have hd₂ : d + 2 ≤ 3 * s := by omega
  have hd₃ : d + 3 ≤ 4 * s := by omega
  have hsteps : searchSteps sys ≤ 1000000000 * s ^ 5 := searchSteps_bound sys
  have hpad : padded.publicSize ≤ 10 * s := padded_publicSize sys
  have hs5 : s ≤ s ^ 5 := Nat.le_self_pow (by decide) _
  have hs6 : s ≤ s ^ 6 := Nat.le_self_pow (by decide) _
  have hs5pos := hs.trans hs5
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ (1000000000 * s ^ 5) * (4 * s) := Nat.mul_le_mul hsteps hd₃
      _ = 4000000000 * s ^ 6 := by ring
      _ ≤ C * s ^ E := Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_right hs (by dsimp [E]; omega))
  · intro x hx
    change x ∈ (rawSearch callback).2 at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, hk, hpoint⟩ := ellipsoidLoop_probeRound cb (searchSteps sys) 0 hx'
    have hk' : k ≤ 1000000000 * s ^ 5 := by
      apply Nat.le_trans _ hsteps
      omega
    let z : Point (d + 2) := fun i => (ellipsoidScale padded : ℚ) * (trajectory cb k).2 i
    have hscale : (ellipsoidScale padded).size ≤ 24 * s := by
      have h := ellipsoidScale_bits padded
      omega
    have hwidth : (ellipsoidScale padded).size + (60 + 6 * k + 14 * (d + 2)) ≤
        8000000000 * s ^ 5 := by
      nlinarith only [hscale, hk', hd₂, hs5, hs5pos]
    have hcenter : (pointWord z).length ≤ 300000000000 * s ^ 6 := by
      calc
        _ ≤ (d + 2) * (8 * ((ellipsoidScale padded).size + (60 + 6 * k + 14 * (d + 2))) + 19) :=
          scaledTrajectoryCenter_bits (by omega) cb k
        _ ≤ (3 * s) * (8 * (8000000000 * s ^ 5) + 19) := by gcongr
        _ ≤ _ := by nlinarith only [hs6]
    have hsum : padded.publicSize + (pointWord z).length + 1 ≤ B * s ^ 6 := by
      have h1s6 := hs.trans hs6
      dsimp only [B]
      nlinarith only [hpad, hcenter, hs6, h1s6]
    calc
      (pointWord (projectPoint x')).length ≤ (pointWord x').length := projectPoint_word_length x'
      _ ≤ A * (padded.publicSize + (pointWord z).length + 1) ^ q := hrepair cb z x' hpoint
      _ ≤ A * (B * s ^ 6) ^ q := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hsum _)
      _ = (A * B ^ q) * s ^ (6 * q) := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]
      _ ≤ C * s ^ E := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right hs (by dsimp [E]; omega))

/-- The state after the given number of rounded steps, completing a stopped
trajectory with unit normals as in the volume and encoding arguments. -/
def searchStateAt {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) : EllipsoidState (d + 2) :=
  trajectory (padDecision callback) k

@[simp] theorem searchStateAt_zero {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) : searchStateAt callback 0 = (1, 0) := rfl

theorem searchStateAt_succ {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) (row : ShortRow (d + 2))
    (hrow : (repairCenter (padDecision callback) (fun i =>
      (ellipsoidScale (padSystem sys) : ℚ) * (searchStateAt callback k).2 i)).1 =
      .centralCut row) :
    searchStateAt callback (k + 1) = ellipsoidStep k (searchStateAt callback k) row := by
  rw [searchStateAt, trajectory]
  congr 1
  rw [selectedRow]
  simp only [searchStateAt] at hrow
  rw [hrow]

open Lax109476.RationalCertificates in
private theorem trajectoryNormal_norm {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (hd : 0 < d) (callback : Decision sys Output) (k : ℕ) :
    1 ≤ realVector (trajectoryNormal callback k) ⬝ᵥ realVector (trajectoryNormal callback k) := by
  let row := selectedRow callback (trajectory callback k)
  have hrow := selectedRow_nonzero hd callback (trajectory callback k)
  change 1 ≤ (fun i => ((row.coeff i : ℚ) : ℝ)) ⬝ᵥ (fun i => ((row.coeff i : ℚ) : ℝ))
  simpa only [Rat.cast_intCast]
    using Lax109476Proofs.RationalSeparation.integer_normal_norm row.coeff hrow

open Lax109476.RationalCertificates in
theorem searchStateAt_form_pos {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) (row : ShortRow (d + 2)) (hrow : row.coeff ≠ 0) :
    let a : Point (d + 2) := fun i => (row.coeff i : ℚ)
    0 < a ⬝ᵥ ((searchStateAt callback k).1 *ᵥ a) := by
  let cb := padDecision callback
  let a : Point (d + 2) := fun i => row.coeff i
  have ha : realVector a ≠ 0 := by
    intro h
    apply hrow
    funext i
    have hi : (a i : ℝ) = 0 := congrFun h i
    dsimp only [a] at hi
    exact_mod_cast hi
  have hshape : (trajectory cb k).1 = shapes (d + 2) (trajectoryNormal cb) k :=
    congrArg Prod.fst (trajectory_eq_sequences cb k)
  have hpd := (shapes_invariant (d + 2) (by omega) (trajectoryNormal cb)
    (trajectoryNormal_norm (by omega) cb) k).1
  rw [← hshape] at hpd
  have hpos := hpd.dotProduct_mulVec_pos ha
  change 0 < a ⬝ᵥ ((trajectory cb k).1 *ᵥ a)
  have hlhs : 0 < realVector a ⬝ᵥ
    (Lax109476Proofs.EllipsoidRounding.realShape (trajectory cb k).1 *ᵥ realVector a) := by
    simpa using hpos
  rw [← cast_direction_form (d + 2) (trajectory cb k).1 a] at hlhs
  exact_mod_cast hlhs

open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding in
private theorem coordinateHeight_of_encoding {q : ℚ} {L : ℕ}
    (hq : bitSize (encodeRational q) ≤ L) : EF1FPO.V5RamSize.Height L q := by
  have hfields := (Lax109476Proofs.EncodingSize.rational_size_bounds q).2
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem searchStateAt_coordinateBounds {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (callback : Decision sys Output) (k : ℕ) :
    let state := searchStateAt callback k
    let height := 60 + 6 * k + 14 * (d + 2)
    (∀ i j, (ratBits (state.1 i j)).length ≤ 4 * height + 9) ∧
      (∀ i, (ratBits (state.2 i)).length ≤ 4 * height + 9) := by
  let cb := padDecision callback
  let a := trajectoryNormal cb
  have ha := trajectoryNormal_norm (by omega) cb
  simpa only [searchStateAt, trajectory_eq_sequences] using
    (show (∀ i j, (ratBits (shapes (d + 2) a k i j)).length ≤
        4 * (60 + 6 * k + 14 * (d + 2)) + 9) ∧
      (∀ i, (ratBits (centers (d + 2) a 0 k i)).length ≤
        4 * (60 + 6 * k + 14 * (d + 2)) + 9) from
      ⟨fun i j => ratBitsBoundOfHeight (coordinateHeight_of_encoding
        (Lax109476Proofs.EllipsoidStateSize.shapes_encoding_size _ (by omega) a ha _ i j)),
        fun i => ratBitsBoundOfHeight (coordinateHeight_of_encoding
          (Lax109476Proofs.EllipsoidStateSize.centers_encoding_size _ (by omega) a ha _ i))⟩)

/-- Polynomially bounded public fields used in every serialized search state. -/
theorem boundedSearch_publicBounds {d : ℕ} (sys : ShortSystem d) :
    1 ≤ sys.publicSize ∧ d ≤ sys.publicSize ∧
      (padSystem sys).publicSize ≤ 10 * sys.publicSize ∧
      searchSteps sys ≤ 1000000000 * sys.publicSize ^ 5 := by
  obtain ⟨hs, hd, _, _⟩ := shortPublic_bits sys
  exact ⟨hs, hd, padded_publicSize sys, searchSteps_bound sys⟩

end SantaClaus.Oracle
