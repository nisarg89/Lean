import EF1FPO.StronglyPolynomial.Eliminate
import EF1FPO.StronglyPolynomial.ForestBuild
import EF1FPO.StronglyPolynomial.Localize
import EF1FPO.StronglyPolynomial.Grid

/-! One executable step of the ceiling-weight search, with explicit exact-solver calls. -/

set_option autoImplicit false

namespace EF1FPO.V5CeilingStep

open V5Eliminate

abbrev Endpoints := (J : Instance) → V5Forest.Factors J → J.Agent → ℚ
abbrev PoweredGrid := (J : Instance) → (J.Agent → ℚ) → ℚ → J.Agent → ℚ

noncomputable def asLocalize {J : Instance} (f : V5Forest.Factors J) : V5Localize.Factors J where
  rho i := (f.rho i : ℝ)
  kappa g := (f.kappa g : ℝ)
  phi := (f.phi : ℝ)
  rho_pos i := Rat.cast_pos.mpr (f.rho_pos i)
  kappa_pos g := Rat.cast_pos.mpr (f.kappa_pos g)
  phi_ge := by exact_mod_cast f.one_le_phi
  ratio_bounds i g h := by
    obtain ⟨hlo, hhi⟩ := f.ratio_bounds (Rat.cast_pos.mp h)
    exact ⟨by simpa only [V5Forest.Factors.ratio, Rat.cast_div, Rat.cast_mul, Rat.cast_inv]
        using (Rat.cast_le (K := ℝ)).mpr hlo,
      by simpa only [V5Forest.Factors.ratio, Rat.cast_div, Rat.cast_mul]
        using (Rat.cast_le (K := ℝ)).mpr hhi⟩

def EndpointSound (endpoints : Endpoints) : Prop :=
  ∀ (J : Instance) (f : V5Forest.Factors J), V5Localize.PrivateCap J J.cap →
    ∀ i, 0 < endpoints J f i ∧ ∀ t : ℝ, 0 < t →
      (V5Localize.Decision (asLocalize f) i t ↔ t ≤ (endpoints J f i : ℝ))

def GridSound (grid : PoweredGrid) : Prop :=
  ∀ (J : Instance) (b : J.Agent → ℚ) (p : ℚ), (∀ i, 0 < b i) → 1 < p →
    (∀ i, J.PositiveRow i) →
    IsGreatest {W | V5Grid.PoweredPostfixed J b p W} (fun i => (grid J b p i : ℝ))

def candidate (I : Instance) (endpoints : Endpoints) (grid : PoweredGrid) (s : Mask I) :
    Option ((I.Agent → ℚ) ⊕ Pair I) :=
  let J := working I s
  let f := V5ForestBuild.factors J
  let b : J.Agent → ℚ := fun i => f.rho i * endpoints J f i
  if f.phi = 1 then some (.inl b)
  else (V5Forest.poweredScan J f.phi (grid J b f.phi)).map Sum.inr

/-- Total compatibility with `V5Eliminate.Step`. `candidate_correct` rules out the
fallback on every invariant mask when the two callbacks satisfy their contracts. -/
def step (I : Instance) (endpoints : Endpoints) (grid : PoweredGrid) : Step I :=
  fun s => (candidate I endpoints grid s).getD (.inl fun _ => 0)

variable {I : Instance} {mode : Bool}

theorem privateGoods (P : Preparation I mode) (hP : P.IsPreparation)
    {s : Mask P.prepared} {w : I.Weights} (h : Invariant P s w) :
    let J := working P.prepared s
    ∀ i, ∃ g, J.v i g = 1 / 4 ∧ ∀ j, j ≠ i → J.v j g = 0 := by
  dsimp only
  intro i
  let a : I.Agent := i
  let g := P.auxiliaryColumn a
  refine ⟨g, ?_, ?_⟩
  · change (if ((a, g) : Pair P.prepared) ∈ s then P.v a g else 0) = _
    split
    · exact (hP.2.2.2 a a).trans (ite_eq_left rfl)
    · rename_i habsent
      exact (habsent (h.private_live a)).elim
  · intro j hj
    let c : I.Agent := j
    change (if ((c, g) : Pair P.prepared) ∈ s then P.v c g else 0) = 0
    split
    · exact (hP.2.2.2 c a).trans (ite_eq_right hj)
    · rfl

theorem candidate_correct (P : Preparation I mode) (hP : P.IsPreparation)
    (endpoints : Endpoints) (grid : PoweredGrid) (he : EndpointSound endpoints) (hg : GridSound grid)
    (s : Mask P.prepared) (w : I.Weights) (h : Invariant P s w) :
    ∃ r, candidate P.prepared endpoints grid s = some r ∧
      match r with
      | .inl q => (working P.prepared s).IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ))
      | .inr p => p ∈ s ∧ (working P.prepared s).bid w p.1 p.2 < (working P.prepared s).price w p.2 := by
  let J := working P.prepared s
  let f := V5ForestBuild.factors J
  let b : J.Agent → ℚ := fun i => f.rho i * endpoints J f i
  let W : J.Agent → ℚ := grid J b f.phi
  have hJ : J.IsGreatestFeasible J.cap w := h.current
  have hPrivate : ∀ i, ∃ g, J.v i g = 1 / 4 ∧ ∀ j, j ≠ i → J.v j g = 0 :=
    privateGoods P hP h
  have hPrivateCap : V5Localize.PrivateCap J J.cap := by
    intro i
    obtain ⟨g, hvalue, hothers⟩ := hPrivate i
    have hv : J.value i g = (1 : ℝ) / 4 := by
      change (J.v i g : ℝ) = _
      rw [hvalue]
      norm_num
    exact ⟨g, by rw [hv]; norm_num, fun j hj => Rat.cast_eq_zero.mpr (hothers j hj),
      by rw [hv]; norm_num [Instance.cap]⟩
  have hcapPos : J.Positive J.cap := fun _ => by norm_num [Instance.cap]
  have hEndpoints := he J f hPrivateCap
  have hb (i : J.Agent) : 0 < b i := mul_pos (f.rho_pos i) (hEndpoints i).1
  have hSand (i : J.Agent) : (b i : ℝ) / (f.phi : ℝ) ^ (2 * J.n) ≤ w i ∧
      w i ≤ (b i : ℝ) * (f.phi : ℝ) ^ (2 * J.n) := by
    have hr : 0 < (f.rho i : ℝ) := Rat.cast_pos.mpr (f.rho_pos i)
    have loc := V5Localize.locate (asLocalize f) hcapPos hPrivateCap hJ i
      (Rat.cast_pos.mpr (hEndpoints i).1) (hEndpoints i).2
    change (endpoints J f i : ℝ) * ((f.phi : ℝ) ^ (2 * J.n))⁻¹ ≤ w i / (f.rho i : ℝ) ∧
      w i / (f.rho i : ℝ) ≤ (endpoints J f i : ℝ) * (f.phi : ℝ) ^ (2 * J.n) at loc
    rw [show (b i : ℝ) = (f.rho i : ℝ) * (endpoints J f i : ℝ) from Rat.cast_mul _ _]
    exact ⟨by simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using (le_div_iff₀ hr).mp loc.1,
      by simpa only [mul_assoc, mul_left_comm, mul_comm] using (div_le_iff₀ hr).mp loc.2⟩
  have hc : candidate P.prepared endpoints grid s =
      if f.phi = 1 then some (.inl b) else (V5Forest.poweredScan J f.phi W).map Sum.inr := rfl
  by_cases hphi : f.phi = 1
  · have hExact : w = fun i => (b i : ℝ) :=
      V5Grid.unit_discrepancy J b w (by simpa only [hphi, Rat.cast_one] using hSand)
    refine ⟨.inl b, hc.trans (ite_eq_left hphi), ?_⟩
    change J.IsGreatestFeasible J.cap (fun i => (b i : ℝ))
    rw [← hExact]
    exact hJ
  · have hp : 1 < f.phi := lt_of_le_of_ne f.one_le_phi (Ne.symm hphi)
    have hrow (i : J.Agent) : J.PositiveRow i := (hPrivateCap i).imp (fun _ ha => ha.1)
    obtain ⟨x, hx, hpow, hlo, hhi⟩ := V5Grid.grid_bounds J b f.phi hb hp w (fun i => (W i : ℝ))
      hJ hrow (fun _ hx hfx => V5Grid.cap_of_private J hPrivate hx hfx) hSand
      (hg J b f.phi hb hp hrow)
    have hnorm : f.Normalized (V5ForestBuild.build J).graph := by
      obtain ⟨other, hρ, hκ, hn⟩ := V5ForestBuild.build_normalized J
      intro i g ha
      change (V5ForestBuild.build J).value (.inl i) * J.v i g =
        (V5ForestBuild.build J).value (.inr g)
      rw [← hρ i, ← hκ g]
      exact hn i g ha
    obtain ⟨⟨i, g⟩, hscan, hbad⟩ := V5Forest.poweredScan_correct f
      (V5ForestBuild.build_spanning J).1 hnorm (V5ForestBuild.build_boundedPaths J) hx hp hpow
    refine ⟨.inr (i, g), ?_, ?_⟩
    · rw [hc, ite_eq_right hphi, hscan]
      rfl
    · refine ⟨?_, V5Forest.powered_deletion_sound hJ.1.1 hlo (fun j => ?_) hbad⟩
      · by_contra hnot
        have hzero : J.v i g = 0 := by
          change (if ((i, g) : Pair P.prepared) ∈ s then P.prepared.v i g else 0) = 0
          split
          · rename_i hmem
            exact (hnot hmem).elim
          · rfl
        exact (ne_of_gt hbad.1) hzero
      · rw [← hpow j]
        exact (hhi j).2

theorem step_sound (P : Preparation I mode) (hP : P.IsPreparation)
    (endpoints : Endpoints) (grid : PoweredGrid) (he : EndpointSound endpoints) (hg : GridSound grid) :
    StepSound P (step P.prepared endpoints grid) := by
  intro s w h
  obtain ⟨r, hr, hsound⟩ := candidate_correct P hP endpoints grid he hg s w h
  cases r <;> simpa only [step, hr, Option.getD_some] using hsound

end EF1FPO.V5CeilingStep
