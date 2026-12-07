import FairDivision.Computation.Optimization.Prices.ContinuousRegularizedDual

/-!
# Regularized dual selection with a parametric singleton-value box

The existing continuous selector fixes the box radius at
`4 * valueL1Bound v + 1`. This variant takes any common bound `V` on
weighted singleton values and uses the manuscript's radius `4 * V + 1`.
It is intended to be specialized to the maximum absolute singleton value
under simplex weights. The lower-hemicontinuity repair is the same convex
mixing argument as in the existing selector, with the center and radius
made explicit parameters.

-/

set_option autoImplicit false

namespace FairDivision.Optimization

open scoped Topology

/-- The manuscript's common dual box radius from a weighted item bound. -/
def dualBoxRadiusAt (V : ℝ) : ℝ := 4 * V + 1

/-- The midpoint of the common box. -/
noncomputable def dualBoxCenterAt (n m : ℕ) (V : ℝ) : DualPoint n m :=
  ((fun _ => dualBoxRadiusAt V / 2),
   (fun _ => dualBoxRadiusAt V / 2))

/-- The midpoint is feasible whenever `V` bounds each weighted item value. -/
theorem dualBoxCenterAt_mem {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (V : ℝ) (hV : 0 ≤ V)
    (hweighted : ∀ i g, |α i * v i g| ≤ V) :
    dualBoxCenterAt n m V ∈
      dualFeasibleBox v α (dualBoxRadiusAt V) := by
  have hM : 0 < dualBoxRadiusAt V := by
    unfold dualBoxRadiusAt
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change |dualBoxRadiusAt V / 2| ≤ dualBoxRadiusAt V
    rw [abs_of_nonneg (by linarith : 0 ≤ dualBoxRadiusAt V / 2)]
    linarith
  · intro g
    change |dualBoxRadiusAt V / 2| ≤ dualBoxRadiusAt V
    rw [abs_of_nonneg (by linarith : 0 ≤ dualBoxRadiusAt V / 2)]
    linarith
  · intro i g
    have hv := (abs_le.mp (hweighted i g)).2
    change α i * v i g ≤ dualBoxRadiusAt V / 2 + dualBoxRadiusAt V / 2
    unfold dualBoxRadiusAt
    linarith

/-- The midpoint has a full unit of slack in every dual inequality. -/
theorem dualBoxCenterAt_margin {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Fin n → ℝ)
    (V : ℝ) (hV : 0 ≤ V)
    (hweighted : ∀ i g, |α i * v i g| ≤ V)
    (i : Fin n) (g : Fin m) :
    α i * v i g + 1 ≤
      (dualBoxCenterAt n m V).1 i + (dualBoxCenterAt n m V).2 g := by
  have hv := (abs_le.mp (hweighted i g)).2
  simp only [dualBoxCenterAt, dualBoxRadiusAt]
  linarith

/-- Convexly repair a boxed feasible point after changing weights. -/
noncomputable def repairDualPointAt {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (V : ℝ) (θ θ' : Θ) (z : DualPoint n m) : DualPoint n m :=
  let μ := dualMixRatio (dualRhsDistance v α θ θ')
  (1 - μ) • z + μ • dualBoxCenterAt n m V

/-- The same one-unit-slack repair works in the sharper box. -/
theorem repairDualPointAt_mem {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (V : ℝ) (hV : 0 ≤ V)
    (hweighted : ∀ θ i g, |α θ i * v i g| ≤ V)
    (θ θ' : Θ) (z : DualPoint n m)
    (hz : z ∈ dualFeasibleBox v (α θ) (dualBoxRadiusAt V)) :
    repairDualPointAt v α V θ θ' z ∈
      dualFeasibleBox v (α θ') (dualBoxRadiusAt V) := by
  let ε := dualRhsDistance v α θ θ'
  let μ := dualMixRatio ε
  have hε : 0 ≤ ε := dualRhsDistance_nonneg v α θ θ'
  have hμ0 : 0 ≤ μ := dualMixRatio_nonneg ε hε
  have hμ1 : μ ≤ 1 := dualMixRatio_le_one ε hε
  have hbalance : (1 - μ) * ε = μ := dualMixRatio_balance ε hε
  have hbase := (dualFeasibleBox_convex v (α θ)
    (dualBoxRadiusAt V)) hz
    (dualBoxCenterAt_mem v (α θ) V hV (hweighted θ))
    (a := 1 - μ) (b := μ) (by linarith) hμ0 (by ring)
  have hrepr : repairDualPointAt v α V θ θ' z =
      (1 - μ) • z + μ • dualBoxCenterAt n m V := rfl
  rw [hrepr]
  obtain ⟨hboxξ, hboxp, _⟩ := hbase
  refine ⟨hboxξ, hboxp, ?_⟩
  intro i g
  have hdelta :
      α θ' i * v i g - ε ≤ α θ i * v i g := by
    have h := (abs_le.mp
      (dualRhsDistance_term_le v α θ θ' i g)).2
    change α θ' i * v i g - α θ i * v i g ≤ ε at h
    linarith
  have hzedge := hz.2.2 i g
  have hc := dualBoxCenterAt_margin v (α θ') V hV
    (hweighted θ') i g
  have h1 : (1 - μ) * (α θ' i * v i g - ε) ≤
      (1 - μ) * (z.1 i + z.2 g) :=
    mul_le_mul_of_nonneg_left (hdelta.trans hzedge) (by linarith)
  have h2 : μ * (α θ' i * v i g + 1) ≤
      μ * ((dualBoxCenterAt n m V).1 i +
        (dualBoxCenterAt n m V).2 g) :=
    mul_le_mul_of_nonneg_left hc hμ0
  have hid : α θ' i * v i g =
      (1 - μ) * (α θ' i * v i g - ε) +
        μ * (α θ' i * v i g + 1) := by
    nlinarith [hbalance]
  have hineq : α θ' i * v i g ≤
      ((1 - μ) * z.1 i + μ * (dualBoxCenterAt n m V).1 i) +
        ((1 - μ) * z.2 g + μ * (dualBoxCenterAt n m V).2 g) := by
    calc
      α θ' i * v i g =
          (1 - μ) * (α θ' i * v i g - ε) +
            μ * (α θ' i * v i g + 1) := hid
      _ ≤ (1 - μ) * (z.1 i + z.2 g) +
            μ * ((dualBoxCenterAt n m V).1 i +
              (dualBoxCenterAt n m V).2 g) := add_le_add h1 h2
      _ = _ := by ring
  simpa [Prod.smul_mk, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul] using hineq

/-- Repair is continuous as the queried weight varies. -/
theorem repairDualPointAt_continuous {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hα : ∀ i, Continuous (fun θ => α θ i))
    (V : ℝ) (θ : Θ) (z : DualPoint n m) :
    Continuous (fun θ' => repairDualPointAt v α V θ θ' z) := by
  let ε : Θ → ℝ := fun θ' => dualRhsDistance v α θ θ'
  have hε : Continuous ε := dualRhsDistance_continuous v α hα θ
  have hden (θ' : Θ) : 1 + ε θ' ≠ 0 := by
    have hnonneg := dualRhsDistance_nonneg v α θ θ'
    change 0 ≤ ε θ' at hnonneg
    linarith
  have hμ : Continuous (fun θ' => dualMixRatio (ε θ')) := by
    unfold dualMixRatio
    exact hε.div (continuous_const.add hε) hden
  unfold repairDualPointAt
  exact ((continuous_const.sub hμ).smul continuous_const).add
    (hμ.smul continuous_const)

/-- Repair at the original weight returns the starting point. -/
theorem repairDualPointAt_self {Θ : Type*} {n m : ℕ}
    (v : Fin n → Fin m → ℝ) (α : Θ → Fin n → ℝ)
    (V : ℝ) (θ : Θ) (z : DualPoint n m) :
    repairDualPointAt v α V θ θ z = z := by
  simp [repairDualPointAt, dualMixRatio]

/-- Lower hemicontinuity of the sharper boxed feasible correspondence. -/
theorem dualFeasibleBox_lowerHemicontinuousAt
    {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hαcont : ∀ i, Continuous (fun θ => α θ i))
    (V : ℝ) (hV : 0 ≤ V)
    (hweighted : ∀ θ i g, |α θ i * v i g| ≤ V) :
    LowerHemicontinuous
      (fun θ => dualFeasibleBox v (α θ) (dualBoxRadiusAt V)) := by
  rw [lowerHemicontinuous_iff]
  intro θ
  rw [lowerHemicontinuousAt_iff]
  intro U hU hnonempty
  obtain ⟨z, hz, hzU⟩ := hnonempty
  have hcont := repairDualPointAt_continuous v α hαcont V θ z
  have hevent : ∀ᶠ θ' in 𝓝 θ,
      repairDualPointAt v α V θ θ' z ∈ U := by
    have hmem : U ∈ 𝓝 (repairDualPointAt v α V θ θ z) := by
      rw [repairDualPointAt_self]
      exact hU.mem_nhds hzU
    exact hcont.continuousAt.eventually hmem
  filter_upwards [hevent] with θ' hU'
  exact ⟨repairDualPointAt v α V θ θ' z,
    repairDualPointAt_mem v α V hV hweighted θ θ' z hz, hU'⟩

/-- A continuous unique regularized dual minimizer inside `[-4V-1,4V+1]`. -/
theorem exists_continuous_regularized_dual_at
    {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [T2Space Θ]
    {n m : ℕ} (v : Fin n → Fin m → ℝ)
    (α : Θ → Fin n → ℝ)
    (hαcont : ∀ i, Continuous (fun θ => α θ i))
    (V : ℝ) (hV : 0 ≤ V)
    (hweighted : ∀ θ i g, |α θ i * v i g| ≤ V)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ z : Θ → DualPoint n m, Continuous z ∧
      ∀ θ, z θ ∈ dualFeasibleBox v (α θ) (dualBoxRadiusAt V) ∧
        ∀ w ∈ dualFeasibleBox v (α θ) (dualBoxRadiusAt V),
          regularizedDualObjective lam (z θ) ≤
            regularizedDualObjective lam w := by
  let Φ : Θ → Set (DualPoint n m) :=
    fun θ => dualFeasibleBox v (α θ) (dualBoxRadiusAt V)
  let f : Θ → DualPoint n m → ℝ :=
    fun _ w => -regularizedDualObjective lam w
  have hf : Continuous (fun p : Θ × DualPoint n m => f p.1 p.2) := by
    exact ((regularizedDualObjective_continuous lam).comp
      continuous_snd).neg
  have hupper : UpperHemicontinuous Φ :=
    dualFeasibleBox_upperHemicontinuous v α hαcont (dualBoxRadiusAt V)
  have hlower : LowerHemicontinuous Φ :=
    dualFeasibleBox_lowerHemicontinuousAt v α hαcont V hV hweighted
  have hcompact : ∀ θ, IsCompact (Φ θ) := fun θ =>
    dualFeasibleBox_isCompact v (α θ) (dualBoxRadiusAt V)
  have hnonempty : ∀ θ, (Φ θ).Nonempty := fun θ =>
    ⟨dualBoxCenterAt n m V,
      dualBoxCenterAt_mem v (α θ) V hV (hweighted θ)⟩
  have hunique : ∀ θ, (Econlib.Optimization.argmax (f θ) (Φ θ)).Subsingleton :=
    fun θ => regularizedDual_argmax_subsingleton v (α θ)
      (dualBoxRadiusAt V) lam hlam
  obtain ⟨z, hzcont, hzmax⟩ :=
    continuous_unique_argmax hf hupper hlower hcompact hnonempty hunique
  refine ⟨z, hzcont, ?_⟩
  intro θ
  refine ⟨(hzmax θ).1, ?_⟩
  intro w hw
  have h := (hzmax θ).2 hw
  dsimp [f] at h
  linarith

end FairDivision.Optimization
