import EF1FPO.StronglyPolynomial.CeilingSize
import EF1FPO.StronglyPolynomial.Trial

/-! Proof-level rational descriptions of the ordinary endpoints and powered grid. -/

set_option autoImplicit false

namespace EF1FPO.StronglyPolynomial.SemanticWitness

private def EndpointAt (I : Instance) (f : V5Forest.Factors I) (i : I.Agent) (x : ℚ) : Prop :=
  0 < x ∧ (∀ t : ℝ, 0 < t → (V5Localize.Decision (V5CeilingStep.asLocalize f) i t ↔ t ≤ (x : ℝ))) ∧
    ∃ j S, S ∈ I.positiveBundles j ∧ x = V5CeilingSize.decisionRoot f j S

private theorem have_endpoint (I : Instance) (f : V5Forest.Factors I)
    (cap : V5Localize.PrivateCap I I.cap) (i : I.Agent) : ∃ x, EndpointAt I f i x := by
  let F := V5CeilingStep.asLocalize f
  obtain ⟨T, positive, closed, j, S, selected, eq⟩ := V5Localize.exists_endpoint_breakpoint F cap i
  let x := V5CeilingSize.decisionRoot f j S
  have hx : T = (x : ℝ) := by
    rw [eq]
    simp [x,F,V5CeilingSize.decisionRoot,V5CeilingSize.rowSum,V5CeilingStep.asLocalize,
      FairDivision.additiveValue, Rat.cast_inv, Rat.cast_mul, Rat.cast_sum]
  refine ⟨x, Rat.cast_pos.mp (hx ▸ positive), ?_, j,S,selected,rfl⟩
  simpa only [← hx] using closed

noncomputable def endpoints : V5CeilingStep.Endpoints := by
  classical
  exact fun I f i => if hc : V5Localize.PrivateCap I I.cap then (have_endpoint I f hc i).choose else 1

private theorem endpoint_at (I : Instance) (f : V5Forest.Factors I)
    (h : V5Localize.PrivateCap I I.cap) (i : I.Agent) : EndpointAt I f i (endpoints I f i) := by
  simpa [endpoints, h] using (have_endpoint I f h i).choose_spec

theorem endpoints_sound : V5CeilingStep.EndpointSound endpoints := by
  intro J f cap i
  obtain ⟨pos, yes, _⟩ := endpoint_at J f cap i
  exact ⟨pos,yes⟩

theorem endpoint_roots (J : Instance) (f : V5Forest.Factors J) (h : V5Localize.PrivateCap J J.cap) :
    V5CeilingSize.Roots f (endpoints J f) :=
  fun i => (endpoint_at J f h i).2.2

theorem endpoint_witnesses :
    ∃ ends : V5CeilingStep.Endpoints, V5CeilingStep.EndpointSound ends ∧
      ∀ (J : Instance) (f : V5Forest.Factors J), V5Localize.PrivateCap J J.cap →
        V5CeilingSize.Roots f (ends J f) := ⟨endpoints,endpoints_sound,endpoint_roots⟩

private def GridAt (J : Instance) (b : J.Agent → ℚ) (p : ℚ) (x : J.Agent → ℚ) : Prop :=
  IsGreatest {w | V5Grid.PoweredPostfixed J b p w} (fun i => (x i : ℝ)) ∧
  V5CeilingSize.ShortProducts J.n (V5Grid.Solver.primitiveValue J b p) x

private theorem have_grid (J : Instance) (b : J.Agent → ℚ) (p : ℚ)
    (hb : ∀ i, 0 < b i) (hp : 1 < p) : ∃ x, GridAt J b p x := by
  let G := V5Grid.Solver.system J b p
  let r := V5Grid.Solver.primitiveValue J b p
  let c := V5Grid.Solver.logCosts J b p
  have positive : ∀ k, 0 < r k := V5Grid.Solver.primitiveValue_pos J b p hb (zero_lt_one.trans hp)
  obtain ⟨y, greatest, _, paths⟩ := G.greatest_paths c
  have names (i : J.Agent) : ∃ l : List (V5Grid.Solver.Primitive J), l.length ≤ J.n ∧ (l.map c).sum = y i := by
    obtain ⟨path, _, width, weight⟩ := (paths i).1
    have spec := (G.policy c y).pathCosts_spec path c
    exact ⟨_, spec.1.trans_le (by simpa using width), spec.2.trans weight⟩
  choose seq properties using names
  let x (i : J.Agent) := ((seq i).map r).prod
  have hx : (fun i => (x i : ℝ)) = fun i => Real.exp (y i) := by
    funext i
    have sums : V5SolverLimit.pathSums seq (fun e => Real.log (r e : ℝ)) i = y i := (properties i).2
    rw [← sums, V5SolverLimit.exp_pathSums_eq_rat_product seq r positive]
  refine ⟨x, hx ▸ ?_, fun i => ⟨seq i, (properties i).1,rfl⟩⟩
  exact V5Grid.Solver.trialGreatest J b p hb hp.le y greatest

noncomputable def grid : V5CeilingStep.PoweredGrid := by
  classical
  exact fun J b p => if h : (∀ i, 0 < b i) ∧ 1 < p then (have_grid J b p h.1 h.2).choose else fun _ => 1

private theorem grid_at (J : Instance) (b : J.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 < p) :
    GridAt J b p (grid J b p) := by
  simpa [grid,hb,hp] using (have_grid J b p hb hp).choose_spec

theorem grid_sound : V5CeilingStep.GridSound grid :=
  fun J b p hb hp _ => (grid_at J b p hb hp).1

theorem grid_products (J : Instance) (b : J.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 < p) :
    V5CeilingSize.ShortProducts J.n (V5Grid.Solver.primitiveValue J b p) (grid J b p) :=
  (grid_at J b p hb hp).2

theorem grid_witnesses :
    ∃ solve : V5CeilingStep.PoweredGrid, V5CeilingStep.GridSound solve ∧
      ∀ (J : Instance) (b : J.Agent → ℚ) (p : ℚ), (∀ i, 0 < b i) → 1 < p →
        V5CeilingSize.ShortProducts J.n (V5Grid.Solver.primitiveValue J b p) (solve J b p) :=
  ⟨grid,grid_sound,grid_products⟩

end EF1FPO.StronglyPolynomial.SemanticWitness
