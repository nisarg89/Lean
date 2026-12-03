import EF1FPO.StronglyPolynomial.EllipsoidNativeSearch
import EF1FPO.StronglyPolynomial.EllipsoidNativeSearchModel
import EF1FPO.StronglyPolynomial.ExactPathProductsRAM
import EF1FPO.StronglyPolynomial.DecisionRAM

/-! NativeSearch-to-exact-RAM solution and callback adapters. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
open OAI.Optimization.LinearProgramming RAM RAM.Callable Filter
open scoped Topology

namespace EF1FPO.V5NativeExactReadout

abbrev Mem := Memory ℚ
abbrev Safe := V5EllipsoidNativeSearch.Safe
abbrev Layout := V5EllipsoidNativeSearch.Layout
abbrev Ports := V5ExactPathProductsRAM.Ports
abbrev NSResult := @V5EllipsoidNativeSearch.Result

noncomputable def timePoly (callback : Polynomial ℕ) : Polynomial ℕ :=
  V5EllipsoidNativeSearch.totalPolynomial callback + Polynomial.C 26 * (Polynomial.X+1)^2

noncomputable def widthPoly : Polynomial ℕ :=
  V5EllipsoidNativeSearch.widthPolynomial + Polynomial.C 3 + Polynomial.C 256 * Polynomial.X^6

def fragment (trial : Fragment) (R : Ports) : Fragment :=
  (V5EllipsoidNativeSearch.fragment trial).seq (V5ExactPathProductsRAM.fragment R)

structure Budget (n D X T B W : ℕ) (clock : Polynomial ℕ) : Prop where
  dimensions : n+D ≤ X
  forms : 2*n+2 ≤ X
  call : T ≤ clock.eval X
  leaf : B ≤ V5CeilingSize.size X
  wide : widthPoly.eval X ≤ W

structure ResidentBudget (n D X T B W : ℕ) (clock : Polynomial ℕ) : Prop where
  dimensions : n+D ≤ X
  forms : 2*n+2 ≤ X
  call : T ≤ clock.eval X
  searchWidth : V5EllipsoidNativeSearch.widthPolynomial.eval X ≤ W
  productWidth : V5ExactPathProductsRAM.width B n ≤ W

structure Setup {n D C : ℕ} (r : Fin D → ℚ) (enc : Fin D → ℕ) (R : Ports)
    (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (m : Mem) : Prop where
  work : V5EllipsoidNativeSearch.Work D (2*n+2) L base cap S I
  entry : V5EllipsoidStepRAM.Addresses D (2*n+2) 0 L m
  quota : m.index V5EllipsoidNativeSearch.ports.quota = V5EllipsoidNativeSearch.horizon D (2*n+2)
  resident : ∀ y u, Hit y u → V5ExactPathProductsRAM.Resident R u enc y.paths r

structure QueryVerified {n D C : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (L : Layout)
    (base cap : ℕ) (S I : Set ℕ) (T W : ℕ) (Hit : V5Exact.Trial n D C → Mem → Prop)
    (trial : Fragment) : Prop where
  specification : V5Exact.TrialSpec G src
  native : V5EllipsoidNativeSearch.ShortTrial r src L base cap S I T W Hit trial

structure ResidentQueryVerified {n D C : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (L : Layout)
    (base cap : ℕ) (S I : Set ℕ) (T W : ℕ) (resident : Mem → Prop)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (trial : Fragment) : Prop where
  specification : V5Exact.TrialSpec G src
  native : V5EllipsoidNativeSearch.ResidentShortTrial r src L base cap S I T W resident Hit trial

structure Readout {n D C : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (R : Ports) (S I : Set ℕ) (Hit : V5Exact.Trial n D C → Mem → Prop)
    (m u t : Mem) (out : V5Exact.Output n D) : Prop where
  searchFrame : V5EllipsoidLoopRAM.Frame S I m u
  hit : ∃ y, Hit y u ∧ out = V5Exact.readout r y
  products : V5ExactPathProductsRAM.Output R u t out.paths r
  correct : V5Exact.Correct G r out
  values : ∀ i, t.data (u.index R.output+i.val) = out.products i
  exp : ∀ i, (t.data (u.index R.output+i.val) : ℝ) =
    Real.exp (V5SolverLimit.pathSums out.paths (V5SignSearch.logs r) i)

theorem fixedAccess (trial : Fragment) [trial.FixedAccess] (R : Ports) : (fragment trial R).FixedAccess := by
  letI := V5ExactPathProductsRAM.fixedAccess R
  unfold fragment
  infer_instance

theorem accepted_correct {n D C : ℕ} (G : V5Trial.System (Fin n) (Fin D)) (r : Fin D → ℚ)
    (src : V5Exact.TrialSource n D C) (Hit : V5Exact.Trial n D C → Mem → Prop)
    (hr : ∀ e, 0 < r e) (spec : V5Exact.TrialSpec G src) {m : Mem}
    (res : V5EllipsoidNativeSearch.Result r src Hit m) :
    ∃ y, Hit y m ∧ V5Exact.Correct G r (V5Exact.readout r y) := by
  obtain ⟨k, _, y, _, hy, _, _, hq, source, _, passed⟩ := res
  let q := (V5SignSearch.searchState (V5EllipsoidNativeSearch.query r src) k).2
  have hg : G.Greatest (fun e => (q e : ℝ)) (V5SolverLimit.pathSums y.paths (fun e => (q e : ℝ))) := by
    rw [source]
    exact spec.greatest q hq
  have hRep : V5Exact.ReplayCorrect G q y := source.symm ▸ spec.replay q hq
  let v : Fin D → ℝ := V5SignSearch.direction (2*n+2)
  have hv : ∀ e, 0 ≤ v e := by intro e; dsimp [v,V5SignSearch.direction]; positivity
  have hPass := (V5Replay.pass_iff_greatest G _ _).mpr hg
  have hsig := V5ExactSearch.pass_eventual r q hr y.comparisons y.bounded passed
  have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let d := V5SolverLimit.perturb (V5SignSearch.logs r) v ε
      V5Replay.Pass G d (V5SolverLimit.pathSums y.paths d) := by
    filter_upwards [hsig] with ε hε
    exact (hRep (V5SignSearch.perturb (2*n+2) r ε) hε).mp hPass
  obtain ⟨great, exp⟩ := V5ExactReplay.exact_of_eventual_replay G y.paths r hr v hv he
  exact ⟨y,hy,⟨y.pathLength,great,fun _ => rfl,exp⟩⟩

theorem budget_bounds {n D X T B W : ℕ} {clock : Polynomial ℕ} (h : Budget n D X T B W clock)
    (hH : V5EllipsoidNativeSearch.horizon D (2*n+2) ≤ V5EllipsoidNativeSearch.limit D (2*n+2)) :
    V5EllipsoidNativeSearch.widthCap D (2*n+2) ≤ W ∧ V5ExactPathProductsRAM.width B n ≤ W ∧
      V5EllipsoidNativeSearch.cost D (2*n+2) T + RAM.polyBound 26 2 (n+D) ≤ (timePoly clock).eval X := by
  have hn : n ≤ X := (Nat.le_add_right n D).trans h.dimensions
  have hD : D ≤ X := (Nat.le_add_left D n).trans h.dimensions
  obtain ⟨ht, hw⟩ := V5EllipsoidNativeSearch.dimension_bounds D (2*n+2) X T clock hD h.forms h.call hH
  have hProd : V5ExactPathProductsRAM.width B n ≤ 3+256*X^6 := by
    apply le_trans _ (V5ExactPathProductsRAM.width_ceiling hn)
    unfold V5ExactPathProductsRAM.width
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.leaf)) _
  have hW := h.wide
  simp only [widthPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hW
  refine ⟨hw.trans (by omega), hProd.trans (by omega), ?_⟩
  have hRead : RAM.polyBound 26 2 (n+D) ≤ 26 * (X+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h.dimensions) 2)
  have hPre : V5EllipsoidNativeSearch.cost D (2*n+2) T ≤
      (V5EllipsoidNativeSearch.totalPolynomial clock).eval X := (Nat.le_succ _).trans ht
  simpa [timePoly] using Nat.add_le_add hPre hRead

theorem resident_budget_bounds {n D X T B W : ℕ} {clock : Polynomial ℕ}
    (h : ResidentBudget n D X T B W clock)
    (hH : V5EllipsoidNativeSearch.horizon D (2*n+2) ≤ V5EllipsoidNativeSearch.limit D (2*n+2)) :
    V5EllipsoidNativeSearch.widthCap D (2*n+2) ≤ W ∧ V5ExactPathProductsRAM.width B n ≤ W ∧
      V5EllipsoidNativeSearch.cost D (2*n+2) T + RAM.polyBound 26 2 (n+D) ≤ (timePoly clock).eval X := by
  have hD : D ≤ X := (Nat.le_add_left D n).trans h.dimensions
  obtain ⟨ht, hw⟩ := V5EllipsoidNativeSearch.dimension_bounds D (2*n+2) X T clock hD h.forms h.call hH
  refine ⟨hw.trans h.searchWidth, h.productWidth, ?_⟩
  have read : RAM.polyBound 26 2 (n+D) ≤ 26 * (X+1)^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h.dimensions) 2)
  have search : V5EllipsoidNativeSearch.cost D (2*n+2) T ≤
      (V5EllipsoidNativeSearch.totalPolynomial clock).eval X := (Nat.le_succ _).trans ht
  simpa [timePoly] using Nat.add_le_add search read

theorem run_with_geometry {n D C X T B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (enc : Fin D → ℕ) (R : Ports)
    (L : Layout) (base cap : ℕ) (S I : Set ℕ) (clock : Polynomial ℕ)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (trial : Fragment) [trial.FixedAccess]
    (spec : QueryVerified G r src L base cap S I T W Hit trial)
    (dim : 2 ≤ D) (hr : ∀ e, 0 < r e) (geo : V5EllipsoidNativeSearch.Geometry r src L)
    (small : ∀ e, ratBits (r e) ≤ B) (bounds : Budget n D X T B W clock)
    (m : Mem) (safe : Safe W m) (cfg : Setup r enc R L base cap S I Hit m) :
    ∃ u t out, (fragment trial R).Run (fun q => ratBits q ≤ W) m ((timePoly clock).eval X) t ∧
      Readout G r R S I Hit m u t out := by
  obtain ⟨wSearch,wProd,tmax⟩ := budget_bounds bounds geo.horizon_le
  obtain ⟨u, sr, frame, res⟩ := V5EllipsoidNativeSearch.search_correct r src L base cap S I T W Hit trial
    spec.native dim (by omega) hr geo cfg.work wSearch m safe cfg.entry cfg.quota
  obtain ⟨y,hy,good⟩ := accepted_correct G r src Hit hr spec.specification res
  obtain ⟨t,pr,output,values,_,exp⟩ := V5ExactPathProductsRAM.run_accepted G R u enc r
    (V5Exact.readout r y) good (cfg.resident y u hy) sr.safe_end small wProd
  exact ⟨u,t,V5Exact.readout r y,(sr.seq pr).mono tmax,
    ⟨frame,⟨y,hy,rfl⟩,output,good,values,exp⟩⟩
theorem run {n D C X T B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (enc : Fin D → ℕ) (R : Ports)
    (L : Layout) (base cap : ℕ) (S I : Set ℕ) (clock : Polynomial ℕ)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (trial : Fragment) [trial.FixedAccess]
    (spec : QueryVerified G r src L base cap S I T W Hit trial)
    (dim : 2 ≤ D) (hr : ∀ e, 0 < r e)
    (small : ∀ e, ratBits (r e) ≤ B) (bounds : Budget n D X T B W clock)
    (m : Mem) (safe : Safe W m) (cfg : Setup r enc R L base cap S I Hit m) :
    ∃ u t out, (fragment trial R).Run (fun q => ratBits q ≤ W) m ((timePoly clock).eval X) t ∧
      Readout G r R S I Hit m u t out := by
  exact run_with_geometry G r src enc R L base cap S I clock Hit trial spec dim hr
    (V5EllipsoidNativeSearchModel.geometry r src L dim hr) small bounds m safe cfg

/-- Solver callbacks can use resident original data. Arithmetic time depends
only on `X`, while `B` separately bounds the original rational factors. -/
theorem run_resident_framed {n D C X T B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (enc : Fin D → ℕ) (R : Ports)
    (L : Layout) (base cap : ℕ) (S I : Set ℕ) (clock : Polynomial ℕ) (resident : Mem → Prop)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (trial : Fragment) [trial.FixedAccess]
    (spec : ResidentQueryVerified G r src L base cap S I T W resident Hit trial)
    (dim : 2 ≤ D) (hr : ∀ e, 0 < r e)
    (small : ∀ e, ratBits (r e) ≤ B) (bounds : ResidentBudget n D X T B W clock)
    (m : Mem) (safe : Safe W m) (present : resident m)
    (stable : V5EllipsoidNativeSearch.FollowsFrame S I resident)
    (cfg : Setup r enc R L base cap S I (fun y u => resident u ∧ Hit y u) m) :
    ∃ u t out, (fragment trial R).Run (fun q => ratBits q ≤ W) m ((timePoly clock).eval X) t ∧
      resident u ∧ Readout G r R S I Hit m u t out := by
  have geo := V5EllipsoidNativeSearchModel.geometry r src L dim hr
  obtain ⟨wSearch, wProd, tmax⟩ := resident_budget_bounds bounds geo.horizon_le
  obtain ⟨u, sr, frame, supplied, res⟩ := V5EllipsoidNativeSearch.search_correct_with_resident r src L base
    cap S I T W resident Hit trial spec.native dim (by omega) hr geo cfg.work wSearch m safe present stable
    cfg.entry cfg.quota
  obtain ⟨y, hy, good⟩ := accepted_correct G r src Hit hr spec.specification res
  obtain ⟨t, pr, output, values, _, exp⟩ := V5ExactPathProductsRAM.run_accepted G R u enc r
    (V5Exact.readout r y) good (cfg.resident y u ⟨supplied,hy⟩) sr.safe_end small wProd
  exact ⟨u, t, V5Exact.readout r y, (sr.seq pr).mono tmax, supplied,
    ⟨frame, ⟨y, hy, rfl⟩, output, good, values, exp⟩⟩

theorem run_resident {n D C X T B W : ℕ} (G : V5Trial.System (Fin n) (Fin D))
    (r : Fin D → ℚ) (src : V5Exact.TrialSource n D C) (enc : Fin D → ℕ) (R : Ports)
    (L : Layout) (base cap : ℕ) (S I : Set ℕ) (clock : Polynomial ℕ) (resident : Mem → Prop)
    (Hit : V5Exact.Trial n D C → Mem → Prop) (trial : Fragment) [trial.FixedAccess]
    (spec : ResidentQueryVerified G r src L base cap S I T W resident Hit trial)
    (dim : 2 ≤ D) (hr : ∀ e, 0 < r e)
    (small : ∀ e, ratBits (r e) ≤ B) (bounds : ResidentBudget n D X T B W clock)
    (m : Mem) (safe : Safe W m) (present : resident m)
    (stable : V5EllipsoidNativeSearch.FollowsFrame S I resident)
    (cfg : Setup r enc R L base cap S I Hit m) :
    ∃ u t out, (fragment trial R).Run (fun q => ratBits q ≤ W) m ((timePoly clock).eval X) t ∧
      resident u ∧ Readout G r R S I Hit m u t out := by
  exact run_resident_framed G r src enc R L base cap S I clock resident Hit trial spec dim hr small bounds
    m safe present stable ⟨cfg.work,cfg.entry,cfg.quota,fun y u h => cfg.resident y u h.2⟩

/-- The native alphabet may contain unused padding (e.g. a unit factor). -/
structure Names (D : ℕ) (κ : Type*) where
  decode : Fin D → κ
  index : κ → Fin D
  decode_index : ∀ k, decode (index k) = k

instance {D : ℕ} {κ : Type*} : CoeFun (Names D κ) (fun _ => Fin D → κ) := ⟨Names.decode⟩
attribute [simp] Names.decode_index

def Names.ofPartial {D : ℕ} {κ : Type*} (encode : κ → Fin D) (decode : Fin D → Option κ)
    (fallback : κ) (h : ∀ k, decode (encode k) = some k) : Names D κ :=
  ⟨fun j => (decode j).getD fallback, encode, fun k => by rw [h]; rfl⟩

def reindexExpr {ι κ : Type*} {D : ℕ} (names : Names D κ) : V5Trial.Expr ι κ → V5Trial.Expr ι (Fin D)
  | .leaf l => .leaf ⟨l.target, names.index l.cost⟩
  | .min a b => .min (reindexExpr names a) (reindexExpr names b)
  | .max a b => .max (reindexExpr names a) (reindexExpr names b)

def reindex {ι κ : Type*} {D : ℕ} (names : Names D κ) (G : V5Trial.System ι κ) : V5Trial.System ι (Fin D) :=
  ⟨fun i => names.index (G.lower i), fun i => names.index (G.upper i), fun i => reindexExpr names (G.body i)⟩

theorem reindex_eval {ι κ A : Type*} [LinearOrder A] [Add A] {D : ℕ} (names : Names D κ)
    (G : V5Trial.System ι κ) (c : κ → A) (x : ι → A) (i : ι) :
    (reindex names G).eval (fun j => c (names j)) x i = G.eval c x i := by
  have h (e : V5Trial.Expr ι κ) : (reindexExpr names e).eval (fun j => c (names j)) x = e.eval c x := by
    induction e with
    | leaf l => cases l.target <;> simp [reindexExpr, V5Trial.Expr.eval, V5Trial.Leaf.eval, *]
    | min a b ha hb => simp [reindexExpr, V5Trial.Expr.eval, ha, hb]
    | max a b ha hb => simp [reindexExpr, V5Trial.Expr.eval, ha, hb]
  simp [V5Trial.System.eval, V5Trial.System.expr, reindex, V5Trial.Expr.eval, V5Trial.Leaf.eval,h]

theorem reindex_greatest {ι κ : Type*} {D : ℕ} (names : Names D κ)
    (G : V5Trial.System ι κ) (c : κ → ℝ) (x : ι → ℝ) :
    (reindex names G).Greatest (fun j => c (names j)) x ↔ G.Greatest c x := by
  simp only [V5Trial.System.Greatest,V5Trial.System.Feasible,Pi.le_def,reindex_eval]

def decisionSolution {I : Instance} {D : ℕ} (names : Names D (V5DecisionSystem.Primitive I))
    (out : V5Exact.Output I.n D) : V5DecisionAlgorithm.Solution I :=
  ⟨Vector.ofFn (fun i => (out.paths i).map names), Vector.ofFn out.products⟩

theorem decision_solution {I : Instance} {D : ℕ} (names : Names D (V5DecisionSystem.Primitive I))
    (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I) (hmatch : d.Matches f) (root : ℚ)
    (out : V5Exact.Output I.n D)
    (h : V5Exact.Correct (reindex names (V5DecisionSystem.decisionSystem f (root : ℝ)))
      (fun j => V5DecisionAlgorithm.factors d (names j)) out) :
    V5DecisionAlgorithm.Correct d f root (decisionSolution names out) := by
  let sol := decisionSolution names out
  let G := V5DecisionSystem.decisionSystem f (root : ℝ)
  let c := V5DecisionSystem.trueCost f
  let r : Fin D → ℚ := fun j => V5DecisionAlgorithm.factors d (names j)
  have he : (fun j => c (names j)) = V5SignSearch.logs r := by
    funext j
    exact (V5DecisionAlgorithm.log_factor hmatch (names j)).symm
  have hp (i : I.Agent) : sol.paths.get i = (out.paths i).map names := by simp [sol, decisionSolution]
  have hx : (fun i => ((sol.paths.get i).map c).sum) = V5SolverLimit.pathSums out.paths (V5SignSearch.logs r) := by
    funext i
    rw [hp, V5SolverLimit.pathSums, List.map_map]
    change (List.map (fun j => c (names j)) (out.paths i)).sum = _
    rw [he]
  refine ⟨?_, ?_, ?_⟩
  · change G.Greatest c (fun i => ((sol.paths.get i).map c).sum)
    rw [hx]
    apply (reindex_greatest names G c _).mp
    rw [he]
    exact h.greatest
  · intro i
    rw [hp, List.map_map]
    simpa [sol, decisionSolution, r, Function.comp_def] using h.product_eq i
  · intro i
    rw [hp, List.length_map]
    exact h.pathLength i

theorem decision_products_unique {I : Instance} {d : V5DecisionAlgorithm.Input I}
    {f : V5Localize.Factors I} (h : d.Matches f) {root : ℚ} {a b : V5DecisionAlgorithm.Solution I}
    (ha : V5DecisionAlgorithm.Correct d f root a) (hb : V5DecisionAlgorithm.Correct d f root b) :
    a.products = b.products := by
  let y (z : V5DecisionAlgorithm.Solution I) (i : I.Agent) := ((z.paths.get i).map (V5DecisionSystem.trueCost f)).sum
  have he : y a = y b := le_antisymm (hb.greatest.2 _ ha.greatest.1) (ha.greatest.2 _ hb.greatest.1)
  have prod (z : V5DecisionAlgorithm.Solution I) (hz : V5DecisionAlgorithm.Correct d f root z)
      (i : I.Agent) : (z.products.get i : ℝ) = Real.exp (y z i) := by
    have hr : ∀ k, 0 < V5DecisionAlgorithm.factors d k := V5DecisionAlgorithm.factors_pos d
    have hf := V5SolverLimit.exp_pathSums_eq_rat_product z.paths.get (V5DecisionAlgorithm.factors d) hr i
    rw [hz.product_eq i]
    symm
    simpa [V5SolverLimit.pathSums, y, V5DecisionAlgorithm.log_factor h] using hf
  apply Vector.ext
  intro j hj
  let i : I.Agent := ⟨j,hj⟩
  change a.products.get i = b.products.get i
  have eq : (a.products.get i : ℝ) = (b.products.get i : ℝ) := by rw [prod a ha i, prod b hb i, he]
  exact_mod_cast eq

theorem strict_callback {I : Instance} {D W T : ℕ} (names : Names D (V5DecisionSystem.Primitive I))
    (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I) (hmatch : d.Matches f)
    (L : V5DecisionRAM.Layout) (extra : V5ParametricProbe.Scratch) (Pre : Mem → Prop)
    (solve : V5DecisionAlgorithm.Solver I) (sound : V5DecisionAlgorithm.SolverSound solve d f) (code : Fragment)
    (native : ∀ m root, V5ParametricProbe.Ready L.probe m root → Pre m → Safe W m →
      ∃ t out, code.Run (fun q => ratBits q ≤ W) m T t ∧
        V5Exact.Correct (reindex names (V5DecisionSystem.decisionSystem f (root : ℝ)))
          (fun j => V5DecisionAlgorithm.factors d (names j)) out ∧
        (∀ i : I.Agent, t.data (L.cell i.val) = out.products i) ∧
        V5ParametricProbe.Frame (V5DecisionRAM.scratch L I.n extra).data
          (V5DecisionRAM.scratch L I.n extra).index m t) :
    V5DecisionRAM.SolverSpec L extra (fun q => ratBits q ≤ W) Pre solve d code T := by
  constructor
  intro m root ready pre safe
  obtain ⟨t,out,run,hout,values,frame⟩ := native m root ready pre safe
  obtain ⟨sol,hs,hvalid⟩ := sound root ready.1
  have hEq := decision_products_unique hmatch (decision_solution names d f hmatch root out hout) hvalid
  refine ⟨t,sol,run,hs,fun i => ?_,frame⟩
  rw [values i, ← hEq]
  simp [decisionSolution]

theorem grid_solution {I : Instance} {D : ℕ} (names : Names D (V5Grid.Solver.Primitive I))
    (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p)
    (out : V5Exact.Output I.n D)
    (correct : V5Exact.Correct (reindex names (V5Grid.Solver.system I b p))
      (fun j => V5Grid.Solver.primitiveValue I b p (names j)) out) :
    IsGreatest {w | V5Grid.PoweredPostfixed I b p w} (fun i => (out.products i : ℝ)) := by
  let y := V5SolverLimit.pathSums out.paths
    (V5SignSearch.logs (fun j => V5Grid.Solver.primitiveValue I b p (names j)))
  have hg : (V5Grid.Solver.system I b p).Greatest (V5Grid.Solver.logCosts I b p) y :=
    (reindex_greatest names _ _ _).mp correct.greatest
  have he : (fun i => Real.exp (y i)) = fun i => (out.products i : ℝ) := funext correct.exp_eq
  simpa only [he] using V5Grid.Solver.trialGreatest I b p hb hp y hg

/-- Native powered-grid solver before any subsequent powered-bid/window preparation. -/
structure GridSolverSpec (I : Instance) (b : I.Agent → ℚ) (p : ℚ) (loc : I.Agent → ℕ)
    (Pre : Mem → Prop) (code : Fragment) (T W : ℕ) : Prop where
  call : ∀ m, Pre m → Safe W m → ∃ (t : Mem) (q : I.Agent → ℚ), code.Run (fun q => ratBits q ≤ W) m T t ∧
    (∀ i, t.data (loc i) = q i) ∧
    IsGreatest {w | V5Grid.PoweredPostfixed I b p w} (fun i => (q i : ℝ))

theorem grid_callback {I : Instance} {D W T : ℕ} (names : Names D (V5Grid.Solver.Primitive I))
    (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p) (loc : I.Agent → ℕ)
    (Pre : Mem → Prop) (code : Fragment)
    (native : ∀ m, Pre m → Safe W m → ∃ t out, code.Run (fun q => ratBits q ≤ W) m T t ∧
      V5Exact.Correct (reindex names (V5Grid.Solver.system I b p))
        (fun j => V5Grid.Solver.primitiveValue I b p (names j)) out ∧
      ∀ i, t.data (loc i) = out.products i) : GridSolverSpec I b p loc Pre code T W := by
  constructor
  intro m pre safe
  obtain ⟨t,out,run,hout,values⟩ := native m pre safe
  exact ⟨t,out.products,run,values,grid_solution names b p hb hp out hout⟩

theorem grid_callback_fixed {I : Instance} {T W : ℕ} (b q : I.Agent → ℚ) (p : ℚ)
    (known : IsGreatest {w | V5Grid.PoweredPostfixed I b p w} (fun i => (q i : ℝ)))
    (loc : I.Agent → ℕ) (Pre : Mem → Prop) (code : Fragment)
    (solves : GridSolverSpec I b p loc Pre code T W) (m : Mem) (pre : Pre m) (safe : Safe W m) :
    ∃ t, code.Run (fun x => ratBits x ≤ W) m T t ∧ ∀ i, t.data (loc i) = q i := by
  obtain ⟨t,u,run,values,cert⟩ := solves.call m pre safe
  have eq : (fun i => (u i : ℝ)) = fun i => (q i : ℝ) :=
    le_antisymm (known.2 cert.1) (cert.2 known.1)
  refine ⟨t,run,fun i => (values i).trans ?_⟩
  exact_mod_cast congrFun eq i

end EF1FPO.V5NativeExactReadout
