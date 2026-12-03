import EF1FPO.StronglyPolynomial.DecisionSystem
import EF1FPO.StronglyPolynomial.LocalizeAdaptive

/-! Executable fixed-parameter rows and decision readout. The short/exact solver
is an external callback; neither row evaluation nor readout expands `System.expr`. -/

set_option autoImplicit false
open scoped BigOperators

namespace EF1FPO.V5DecisionAlgorithm

open V5DecisionSystem V5Trial

variable {I : Instance}

structure Input (I : Instance) where
  rho : I.Agent → ℚ
  phi : ℚ

def Input.Matches (d : Input I) (f : V5Localize.Factors I) : Prop :=
  (∀ a, (d.rho a : ℝ) = f.rho a) ∧ (d.phi : ℝ) = f.phi

def base (d : Input I) : ℚ := max 2 (d.phi ^ 2)

def threshold (d : Input I) : ℚ := (base d ^ I.n)⁻¹

private def rawGain (d : Input I) (a j : I.Agent) (g : I.Good) : ℚ :=
  d.rho j * I.v j g / (d.rho a * I.v a g)

/-- Unused zero gains are encoded by one, so every name has a positive factor. -/
def factors (d : Input I) : Primitive I → ℚ
  | .floor => (base d ^ (2 * I.n))⁻¹
  | .ceiling => 1
  | .gain a j g => if 0 < rawGain d a j g then rawGain d a j g else 1

theorem factors_pos (d : Input I) (k : Primitive I) : 0 < factors d k := by
  cases k with
  | floor =>
    exact inv_pos.mpr (pow_pos ((by norm_num : (0 : ℚ) < 2).trans_le (le_max_left _ _)) _)
  | ceiling => exact zero_lt_one
  | gain a j g =>
    change 0 < (if 0 < rawGain d a j g then rawGain d a j g else 1)
    split
    · assumption
    · exact zero_lt_one

private theorem cast_base {d : Input I} {f : V5Localize.Factors I} (h : d.Matches f) :
    (base d : ℝ) = psi f := by
  simp [base, psi, Rat.cast_max, h.2]

theorem log_factor {d : Input I} {f : V5Localize.Factors I} (h : d.Matches f)
    (k : Primitive I) : Real.log (factors d k : ℝ) = trueCost f k := by
  cases k with
  | floor => simp [factors, trueCost, zeta, cast_base h]
  | ceiling => simp [factors, trueCost]
  | gain a j g =>
    have hρ (i : I.Agent) : 0 ≤ d.rho i := Rat.cast_nonneg.mp (by rw [h.1 i]; exact (f.rho_pos i).le)
    have hn : 0 ≤ rawGain d a j g :=
      div_nonneg (mul_nonneg (hρ j) (I.nonneg j g)) (mul_nonneg (hρ a) (I.nonneg a g))
    have he : (rawGain d a j g : ℝ) = (V5Localize.clauses f 0).gain a (j, g) := by
      simp [rawGain, V5Localize.clauses, h.1]
    by_cases hg : 0 < rawGain d a j g
    · simp [factors, trueCost, hg, he]
    · have hz := le_antisymm (le_of_not_gt hg) hn
      simp [factors, trueCost, ← he, hz]

def goods (I : Instance) (a : I.Agent) : List I.Good :=
  (List.finRange I.m).filter fun g => decide (0 < I.v a g)

def rivals (I : Instance) (a : I.Agent) (g : I.Good) : List I.Agent :=
  (List.finRange I.n).filter fun j => decide (j ≠ a ∧ 0 < I.v j g)

def level {V : Type} [LinearOrder V] [Add V] (cost : Primitive I → V)
    (x : I.Agent → V) (a : I.Agent) (g : I.Good) : WithBot V :=
  (rivals I a g).foldr (fun j b => max (↑(x j + cost (.gain a j g))) b) ⊥

def budget (d : Input I) (t : ℚ) (a : I.Agent) : Finset I.Good → Prop :=
  V5Cutoff.bundleTest true (fun g => d.rho a * t * I.v a g) 1

instance (d : Input I) (t : ℚ) (a : I.Agent) : DecidablePred (budget d t a) :=
  inferInstanceAs (DecidablePred (V5Cutoff.bundleTest true (fun g => d.rho a * t * I.v a g) 1))

theorem budget_iff (d : Input I) (t : ℚ) (a : I.Agent) (S : Finset I.Good) :
    budget d t a S ↔ 1 < d.rho a * t * ∑ g ∈ S, I.v a g := by
  simp [budget, V5Cutoff.bundleTest, Finset.mul_sum]

theorem budget_active {d : Input I} {f : V5Localize.Factors I} (h : d.Matches f)
    (t : ℚ) (a : I.Agent) (S : Finset I.Good) :
    (V5Localize.clauses f (t : ℝ)).active a S ↔
      S ⊆ (goods I a).toFinset ∧ S.Nonempty ∧ budget d t a S := by
  rw [budget_iff]
  have hgoods : (goods I a).toFinset = I.positiveGoods a := by
    ext g
    simp [goods, Instance.positiveGoods]
  have hcast : (1 < d.rho a * t * ∑ g ∈ S, I.v a g) ↔
      (1 : ℝ) < f.rho a * (t : ℝ) * I.utility a S := by
    rw [← h.1 a]
    simp only [Instance.utility, FairDivision.additiveValue]
    norm_cast
  simp only [V5Localize.clauses, hcast, hgoods, Instance.positiveBundles, Finset.mem_erase,
    Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  tauto

/-- Arbitrary trial coordinates and costs; the rational gate is frozen at `t`. -/
def row {V : Type} [LinearOrder V] [Add V] (d : Input I) (t : ℚ)
    (cost : Primitive I → V) (x : I.Agent → V) (a : I.Agent) : V :=
  let L := level cost x a
  let lo : WithBot V := ↑(cost .floor)
  let hi : WithBot V := ↑(cost .ceiling)
  ((V5Cutoff.clip L lo hi (V5Cutoff.select (goods I a) (budget d t a) L)).value lo hi L).unbotD
    (cost .ceiling)

theorem level_ge {V : Type} [LinearOrder V] [Add V] (c : Primitive I → V)
    (x : I.Agent → V) (a : I.Agent) (g : I.Good) (r : V) :
    (r : WithBot V) ≤ level c x a g ↔
      ∃ j ∈ rivals I a g, r ≤ x j + c (.gain a j g) := by
  unfold level
  induction (rivals I a g) with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldr_cons, le_max_iff, WithBot.coe_le_coe, ih, List.mem_cons,
      exists_eq_or_imp]

private theorem fold_min_ge {V D : Type} [LinearOrder V] [Add V] (l : List D)
    (b : D → Expr I.Agent (Primitive I)) (s : Expr I.Agent (Primitive I))
    (c : Primitive I → V) (x : I.Agent → V) (r : V) :
    r ≤ (l.foldr (fun d q => .min (b d) q) s).eval c x ↔
      r ≤ s.eval c x ∧ ∀ d ∈ l, r ≤ (b d).eval c x := by
  induction l with
  | nil => simp
  | cons d l ih => simp [Expr.eval, ih, and_left_comm]

private theorem fold_max_ge {V D : Type} [LinearOrder V] [Add V] (l : List D)
    (b : D → Expr I.Agent (Primitive I)) (s : Expr I.Agent (Primitive I))
    (c : Primitive I → V) (x : I.Agent → V) (r : V) :
    r ≤ (l.foldr (fun d q => .max (b d) q) s).eval c x ↔
      r ≤ s.eval c x ∨ ∃ d ∈ l, r ≤ (b d).eval c x := by
  induction l with
  | nil => simp
  | cons d l ih => simp [Expr.eval, le_max_iff, ih, or_left_comm]

theorem system_ge {V : Type} [LinearOrder V] [Add V] {d : Input I}
    {f : V5Localize.Factors I} (h : d.Matches f) (t : ℚ) (c : Primitive I → V)
    (x : I.Agent → V) (a : I.Agent) (r : V) :
    r ≤ (decisionSystem f (t : ℝ)).eval c x a ↔
      r ≤ c .ceiling ∧ (r ≤ c .floor ∨ ∀ S, (V5Localize.clauses f (t : ℝ)).active a S →
        ∃ g ∈ S, (r : WithBot V) ≤ level c x a g) := by
  classical
  let lo : Expr I.Agent (Primitive I) := .leaf ⟨none, .floor⟩
  let hi : Expr I.Agent (Primitive I) := .leaf ⟨none, .ceiling⟩
  let edge (k : I.Agent × I.Good) : Expr I.Agent (Primitive I) :=
    .leaf ⟨some k.1, .gain a k.1 k.2⟩
  let bundle (S : Finset I.Good) :=
    (Finset.univ.filter ((V5Localize.clauses f 0).edge a S)).toList.foldr
      (fun k q => Expr.max (edge k) q) lo
  have hb (S : Finset I.Good) (hS : (V5Localize.clauses f (t : ℝ)).active a S) :
      r ≤ (bundle S).eval c x ↔ r ≤ c .floor ∨ ∃ g ∈ S, (r : WithBot V) ≤ level c x a g := by
    have hsub := ((budget_active h t a S).mp hS).1
    unfold bundle
    rw [fold_max_ge]
    apply or_congr Iff.rfl
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, level_ge]
    constructor
    · rintro ⟨⟨j, g⟩, hk, hr⟩
      have hv : 0 < I.v j g := Rat.cast_pos.mp hk.2.2.2
      exact ⟨g, hk.1, j, by simp [rivals, hk.2.1, hv], hr⟩
    · rintro ⟨g, hg, j, hj, hr⟩
      have ha : 0 < I.v a g := by simpa [goods, List.mem_finRange] using hsub hg
      have hj' : j ≠ a ∧ 0 < I.v j g := by simpa [rivals, List.mem_finRange] using hj
      exact ⟨(j, g), ⟨hg, hj'.1, by exact_mod_cast ha, by exact_mod_cast hj'.2⟩, hr⟩
  change r ≤ min (c .ceiling) (max (c .floor)
    (((Finset.univ.filter ((V5Localize.clauses f (t : ℝ)).active a)).toList.foldr
      (fun S q => Expr.min (bundle S) q) hi).eval c x)) ↔ _
  simp only [le_min_iff, le_max_iff, fold_min_ge, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change (r ≤ c .ceiling ∧ (r ≤ c .floor ∨ (r ≤ c .ceiling ∧ _))) ↔ _
  constructor
  · rintro ⟨hu, hl | ⟨_, H⟩⟩
    · exact ⟨hu, Or.inl hl⟩
    · by_cases hl : r ≤ c .floor
      · exact ⟨hu, Or.inl hl⟩
      · exact ⟨hu, Or.inr fun S hS => ((hb S hS).mp (H S hS)).resolve_left hl⟩
  · rintro ⟨hu, hl | H⟩
    · exact ⟨hu, Or.inl hl⟩
    · exact ⟨hu, Or.inr ⟨hu, fun S hS => (hb S hS).mpr (Or.inr (H S hS))⟩⟩

/-- The concrete cutoff row agrees for arbitrary costs, including short-trial
costs that need not be the true logarithms. -/
theorem row_correct {V : Type} [LinearOrder V] [Add V] {d : Input I}
    {f : V5Localize.Factors I} (h : d.Matches f) (t : ℚ) (ht : 0 ≤ t)
    (c : Primitive I → V) (x : I.Agent → V) (a : I.Agent) :
    row d t c x a = (decisionSystem f (t : ℝ)).eval c x a := by
  classical
  let L := level c x a
  let E := (goods I a).toFinset
  let P := budget d t a
  let e (r : V) : V5Cutoff.Extended V := ↑(r : WithBot V)
  have he {r s : V} : e r ≤ e s ↔ r ≤ s := by simp [e]
  have hρ : 0 < d.rho a := Rat.cast_pos.mp (by rw [h.1 a]; exact f.rho_pos a)
  have up : V5Cutoff.Upward E P :=
    V5Cutoff.bundleTest_upward E true _ 1 fun g _ =>
      mul_nonneg (mul_nonneg hρ.le ht) (I.nonneg a g)
  let w := (V5Cutoff.clip L (↑(c .floor)) (↑(c .ceiling))
    (V5Cutoff.select (goods I a) P L)).value ↑(c .floor) ↑(c .ceiling) L
  have hw : (w : V5Cutoff.Extended V) =
      min (e (c .ceiling)) (max (e (c .floor)) (V5Cutoff.spec E P L)) := by
    rw [← V5Cutoff.search_eq_spec (goods I a) P L up]
    exact V5Cutoff.clip_correct (goods I a) P L _ _
  have hbot : ((⊥ : WithBot V) : V5Cutoff.Extended V) < (w : V5Cutoff.Extended V) := by
    rw [hw]
    exact lt_min (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _))
      ((WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)).trans_le (le_max_left _ _))
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (WithTop.coe_lt_coe.mp hbot))
  have hrow : e (row d t c x a) = (w : V5Cutoff.Extended V) := by
    change e (w.unbotD _) = _
    rw [← hb, WithBot.unbotD_coe]
  have hs (r : V) : e r ≤ V5Cutoff.spec E P L ↔
      ∀ S, (V5Localize.clauses f (t : ℝ)).active a S → ∃ g ∈ S, (r : WithBot V) ≤ L g := by
    rw [V5Cutoff.spec, Finset.le_inf_iff]
    constructor
    · intro H S hS
      obtain ⟨hsub, hne, hp⟩ := (budget_active h t a S).mp hS
      have hv := H S (Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr hsub⟩)
      rw [ite_eq_left hp, Finset.le_sup_iff (show (⊥ : V5Cutoff.Extended V) < e r from
        WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _))] at hv
      simpa only [e, WithTop.coe_le_coe] using hv
    · intro H S hS
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
      by_cases hp : P S
      · obtain ⟨g, hg, hL⟩ := H S ((budget_active h t a S).mpr
          ⟨Finset.mem_powerset.mp hsub, Finset.nonempty_iff_ne_empty.mpr hne, hp⟩)
        rw [ite_eq_left hp]
        exact (WithTop.coe_le_coe.mpr hL).trans (Finset.le_sup (f := fun g => (↑(L g) : V5Cutoff.Extended V)) hg)
      · simp [hp]
  have eq (r : V) : r ≤ row d t c x a ↔ r ≤ (decisionSystem f (t : ℝ)).eval c x a := by
    rw [← he, hrow, hw, le_min_iff, le_max_iff, he, he, hs, system_ge h]
  exact le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

abbrev TrialRows (I : Instance) := (Primitive I → ℚ) → (I.Agent → ℚ) → I.Agent → ℚ

structure Solution (I : Instance) where
  paths : Vector (List (Primitive I)) I.n
  products : Vector ℚ I.n

abbrev Solver (I : Instance) := (Primitive I → ℚ) → TrialRows I → Option (Solution I)

/-- The solver sees only fixed primitive factors and an executable trial-row function. -/
def solveAt (solve : Solver I) (d : Input I) (t : ℚ) : Option (Solution I) :=
  solve (factors d) (row d t)

def rowArray (d : Input I) (t : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) : Vector ℚ I.n :=
  Vector.ofFn (row d t c x)

@[simp] theorem rowArray_get (d : Input I) (t : ℚ) (c : Primitive I → ℚ)
    (x : I.Agent → ℚ) (i : I.Agent) : (rowArray d t c x).get i = row d t c x i := by
  simp [rowArray]

def readout (d : Input I) (out : Solution I) (i : I.Agent) : Bool :=
  decide (threshold d ≤ out.products.get i)

/-- The scalar replay ABI uses a Boolean. A missing callback result is rejected;
`SolverSound` below rules out this fallback on positive trials. -/
def decideRoot (solve : Solver I) (d : Input I) (i : I.Agent) (t : ℚ) : Bool :=
  ((solveAt solve d t).map fun paths => readout d paths i).getD false

structure Correct (d : Input I) (f : V5Localize.Factors I) (t : ℚ)
    (out : Solution I) : Prop where
  greatest : (decisionSystem f (t : ℝ)).Greatest (trueCost f)
    (fun i => ((out.paths.get i).map (trueCost f)).sum)
  product_eq : ∀ i, out.products.get i = ((out.paths.get i).map (factors d)).prod
  pathLength : ∀ i, (out.paths.get i).length ≤ I.n

def SolverSound (solve : Solver I) (d : Input I) (f : V5Localize.Factors I) : Prop :=
  ∀ t : ℚ, 0 < t → ∃ out, solveAt solve d t = some out ∧ Correct d f t out

private theorem exp_product {d : Input I} {f : V5Localize.Factors I} (h : d.Matches f)
    (p : List (Primitive I)) : Real.exp (p.map (trueCost f)).sum = ((p.map (factors d)).prod : ℝ) := by
  induction p with
  | nil => simp
  | cons k p ih =>
    have hk : 0 < (factors d k : ℝ) := Rat.cast_pos.mpr (factors_pos d k)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Rat.cast_mul, Real.exp_add,
      ← log_factor h k, Real.exp_log hk, ih]

theorem readout_correct {d : Input I} {f : V5Localize.Factors I} (h : d.Matches f)
    {t : ℚ} {out : Solution I} (hc : Correct d f t out) (i : I.Agent) :
    readout d out i = true ↔ V5Localize.Decision f i (t : ℝ) := by
  let y : I.Weights := fun j => ((out.paths.get j).map (trueCost f)).sum
  have hx := (trial_greatest_iff f (t : ℝ) y).mp hc.greatest
  have hp : Real.exp (y i) = (out.products.get i : ℝ) := by
    rw [hc.product_eq]; exact exp_product h _
  have hτ : (threshold d : ℝ) = (psi f ^ I.n)⁻¹ := by
    simp [threshold, cast_base h]
  have H := V5Localize.decision_exact f i (t : ℝ) _ hx
  change V5Localize.Decision f i (t : ℝ) ↔ (psi f ^ I.n)⁻¹ ≤ Real.exp (y i) at H
  rw [hp, ← hτ] at H
  exact (by simpa [readout] using H.symm)

theorem decideRoot_correct {solve : Solver I} {d : Input I} {f : V5Localize.Factors I}
    (h : d.Matches f) (hs : SolverSound solve d f) (i : I.Agent) (t : ℚ) (ht : 0 < t) :
    decideRoot solve d i t = true ↔ V5Localize.Decision f i (t : ℝ) := by
  obtain ⟨paths, hpaths, hc⟩ := hs t ht
  simpa [decideRoot, hpaths] using readout_correct h hc i

/-- Scalar verdict for `V5ParametricProbe.DecisionSpec`; memory and frame obligations
are separate. -/
def verdict (solve : Solver I) (d : Input I) (i : I.Agent) (t : ℚ) : ℚ :=
  if decideRoot solve d i t then 1 else 0

theorem verdict_correct {solve : Solver I} {d : Input I} {f : V5Localize.Factors I}
    (h : d.Matches f) (hs : SolverSound solve d f) (i : I.Agent) (t : ℚ) (ht : 0 < t) :
    verdict solve d i t = 1 ↔ V5Localize.Decision f i (t : ℝ) := by
  simpa [verdict] using decideRoot_correct h hs i t ht

/-- Access a cutoff total by its bounded array index before forming the root.
Zero totals are fixed-false comparisons, not callable probes. -/
def rootAt {m : ℕ} (scale : ℚ) (totals : Vector ℚ m) (i : Fin m) : Option ℚ :=
  if 0 < scale * totals.get i then some (V5Parametric.positiveSumRoot scale (totals.get i)) else none

/-- The stored total is loaded by index. The result is the same strict comparison
on real trials, so it can supply a replay node without an arithmetic approximation. -/
theorem rootAt_correct {m : ℕ} (scale : ℚ) (totals : Vector ℚ m) (i : Fin m)
    (hs : 0 < scale) (hv : 0 ≤ totals.get i) :
    match rootAt scale totals i with
    | none => ∀ t : ℝ, ¬ 1 < (scale : ℝ) * t * (totals.get i : ℝ)
    | some r => 0 < r ∧ ∀ t : ℝ, ((r : ℝ) < t ↔ 1 < (scale : ℝ) * t * (totals.get i : ℝ)) := by
  let a : Unit → ℚ := fun _ => totals.get i
  have ha : (∑ g ∈ ({()} : Finset Unit), a g) = totals.get i := by simp [a]
  have hg := V5DecisionSystem.strict_cutoff_root ({()} : Finset Unit) a scale hs (ha.symm ▸ hv)
  simp only [V5Cutoff.bundleTest, ite_true, Finset.sum_singleton, a, ha] at hg
  rcases hv.eq_or_lt with hz | hp
  · simp [rootAt, ← hz]
  · rw [rootAt, ite_eq_left (mul_pos hs hp)]
    obtain hf | ⟨hr, hiff⟩ := hg
    · have hh : 0 < (scale : ℝ) * (totals.get i : ℝ) :=
        mul_pos (Rat.cast_pos.mpr hs) (Rat.cast_pos.mpr hp)
      have hx : (scale : ℝ) * (2 / ((scale : ℝ) * (totals.get i : ℝ))) *
          (totals.get i : ℝ) = 2 := by
        rw [mul_right_comm]
        field_simp [hh.ne']
      exact (hf _ (by rw [hx]; norm_num)).elim
    · exact ⟨hr, fun t => (hiff t).symm⟩

def replayNode {m : ℕ} (scale : ℚ) (totals : Vector ℚ m) (i : Fin m)
    (yes no : V5Parametric.Tree) : V5Parametric.Tree :=
  if h : 0 < scale * totals.get i then
    .root (V5Parametric.positiveSumRoot scale (totals.get i)) (inv_pos.mpr h) yes no
  else .fixed false yes no

theorem replayNode_correct {m : ℕ} (scale : ℚ) (totals : Vector ℚ m) (i : Fin m)
    (hs : 0 < scale) (hv : 0 ≤ totals.get i) (yes no : V5Parametric.Tree) (t : ℝ) :
    (replayNode scale totals i yes no).evalReal t =
      if 1 < (scale : ℝ) * t * (totals.get i : ℝ) then yes.evalReal t else no.evalReal t := by
  have H := rootAt_correct scale totals i hs hv
  by_cases h : 0 < scale * totals.get i
  · simp only [rootAt, ite_eq_left h] at H
    simp [replayNode, h, V5Parametric.Tree.evalReal, V5Parametric.Tree.evalWith, H.2 t]
  · simp only [rootAt, ite_eq_right h] at H
    simp [replayNode, h, V5Parametric.Tree.evalReal, V5Parametric.Tree.evalWith, H t]

def cutoffTotals {V : Type} [LinearOrder V] (a : I.Agent) (key : I.Good → V) : Vector ℚ I.m :=
  Vector.ofFn fun g => ∑ j ∈ cutoff (goods I a).toFinset key g, I.v a j

theorem cutoffRoot_correct {V : Type} [LinearOrder V] (d : Input I) (a : I.Agent)
    (key : I.Good → V) (g : I.Good) (hs : 0 < d.rho a) :
    match rootAt (d.rho a) (cutoffTotals a key) g with
    | none => ∀ t : ℚ, ¬ budget d t a (cutoff (goods I a).toFinset key g)
    | some r => 0 < r ∧ ∀ t : ℚ, (r < t ↔ budget d t a (cutoff (goods I a).toFinset key g)) := by
  have total : (cutoffTotals a key).get g = ∑ j ∈ cutoff (goods I a).toFinset key g, I.v a j := by
    simp [cutoffTotals]
  have hv : 0 ≤ (cutoffTotals a key).get g := by
    rw [total]
    exact Finset.sum_nonneg fun j _ => I.nonneg a j
  have H := rootAt_correct (d.rho a) (cutoffTotals a key) g hs hv
  cases he : rootAt (d.rho a) (cutoffTotals a key) g with
  | none =>
    rw [he] at H
    intro t ht
    apply H (t : ℝ)
    rw [total]
    exact_mod_cast (budget_iff d t a _).mp ht
  | some r =>
    rw [he] at H
    refine ⟨H.1, fun t => ?_⟩
    rw [budget_iff]
    have hh := H.2 (t : ℝ)
    rw [total] at hh
    exact_mod_cast hh

/-- The per-agent endpoint value expected by the ceiling pass. The native pass
still supplies its own memory trace and writes `rho i * replayEndpoint tree`. -/
def replayEndpoint (tree : V5Parametric.Tree) : ℚ := tree.search.getD 0

theorem replayEndpoint_correct {solve : Solver I} {d : Input I} {f : V5Localize.Factors I}
    {cap : I.Weights} (h : d.Matches f) (hs : SolverSound solve d f)
    (hp : V5Localize.PrivateCap I cap) (i : I.Agent) (tree : V5Parametric.Tree)
    (agrees : ∀ q : ℚ, 0 < q → tree.eval q = decideRoot solve d i q) :
    0 < replayEndpoint tree ∧ ∀ t : ℝ, 0 < t →
      (V5Localize.Decision f i t ↔ t ≤ (replayEndpoint tree : ℝ)) := by
  obtain ⟨T, _, hT⟩ := V5Localize.exists_endpoint f hp i
  have eq (t : ℝ) (ht : 0 < t) : tree.evalReal t = true ↔ V5Localize.Decision f i t := by
    obtain ⟨b, hb, hleft⟩ := tree.evalReal_left t
    let a := if T < t then max (max 0 b) T else max 0 b
    have ha : a < t := by dsimp [a]; split <;> aesop (add safe max_lt)
    have ha₀ : 0 ≤ a := by dsimp [a]; split <;> (first | exact le_max_left _ _ |
      exact (le_max_left 0 b).trans (le_max_left _ _))
    have hab : b ≤ a := by dsimp [a]; split <;> (first | exact le_max_right _ _ |
      exact (le_max_right 0 b).trans (le_max_left _ _))
    obtain ⟨q, hq, hqt⟩ := exists_rat_btwn ha
    have hq₀ : 0 < q := Rat.cast_pos.mp (ha₀.trans_lt hq)
    have hcomp : (q : ℝ) ≤ T ↔ t ≤ T := by
      by_cases htT : T < t
      · have hTq : T < (q : ℝ) := (show T ≤ a by simp [a, htT]).trans_lt hq
        simp [htT.not_ge, hTq.not_ge]
      · exact ⟨fun _ => le_of_not_gt htT, fun H => hqt.le.trans H⟩
    rw [← hleft (q : ℝ) (hab.trans_lt hq) hqt.le, V5Parametric.Tree.evalReal_cast,
      agrees q hq₀, decideRoot_correct h hs i q hq₀, hT _ (Rat.cast_pos.mpr hq₀), hT t ht]
    exact hcomp
  obtain ⟨r, hr, hr₀, hroot, _, _⟩ := V5Localize.recover_adaptive f hp i tree eq
  simpa [replayEndpoint, hr] using And.intro (Rat.cast_pos.mp hr₀) hroot

/-- The value written to a ceiling-pass weight cell, before any powered-grid step. -/
def ceilingCenter (d : Input I) (i : I.Agent) (tree : V5Parametric.Tree) : ℚ :=
  d.rho i * replayEndpoint tree

theorem ceilingCenter_correct {solve : Solver I} {d : Input I} {f : V5Localize.Factors I}
    {cap : I.Weights} (h : d.Matches f) (hs : SolverSound solve d f)
    (hp : V5Localize.PrivateCap I cap) (i : I.Agent) (tree : V5Parametric.Tree)
    (agrees : ∀ q : ℚ, 0 < q → tree.eval q = decideRoot solve d i q) :
    0 < ceilingCenter d i tree ∧ ∀ t : ℝ, 0 < t →
      (V5Localize.Decision f i t ↔ f.rho i * t ≤ (ceilingCenter d i tree : ℝ)) := by
  obtain ⟨he, H⟩ := replayEndpoint_correct h hs hp i tree agrees
  have hρ : 0 < d.rho i := Rat.cast_pos.mp (by rw [h.1 i]; exact f.rho_pos i)
  refine ⟨mul_pos hρ he, fun t ht => ?_⟩
  simpa [ceilingCenter, h.1 i, mul_le_mul_iff_of_pos_left (f.rho_pos i)] using H t ht

end EF1FPO.V5DecisionAlgorithm
