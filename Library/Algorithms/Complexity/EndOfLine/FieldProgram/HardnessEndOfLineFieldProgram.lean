import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramGeometrySemantics
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineSourcePatchedGlobalField
import Mathlib.Tactic

/-!
# An actual scoped rational program for the literal patched global EOL field

The only candidate labels are the rounded first/third blocks and the actual
successor/predecessor circuit replies. Exactly six phase expressions are
constructed. Their finite tube tests, wedge guards and actual nondefault
field tests are evaluated in the same order as the mathematical selector.
The lower-height branch uses the literal inward entrance patch. The final
object is the shared finite instruction array, with no evaluator, source
circuit, search algorithm or runtime annotation left as a premise.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {inputs N : ℕ}

@[simp] theorem truth_literal (input : Fin inputs → Fraction) (q : ℚ) :
    truth input (.literal q) = decide (q ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [truth_iff]

@[simp] theorem truth_select (input : Fin inputs → Fraction) (c a b : Expr inputs) :
    truth input (.select c a b) = if truth input c then truth input a else truth input b := by
  by_cases h : truth input c = true <;> apply Bool.eq_iff_iff.mpr <;>
    simp [truth_iff, value_select, h]

def sameBit (a b : Expr inputs) : Expr inputs := .equal (boolFlag a) (boolFlag b)

@[simp] theorem truth_sameBit (input : Fin inputs → Fraction) (a b : Expr inputs) :
    truth input (sameBit a b) = decide (truth input a = truth input b) := by
  cases ha : truth input a <;> cases hb : truth input b <;>
    simp [sameBit, boolFlag, ha, hb]

def coordinateLower (a b x r : Expr inputs) : Expr inputs :=
  .select (sameBit a b) (.literal 0)
    (.select b (.mul (.literal 2) (.sub (.sub x (.literal (1 / 4))) r))
      (.mul (.literal 2) (.sub (.sub (.literal (3 / 4)) x) r)))

def coordinateUpper (a b x r : Expr inputs) : Expr inputs :=
  .select (sameBit a b) (.literal 1)
    (.select b (.mul (.literal 2) (.add (.sub x (.literal (1 / 4))) r))
      (.mul (.literal 2) (.add (.sub (.literal (3 / 4)) x) r)))

def lower (u v : Node inputs N) (phase : Phase) (x : Vec inputs (3 * N + 1)) (r : Expr inputs) : Expr inputs :=
  (List.ofFn (fun i : Fin N => coordinateLower (u i) (v i)
    (body x (RationalTube.movingBlock phase) i) r)).foldr Expression.maximum (.literal 0)

def upper (u v : Node inputs N) (phase : Phase) (x : Vec inputs (3 * N + 1)) (r : Expr inputs) : Expr inputs :=
  (List.ofFn (fun i : Fin N => coordinateUpper (u i) (v i)
    (body x (RationalTube.movingBlock phase) i) r)).foldr Expression.minimum (.literal 1)

def fixedFits (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) : Expr inputs :=
  all (fun j : Fin (3 * N) =>
    let p : Fin 3 × Fin N := finProdFinEquiv.symm j
    if p.1 = RationalTube.movingBlock phase then .literal 1
    else .leq (abs (.sub (body x p.1 p.2) (startBody u v phase p.1 p.2))) r)

def constantFits (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) : Expr inputs :=
  all (fun i => .select (sameBit (u i) (v i))
    (.leq (abs (.sub (body x (RationalTube.movingBlock phase) i) (bit (u i)))) r) (.literal 1))

def tubeTest (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) : Expr inputs :=
  boolAnd (fixedFits u v phase x r)
    (boolAnd (constantFits u v phase x r) (.leq (lower u v phase x r) (upper u v phase x r)))

/-- Only two pointer circuit calls create the six candidate edge labels. -/
def roundedBlock (x : Fin N → Expr inputs) : Node inputs N :=
  fun i => .less (.literal (1 / 2)) (x i)

abbrev Route (inputs N : ℕ) := (Node inputs N × Node inputs N) × Phase

def routeValue (input : Fin inputs → Fraction) (route : Route inputs N) : FiniteLocalRoutes.Route N :=
  ((nodeValue input route.1.1, nodeValue input route.1.2), route.2)

def candidates {gs gp : ℕ} (C : EOLCircuitPair N gs gp)
    (x : Vec inputs (3 * N + 1)) : List (Route inputs N) :=
  let u := roundedBlock (body x 0)
  let v := roundedBlock (body x 2)
  [(u, circuitNode C.successor C.successorScoped u),
   (circuitNode C.predecessor C.predecessorScoped v, v)].flatMap
    (fun edge => FiniteLocalRoutes.phases.map (fun phase => (edge, phase)))

@[simp] theorem candidates_length {gs gp : ℕ} (C : EOLCircuitPair N gs gp)
    (x : Vec inputs (3 * N + 1)) : (candidates C x).length = 6 := by
  simp [candidates, FiniteLocalRoutes.phases]

def active {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (route : Route inputs N) : Expr inputs :=
  boolAnd (inPiece C route.1.1 route.1.2 route.2 x H)
    (boolNot (equalVector (phaseField C source route.1.1 route.1.2 route.2 x H h) (default N)))

def keep {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (route : Route inputs N) : Expr inputs :=
  let r := .add (.div H (.literal 2)) (.mul (.literal 3) h)
  boolAnd (boolAnd (edge C route.1.1 route.1.2) (tubeTest route.1.1 route.1.2 route.2 x r))
    (active C source x H h route)

/-- The first retained route is selected by six literal nested branches. -/
def upperField {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  (candidates C x).foldr (fun route fallback => selectVector (keep C source x H h route)
    (phaseField C source route.1.1 route.1.2 route.2 x H h) fallback) (default N)

/-- Literal full field syntax, with the original lower-cut inequality. -/
def field {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  selectVector (.leq (x 0) (.mul (.literal (3 / 4)) (.sub (.literal 1) H)))
    (entrancePatch source x h) (upperField C source x H h)

@[simp] theorem value_coordinateLower (input : Fin inputs → Fraction) (a b x r : Expr inputs) :
    value input (coordinateLower a b x r) = RationalTube.coordinateLower
      (truth input a) (truth input b) (value input x) (value input r) := by
  simp [coordinateLower, RationalTube.coordinateLower]

@[simp] theorem value_coordinateUpper (input : Fin inputs → Fraction) (a b x r : Expr inputs) :
    value input (coordinateUpper a b x r) = RationalTube.coordinateUpper
      (truth input a) (truth input b) (value input x) (value input r) := by
  simp [coordinateUpper, RationalTube.coordinateUpper]

private theorem value_maxFold (input : Fin inputs → Fraction) (xs : List (Expr inputs)) :
    value input (xs.foldr Expression.maximum (.literal 0)) =
      (xs.map (value input)).foldr max 0 := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp [ih]

private theorem value_minFold (input : Fin inputs → Fraction) (xs : List (Expr inputs)) :
    value input (xs.foldr Expression.minimum (.literal 1)) =
      (xs.map (value input)).foldr min 1 := by
  induction xs with
  | nil => simp
  | cons e xs ih => simp [ih]

@[simp] theorem value_body (input : Fin inputs → Fraction) (x : Vec inputs (3 * N + 1))
    (block : Fin 3) (i : Fin N) :
    value input (body x block i) = EndpointCaps.body (vectorValue input x) block i := rfl

@[simp] theorem value_lower (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) :
    value input (lower u v phase x r) = RationalTube.lower
      (EndpointCaps.body (vectorValue input x)) (nodeValue input u) (nodeValue input v) phase (value input r) := by
  simp [lower, value_maxFold, RationalTube.lower, RationalTube.lowerList,
    RationalTube.lowerFold, List.ofFn_eq_map, List.map_map, Function.comp_def, nodeValue]

@[simp] theorem value_upper (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) :
    value input (upper u v phase x r) = RationalTube.upper
      (EndpointCaps.body (vectorValue input x)) (nodeValue input u) (nodeValue input v) phase (value input r) := by
  simp [upper, value_minFold, RationalTube.upper, RationalTube.upperList,
    RationalTube.upperFold, List.ofFn_eq_map, List.map_map, Function.comp_def, nodeValue]

local instance (x : Fin 3 → Fin N → ℚ) (u v : Fin N → Bool) (phase : Phase) (r : ℚ) :
    Decidable (RationalTube.FixedFits x u v phase r) := by
  unfold RationalTube.FixedFits
  infer_instance

@[simp] theorem truth_fixedFits (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) :
    truth input (fixedFits u v phase x r) = decide (RationalTube.FixedFits
      (EndpointCaps.body (vectorValue input x)) (nodeValue input u) (nodeValue input v) phase (value input r)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fixedFits, truth_all, decide_eq_true_eq]
  simp only [RationalTube.FixedFits]
  have hStart (block : Fin 3) (i : Fin N) :
      value input (startBody u v phase block i) =
        RationalTube.point (nodeValue input u) (nodeValue input v) phase 0 block i := by
    have h := congrFun (vectorValue_start input u v phase)
      (SegmentField.coordinateIndex (some (block, i)))
    rw [SegmentField.start, SegmentField.flatten_coordinate] at h
    change value input (startBody u v phase
      (finProdFinEquiv.symm (finProdFinEquiv (block, i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (block, i))).2) = _ at h
    simpa only [Equiv.symm_apply_apply, SourceCollar.raisedEdge] using h
  constructor
  · intro h block i hBlock
    have hOne := h (finProdFinEquiv (block, i))
    simp only [Equiv.symm_apply_apply] at hOne
    simp [hBlock, hStart] at hOne
    exact hOne
  · intro h j
    let p : Fin 3 × Fin N := finProdFinEquiv.symm j
    change truth input (if p.1 = RationalTube.movingBlock phase then .literal 1 else
      .leq (abs (.sub (body x p.1 p.2) (startBody u v phase p.1 p.2))) r) = true
    by_cases hBlock : p.1 = RationalTube.movingBlock phase
    · simp [hBlock]
    · simpa [hBlock, hStart] using h p.1 p.2 hBlock

@[simp] theorem truth_constantFits (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) :
    truth input (constantFits u v phase x r) = decide (∀ i, RationalTube.constantCompatible
      (nodeValue input u i) (nodeValue input v i)
      (EndpointCaps.body (vectorValue input x) (RationalTube.movingBlock phase) i) (value input r)) := by
  apply Bool.eq_iff_iff.mpr
  change _ = true ↔ _ = true
  rw [decide_eq_true_iff]
  simp only [constantFits, truth_all, truth_select, truth_sameBit, truth_leq,
    value_abs, value_sub, value_body, value_bit, RationalTube.constantCompatible, nodeValue]
  apply forall_congr'
  intro i
  by_cases h : truth input (u i) = truth input (v i) <;> simp [h]

@[simp] theorem truth_tubeTest (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) :
    truth input (tubeTest u v phase x r) = RationalTube.test
      (EndpointCaps.body (vectorValue input x)) (nodeValue input u) (nodeValue input v) phase (value input r) := by
  apply Bool.eq_iff_iff.mpr
  change _ = true ↔ RationalTube.test _ _ _ _ _ = true
  rw [RationalTube.test_eq_true_iff]
  simp only [tubeTest, truth_boolAnd, Bool.and_eq_true, truth_fixedFits, truth_constantFits,
    truth_leq, value_lower, value_upper, decide_eq_true_eq]
  exact RationalTube.fits_iff _ _ _ _ _

@[simp] theorem nodeValue_roundedBlock (input : Fin inputs → Fraction) (x : Fin N → Expr inputs) :
    nodeValue input (roundedBlock x) = FiniteLocalRoutes.roundedBlock (fun i => value input (x i)) := by
  funext i
  simp [nodeValue, roundedBlock, FiniteLocalRoutes.roundedBlock]

@[simp] theorem candidate_values {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (x : Vec inputs (3 * N + 1)) :
    (candidates C x).map (routeValue input) = FiniteLocalRoutes.candidates
      C.predecessorFun C.successorFun (EndpointCaps.body (vectorValue input x)) := by
  simp [candidates, routeValue, FiniteLocalRoutes.candidates, FiniteLocalRoutes.edges,
    List.map_flatMap, List.map_map, Function.comp_def, EOLCircuitPair.predecessorFun,
    EOLCircuitPair.successorFun]

/-- The source override is exactly the one in the literal mathematical field. -/
theorem vectorValue_phaseField {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (source u v : Node inputs N) (hSource : nodeValue input source = E.source)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (phaseField C source u v phase x H h) = SourcePatchedGlobalField.phaseField
      E (nodeValue input u) (nodeValue input v) phase (vectorValue input x) (value input H) (value input h) := by
  cases phase <;> simp [phaseField, SourcePatchedGlobalField.phaseField, hP, hS, hSource]

/-- The first-filtered-element fold retains precisely the list selector's order. -/
private theorem first_filter_fold {α β : Type} (xs : List α) (test : α → Bool)
    (f : α → β) (fallback : β) :
    xs.foldr (fun a rest => if test a then f a else rest) fallback =
      match xs.filter test with | [] => fallback | a :: _ => f a := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases h : test a <;> simp [h, ih]

/-- The active-route test evaluates no geometric existence predicate: its
finite interval, pointer, wedge and nondefault tests are all the literal ones. -/
theorem truth_keep {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (source : Node inputs N) (hSource : nodeValue input source = E.source)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (route : Route inputs N) :
    truth input (keep C source x H h route) =
      (FiniteLocalRoutes.accepts E.predecessor E.successor (EndpointCaps.body (vectorValue input x))
        (FeatureSupport.radius (value input H) (value input h)) (routeValue input route) &&
       SourcePatchedGlobalField.active E (vectorValue input x) (value input H) (value input h)
         (routeValue input route)) := by
  simp [keep, active, FiniteLocalRoutes.accepts, SourcePatchedGlobalField.active,
    routeValue, vectorValue_phaseField input C E hP hS source _ _ hSource,
    FeatureSupport.radius, hP, hS]

/-- Exact value of the finite six-branch upper selector. -/
theorem vectorValue_upperField {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (source : Node inputs N) (hSource : nodeValue input source = E.source)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (upperField C source x H h) =
      SourcePatchedGlobalField.upperField E (vectorValue input x) (value input H) (value input h) := by
  have hFold : ∀ routes : List (Route inputs N),
      vectorValue input (routes.foldr (fun route fallback => selectVector
        (keep C source x H h route) (phaseField C source route.1.1 route.1.2 route.2 x H h) fallback)
        (default N)) =
      (routes.map (routeValue input)).foldr (fun route fallback =>
        if FiniteLocalRoutes.accepts E.predecessor E.successor (EndpointCaps.body (vectorValue input x))
            (FeatureSupport.radius (value input H) (value input h)) route &&
          SourcePatchedGlobalField.active E (vectorValue input x) (value input H) (value input h) route
        then SourcePatchedGlobalField.phaseField E route.1.1 route.1.2 route.2
          (vectorValue input x) (value input H) (value input h) else fallback) (SegmentField.defaultVector N) := by
    intro routes
    induction routes with
    | nil => simp
    | cons route rest ih =>
        simp only [List.foldr_cons, List.map_cons, vectorValue_selectVector, ih,
          truth_keep input C E hP hS source hSource]
        rw [vectorValue_phaseField input C E hP hS source _ _ hSource]
        rfl
  rw [upperField, hFold, candidate_values]
  rw [first_filter_fold]
  simp only [SourcePatchedGlobalField.upperField, SourcePatchedGlobalField.activeRoutes,
    FiniteLocalRoutes.search, List.filter_filter]
  rw [hP, hS]
  simp only [Bool.and_comm]
  generalize List.filter (fun route =>
    FiniteLocalRoutes.accepts C.predecessorFun C.successorFun (EndpointCaps.body (vectorValue input x))
      (FeatureSupport.radius (value input H) (value input h)) route &&
    SourcePatchedGlobalField.active E (vectorValue input x) (value input H) (value input h) route)
      (FiniteLocalRoutes.candidates C.predecessorFun C.successorFun (EndpointCaps.body (vectorValue input x))) = routes
  cases routes <;> rfl

/-- No geometric promise is used in the field reification: all rational
queries and all graph pointer circuits have exact literal agreement. -/
theorem vectorValue_field {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (E : FiniteEOLInstance N)
    (hP : E.predecessor = C.predecessorFun) (hS : E.successor = C.successorFun)
    (source : Node inputs N) (hSource : nodeValue input source = E.source)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (field C source x H h) =
      SourcePatchedGlobalField.field E (vectorValue input x) (value input H) (value input h) := by
  simp [field, SourcePatchedGlobalField.field, SourcePatchedGlobalField.entranceCut,
    vectorValue_upperField input C E hP hS source hSource, vectorValue, hSource] <;> rfl

/-- Actual fixed-width field instruction array for this source circuit pair. -/
def program {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (H h : ℚ) : Fragment (3 * N + 1) (3 * N + 1) :=
  Expression.vectorCompile (field C (literalNode source) Expression.coordinate (.literal H) (.literal h))

/-- Exact computation of every field coordinate on the ordinary uniform grid. -/
theorem program_evalGrid {gs gp : ℕ} (C : EOLCircuitPair N gs gp)
    (E : FiniteEOLInstance N) (hP : E.predecessor = C.predecessorFun)
    (hS : E.successor = C.successorFun) (H h : ℚ) (M : ℕ) (hM : 2 ≤ M)
    (x : Fin (3 * N + 1) → Fin M) (i : Fin (3 * N + 1)) :
    ((program C E.source H h).program.evalGrid M hM x i).value =
      SourcePatchedGlobalField.field E (fun j => (x j).val / (M - 1 : ℕ)) H h i := by
  let input := fun j => gridCoordinate M hM (x j).val
  have hValue := vectorValue_field input C E hP hS (literalNode E.source)
    (nodeValue_literalNode input E.source) Expression.coordinate (.literal H) (.literal h)
  have hGrid : vectorValue input Expression.coordinate = fun j => ((x j).val : ℚ) / (M - 1 : ℕ) := by
    funext j
    simp [vectorValue, input]
  have hCoordinate := congrFun hValue i
  rw [hGrid, value_literal, value_literal] at hCoordinate
  simpa [program, Program.evalGrid, Expression.vectorCompile_eval,
    vectorValue, value, input] using hCoordinate

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
