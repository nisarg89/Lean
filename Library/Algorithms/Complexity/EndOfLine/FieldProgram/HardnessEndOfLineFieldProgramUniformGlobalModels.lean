import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformGuardModels
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldLabelProgram

/-!
# Exact lower patch and six-route global syntax equality

The finite route list agrees in order with the actual shared field syntax.
Every comparison, nondefault test and source entrance branch is retained.
The resulting closed label-template equality has no geometric, evaluator,
runtime, source-generation or resource premise.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp k : ℕ}
variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

theorem radialCoefficient_model {q : Scalar} {eq : Expression (3 * N + 1)} (hq : ScalarModel C source q eq) :
    ScalarModel C source (radialCoefficient q) (FieldProgram.radialCoefficient eq) := by
  let c := constant_model C source
  have hFirst := scalarBinary_model C source .leq hq (c 1)
  have hLast := scalarBinary_model C source .leq hq (c 4)
  have hValue := scalarBinary_model C source .div (scalarBinary_model C source .sub (c 4) hq) (c 3)
  exact scalarSelect_model C source hFirst hq (scalarSelect_model C source hLast hValue (c 0))

theorem heightCoefficient_model {V q : Scalar} {eV eq : Expression (3 * N + 1)}
    (hV : ScalarModel C source V eV) (hq : ScalarModel C source q eq) :
    ScalarModel C source (heightCoefficient V q) (FieldProgram.heightCoefficient eV eq) := by
  let c := constant_model C source
  have hFirst := scalarBinary_model C source .leq hq (c 1)
  have hNext := scalarBinary_model C source .leq hq (c 4)
  have hLast := scalarBinary_model C source .leq hq (c 9)
  have hFirstValue := scalarBinary_model C source .mul (scalarBinary_model C source .sub (c 1) hq) hV
  have hNextSlope := scalarNegate_model C source
    (scalarBinary_model C source .div (scalarBinary_model C source .sub hq (c 1)) (c 3))
  have hNextValue := scalarBinary_model C source .mul hNextSlope hV
  have hLastSlope := scalarNegate_model C source
    (scalarBinary_model C source .div (scalarBinary_model C source .sub (c 9) hq) (c 5))
  have hLastShift := scalarBinary_model C source .div (scalarBinary_model C source .sub hq (c 4)) (c 10)
  have hLastValue := scalarBinary_model C source .sub
    (scalarBinary_model C source .mul hLastSlope hV) hLastShift
  exact scalarSelect_model C source hFirst hFirstValue
    (scalarSelect_model C source hNext hNextValue (scalarSelect_model C source hLast hLastValue (c (-1 / 2))))

theorem entrancePatch_model {s x : Vector} {h : Scalar} {es : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hx : VectorModel C source (3 * N + 1) x ex)
    (hh : ScalarModel C source h eh) :
    VectorModel C source (3 * N + 1) (entrancePatch s x h) (FieldProgram.entrancePatch es ex eh) := by
  have hNormal := projectionNormal_model C source (entranceStart_model C source hs)
    (entranceFinish_model C source hs) hx
  have hQ := radiusParameter_model C source hNormal hh
  have hV := scalarBinary_model C source .mul (constant_model C source (4 / 3)) (speed_model C source)
  have hR := radialCoefficient_model C source hQ
  have hHeight := heightCoefficient_model C source hV hQ
  have hX0 := component_model C source hx (0 : Fin (3 * N + 1))
  let c := constant_model C source
  have hScaledX := scalarBinary_model C source .mul (c 4) hX0
  have hShiftedX := scalarBinary_model C source .sub (c 1) hScaledX
  have hClip := scalarBinary_model C source .maximum (c 0)
    (scalarBinary_model C source .minimum hShiftedX (c 1))
  have hRadial := scalarBinary_model C source .add hR hClip
  have hNormalScaled := scaled_model C source (scalarBinary_model C source .div (c 1) hh) hNormal
  have hSpeed := scalarBinary_model C source .add hV (c (1 / 2))
  have hHeightOffset := scalarBinary_model C source .mul hClip hSpeed
  have hVertical := scalarBinary_model C source .add hHeight hHeightOffset
  exact blend_model C source hRadial hVertical hNormalScaled (heightUnit_model C source)

theorem active_model {s u v x : Vector} {H h : Scalar} {es eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    ScalarModel C source (active s x H h ((u, v), phase))
      (FieldProgram.active C es ex eH eh ((eu, ev), phase)) := by
  have hPiece := inPiece_model C source hu hv hx hH phase
  have hField := phaseField_model C source hs hu hv hx hH hh phase
  have hEqual := equalVector_model C source hField (default_model C source)
  have hZero := constant_model C source 0
  have hDifferent := scalarBinary_model C source .equal hEqual hZero
  exact scalarSelect_model C source hPiece hDifferent hZero

theorem keep_model {s u v x : Vector} {H h : Scalar} {es eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    ScalarModel C source (keep s x H h ((u, v), phase))
      (FieldProgram.keep C es ex eH eh ((eu, ev), phase)) := by
  have hRadius := scalarBinary_model C source .add
    (scalarBinary_model C source .div hH (constant_model C source 2))
    (scalarBinary_model C source .mul (constant_model C source 3) hh)
  have hEdge := edge_model C source hu hv
  have hTube := tubeTest_model C source hu hv hx hRadius phase
  have hActive := active_model C source hs hu hv hx hH hh phase
  have hZero := constant_model C source 0
  exact scalarSelect_model C source (scalarSelect_model C source hEdge hTube hZero) hActive hZero

theorem roundedBlock_model {x : Vector} {ex : Fin k → Expression (3 * N + 1)}
    (hx : VectorModel C source k x ex) :
    VectorModel C source k (roundedBlock x) (FieldProgram.roundedBlock ex) :=
  vectorBinary_model C source .less (vectorConstant_model C source (1 / 2)) hx

def RouteModel (route : Route) (actual : FieldProgram.Route (3 * N + 1) N) : Prop :=
  VectorModel C source N route.1.1 actual.1.1 ∧
    VectorModel C source N route.1.2 actual.1.2 ∧ route.2 = actual.2

theorem candidates_model {x : Vector} {ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (hx : VectorModel C source (3 * N + 1) x ex) :
    List.Forall₂ (RouteModel C source) (candidates x) (FieldProgram.candidates C ex) := by
  have hu := roundedBlock_model C source (body_model C source hx (0 : Fin 3))
  have hv := roundedBlock_model C source (body_model C source hx (2 : Fin 3))
  have hS := pointer_model C source false hu
  have hP := pointer_model C source true hv
  simp only [candidates, FieldProgram.candidates, FiniteLocalRoutes.phases,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append]
  exact .cons ⟨hu, hS, rfl⟩ (.cons ⟨hu, hS, rfl⟩ (.cons ⟨hu, hS, rfl⟩
    (.cons ⟨hP, hv, rfl⟩ (.cons ⟨hP, hv, rfl⟩ (.cons ⟨hP, hv, rfl⟩ .nil)))))

theorem upperField_model {s x : Vector} {H h : Scalar} {es : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hx : VectorModel C source (3 * N + 1) x ex)
    (hH : ScalarModel C source H eH) (hh : ScalarModel C source h eh) :
    VectorModel C source (3 * N + 1) (upperField s x H h) (FieldProgram.upperField C es ex eH eh) := by
  have hFold (routes : List Route) (actual : List (FieldProgram.Route (3 * N + 1) N))
      (hRoutes : List.Forall₂ (RouteModel C source) routes actual) :
      VectorModel C source (3 * N + 1)
        (routes.foldr (fun route fallback => selectVector (keep s x H h route)
          (phaseField s route.1.1 route.1.2 route.2 x H h) fallback) default)
        (actual.foldr (fun route fallback => FieldProgram.selectVector (FieldProgram.keep C es ex eH eh route)
          (FieldProgram.phaseField C es route.1.1 route.1.2 route.2 ex eH eh) fallback) (FieldProgram.default N)) := by
    induction hRoutes with
    | nil => exact default_model C source
    | @cons route actual routes rest hRoute hRest ih =>
        rcases hRoute with ⟨hu, hv, hPhase⟩
        cases route with
        | mk edge phase =>
          cases edge with
          | mk u v =>
            cases actual with
            | mk actualEdge actualPhase =>
              cases actualEdge with
              | mk eu ev =>
                simp only [Prod.fst, Prod.snd] at hPhase hu hv ⊢
                subst actualPhase
                exact selectVector_model C source (keep_model C source hs hu hv hx hH hh phase)
                  (phaseField_model C source hs hu hv hx hH hh phase) ih
  exact hFold _ _ (candidates_model C source hx)

theorem field_model {s x : Vector} {H h : Scalar} {es : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hx : VectorModel C source (3 * N + 1) x ex)
    (hH : ScalarModel C source H eH) (hh : ScalarModel C source h eh) :
    VectorModel C source (3 * N + 1) (field s x H h) (FieldProgram.field C es ex eH eh) := by
  have hX0 := component_model C source hx (0 : Fin (3 * N + 1))
  have hPatch := entrancePatch_model C source hs hx hh
  have hUpper := upperField_model C source hs hx hH hh
  have hMargin := scalarBinary_model C source .sub (constant_model C source 1) hH
  have hHeight := scalarBinary_model C source .mul (constant_model C source (3 / 4)) hMargin
  have hLower := scalarBinary_model C source .leq hX0 hHeight
  exact selectVector_model C source hLower hPatch hUpper

/-- Every bound register of the fixed template is allocated at its exact
nesting depth; this closed finite syntax check is a kernel computation. -/
theorem labelTerm_scoped : labelTerm.Scoped 1 := by decide

/-- Exact original label expression, for an arbitrary real output index. -/
theorem labelTerm_expression (environment : ℕ → ℕ) (hi : environment 0 < 3 * N + 1) :
    labelTerm.expression C source environment = FieldProgram.labelExpression C source ⟨environment 0, hi⟩ := by
  have hField := field_model C source (source_model C source) (point_model C source)
    (constant_model C source (1 / 100)) (constant_model C source (1 / 10000))
  have h := hField.expression_eq 1 environment (.variable 0) (by simpa [Index.evalData] using hi)
  simpa [labelTerm, leq, Term.expression, Binary.expression, Index.evalData,
    FieldProgram.labelExpression, FieldProgram.fixedExpression] using
      congrArg (fun e => Expression.leq (.literal 0) e) h

include C source in
theorem labelTerm_valid (environment : ℕ → ℕ) (hi : environment 0 < 3 * N + 1) :
    labelTerm.Valid N gs gp environment := by
  have hField := field_model C source (source_model C source) (point_model C source)
    (constant_model C source (1 / 100)) (constant_model C source (1 / 10000))
  exact ⟨trivial, hField.valid 1 environment (.variable 0) (by simpa [Index.evalData] using hi)⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
