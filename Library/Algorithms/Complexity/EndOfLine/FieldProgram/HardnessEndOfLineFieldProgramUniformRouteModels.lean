import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformLocalModels

/-!
# Exact guarded route and entrance syntax models

All neighbor queries are the actual P/S calls. The finite phase cases and
source-first-phase override keep the manuscript reduction's original guards.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp : ℕ}
variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

local macro "route_model" : tactic => `(tactic|
  (try simp only [add, sub, mul, div, leq, less, equal, maximum, minimum,
      boolFlag, boolNot, boolAnd, FieldProgram.boolFlag, FieldProgram.boolNot, FieldProgram.boolAnd] at *
   aesop (add safe apply [constant_model, scalarBinary_model, scalarNegate_model,
     scalarSelect_model, vectorConstant_model, vectorOfScalar_model, vectorBinary_model,
     vectorSelect_model, difference_model, scaled_model, blend_model, selectVector_model,
     point_model, source_model, default_model, heightUnit_model, entranceTangent_model,
     speed_model, start_model, finish_model, tangent_model, pointer_model,
     lineParameter_model, projectionNormal_model, radiusParameter_model, profile_model,
     parameter_model, straight_model, relativeParameter_model, incomingOffset_model,
     outgoingOffset_model, alpha_model, cornerPoint_model, cornerVelocity_model,
     guardedCorner_model]) (add simp [Binary.expression])))

theorem equalNode_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) :
    ScalarModel C source (equalNode u v) (FieldProgram.equalNode eu ev) := by
  have hFlagU := vectorSelect_model C source hu (vectorConstant_model C source (k := N) 1)
    (vectorConstant_model C source (k := N) 0)
  have hFlagV := vectorSelect_model C source hv (vectorConstant_model C source (k := N) 1)
    (vectorConstant_model C source (k := N) 0)
  simpa [equalNode, sameBit, boolFlag, FieldProgram.equalNode, FieldProgram.boolFlag, equal,
    Binary.expression] using all_model C source n (by intro; rfl)
      (vectorBinary_model C source .equal hFlagU hFlagV)

theorem equalVector_model {u v : Vector} {eu ev : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (hu : VectorModel C source (3 * N + 1) u eu) (hv : VectorModel C source (3 * N + 1) v ev) :
    ScalarModel C source (equalVector u v) (FieldProgram.equalVector eu ev) := by
  simpa [equalVector, FieldProgram.equalVector, equal, Binary.expression] using
    all_model C source D (by intro; rfl) (vectorBinary_model C source .equal hu hv)

theorem edge_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) :
    ScalarModel C source (edge u v) (FieldProgram.edge C eu ev) := by
  have h₁ := equalNode_model C source (pointer_model C source false hu) hv
  have h₂ := equalNode_model C source (pointer_model C source true hv) hu
  have h₃ := equalNode_model C source hu hv
  have hz := constant_model C source 0
  have hne := scalarBinary_model C source .equal h₃ hz
  unfold edge FieldProgram.edge
  route_model

theorem hasIncoming_model {u : Vector} {eu : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) :
    ScalarModel C source (hasIncoming u) (FieldProgram.hasIncoming C eu) :=
  edge_model C source (pointer_model C source true hu) hu

theorem hasOutgoing_model {u : Vector} {eu : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) :
    ScalarModel C source (hasOutgoing u) (FieldProgram.hasOutgoing C eu) :=
  edge_model C source hu (pointer_model C source false hu)

theorem corner_model {vertex u v u' v' x : Vector} {H h : Scalar}
    {eVertex ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    {eu ev eu' ev' : Fin N → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hvtx : VectorModel C source (3 * N + 1) vertex eVertex)
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hu' : VectorModel C source N u' eu') (hv' : VectorModel C source N v' ev')
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase phase' : Phase) :
    VectorModel C source (3 * N + 1) (corner vertex u v u' v' phase phase' x H h)
      (FieldProgram.corner eVertex eu ev eu' ev' phase phase' ex eH eh) :=
  guardedCorner_model C source hvtx (tangent_model C source hu hv phase)
    (tangent_model C source hu' hv' phase') hx (default_model C source) hH hh (speed_model C source)

theorem taper_model {f base : Vector} {H d : Scalar}
    {ef ed : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH ep : Expression (3 * N + 1)}
    (hf : VectorModel C source (3 * N + 1) f ef) (hd : VectorModel C source (3 * N + 1) base ed)
    (hH : ScalarModel C source H eH) (hp : ScalarModel C source d ep) :
    VectorModel C source (3 * N + 1) (taper f base H d) (FieldProgram.taper ef ed eH ep) := by
  have h0 := constant_model C source 0
  have h1 := constant_model C source 1
  have h2 := constant_model C source 2
  have hScale := scalarBinary_model C source .mul h2 hH
  have hShift := scalarBinary_model C source .add hp hH
  have hRatio := scalarBinary_model C source .div hShift hScale
  have hMin := scalarBinary_model C source .minimum hRatio h1
  have hClip := scalarBinary_model C source .maximum h0 hMin
  have hComplement := scalarBinary_model C source .sub h1 hClip
  unfold taper FieldProgram.taper clip FieldProgram.clip
  route_model

theorem startCap_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (startCap u v phase x H h) (FieldProgram.startCap eu ev phase ex eH eh) :=
  taper_model C source (straight_model C source hu hv hx hh phase) (default_model C source) hH
    (parameter_model C source hu hv hx phase)

theorem finishCap_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (finishCap u v phase x H h) (FieldProgram.finishCap eu ev phase ex eH eh) :=
  taper_model C source (straight_model C source hu hv hx hh phase) (default_model C source) hH
    (scalarBinary_model C source .sub (constant_model C source 1) (parameter_model C source hu hv hx phase))

theorem startRoutine_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (startRoutine u v phase x H h) (FieldProgram.startRoutine C eu ev phase ex eH eh) := by
  have hIn := hasIncoming_model C source hu
  have hPred := pointer_model C source true hu
  have hCap := startCap_model C source hu hv hx hH hh .first
  cases phase <;> simp only [startRoutine, FieldProgram.startRoutine]
  all_goals aesop (add safe apply [selectVector_model, corner_model, start_model, pointer_model])

theorem finishRoutine_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (finishRoutine u v phase x H h) (FieldProgram.finishRoutine C eu ev phase ex eH eh) := by
  have hOut := hasOutgoing_model C source hv
  have hSucc := pointer_model C source false hv
  have hCap := finishCap_model C source hu hv hx hH hh .last
  cases phase <;> simp only [finishRoutine, FieldProgram.finishRoutine]
  all_goals aesop (add safe apply [selectVector_model, corner_model, finish_model, pointer_model])

theorem ordinaryPhaseField_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (ordinaryPhaseField u v phase x H h)
      (FieldProgram.ordinaryPhaseField C eu ev phase ex eH eh) := by
  have hp := parameter_model C source hu hv hx phase
  have hStart := startRoutine_model C source hu hv hx hH hh phase
  have hFinish := finishRoutine_model C source hu hv hx hH hh phase
  have hStraight := straight_model C source hu hv hx hh phase
  have hStartTest := scalarBinary_model C source .less hp hH
  have hRemaining := scalarBinary_model C source .sub (constant_model C source 1) hH
  have hFinishTest := scalarBinary_model C source .less hRemaining hp
  unfold ordinaryPhaseField FieldProgram.ordinaryPhaseField
  route_model

theorem entranceFinish_model {u : Vector} {eu : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) :
    VectorModel C source (3 * N + 1) (entranceFinish u) (FieldProgram.entranceFinish eu) := by
  apply flattenBody_model C source (constant_model C source (3 / 4))
  constructor
  · intro depth environment block index hb hi
    exact ⟨hu.valid _ _ _ hi, trivial, trivial⟩
  · intro depth environment block index hb hi
    simpa [bit, Term.expression, FieldProgram.bit] using
      congrArg (fun e => Expression.select e (.literal (3 / 4)) (.literal (1 / 4))) (hu.expression_eq _ _ _ hi)

theorem entranceStart_model {u : Vector} {eu : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) :
    VectorModel C source (3 * N + 1) (entranceStart u) (FieldProgram.entranceStart eu) := by
  apply flattenBody_model C source (constant_model C source 0)
  constructor
  · intro depth environment block index hb hi
    exact ⟨hu.valid _ _ _ hi, trivial, trivial⟩
  · intro depth environment block index hb hi
    simpa [bit, Term.expression, FieldProgram.bit] using
      congrArg (fun e => Expression.select e (.literal (3 / 4)) (.literal (1 / 4))) (hu.expression_eq _ _ _ hi)

theorem entranceCorner_model {u v x : Vector} {H h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) :
    VectorModel C source (3 * N + 1) (entranceCorner u v x H h) (FieldProgram.entranceCorner eu ev ex eH eh) :=
  guardedCorner_model C source (entranceFinish_model C source hu) (entranceTangent_model C source)
    (tangent_model C source hu hv .first) hx (default_model C source) hH hh (speed_model C source)

theorem phaseField_model {s u v x : Vector} {H h : Scalar} {es eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh : Expression (3 * N + 1)}
    (hs : VectorModel C source N s es) (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (phaseField s u v phase x H h)
      (FieldProgram.phaseField C es eu ev phase ex eH eh) := by
  have ho := ordinaryPhaseField_model C source hu hv hx hH hh phase
  have he := equalNode_model C source hu hs
  have hp := parameter_model C source hu hv hx .first
  have hTest := scalarBinary_model C source .less hp hH
  have hZero := constant_model C source 0
  have hc := entranceCorner_model C source hs hv hx hH hh
  cases phase <;> simp only [phaseField, FieldProgram.phaseField]
  all_goals route_model

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
