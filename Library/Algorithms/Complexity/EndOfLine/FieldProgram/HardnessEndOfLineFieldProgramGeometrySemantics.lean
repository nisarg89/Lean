import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramGeometry
import Algorithms.Complexity.EndOfLine.BoundaryField.HardnessEndOfLineEntranceBoundaryPatch
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineRoutedPhaseField
import Mathlib.Tactic

/-! # Exact evaluation identities for every local field-program routine -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {inputs N : ℕ}

@[simp] theorem truth_equalVector {D : ℕ} (input : Fin inputs → Fraction) (a b : Vec inputs D) :
    truth input (equalVector a b) = decide (vectorValue input a = vectorValue input b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalVector, truth_all, truth_equal, decide_eq_true_eq, funext_iff, vectorValue]

@[simp] theorem value_bit (input : Fin inputs → Fraction) (e : Expr inputs) :
    value input (bit e) = RationalTube.bit (truth input e) := by
  simp [bit, RationalTube.bit]

@[simp] theorem vectorValue_default (input : Fin inputs → Fraction) (N : ℕ) :
    vectorValue input (default N) = SegmentField.defaultVector N := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [default, vectorValue, SegmentField.defaultVector]

@[simp] theorem vectorValue_heightUnit (input : Fin inputs → Fraction) (N : ℕ) :
    vectorValue input (heightUnit N) = EntranceBoundaryPatch.heightUnit N := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [heightUnit, vectorValue, EntranceBoundaryPatch.heightUnit]

@[simp] private theorem divNat_at (b : Fin 3) (i : Fin N) :
    (finProdFinEquiv (b,i)).divNat = b :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (b,i))

@[simp] private theorem modNat_at (b : Fin 3) (i : Fin N) :
    (finProdFinEquiv (b,i)).modNat = i :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (b,i))

@[simp] theorem vectorValue_start (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase) :
    vectorValue input (start u v phase) = SegmentField.start (nodeValue input u) (nodeValue input v) phase := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · simp [start, flattenBody, vectorValue, SegmentField.start, SegmentField.flatten, SourceCollar.raisedEdge]
  · obtain ⟨⟨block,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    cases phase <;> fin_cases block <;>
      simp [start, flattenBody, startBody, vectorValue, SegmentField.start, SegmentField.flatten,
        SourceCollar.raisedEdge, RationalTube.point, RationalTube.interpolateBit, nodeValue] <;>
      first | exact value_bit input (u i) | exact value_bit input (v i)

@[simp] theorem vectorValue_finish (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase) :
    vectorValue input (finish u v phase) = SegmentField.finish (nodeValue input u) (nodeValue input v) phase := by
  funext index
  refine Fin.cases ?_ (fun j => ?_) index
  · simp [finish, flattenBody, vectorValue, SegmentField.finish, SegmentField.flatten, SourceCollar.raisedEdge]
  · obtain ⟨⟨block,i⟩,rfl⟩ := finProdFinEquiv.surjective j
    cases phase <;> fin_cases block <;>
      simp [finish, flattenBody, finishBody, vectorValue, SegmentField.finish, SegmentField.flatten,
        SourceCollar.raisedEdge, RationalTube.point, RationalTube.interpolateBit, nodeValue] <;>
      first | exact value_bit input (u i) | exact value_bit input (v i)

@[simp] theorem vectorValue_tangent (input : Fin inputs → Fraction) (u v : Node inputs N) (phase : Phase) :
    vectorValue input (tangent u v phase) = SegmentField.tangent (nodeValue input u) (nodeValue input v) phase := by
  simp [tangent, SegmentField.tangent]

@[simp] theorem value_speed (input : Fin inputs → Fraction) (N : ℕ) :
    value input (speed N) = PhaseCornerField.speed N := by simp [speed]

@[simp] theorem value_parameter (input : Fin inputs → Fraction) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) :
    value input (parameter u v phase x) = RoutedPhaseField.parameter
      (nodeValue input u) (nodeValue input v) phase (vectorValue input x) := by
  simp [parameter, RoutedPhaseField.parameter]

@[simp] theorem vectorValue_straight (input : Fin inputs → Fraction) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (h : Expr inputs) :
    vectorValue input (straight u v phase x h) = PhaseCornerField.straightField
      (nodeValue input u) (nodeValue input v) phase (vectorValue input x) (value input h) := by
  simp [straight, PhaseCornerField.straightField, PhaseCornerField.straightVelocity]

@[simp] theorem value_relativeParameter {D : ℕ} (input : Fin inputs → Fraction)
    (vertex direction x : Vec inputs D) :
    value input (relativeParameter vertex direction x) = RationalCornerCut.relativeParameter
      (vectorValue input vertex) (vectorValue input direction) (vectorValue input x) := by
  simp [relativeParameter, RationalCornerCut.relativeParameter]

@[simp] theorem value_incomingOffset {D : ℕ} (input : Fin inputs → Fraction)
    (vertex incoming x : Vec inputs D) (H : Expr inputs) :
    value input (incomingOffset vertex incoming x H) = RationalCornerCut.incomingOffset
      (vectorValue input vertex) (vectorValue input incoming) (vectorValue input x) (value input H) := by
  simp [incomingOffset, RationalCornerCut.incomingOffset]

@[simp] theorem value_outgoingOffset {D : ℕ} (input : Fin inputs → Fraction)
    (vertex outgoing x : Vec inputs D) (H : Expr inputs) :
    value input (outgoingOffset vertex outgoing x H) = RationalCornerCut.outgoingOffset
      (vectorValue input vertex) (vectorValue input outgoing) (vectorValue input x) (value input H) := by
  simp [outgoingOffset, RationalCornerCut.outgoingOffset]

@[simp] theorem value_alpha {D : ℕ} (input : Fin inputs → Fraction)
    (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) :
    value input (alpha vertex incoming outgoing x H) = RationalCornerCut.alpha
      (vectorValue input vertex) (vectorValue input incoming) (vectorValue input outgoing)
      (vectorValue input x) (value input H) := by
  simp [alpha, RationalCornerCut.alpha]

@[simp] theorem vectorValue_cornerPoint {D : ℕ} (input : Fin inputs → Fraction)
    (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) :
    vectorValue input (cornerPoint vertex incoming outgoing x H) = RationalCornerCut.cutPoint
      (vectorValue input vertex) (vectorValue input incoming) (vectorValue input outgoing)
      (vectorValue input x) (value input H) := by
  funext i
  simp [cornerPoint, vectorValue, RationalCornerCut.cutPoint]

@[simp] theorem vectorValue_cornerVelocity {D : ℕ} (input : Fin inputs → Fraction)
    (vertex incoming outgoing x : Vec inputs D) (H s : Expr inputs) :
    vectorValue input (cornerVelocity vertex incoming outgoing x H s) = RationalCornerCut.velocity
      (vectorValue input vertex) (vectorValue input incoming) (vectorValue input outgoing)
      (vectorValue input x) (value input H) (value input s) := by
  simp [cornerVelocity, RationalCornerCut.velocity]

@[simp] theorem vectorValue_guardedCorner {D : ℕ} (input : Fin inputs → Fraction)
    (vertex incoming outgoing x fallback : Vec inputs D) (H h s : Expr inputs) :
    vectorValue input (guardedCorner vertex incoming outgoing x fallback H h s) = RationalCornerGuard.field
      (vectorValue input vertex) (vectorValue input incoming) (vectorValue input outgoing)
      (vectorValue input x) (vectorValue input fallback) (value input H) (value input h) (value input s) := by
  simp [guardedCorner, RationalCornerGuard.field, RationalCornerCut.normal]

@[simp] theorem vectorValue_corner (input : Fin inputs → Fraction)
    (vertex : Vec inputs (3 * N + 1)) (u v u' v' : Node inputs N) (phase phase' : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (corner vertex u v u' v' phase phase' x H h) = PhaseCornerField.field
      (vectorValue input vertex) (nodeValue input u) (nodeValue input v)
      (nodeValue input u') (nodeValue input v') phase phase' (vectorValue input x) (value input H) (value input h) := by
  simp [corner, PhaseCornerField.field]

@[simp] theorem vectorValue_taper {D : ℕ} (input : Fin inputs → Fraction)
    (s fallback : Vec inputs D) (H d : Expr inputs) :
    vectorValue input (taper s fallback H d) = EndpointCaps.taper
      (vectorValue input s) (vectorValue input fallback) (value input H) (value input d) := by
  simp [taper, EndpointCaps.taper, EndpointCaps.coefficient]

@[simp] theorem vectorValue_startCap (input : Fin inputs → Fraction) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (startCap u v phase x H h) = EndpointCaps.startField
      (nodeValue input u) (nodeValue input v) phase (vectorValue input x) (value input H) (value input h) := by
  simp [startCap, EndpointCaps.startField, RoutedPhaseField.parameter]

@[simp] theorem vectorValue_finishCap (input : Fin inputs → Fraction) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (finishCap u v phase x H h) = EndpointCaps.finishField
      (nodeValue input u) (nodeValue input v) phase (vectorValue input x) (value input H) (value input h) := by
  simp [finishCap, EndpointCaps.finishField, RoutedPhaseField.parameter]

@[simp] theorem truth_edge {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u v : Node inputs N) :
    truth input (edge C u v) = decide (IsEdge C.predecessorFun C.successorFun
      (nodeValue input u) (nodeValue input v)) := by
  apply Bool.eq_iff_iff.mpr
  simp [edge, IsEdge, EOLCircuitPair.predecessorFun, EOLCircuitPair.successorFun]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

@[simp] theorem truth_hasIncoming {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u : Node inputs N) :
    truth input (hasIncoming C u) = decide (RoutedEndpoints.HasIncoming
      C.predecessorFun C.successorFun (nodeValue input u)) := by
  apply Bool.eq_iff_iff.mpr
  simp [hasIncoming, RoutedEndpoints.HasIncoming, EOLCircuitPair.predecessorFun]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

@[simp] theorem truth_hasOutgoing {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u : Node inputs N) :
    truth input (hasOutgoing C u) = decide (RoutedEndpoints.HasOutgoing
      C.predecessorFun C.successorFun (nodeValue input u)) := by
  apply Bool.eq_iff_iff.mpr
  simp [hasOutgoing, RoutedEndpoints.HasOutgoing, EOLCircuitPair.successorFun]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

@[simp] theorem vectorValue_startRoutine {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (startRoutine C u v phase x H h) = RoutedPhaseField.startRoutine
      C.predecessorFun C.successorFun (nodeValue input u) (nodeValue input v) phase
      (vectorValue input x) (value input H) (value input h) := by
  by_cases hi : RoutedEndpoints.HasIncoming C.predecessorFun C.successorFun (nodeValue input u) <;>
    dsimp only [EOLCircuitPair.predecessorFun] at hi <;>
    cases phase <;> simp [hi,startRoutine, RoutedPhaseField.startRoutine, PhaseAdjacency.previous,
    EOLCircuitPair.predecessorFun]

@[simp] theorem vectorValue_finishRoutine {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (finishRoutine C u v phase x H h) = RoutedPhaseField.finishRoutine
      C.predecessorFun C.successorFun (nodeValue input u) (nodeValue input v) phase
      (vectorValue input x) (value input H) (value input h) := by
  by_cases ho : RoutedEndpoints.HasOutgoing C.predecessorFun C.successorFun (nodeValue input v) <;>
    dsimp only [EOLCircuitPair.successorFun] at ho <;>
    cases phase <;> simp [ho,finishRoutine, RoutedPhaseField.finishRoutine, PhaseAdjacency.next,
    EOLCircuitPair.successorFun]

@[simp] theorem vectorValue_ordinaryPhaseField {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (ordinaryPhaseField C u v phase x H h) = RoutedPhaseField.field
      C.predecessorFun C.successorFun (nodeValue input u) (nodeValue input v) phase
      (vectorValue input x) (value input H) (value input h) := by
  simp [ordinaryPhaseField, RoutedPhaseField.field]

@[simp] theorem vectorValue_entranceStart (input : Fin inputs → Fraction) (source : Node inputs N) :
    vectorValue input (entranceStart source) = EntranceField.start (nodeValue input source) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [entranceStart, flattenBody, vectorValue, EntranceField.start,
      SegmentField.flatten, SourceCollar.entrance, nodeValue]

@[simp] theorem vectorValue_entranceFinish (input : Fin inputs → Fraction) (source : Node inputs N) :
    vectorValue input (entranceFinish source) = EntranceField.finish (nodeValue input source) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [entranceFinish, flattenBody, vectorValue, EntranceField.finish,
      PhaseAdjacency.vertex, SegmentField.flatten, SourceCollar.entrance, nodeValue]

@[simp] theorem vectorValue_entranceTangent (input : Fin inputs → Fraction) (N : ℕ) :
    vectorValue input (entranceTangent N) = EntranceField.tangent N := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [entranceTangent, vectorValue, EntranceField.tangent]

@[simp] theorem vectorValue_entranceCorner (input : Fin inputs → Fraction) (source target : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) :
    vectorValue input (entranceCorner source target x H h) = EntranceField.corner
      (nodeValue input source) (nodeValue input target) (vectorValue input x) (value input H) (value input h) := by
  simp [entranceCorner, EntranceField.corner]

@[simp] private theorem truth_selectExpr (input : Fin inputs → Fraction) (c a b : Expr inputs) :
    truth input (.select c a b) = if truth input c then truth input a else truth input b := by
  cases h : truth input c <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,truth_iff,value_select,h]

@[simp] private theorem truth_one (input : Fin inputs → Fraction) :
    truth input (.literal 1) = true := by rw [truth_iff,value_literal];norm_num

@[simp] theorem truth_inPiece {gs gp : ℕ} (input : Fin inputs → Fraction)
    (C : EOLCircuitPair N gs gp) (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H : Expr inputs) :
    truth input (inPiece C u v phase x H) = decide (FeatureSupport.inPiece
      C.predecessorFun C.successorFun (nodeValue input u) (nodeValue input v) phase
      (vectorValue input x) (value input H)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  by_cases hi : RoutedEndpoints.HasIncoming C.predecessorFun C.successorFun (nodeValue input u) <;>
    by_cases ho : RoutedEndpoints.HasOutgoing C.predecessorFun C.successorFun (nodeValue input v) <;>
    cases phase <;> simp [inPiece, FeatureSupport.inPiece, PhaseAdjacency.previous,PhaseAdjacency.next,
      hi,ho] <;> (try split_ifs) <;> simp_all [EOLCircuitPair.predecessorFun,EOLCircuitPair.successorFun] <;> grind

@[simp] theorem value_radialCoefficient (input : Fin inputs → Fraction) (q : Expr inputs) :
    value input (radialCoefficient q) = EntranceBoundaryPatch.radialCoefficient (value input q) := by
  simp [radialCoefficient, EntranceBoundaryPatch.radialCoefficient]

@[simp] theorem value_heightCoefficient (input : Fin inputs → Fraction) (V q : Expr inputs) :
    value input (heightCoefficient V q) = EntranceBoundaryPatch.heightCoefficient (value input V) (value input q) := by
  simp [heightCoefficient, EntranceBoundaryPatch.heightCoefficient]

@[simp] theorem vectorValue_entrancePatch (input : Fin inputs → Fraction) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (h : Expr inputs) :
    vectorValue input (entrancePatch source x h) = EntranceBoundaryPatch.field
      (nodeValue input source) (vectorValue input x) (value input h) := by
  simp [entrancePatch, EntranceBoundaryPatch.field, EntranceBoundaryPatch.patched,
    EntranceBoundaryPatch.cutoff,EntranceBoundaryPatch.heightSpeed,ThreeShellField.normalDirection,vectorValue]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
