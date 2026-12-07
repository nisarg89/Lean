import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramPrimitives
import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLinePhaseCornerField
import Mathlib.Tactic

/-!
# Explicit rational corner, endpoint and entrance program expressions

These are syntax-level implementations of all local routines called by the
actual patched global field. The predecessor and successor are supplied as
actual scoped Boolean circuits. Their evaluations are reified by circuit
instructions, never by an unimplemented graph oracle.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {inputs N : ℕ}

def bit (e : Expr inputs) : Expr inputs := .select e (.literal (3 / 4)) (.literal (1 / 4))

def default (N : ℕ) : Vec inputs (3 * N + 1) := Fin.cases (.literal (-1 / 2)) (fun _ => .literal 0)

def heightUnit (N : ℕ) : Vec inputs (3 * N + 1) := Fin.cases (.literal 1) (fun _ => .literal 0)

def body (x : Vec inputs (3 * N + 1)) (block : Fin 3) (i : Fin N) : Expr inputs :=
  x (SegmentField.coordinateIndex (some (block, i)))

/-- Exact phase endpoint bodies, avoiding multiplication by literal zero. -/
def startBody (u v : Node inputs N) : Phase → Fin 3 → Fin N → Expr inputs
  | .first => Fin.cases (fun i => bit (u i)) (Fin.cases (fun i => bit (u i)) (fun _ i => bit (u i)))
  | .middle => Fin.cases (fun i => bit (u i)) (Fin.cases (fun i => bit (u i)) (fun _ i => bit (v i)))
  | .last => Fin.cases (fun i => bit (u i)) (Fin.cases (fun i => bit (v i)) (fun _ i => bit (v i)))

def finishBody (u v : Node inputs N) : Phase → Fin 3 → Fin N → Expr inputs
  | .first => Fin.cases (fun i => bit (u i)) (Fin.cases (fun i => bit (u i)) (fun _ i => bit (v i)))
  | .middle => Fin.cases (fun i => bit (u i)) (Fin.cases (fun i => bit (v i)) (fun _ i => bit (v i)))
  | .last => Fin.cases (fun i => bit (v i)) (Fin.cases (fun i => bit (v i)) (fun _ i => bit (v i)))

def flattenBody (height : Expr inputs) (v : Fin 3 → Fin N → Expr inputs) : Vec inputs (3 * N + 1) :=
  Fin.cases height (fun j => let p := finProdFinEquiv.symm j; v p.1 p.2)

def start (u v : Node inputs N) (phase : Phase) : Vec inputs (3 * N + 1) :=
  flattenBody (.literal (3 / 4)) (startBody u v phase)

def finish (u v : Node inputs N) (phase : Phase) : Vec inputs (3 * N + 1) :=
  flattenBody (.literal (3 / 4)) (finishBody u v phase)

def tangent (u v : Node inputs N) (phase : Phase) : Vec inputs (3 * N + 1) :=
  difference (start u v phase) (finish u v phase)

def speed (N : ℕ) : Expr inputs := .literal (PhaseCornerField.speed N)

def parameter (u v : Node inputs N) (phase : Phase) (x : Vec inputs (3 * N + 1)) : Expr inputs :=
  lineParameter (start u v phase) (finish u v phase) x

def straight (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (h : Expr inputs) : Vec inputs (3 * N + 1) :=
  profile (scaled (.div (speed N) (squareNorm (tangent u v phase))) (tangent u v phase))
    (projectionNormal (start u v phase) (finish u v phase) x) (default N) h

def relativeParameter {D : ℕ} (vertex direction x : Vec inputs D) : Expr inputs :=
  .div (dot direction (difference vertex x)) (squareNorm direction)

def incomingOffset {D : ℕ} (vertex incoming x : Vec inputs D) (H : Expr inputs) : Expr inputs :=
  .add (relativeParameter vertex incoming x) H

def outgoingOffset {D : ℕ} (vertex outgoing x : Vec inputs D) (H : Expr inputs) : Expr inputs :=
  .sub H (relativeParameter vertex outgoing x)

def alpha {D : ℕ} (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) : Expr inputs :=
  .div (outgoingOffset vertex outgoing x H)
    (.add (incomingOffset vertex incoming x H) (outgoingOffset vertex outgoing x H))

def cornerPoint {D : ℕ} (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) : Vec inputs D :=
  let a := alpha vertex incoming outgoing x H
  fun i => .add (.sub (vertex i) (.mul (.mul H a) (incoming i)))
    (.mul (.mul H (.sub (.literal 1) a)) (outgoing i))

def cornerVelocity {D : ℕ} (vertex incoming outgoing x : Vec inputs D) (H s : Expr inputs) : Vec inputs D :=
  let a := alpha vertex incoming outgoing x H
  blend (.div (.mul s a) (squareNorm incoming)) incoming
    (.div (.mul s (.sub (.literal 1) a)) (squareNorm outgoing)) outgoing

/-- The original positivity guard is retained as an actual rational comparison. -/
def guardedCorner {D : ℕ} (vertex incoming outgoing x fallback : Vec inputs D)
    (H h s : Expr inputs) : Vec inputs D :=
  let den := .add (incomingOffset vertex incoming x H) (outgoingOffset vertex outgoing x H)
  selectVector (.less (.literal 0) den)
    (profile (cornerVelocity vertex incoming outgoing x H s)
      (difference x (cornerPoint vertex incoming outgoing x H)) fallback h) fallback

def corner (vertex : Vec inputs (3 * N + 1))
    (u v u' v' : Node inputs N) (phase phase' : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  guardedCorner vertex (tangent u v phase) (tangent u' v' phase') x (default N) H h (speed N)

def taper {D : ℕ} (straight fallback : Vec inputs D) (H d : Expr inputs) : Vec inputs D :=
  let a := clip (.div (.add d H) (.mul (.literal 2) H))
  blend a straight (.sub (.literal 1) a) fallback

def startCap (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  taper (straight u v phase x h) (default N) H (parameter u v phase x)

def finishCap (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  taper (straight u v phase x h) (default N) H (.sub (.literal 1) (parameter u v phase x))

def edge {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u v : Node inputs N) : Expr inputs :=
  boolAnd (equalNode (circuitNode C.successor C.successorScoped u) v)
    (boolAnd (equalNode (circuitNode C.predecessor C.predecessorScoped v) u) (boolNot (equalNode u v)))

def hasIncoming {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u : Node inputs N) : Expr inputs :=
  edge C (circuitNode C.predecessor C.predecessorScoped u) u

def hasOutgoing {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u : Node inputs N) : Expr inputs :=
  edge C u (circuitNode C.successor C.successorScoped u)

/-- The ordinary route-neighbor branches are finite phase cases. -/
def startRoutine {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  match phase with
  | .first => selectVector (hasIncoming C u)
      (corner (start u v .first) (circuitNode C.predecessor C.predecessorScoped u) u u v .last .first x H h)
      (startCap u v .first x H h)
  | .middle => corner (start u v .middle) u v u v .first .middle x H h
  | .last => corner (start u v .last) u v u v .middle .last x H h

def finishRoutine {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  match phase with
  | .first => corner (finish u v .first) u v u v .first .middle x H h
  | .middle => corner (finish u v .middle) u v u v .middle .last x H h
  | .last => selectVector (hasOutgoing C v)
      (corner (finish u v .last) u v v (circuitNode C.successor C.successorScoped v) .last .first x H h)
      (finishCap u v .last x H h)

def ordinaryPhaseField {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  let t := parameter u v phase x
  selectVector (.less t H) (startRoutine C u v phase x H h)
    (selectVector (.less (.sub (.literal 1) H) t) (finishRoutine C u v phase x H h)
      (straight u v phase x h))

def entranceStart (source : Node inputs N) : Vec inputs (3 * N + 1) :=
  flattenBody (.literal 0) (fun _ i => bit (source i))

def entranceFinish (source : Node inputs N) : Vec inputs (3 * N + 1) :=
  flattenBody (.literal (3 / 4)) (fun _ i => bit (source i))

def entranceTangent (N : ℕ) : Vec inputs (3 * N + 1) :=
  Fin.cases (.literal (3 / 4)) (fun _ => .literal 0)

def entranceCorner (source target : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  guardedCorner (entranceFinish source) (entranceTangent N) (tangent source target .first)
    x (default N) H h (speed N)

def phaseField {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (source u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) : Vec inputs (3 * N + 1) :=
  match phase with
  | .first => selectVector (boolAnd (equalNode u source) (.less (parameter u v .first x) H))
      (entranceCorner source v x H h) (ordinaryPhaseField C u v .first x H h)
  | _ => ordinaryPhaseField C u v phase x H h

/-- The remaining actual wedge guard is encoded independently of selecting
which endpoint/corner routine supplies the displacement. -/
def inPiece {gs gp : ℕ} (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H : Expr inputs) : Expr inputs :=
  let before := match phase with
    | .first => .select (hasIncoming C u)
        (.leq (.literal 0) (incomingOffset (start u v .first)
          (tangent (circuitNode C.predecessor C.predecessorScoped u) u .last) x H)) (.literal 1)
    | .middle => .leq (.literal 0) (incomingOffset (start u v .middle) (tangent u v .first) x H)
    | .last => .leq (.literal 0) (incomingOffset (start u v .last) (tangent u v .middle) x H)
  let after := match phase with
    | .first => .leq (.literal 0) (outgoingOffset (finish u v .first) (tangent u v .middle) x H)
    | .middle => .leq (.literal 0) (outgoingOffset (finish u v .middle) (tangent u v .last) x H)
    | .last => .select (hasOutgoing C v)
        (.leq (.literal 0) (outgoingOffset (finish u v .last)
          (tangent v (circuitNode C.successor C.successorScoped v) .first) x H)) (.literal 1)
  let t := parameter u v phase x
  .select (.less t H) before (.select (.less (.sub (.literal 1) H) t) after (.literal 1))

/-- Coefficients of the original actual lower boundary patch. -/
def radialCoefficient (q : Expr inputs) : Expr inputs :=
  .select (.leq q (.literal 1)) q
    (.select (.leq q (.literal 4)) (.div (.sub (.literal 4) q) (.literal 3)) (.literal 0))

def heightCoefficient (V q : Expr inputs) : Expr inputs :=
  .select (.leq q (.literal 1)) (.mul (.sub (.literal 1) q) V)
    (.select (.leq q (.literal 4)) (.mul (.negate (.div (.sub q (.literal 1)) (.literal 3))) V)
      (.select (.leq q (.literal 9))
        (.sub (.mul (.negate (.div (.sub (.literal 9) q) (.literal 5))) V)
          (.div (.sub q (.literal 4)) (.literal 10))) (.literal (-1 / 2))))

def entrancePatch (source : Node inputs N) (x : Vec inputs (3 * N + 1)) (h : Expr inputs) :
    Vec inputs (3 * N + 1) :=
  let V := .mul (.literal (4 / 3)) (speed N)
  let normal := projectionNormal (entranceStart source) (entranceFinish source) x
  let q := radiusParameter normal h
  let β := clip (.sub (.literal 1) (.mul (.literal 4) (x 0)))
  blend (.add (radialCoefficient q) β) (scaled (.div (.literal 1) h) normal)
    (.add (heightCoefficient V q) (.mul β (.add V (.literal (1 / 2))))) (heightUnit N)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
