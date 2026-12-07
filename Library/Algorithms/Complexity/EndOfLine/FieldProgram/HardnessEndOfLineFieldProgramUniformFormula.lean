import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformTemplate
import Algorithms.Complexity.EndOfLine.FieldGeometry.HardnessEndOfLineCubicalEmbedding

/-!
# Fixed finite template of the actual patched six-route field

This file gives the complete uniform source formula. The template is fixed;
source dimensions appear only as unary indices and explicit coordinate-fold
bounds. Register 0 holds the output coordinate, and every nested fold uses
its supplied fresh register. Pointer calls use the actual P/S table tags and
actual output indices. All weak shell comparisons, source corner guards,
route order and the original lower cut are retained literally.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization
open Complexity Complexity.Tactic.PolyTime

abbrev Scalar := ℕ → Term
abbrev Vector := ℕ → Index → Term

def nat (n : ℕ) : Index := .literal n
def n : Index := .bits
def D : Index := .add (.mul (nat 3) n) (nat 1)

def c (q : ℚ) : Scalar := fun _ => .literal q

def add (a b : Term) : Term := .binary .add a b
def sub (a b : Term) : Term := .binary .sub a b
def mul (a b : Term) : Term := .binary .mul a b
def div (a b : Term) : Term := .binary .div a b
def maximum (a b : Term) : Term := .binary .maximum a b
def minimum (a b : Term) : Term := .binary .minimum a b
def leq (a b : Term) : Term := .binary .leq a b
def less (a b : Term) : Term := .binary .less a b
def equal (a b : Term) : Term := .binary .equal a b

def boolFlag (a : Term) : Term := .select a (.literal 1) (.literal 0)
def boolNot (a : Term) : Term := equal a (.literal 0)
def boolAnd (a b : Term) : Term := .select a b (.literal 0)
def sameBit (a b : Term) : Term := equal (boolFlag a) (boolFlag b)
def bit (a : Term) : Term := .select a (.literal (3 / 4)) (.literal (1 / 4))
def abs (a : Term) : Term := maximum a (.negate a)
def clip (a : Term) : Term := maximum (.literal 0) (minimum a (.literal 1))

def selectVector (condition : Scalar) (a b : Vector) : Vector :=
  fun depth i => .select (condition depth) (a depth i) (b depth i)

def scaled (a : Scalar) (v : Vector) : Vector := fun depth i => mul (a depth) (v depth i)

def blend (a : Scalar) (v : Vector) (b : Scalar) (w : Vector) : Vector :=
  fun depth i => add (mul (a depth) (v depth i)) (mul (b depth) (w depth i))

def difference (a b : Vector) : Vector := fun depth i => sub (b depth i) (a depth i)

def dot (dimension : Index) (a b : Vector) : Scalar := fun depth =>
  .fold .add 0 dimension depth (mul (a (depth + 1) (.variable depth)) (b (depth + 1) (.variable depth)))

def squareNorm (dimension : Index) (a : Vector) : Scalar := dot dimension a a

def all (dimension : Index) (f : Vector) : Scalar := fun depth =>
  .andFold dimension depth (f (depth + 1) (.variable depth))

def equalNode (u v : Vector) : Scalar := all n (fun depth i => sameBit (u depth i) (v depth i))
def equalVector (u v : Vector) : Scalar := all D (fun depth i => equal (u depth i) (v depth i))

def lineParameter (start finish x : Vector) : Scalar := fun depth =>
  div (dot D (difference start finish) (difference start x) depth)
    (squareNorm D (difference start finish) depth)

def projectionNormal (start finish x : Vector) : Vector :=
  difference x (fun depth i => add (start depth i)
    (mul (lineParameter start finish x depth) (sub (finish depth i) (start depth i))))

def radiusParameter (normal : Vector) (h : Scalar) : Scalar := fun depth =>
  div (squareNorm D normal depth) (mul (h depth) (h depth))

def profile (tangent normal «def» : Vector) (h : Scalar) : Vector :=
  let q := radiusParameter normal h
  let radial := scaled (fun depth => div (.literal 1) (h depth)) normal
  selectVector (fun depth => leq (q depth) (.literal 1))
    (blend (fun depth => sub (.literal 1) (q depth)) tangent q radial)
    (selectVector (fun depth => leq (q depth) (.literal 4))
      (blend (fun depth => div (sub (.literal 4) (q depth)) (.literal 3)) radial
        (fun depth => div (sub (q depth) (.literal 1)) (.literal 3)) (scaled (c (-1)) tangent))
      (selectVector (fun depth => leq (q depth) (.literal 9))
        (blend (fun depth => div (sub (.literal 9) (q depth)) (.literal 5)) (scaled (c (-1)) tangent)
          (fun depth => div (sub (q depth) (.literal 4)) (.literal 5)) «def») «def»))

def point : Vector := fun _ i => .coordinate i

def source : Vector := fun _ i => .sourceBit i

def default : Vector := fun _ i => .ifIndex (.equal i (nat 0)) (.literal (-1 / 2)) (.literal 0)
def heightUnit : Vector := fun _ i => .ifIndex (.equal i (nat 0)) (.literal 1) (.literal 0)
def entranceTangent : Vector := fun _ i => .ifIndex (.equal i (nat 0)) (.literal (3 / 4)) (.literal 0)
def speed : Scalar := fun _ => .natural D

def bodyIndex (block i : Index) : Index := .add (.add (nat 1) (.mul block n)) i

def body (x : Vector) (block : Index) : Vector := fun depth i => x depth (bodyIndex block i)

def flattenBody (height : Scalar) (v : Index → Vector) : Vector := fun depth i =>
  .ifIndex (.equal i (nat 0)) (height depth)
    (v (.div (.sub i (nat 1)) n) depth (.mod (.sub i (nat 1)) n))

def startBody (u v : Vector) : Phase → Index → Vector
  | .first, _ => fun depth i => bit (u depth i)
  | .middle, block => fun depth i => .ifIndex (.equal block (nat 2)) (bit (v depth i)) (bit (u depth i))
  | .last, block => fun depth i => .ifIndex (.equal block (nat 0)) (bit (u depth i)) (bit (v depth i))

def finishBody (u v : Vector) : Phase → Index → Vector
  | .first, block => fun depth i => .ifIndex (.equal block (nat 2)) (bit (v depth i)) (bit (u depth i))
  | .middle, block => fun depth i => .ifIndex (.equal block (nat 0)) (bit (u depth i)) (bit (v depth i))
  | .last, _ => fun depth i => bit (v depth i)

def start (u v : Vector) (phase : Phase) : Vector := flattenBody (c (3 / 4)) (startBody u v phase)
def finish (u v : Vector) (phase : Phase) : Vector := flattenBody (c (3 / 4)) (finishBody u v phase)
def tangent (u v : Vector) (phase : Phase) : Vector := difference (start u v phase) (finish u v phase)

def parameter (u v : Vector) (phase : Phase) (x : Vector) : Scalar :=
  lineParameter (start u v phase) (finish u v phase) x

def straight (u v : Vector) (phase : Phase) (x : Vector) (h : Scalar) : Vector :=
  profile (scaled (fun depth => div (speed depth) (squareNorm D (tangent u v phase) depth))
    (tangent u v phase)) (projectionNormal (start u v phase) (finish u v phase) x) default h

def relativeParameter (vertex direction x : Vector) : Scalar := fun depth =>
  div (dot D direction (difference vertex x) depth) (squareNorm D direction depth)

def incomingOffset (vertex incoming x : Vector) (H : Scalar) : Scalar := fun depth =>
  add (relativeParameter vertex incoming x depth) (H depth)

def outgoingOffset (vertex outgoing x : Vector) (H : Scalar) : Scalar := fun depth =>
  sub (H depth) (relativeParameter vertex outgoing x depth)

def alpha (vertex incoming outgoing x : Vector) (H : Scalar) : Scalar := fun depth =>
  div (outgoingOffset vertex outgoing x H depth)
    (add (incomingOffset vertex incoming x H depth) (outgoingOffset vertex outgoing x H depth))

def cornerPoint (vertex incoming outgoing x : Vector) (H : Scalar) : Vector :=
  let a := alpha vertex incoming outgoing x H
  fun depth i => add (sub (vertex depth i) (mul (mul (H depth) (a depth)) (incoming depth i)))
    (mul (mul (H depth) (sub (.literal 1) (a depth))) (outgoing depth i))

def cornerVelocity (vertex incoming outgoing x : Vector) (H s : Scalar) : Vector :=
  let a := alpha vertex incoming outgoing x H
  blend (fun depth => div (mul (s depth) (a depth)) (squareNorm D incoming depth)) incoming
    (fun depth => div (mul (s depth) (sub (.literal 1) (a depth))) (squareNorm D outgoing depth)) outgoing

def guardedCorner (vertex incoming outgoing x «def» : Vector) (H h s : Scalar) : Vector :=
  selectVector (fun depth => less (.literal 0)
    (add (incomingOffset vertex incoming x H depth) (outgoingOffset vertex outgoing x H depth)))
    (profile (cornerVelocity vertex incoming outgoing x H s) (difference x (cornerPoint vertex incoming outgoing x H)) «def» h) «def»

def corner (vertex : Vector) (u v u' v' : Vector) (phase phase' : Phase)
    (x : Vector) (H h : Scalar) : Vector :=
  guardedCorner vertex (tangent u v phase) (tangent u' v' phase') x default H h speed

def taper (straight «def» : Vector) (H d : Scalar) : Vector :=
  let a : Scalar := fun depth => clip (div (add (d depth) (H depth)) (mul (.literal 2) (H depth)))
  blend a straight (fun depth => sub (.literal 1) (a depth)) «def»

def startCap (u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  taper (straight u v phase x h) default H (parameter u v phase x)

def finishCap (u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  taper (straight u v phase x h) default H (fun depth => sub (.literal 1) (parameter u v phase x depth))

def pointer (pred : Bool) (u : Vector) : Vector := fun depth i =>
  .pointer pred i depth (u (depth + 1) (.variable depth))

def edge (u v : Vector) : Scalar := fun depth =>
  boolAnd (equalNode (pointer false u) v depth)
    (boolAnd (equalNode (pointer true v) u depth) (boolNot (equalNode u v depth)))

def hasIncoming (u : Vector) : Scalar := edge (pointer true u) u
def hasOutgoing (u : Vector) : Scalar := edge u (pointer false u)

def startRoutine (u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  match phase with
  | .first => selectVector (hasIncoming u)
      (corner (start u v .first) (pointer true u) u u v .last .first x H h) (startCap u v .first x H h)
  | .middle => corner (start u v .middle) u v u v .first .middle x H h
  | .last => corner (start u v .last) u v u v .middle .last x H h

def finishRoutine (u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  match phase with
  | .first => corner (finish u v .first) u v u v .first .middle x H h
  | .middle => corner (finish u v .middle) u v u v .middle .last x H h
  | .last => selectVector (hasOutgoing v)
      (corner (finish u v .last) u v v (pointer false v) .last .first x H h) (finishCap u v .last x H h)

def ordinaryPhaseField (u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  let t := parameter u v phase x
  selectVector (fun depth => less (t depth) (H depth)) (startRoutine u v phase x H h)
    (selectVector (fun depth => less (sub (.literal 1) (H depth)) (t depth))
      (finishRoutine u v phase x H h) (straight u v phase x h))

def entranceStart (source : Vector) : Vector := flattenBody (c 0) (fun _ depth i => bit (source depth i))
def entranceFinish (source : Vector) : Vector := flattenBody (c (3 / 4)) (fun _ depth i => bit (source depth i))

def entranceCorner (source target : Vector) (x : Vector) (H h : Scalar) : Vector :=
  guardedCorner (entranceFinish source) entranceTangent (tangent source target .first) x default H h speed

def phaseField (source u v : Vector) (phase : Phase) (x : Vector) (H h : Scalar) : Vector :=
  match phase with
  | .first => selectVector (fun depth => boolAnd (equalNode u source depth)
      (less (parameter u v .first x depth) (H depth)))
      (entranceCorner source v x H h) (ordinaryPhaseField u v .first x H h)
  | _ => ordinaryPhaseField u v phase x H h

def inPiece (u v : Vector) (phase : Phase) (x : Vector) (H : Scalar) : Scalar :=
  let before : Scalar := match phase with
    | .first => fun depth => .select (hasIncoming u depth)
        (leq (.literal 0) (incomingOffset (start u v .first) (tangent (pointer true u) u .last) x H depth)) (.literal 1)
    | .middle => fun depth => leq (.literal 0) (incomingOffset (start u v .middle) (tangent u v .first) x H depth)
    | .last => fun depth => leq (.literal 0) (incomingOffset (start u v .last) (tangent u v .middle) x H depth)
  let after : Scalar := match phase with
    | .first => fun depth => leq (.literal 0) (outgoingOffset (finish u v .first) (tangent u v .middle) x H depth)
    | .middle => fun depth => leq (.literal 0) (outgoingOffset (finish u v .middle) (tangent u v .last) x H depth)
    | .last => fun depth => .select (hasOutgoing v depth)
        (leq (.literal 0) (outgoingOffset (finish u v .last) (tangent v (pointer false v) .first) x H depth)) (.literal 1)
  let t := parameter u v phase x
  fun depth => .select (less (t depth) (H depth)) (before depth)
    (.select (less (sub (.literal 1) (H depth)) (t depth)) (after depth) (.literal 1))

def radialCoefficient (q : Scalar) : Scalar := fun depth =>
  .select (leq (q depth) (.literal 1)) (q depth)
    (.select (leq (q depth) (.literal 4)) (div (sub (.literal 4) (q depth)) (.literal 3)) (.literal 0))

def heightCoefficient (V q : Scalar) : Scalar := fun depth =>
  .select (leq (q depth) (.literal 1)) (mul (sub (.literal 1) (q depth)) (V depth))
    (.select (leq (q depth) (.literal 4))
      (mul (.negate (div (sub (q depth) (.literal 1)) (.literal 3))) (V depth))
      (.select (leq (q depth) (.literal 9))
        (sub (mul (.negate (div (sub (.literal 9) (q depth)) (.literal 5))) (V depth))
          (div (sub (q depth) (.literal 4)) (.literal 10))) (.literal (-1 / 2))))

def entrancePatch (source x : Vector) (h : Scalar) : Vector :=
  let V : Scalar := fun depth => mul (.literal (4 / 3)) (speed depth)
  let normal := projectionNormal (entranceStart source) (entranceFinish source) x
  let q := radiusParameter normal h
  let β : Scalar := fun depth => clip (sub (.literal 1) (mul (.literal 4) (x depth (nat 0))))
  blend (fun depth => add (radialCoefficient q depth) (β depth))
    (scaled (fun depth => div (.literal 1) (h depth)) normal)
    (fun depth => add (heightCoefficient V q depth) (mul (β depth) (add (V depth) (.literal (1 / 2))))) heightUnit

def coordinateLower (a b x r : Term) : Term :=
  .select (sameBit a b) (.literal 0)
    (.select b (mul (.literal 2) (sub (sub x (.literal (1 / 4))) r))
      (mul (.literal 2) (sub (sub (.literal (3 / 4)) x) r)))

def coordinateUpper (a b x r : Term) : Term :=
  .select (sameBit a b) (.literal 1)
    (.select b (mul (.literal 2) (add (sub x (.literal (1 / 4))) r))
      (mul (.literal 2) (add (sub (.literal (3 / 4)) x) r)))

def movingBlock : Phase → ℕ | .first => 2 | .middle => 1 | .last => 0

def lower (u v : Vector) (phase : Phase) (x : Vector) (r : Scalar) : Scalar := fun depth =>
  .fold .maximum 0 n depth (coordinateLower (u (depth + 1) (.variable depth))
    (v (depth + 1) (.variable depth)) (body x (nat (movingBlock phase)) (depth + 1) (.variable depth)) (r (depth + 1)))

def upper (u v : Vector) (phase : Phase) (x : Vector) (r : Scalar) : Scalar := fun depth =>
  .fold .minimum 1 n depth (coordinateUpper (u (depth + 1) (.variable depth))
    (v (depth + 1) (.variable depth)) (body x (nat (movingBlock phase)) (depth + 1) (.variable depth)) (r (depth + 1)))

def fixedFits (u v : Vector) (phase : Phase) (x : Vector) (r : Scalar) : Scalar :=
  all (.mul (nat 3) n) (fun depth j =>
    let block := Index.div j n
    let i := Index.mod j n
    .ifIndex (.equal block (nat (movingBlock phase))) (.literal 1)
      (leq (abs (sub (body x block depth i) (startBody u v phase block depth i))) (r depth)))

def constantFits (u v : Vector) (phase : Phase) (x : Vector) (r : Scalar) : Scalar :=
  all n (fun depth i => .select (sameBit (u depth i) (v depth i))
    (leq (abs (sub (body x (nat (movingBlock phase)) depth i) (bit (u depth i)))) (r depth)) (.literal 1))

def tubeTest (u v : Vector) (phase : Phase) (x : Vector) (r : Scalar) : Scalar := fun depth =>
  boolAnd (fixedFits u v phase x r depth)
    (boolAnd (constantFits u v phase x r depth) (leq (lower u v phase x r depth) (upper u v phase x r depth)))

def roundedBlock (x : Vector) : Vector := fun depth i => less (.literal (1 / 2)) (x depth i)

abbrev Route := (Vector × Vector) × Phase

def candidates (x : Vector) : List Route :=
  let u := roundedBlock (body x (nat 0))
  let v := roundedBlock (body x (nat 2))
  [(u, pointer false u), (pointer true v, v)].flatMap
    (fun edge => [Phase.first, Phase.middle, Phase.last].map (fun phase => (edge, phase)))

def active (source x : Vector) (H h : Scalar) (route : Route) : Scalar := fun depth =>
  boolAnd (inPiece route.1.1 route.1.2 route.2 x H depth)
    (boolNot (equalVector (phaseField source route.1.1 route.1.2 route.2 x H h) default depth))

def keep (source x : Vector) (H h : Scalar) (route : Route) : Scalar :=
  let r : Scalar := fun depth => add (div (H depth) (.literal 2)) (mul (.literal 3) (h depth))
  fun depth => boolAnd (boolAnd (edge route.1.1 route.1.2 depth)
    (tubeTest route.1.1 route.1.2 route.2 x r depth)) (active source x H h route depth)

def upperField (source x : Vector) (H h : Scalar) : Vector :=
  (candidates x).foldr (fun route fallback => selectVector (keep source x H h route)
    (phaseField source route.1.1 route.1.2 route.2 x H h) fallback) default

def field (source x : Vector) (H h : Scalar) : Vector :=
  selectVector (fun depth => leq (x depth (nat 0)) (mul (.literal (3 / 4)) (sub (.literal 1) (H depth))))
    (entrancePatch source x h) (upperField source x H h)

/-- This finite syntax is independent of every input dimension and circuit.
Register zero is the actual output coordinate; nested loops start at one. -/
def labelTerm : Term := leq (.literal 0) (field source point (c (1 / 100)) (c (1 / 10000)) 1 (.variable 0))

def contextProgram : UniformTemplate.Word → UniformTemplate.Word :=
  UniformRationalPostorder.collect (fun u => labelTerm.compile (UniformTemplate.bind 0 u))
    Term.inputCount Term.arity Term.inputCount

def sourceProgram (z : UniformTemplate.Word) : UniformTemplate.Word := contextProgram (UniformTemplate.initial z)

/-- Actual all-word FP for the complete literal field Program constructor. -/
theorem sourceProgram_mem_FP : sourceProgram ∈ FP := by
  have hChild : (fun u => labelTerm.compile (UniformTemplate.bind 0 u)) ∈ FP :=
    mem_FP_comp (UniformTemplate.bind_mem_FP 0) labelTerm.compile_mem_FP
  have hContext := UniformRationalPostorder.collect_mem_FP hChild
    Term.inputCount_unary Term.arity_unary Term.inputCount_unary
  exact mem_FP_comp UniformTemplate.initial_mem_FP hContext

/-- Both retained source and actual emitted Program are available to the
subsequent uniform bit-blaster controller, in the shared public FP class. -/
theorem retained_sourceProgram_mem_FP : (fun z => pair z (sourceProgram z)) ∈ FP :=
  mem_FP_pair id_mem_FP sourceProgram_mem_FP

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
