import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformGeometryModels

/-!
# Compositional local-field syntax equality for the uniform source

These models use the already constructed coordinate-fold and pointer models.
The original profile branches and the original guarded corner/cap formulas
are identified expression by expression.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp k : ℕ}
variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

theorem squareNorm_model (dimension : Index) (hDim : ∀ environment, dimension.evalData N gs gp environment = k)
    {v : Vector} {ev : Fin k → Expression (3 * N + 1)} (hv : VectorModel C source k v ev) :
    ScalarModel C source (squareNorm dimension v) (FieldProgram.squareNorm ev) :=
  dot_model C source dimension hDim hv hv

theorem lineParameter_model {a b x : Vector} {ea eb ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (ha : VectorModel C source (3 * N + 1) a ea) (hb : VectorModel C source (3 * N + 1) b eb)
    (hx : VectorModel C source (3 * N + 1) x ex) :
    ScalarModel C source (lineParameter a b x) (FieldProgram.lineParameter ea eb ex) := by
  have hDim : ∀ environment, D.evalData N gs gp environment = 3 * N + 1 := by intro; rfl
  have hDot := dot_model C source D hDim (difference_model C source ha hb) (difference_model C source ha hx)
  have hNorm := squareNorm_model C source D hDim (difference_model C source ha hb)
  exact scalarBinary_model C source .div hDot hNorm

theorem projectionNormal_model {a b x : Vector} {ea eb ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (ha : VectorModel C source (3 * N + 1) a ea) (hb : VectorModel C source (3 * N + 1) b eb)
    (hx : VectorModel C source (3 * N + 1) x ex) :
    VectorModel C source (3 * N + 1) (projectionNormal a b x) (FieldProgram.projectionNormal ea eb ex) := by
  have hParameter := lineParameter_model C source ha hb hx
  exact difference_model C source hx
    (vectorBinary_model C source .add ha
      (scaled_model C source hParameter (difference_model C source ha hb)))

theorem radiusParameter_model {normal : Vector} {h : Scalar}
    {en : Fin (3 * N + 1) → Expression (3 * N + 1)} {eh : Expression (3 * N + 1)}
    (hn : VectorModel C source (3 * N + 1) normal en) (hh : ScalarModel C source h eh) :
    ScalarModel C source (radiusParameter normal h) (FieldProgram.radiusParameter en eh) := by
  have hNorm := squareNorm_model C source D (by intro; rfl) hn
  exact scalarBinary_model C source .div hNorm (scalarBinary_model C source .mul hh hh)

theorem profile_model {tangent normal fallback : Vector} {h : Scalar}
    {et en ed : Fin (3 * N + 1) → Expression (3 * N + 1)} {eh : Expression (3 * N + 1)}
    (ht : VectorModel C source (3 * N + 1) tangent et)
    (hn : VectorModel C source (3 * N + 1) normal en)
    (hd : VectorModel C source (3 * N + 1) fallback ed) (hh : ScalarModel C source h eh) :
    VectorModel C source (3 * N + 1) (profile tangent normal fallback h) (FieldProgram.profile et en ed eh) := by
  have hQ := radiusParameter_model C source hn hh
  have hOne := constant_model C source 1
  have hThree := constant_model C source 3
  have hFour := constant_model C source 4
  have hFive := constant_model C source 5
  have hNine := constant_model C source 9
  have hRadial := scaled_model C source (scalarBinary_model C source .div hOne hh) hn
  have hReverse := scaled_model C source (constant_model C source (-1)) ht
  have hTotal := blend_model C source (scalarBinary_model C source .sub hOne hQ) hQ ht hRadial
  have hMiddle := blend_model C source
    (scalarBinary_model C source .div (scalarBinary_model C source .sub hFour hQ) hThree)
    (scalarBinary_model C source .div (scalarBinary_model C source .sub hQ hOne) hThree)
    hRadial hReverse
  have hOuter := blend_model C source
    (scalarBinary_model C source .div (scalarBinary_model C source .sub hNine hQ) hFive)
    (scalarBinary_model C source .div (scalarBinary_model C source .sub hQ hFour) hFive)
    hReverse hd
  exact selectVector_model C source (scalarBinary_model C source .leq hQ hOne) hTotal
    (selectVector_model C source (scalarBinary_model C source .leq hQ hFour) hMiddle
      (selectVector_model C source (scalarBinary_model C source .leq hQ hNine) hOuter hd))

theorem parameter_model {u v x : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (phase : Phase) :
    ScalarModel C source (parameter u v phase x) (FieldProgram.parameter eu ev phase ex) :=
  lineParameter_model C source (start_model C source hu hv phase) (finish_model C source hu hv phase) hx

theorem straight_model {u v x : Vector} {h : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eh : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hh : ScalarModel C source h eh) (phase : Phase) :
    VectorModel C source (3 * N + 1) (straight u v phase x h) (FieldProgram.straight eu ev phase ex eh) := by
  have ht := tangent_model C source hu hv phase
  have hNorm := squareNorm_model C source D (by intro; rfl) ht
  have hNormal := projectionNormal_model C source (start_model C source hu hv phase)
    (finish_model C source hu hv phase) hx
  exact profile_model C source
    (scaled_model C source (scalarBinary_model C source .div (speed_model C source) hNorm) ht)
    hNormal (default_model C source) hh

theorem relativeParameter_model {vertex direction x : Vector}
    {ev ed ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hd : VectorModel C source (3 * N + 1) direction ed)
    (hx : VectorModel C source (3 * N + 1) x ex) :
    ScalarModel C source (relativeParameter vertex direction x) (FieldProgram.relativeParameter ev ed ex) := by
  have hDot := dot_model C source D (by intro; rfl) hd (difference_model C source hv hx)
  have hNorm := squareNorm_model C source D (by intro; rfl) hd
  exact scalarBinary_model C source .div hDot hNorm

theorem incomingOffset_model {vertex incoming x : Vector} {H : Scalar}
    {ev ei ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hi : VectorModel C source (3 * N + 1) incoming ei)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH) :
    ScalarModel C source (incomingOffset vertex incoming x H) (FieldProgram.incomingOffset ev ei ex eH) :=
  scalarBinary_model C source .add (relativeParameter_model C source hv hi hx) hH

theorem outgoingOffset_model {vertex outgoing x : Vector} {H : Scalar}
    {ev eo ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (ho : VectorModel C source (3 * N + 1) outgoing eo)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH) :
    ScalarModel C source (outgoingOffset vertex outgoing x H) (FieldProgram.outgoingOffset ev eo ex eH) :=
  scalarBinary_model C source .sub hH (relativeParameter_model C source hv ho hx)

theorem alpha_model {vertex incoming outgoing x : Vector} {H : Scalar}
    {ev ei eo ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hi : VectorModel C source (3 * N + 1) incoming ei)
    (ho : VectorModel C source (3 * N + 1) outgoing eo) (hx : VectorModel C source (3 * N + 1) x ex)
    (hH : ScalarModel C source H eH) :
    ScalarModel C source (alpha vertex incoming outgoing x H) (FieldProgram.alpha ev ei eo ex eH) := by
  have hIn := incomingOffset_model C source hv hi hx hH
  have hOut := outgoingOffset_model C source hv ho hx hH
  exact scalarBinary_model C source .div hOut (scalarBinary_model C source .add hIn hOut)

theorem cornerPoint_model {vertex incoming outgoing x : Vector} {H : Scalar}
    {ev ei eo ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hi : VectorModel C source (3 * N + 1) incoming ei)
    (ho : VectorModel C source (3 * N + 1) outgoing eo) (hx : VectorModel C source (3 * N + 1) x ex)
    (hH : ScalarModel C source H eH) :
    VectorModel C source (3 * N + 1) (cornerPoint vertex incoming outgoing x H) (FieldProgram.cornerPoint ev ei eo ex eH) := by
  have ha := alpha_model C source hv hi ho hx hH
  have hRest := scalarBinary_model C source .sub (constant_model C source 1) ha
  exact vectorBinary_model C source .add
    (vectorBinary_model C source .sub hv
      (scaled_model C source (scalarBinary_model C source .mul hH ha) hi))
    (scaled_model C source (scalarBinary_model C source .mul hH hRest) ho)

theorem cornerVelocity_model {vertex incoming outgoing x : Vector} {H s : Scalar}
    {ev ei eo ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH es : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hi : VectorModel C source (3 * N + 1) incoming ei)
    (ho : VectorModel C source (3 * N + 1) outgoing eo) (hx : VectorModel C source (3 * N + 1) x ex)
    (hH : ScalarModel C source H eH) (hs : ScalarModel C source s es) :
    VectorModel C source (3 * N + 1) (cornerVelocity vertex incoming outgoing x H s)
      (FieldProgram.cornerVelocity ev ei eo ex eH es) := by
  have ha := alpha_model C source hv hi ho hx hH
  have hIn := squareNorm_model C source D (by intro; rfl) hi
  have hOut := squareNorm_model C source D (by intro; rfl) ho
  have hRest := scalarBinary_model C source .sub (constant_model C source 1) ha
  exact blend_model C source
    (scalarBinary_model C source .div (scalarBinary_model C source .mul hs ha) hIn)
    (scalarBinary_model C source .div (scalarBinary_model C source .mul hs hRest) hOut) hi ho

theorem guardedCorner_model {vertex incoming outgoing x fallback : Vector} {H h s : Scalar}
    {ev ei eo ex ed : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH eh es : Expression (3 * N + 1)}
    (hv : VectorModel C source (3 * N + 1) vertex ev) (hi : VectorModel C source (3 * N + 1) incoming ei)
    (ho : VectorModel C source (3 * N + 1) outgoing eo) (hx : VectorModel C source (3 * N + 1) x ex)
    (hd : VectorModel C source (3 * N + 1) fallback ed) (hH : ScalarModel C source H eH)
    (hh : ScalarModel C source h eh) (hs : ScalarModel C source s es) :
    VectorModel C source (3 * N + 1) (guardedCorner vertex incoming outgoing x fallback H h s)
      (FieldProgram.guardedCorner ev ei eo ex ed eH eh es) := by
  have hIn := incomingOffset_model C source hv hi hx hH
  have hOut := outgoingOffset_model C source hv ho hx hH
  have hVelocity := cornerVelocity_model C source hv hi ho hx hH hs
  have hPoint := cornerPoint_model C source hv hi ho hx hH
  have hProfile := profile_model C source hVelocity (difference_model C source hx hPoint) hd hh
  have hCondition := scalarBinary_model C source .less (constant_model C source 0)
    (scalarBinary_model C source .add hIn hOut)
  exact selectVector_model C source hCondition hProfile hd

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
