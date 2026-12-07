import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformRouteModels
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgram

/-!
# Exact finite wedge and tube-test syntax models

The arithmetic finite folds retain their actual seed and coordinate order.
The only static cases inspect the literal coordinate block; all rational
comparisons remain real instructions in the emitted Program.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp k : ℕ}
variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

local macro "guard_model" : tactic => `(tactic|
  (try simp only [add, sub, mul, div, leq, less, equal, maximum, minimum,
      boolFlag, boolNot, boolAnd, FieldProgram.boolFlag, FieldProgram.boolNot, FieldProgram.boolAnd] at *
   aesop (add safe apply [constant_model, scalarBinary_model, scalarNegate_model,
     scalarSelect_model, vectorConstant_model, vectorOfScalar_model, vectorBinary_model,
     vectorSelect_model, difference_model, scaled_model, blend_model, selectVector_model,
     point_model, source_model, default_model, heightUnit_model, entranceTangent_model,
     speed_model, start_model, finish_model, tangent_model, pointer_model,
     parameter_model, relativeParameter_model, incomingOffset_model, outgoingOffset_model,
     equalNode_model, equalVector_model, edge_model, hasIncoming_model, hasOutgoing_model])
     (add simp [Binary.expression])))

theorem component_model {v : Vector} {ev : Fin k → Expression (3 * N + 1)}
    (hv : VectorModel C source k v ev) (i : Fin k) :
    ScalarModel C source (fun depth => v depth (nat i.val)) (ev i) where
  valid := by intro depth environment; exact hv.valid _ _ _ (by simpa [nat, Index.evalData] using i.isLt)
  expression_eq := by
    intro depth environment
    simpa [nat, Index.evalData] using
      hv.expression_eq depth environment (nat i.val) (by simpa [nat, Index.evalData] using i.isLt)

theorem vectorNegate_model {v : Vector} {ev : Fin k → Expression (3 * N + 1)}
    (hv : VectorModel C source k v ev) :
    VectorModel C source k (fun depth i => .negate (v depth i)) (fun i => .negate (ev i)) where
  valid := by intros; exact hv.valid _ _ _ (by assumption)
  expression_eq := by intros; simp [Term.expression, hv.expression_eq _ _ _ (by assumption)]

theorem finiteFold_model (op : Binary) (q : ℚ) (dimension : Index)
    (hDim : ∀ environment, dimension.evalData N gs gp environment = k)
    {v : Vector} {ev : Fin k → Expression (3 * N + 1)} (hv : VectorModel C source k v ev) :
    ScalarModel C source (fun depth => .fold op q dimension depth (v (depth + 1) (.variable depth)))
      ((List.ofFn ev).foldr op.expression (.literal q)) where
  valid := by
    intro depth environment i
    exact hv.valid (depth + 1) (Function.update environment depth i.val) (.variable depth)
      (by simpa [Index.evalData, hDim] using i.isLt)
  expression_eq := by
    intro depth environment
    simp only [Term.expression, hDim]
    congr 1
    apply congrArg List.ofFn
    funext i
    simpa [Index.evalData] using hv.expression_eq (depth + 1)
      (Function.update environment depth i.val) (.variable depth) (by simpa [Index.evalData] using i.isLt)

theorem inPiece_model {u v x : Vector} {H : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {eH : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hH : ScalarModel C source H eH) (phase : Phase) :
    ScalarModel C source (inPiece u v phase x H) (FieldProgram.inPiece C eu ev phase ex eH) := by
  have h0 := constant_model C source 0
  have h1 := constant_model C source 1
  have hParameter := parameter_model C source hu hv hx phase
  have hBefore := scalarBinary_model C source .less hParameter hH
  have hRemaining := scalarBinary_model C source .sub h1 hH
  have hAfter := scalarBinary_model C source .less hRemaining hParameter
  have finishBranch := fun {a b ea eb} (ha : ScalarModel C source a ea)
      (hb : ScalarModel C source b eb) =>
    scalarSelect_model C source hBefore ha (scalarSelect_model C source hAfter hb h1)
  cases phase with
  | first =>
      exact finishBranch (scalarSelect_model C source (hasIncoming_model C source hu)
        (scalarBinary_model C source .leq h0 (incomingOffset_model C source
          (start_model C source hu hv .first)
          (tangent_model C source (pointer_model C source true hu) hu .last) hx hH)) h1)
        (scalarBinary_model C source .leq h0 (outgoingOffset_model C source
          (finish_model C source hu hv .first) (tangent_model C source hu hv .middle) hx hH))
  | middle =>
      exact finishBranch (scalarBinary_model C source .leq h0 (incomingOffset_model C source
        (start_model C source hu hv .middle) (tangent_model C source hu hv .first) hx hH))
        (scalarBinary_model C source .leq h0 (outgoingOffset_model C source
          (finish_model C source hu hv .middle) (tangent_model C source hu hv .last) hx hH))
  | last =>
      exact finishBranch (scalarBinary_model C source .leq h0 (incomingOffset_model C source
        (start_model C source hu hv .last) (tangent_model C source hu hv .middle) hx hH))
        (scalarSelect_model C source (hasOutgoing_model C source hv)
          (scalarBinary_model C source .leq h0 (outgoingOffset_model C source
            (finish_model C source hu hv .last)
            (tangent_model C source hv (pointer_model C source false hv) .first) hx hH)) h1)

theorem coordinateLower_model {u v x : Vector} {r : Scalar}
    {eu ev ex : Fin k → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source k u eu) (hv : VectorModel C source k v ev)
    (hx : VectorModel C source k x ex) (hr : ScalarModel C source r er) :
    VectorModel C source k (fun depth i => coordinateLower (u depth i) (v depth i) (x depth i) (r depth))
      (fun i => FieldProgram.coordinateLower (eu i) (ev i) (ex i) er) := by
  unfold coordinateLower FieldProgram.coordinateLower sameBit FieldProgram.sameBit
  guard_model

theorem coordinateUpper_model {u v x : Vector} {r : Scalar}
    {eu ev ex : Fin k → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source k u eu) (hv : VectorModel C source k v ev)
    (hx : VectorModel C source k x ex) (hr : ScalarModel C source r er) :
    VectorModel C source k (fun depth i => coordinateUpper (u depth i) (v depth i) (x depth i) (r depth))
      (fun i => FieldProgram.coordinateUpper (eu i) (ev i) (ex i) er) := by
  unfold coordinateUpper FieldProgram.coordinateUpper sameBit FieldProgram.sameBit
  guard_model

@[simp] theorem movingBlock_value (phase : Phase) : movingBlock phase = (RationalTube.movingBlock phase).val := by
  cases phase <;> rfl

theorem lower_model {u v x : Vector} {r : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hr : ScalarModel C source r er) (phase : Phase) :
    ScalarModel C source (lower u v phase x r) (FieldProgram.lower eu ev phase ex er) := by
  have hBody := body_model C source hx (RationalTube.movingBlock phase)
  rw [← movingBlock_value phase] at hBody
  unfold lower FieldProgram.lower
  simpa only [Binary.expression] using finiteFold_model C source .maximum 0 n
    (by intro; rfl) (coordinateLower_model C source hu hv hBody hr)

theorem upper_model {u v x : Vector} {r : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hr : ScalarModel C source r er) (phase : Phase) :
    ScalarModel C source (upper u v phase x r) (FieldProgram.upper eu ev phase ex er) := by
  have hBody := body_model C source hx (RationalTube.movingBlock phase)
  rw [← movingBlock_value phase] at hBody
  unfold upper FieldProgram.upper
  simpa only [Binary.expression] using finiteFold_model C source .minimum 1 n
    (by intro; rfl) (coordinateUpper_model C source hu hv hBody hr)

theorem constantFits_model {u v x : Vector} {r : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hr : ScalarModel C source r er) (phase : Phase) :
    ScalarModel C source (constantFits u v phase x r) (FieldProgram.constantFits eu ev phase ex er) := by
  have hBody := body_model C source hx (RationalTube.movingBlock phase)
  unfold constantFits FieldProgram.constantFits
  apply all_model C source n (by intro; rfl)
  unfold sameBit FieldProgram.sameBit abs FieldProgram.abs bit FieldProgram.bit
  have hBit := vectorSelect_model C source hu
    (vectorConstant_model C source (k := N) (3 / 4)) (vectorConstant_model C source (k := N) (1 / 4))
  have hSub := vectorBinary_model C source .sub hBody hBit
  have hNegative := vectorNegate_model C source hSub
  guard_model

theorem fixedFits_model {u v x : Vector} {r : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hr : ScalarModel C source r er) (phase : Phase) :
    ScalarModel C source (fixedFits u v phase x r) (FieldProgram.fixedFits eu ev phase ex er) := by
  have hStart := startBody_model C source hu hv phase
  have hIndex (environment : ℕ → ℕ) (index : Index) :
      (bodyIndex (.div index n) (.mod index n)).evalData N gs gp environment =
        1 + index.evalData N gs gp environment := by
    let j := index.evalData N gs gp environment
    change 1 + j / N * N + j % N = 1 + j
    rw [Nat.mul_comm (j / N) N]
    have hDivision := Nat.mod_add_div j N
    omega
  unfold fixedFits FieldProgram.fixedFits
  apply all_model C source (.mul (nat 3) n) (by intro; rfl)
  constructor
  · intro depth environment index hi
    let j := index.evalData N gs gp environment
    have hN : 0 < N := by change j < 3 * N at hi; omega
    have hb : j / N < 3 := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hi)
    have hg : j % N < N := Nat.mod_lt _ hN
    have hX := hx.valid depth environment (bodyIndex (.div index n) (.mod index n)) (by
      rw [hIndex]
      change 1 + j < 3 * N + 1
      omega)
    have hV := hStart.valid depth environment (.div index n) (.mod index n)
      (by simpa [Index.evalData, n, j] using hb) (by simpa [Index.evalData, n, j] using hg)
    simp only [Term.Valid, leq, abs, maximum, sub, body]
    split
    · trivial
    · exact ⟨⟨⟨hX, hV⟩, ⟨hX, hV⟩⟩, hr.valid _ _⟩
  · intro depth environment index hi
    let j := index.evalData N gs gp environment
    have hN : 0 < N := by change j < 3 * N at hi; omega
    have hb : j / N < 3 := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hi)
    have hg : j % N < N := Nat.mod_lt _ hN
    have hX := hx.expression_eq depth environment (bodyIndex (.div index n) (.mod index n)) (by
      rw [hIndex]
      change 1 + j < 3 * N + 1
      omega)
    have hV := hStart.expression_eq depth environment (.div index n) (.mod index n)
      (by simpa [Index.evalData, n, j] using hb) (by simpa [Index.evalData, n, j] using hg)
    have hXPublic : Term.expression C source environment (x depth (bodyIndex (.div index n) (.mod index n))) =
        ex ⟨1 + j, by omega⟩ := hX.trans (congrArg ex (Fin.ext (hIndex environment index)))
    simp only [abs, sub, maximum, leq, Term.expression, Binary.expression, body, hXPublic, hV, hr.expression_eq]
    simp [Test.evalData, Index.evalData, n, nat, j, hIndex, FieldProgram.abs,
      finProdFinEquiv, Fin.divNat, Fin.modNat, FieldProgram.body, SegmentField.coordinateIndex,
      Fin.ext_iff, Nat.mod_add_div, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem tubeTest_model {u v x : Vector} {r : Scalar} {eu ev : Fin N → Expression (3 * N + 1)}
    {ex : Fin (3 * N + 1) → Expression (3 * N + 1)} {er : Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev)
    (hx : VectorModel C source (3 * N + 1) x ex) (hr : ScalarModel C source r er) (phase : Phase) :
    ScalarModel C source (tubeTest u v phase x r) (FieldProgram.tubeTest eu ev phase ex er) := by
  have hF := fixedFits_model C source hu hv hx hr phase
  have hC := constantFits_model C source hu hv hx hr phase
  have hL := lower_model C source hu hv hx hr phase
  have hU := upper_model C source hu hv hx hr phase
  have hCompare := scalarBinary_model C source .leq hL hU
  have hZero := constant_model C source 0
  unfold tubeTest FieldProgram.tubeTest
  guard_model

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
