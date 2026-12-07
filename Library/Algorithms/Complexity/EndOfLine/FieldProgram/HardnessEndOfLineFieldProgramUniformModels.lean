import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformMeaning

/-!
# Compositional exact syntax models for the uniform field template

A model proves both all finite index guards and equality with the actual
shared expression syntax. It contains no evaluator or efficiency premise.
The statements quantify over all loop environments, so a fresh coordinate
binder can reuse the same model directly.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp k : ℕ}

structure ScalarModel (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (s : Scalar) (e : Expression (3 * N + 1)) : Prop where
  valid : ∀ depth environment, (s depth).Valid N gs gp environment
  expression_eq : ∀ depth environment, (s depth).expression C source environment = e

structure VectorModel (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)
    (k : ℕ) (v : Vector) (e : Fin k → Expression (3 * N + 1)) : Prop where
  valid : ∀ depth environment index, index.evalData N gs gp environment < k →
    (v depth index).Valid N gs gp environment
  expression_eq : ∀ depth environment index (hIndex : index.evalData N gs gp environment < k),
    (v depth index).expression C source environment = e ⟨index.evalData N gs gp environment, hIndex⟩

variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

theorem constant_model (q : ℚ) : ScalarModel C source (c q) (.literal q) where
  valid := by intros; trivial
  expression_eq := by intros; rfl

theorem natural_model (index : Index) (v : ℕ)
    (h : ∀ environment, index.evalData N gs gp environment = v) :
    ScalarModel C source (fun _ => .natural index) (.literal v) where
  valid := by intros; trivial
  expression_eq := by intro depth environment; simp [Term.expression, h]

theorem scalarBinary_model (op : Binary) {a b : Scalar} {ea eb : Expression (3 * N + 1)}
    (ha : ScalarModel C source a ea) (hb : ScalarModel C source b eb) :
    ScalarModel C source (fun depth => .binary op (a depth) (b depth)) (op.expression ea eb) where
  valid := fun depth environment => ⟨ha.valid _ _, hb.valid _ _⟩
  expression_eq := by intro depth environment; simp [Term.expression, ha.expression_eq, hb.expression_eq]

theorem scalarNegate_model {a : Scalar} {ea : Expression (3 * N + 1)} (ha : ScalarModel C source a ea) :
    ScalarModel C source (fun depth => .negate (a depth)) (.negate ea) where
  valid := ha.valid
  expression_eq := by intro depth environment; simp [Term.expression, ha.expression_eq]

theorem scalarSelect_model {c a b : Scalar} {ec ea eb : Expression (3 * N + 1)}
    (hc : ScalarModel C source c ec) (ha : ScalarModel C source a ea) (hb : ScalarModel C source b eb) :
    ScalarModel C source (fun depth => .select (c depth) (a depth) (b depth)) (.select ec ea eb) where
  valid := fun depth environment => ⟨hc.valid _ _, ha.valid _ _, hb.valid _ _⟩
  expression_eq := by intro depth environment; simp [Term.expression, hc.expression_eq, ha.expression_eq, hb.expression_eq]

theorem vectorConstant_model (q : ℚ) :
    VectorModel C source k (fun _ _ => .literal q) (fun _ => .literal q) where
  valid := by intros; trivial
  expression_eq := by intros; rfl

theorem vectorOfScalar_model {a : Scalar} {ea : Expression (3 * N + 1)} (ha : ScalarModel C source a ea) :
    VectorModel C source k (fun depth _ => a depth) (fun _ => ea) where
  valid := by intros; exact ha.valid _ _
  expression_eq := by intros; exact ha.expression_eq _ _

theorem vectorBinary_model (op : Binary) {a b : Vector} {ea eb : Fin k → Expression (3 * N + 1)}
    (ha : VectorModel C source k a ea) (hb : VectorModel C source k b eb) :
    VectorModel C source k (fun depth i => .binary op (a depth i) (b depth i))
      (fun i => op.expression (ea i) (eb i)) where
  valid := fun depth environment index hi => ⟨ha.valid _ _ _ hi, hb.valid _ _ _ hi⟩
  expression_eq := by
    intro depth environment index hi
    simp [Term.expression, ha.expression_eq _ _ _ hi, hb.expression_eq _ _ _ hi]

theorem vectorSelect_model {condition a b : Vector} {ec ea eb : Fin k → Expression (3 * N + 1)}
    (hc : VectorModel C source k condition ec) (ha : VectorModel C source k a ea)
    (hb : VectorModel C source k b eb) :
    VectorModel C source k (fun depth i => .select (condition depth i) (a depth i) (b depth i))
      (fun i => .select (ec i) (ea i) (eb i)) where
  valid := fun depth environment index hi => ⟨hc.valid _ _ _ hi, ha.valid _ _ _ hi, hb.valid _ _ _ hi⟩
  expression_eq := by
    intro depth environment index hi
    simp [Term.expression, hc.expression_eq _ _ _ hi, ha.expression_eq _ _ _ hi, hb.expression_eq _ _ _ hi]

theorem point_model : VectorModel C source (3 * N + 1) point Expression.coordinate where
  valid := by intro depth environment index hi; exact hi
  expression_eq := by intro depth environment index hi; simp [point, Term.expression, hi]

theorem source_model : VectorModel C source N UniformFormula.source (FieldProgram.literalNode source) where
  valid := by intro depth environment index hi; exact hi
  expression_eq := by
    intro depth environment index hi
    simp [UniformFormula.source, Term.expression, hi, FieldProgram.literalNode, FieldProgram.ofBool]

theorem dot_model (dimension : Index) (hDimension : ∀ environment, dimension.evalData N gs gp environment = k)
    {a b : Vector} {ea eb : Fin k → Expression (3 * N + 1)}
    (ha : VectorModel C source k a ea) (hb : VectorModel C source k b eb) :
    ScalarModel C source (dot dimension a b) (FieldProgram.sum (fun i => .mul (ea i) (eb i))) where
  valid := by
    intro depth environment
    change ∀ i : Fin (dimension.evalData N gs gp environment), _
    intro i
    have hi : i.val < k := by simpa [hDimension] using i.isLt
    exact ⟨ha.valid (depth + 1) (Function.update environment depth i.val) (.variable depth) (by simpa [Index.evalData]),
      hb.valid (depth + 1) (Function.update environment depth i.val) (.variable depth) (by simpa [Index.evalData])⟩
  expression_eq := by
    intro depth environment
    simp only [dot, Term.expression, hDimension, Binary.expression, FieldProgram.sum]
    congr 1
    apply congrArg List.ofFn
    funext i
    have ha' := ha.expression_eq (depth + 1) (Function.update environment depth i.val) (.variable depth)
      (by simpa [Index.evalData] using i.isLt)
    have hb' := hb.expression_eq (depth + 1) (Function.update environment depth i.val) (.variable depth)
      (by simpa [Index.evalData] using i.isLt)
    simpa [mul, Term.expression, Binary.expression, Index.evalData] using congrArg₂ Expression.mul ha' hb'

theorem all_model (dimension : Index) (hDimension : ∀ environment, dimension.evalData N gs gp environment = k)
    {v : Vector} {ev : Fin k → Expression (3 * N + 1)}
    (hv : VectorModel C source k v ev) :
    ScalarModel C source (all dimension v) (FieldProgram.all ev) where
  valid := by
    intro depth environment i
    have hi : i.val < k := by simpa [hDimension] using i.isLt
    exact hv.valid (depth + 1) (Function.update environment depth i.val) (.variable depth)
      (by simpa [Index.evalData] using hi)
  expression_eq := by
    intro depth environment
    simp only [all, Term.expression, hDimension, FieldProgram.all]
    congr 1
    apply congrArg List.ofFn
    funext i
    simpa [Index.evalData] using hv.expression_eq (depth + 1)
      (Function.update environment depth i.val) (.variable depth) (by simpa [Index.evalData] using i.isLt)

/-- Exact P/S output restrictions, with real argument arrays in source order. -/
theorem pointer_model (pred : Bool) {u : Vector} {eu : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) :
    VectorModel C source N (pointer pred u)
      (if pred then FieldProgram.circuitNode C.predecessor C.predecessorScoped eu
        else FieldProgram.circuitNode C.successor C.successorScoped eu) where
  valid := by
    intro depth environment output hi
    refine ⟨hi, ?_⟩
    intro i
    exact hu.valid (depth + 1) (Function.update environment depth i.val) (.variable depth)
      (by simpa [Index.evalData] using i.isLt)
  expression_eq := by
    intro depth environment output hi
    have hArgs : (fun i : Fin N => (u (depth + 1) (.variable depth)).expression C source
        (Function.update environment depth i.val)) = eu := by
      funext i
      simpa [Index.evalData] using hu.expression_eq (depth + 1)
        (Function.update environment depth i.val) (.variable depth) (by simpa [Index.evalData] using i.isLt)
    cases pred <;> simp [pointer, Term.expression, hi, hArgs, FieldProgram.circuitNode]

theorem difference_model {a b : Vector} {ea eb : Fin k → Expression (3 * N + 1)}
    (ha : VectorModel C source k a ea) (hb : VectorModel C source k b eb) :
    VectorModel C source k (difference a b) (FieldProgram.difference ea eb) :=
  vectorBinary_model C source .sub hb ha

theorem scaled_model {a : Scalar} {v : Vector} {ea : Expression (3 * N + 1)}
    {ev : Fin k → Expression (3 * N + 1)} (ha : ScalarModel C source a ea)
    (hv : VectorModel C source k v ev) :
    VectorModel C source k (scaled a v) (FieldProgram.scaled ea ev) :=
  vectorBinary_model C source .mul (vectorOfScalar_model C source ha) hv

theorem blend_model {a b : Scalar} {v w : Vector} {ea eb : Expression (3 * N + 1)}
    {ev ew : Fin k → Expression (3 * N + 1)} (ha : ScalarModel C source a ea)
    (hb : ScalarModel C source b eb) (hv : VectorModel C source k v ev) (hw : VectorModel C source k w ew) :
    VectorModel C source k (blend a v b w) (FieldProgram.blend ea ev eb ew) :=
  vectorBinary_model C source .add (scaled_model C source ha hv) (scaled_model C source hb hw)

theorem selectVector_model {condition : Scalar} {a b : Vector} {ec : Expression (3 * N + 1)}
    {ea eb : Fin k → Expression (3 * N + 1)} (hc : ScalarModel C source condition ec)
    (ha : VectorModel C source k a ea) (hb : VectorModel C source k b eb) :
    VectorModel C source k (selectVector condition a b) (FieldProgram.selectVector ec ea eb) :=
  vectorSelect_model C source (vectorOfScalar_model C source hc) ha hb

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
