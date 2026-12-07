import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramUniformModels
import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramGeometry

/-!
# Exact coordinate order and local geometric-template models

The only compile-time coordinate cases are height versus body, phase endpoint
choices, and the literal finite block indices. Quotient/remainder indexing
is the same Mathlib `finProdFinEquiv` used by the actual shared expressions.

-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula

open UniformTemplate
open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {N gs gp : ℕ}
variable (C : EOLCircuitPair N gs gp) (source : Fin N → Bool)

structure BlockModel (v : Index → Vector)
    (e : Fin 3 → Fin N → Expression (3 * N + 1)) : Prop where
  valid : ∀ depth environment block index, block.evalData N gs gp environment < 3 →
    index.evalData N gs gp environment < N → (v block depth index).Valid N gs gp environment
  expression_eq : ∀ depth environment block index (hBlock : block.evalData N gs gp environment < 3)
    (hIndex : index.evalData N gs gp environment < N),
    (v block depth index).expression C source environment =
      e ⟨block.evalData N gs gp environment, hBlock⟩ ⟨index.evalData N gs gp environment, hIndex⟩

theorem flattenBody_model {height : Scalar} {v : Index → Vector}
    {eh : Expression (3 * N + 1)} {ev : Fin 3 → Fin N → Expression (3 * N + 1)}
    (hh : ScalarModel C source height eh) (hv : BlockModel C source v ev) :
    VectorModel C source (3 * N + 1) (flattenBody height v) (FieldProgram.flattenBody eh ev) where
  valid := by
    intro depth environment index hi
    let i := index.evalData N gs gp environment
    by_cases hz : i = 0
    · dsimp [i] at hz
      simpa only [flattenBody, Term.Valid, Test.evalData, nat, Index.evalData, hz, ite_true, ite_false] using hh.valid depth environment
    · have hN : 0 < N := by dsimp [i] at hz; omega
      have hBody : i - 1 < 3 * N := by dsimp [i]; omega
      have hBlock : (i - 1) / N < 3 :=
        (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hBody)
      have hIndex : (i - 1) % N < N := Nat.mod_lt _ hN
      dsimp [i] at hz
      simpa only [flattenBody, Term.Valid, Test.evalData, nat, Index.evalData, hz, ite_true, ite_false] using
        hv.valid depth environment (.div (.sub index (nat 1)) n) (.mod (.sub index (nat 1)) n)
          (by simpa [Index.evalData, nat, n] using hBlock) (by simpa [Index.evalData, nat, n] using hIndex)
  expression_eq := by
    intro depth environment index hi
    let i := index.evalData N gs gp environment
    by_cases hz : i = 0
    · have hFin : (⟨index.evalData N gs gp environment, hi⟩ : Fin (3 * N + 1)) = 0 := Fin.ext hz
      dsimp [i] at hz
      simp only [flattenBody, Term.expression, Test.evalData, nat, Index.evalData, hz,
        ite_true, hFin, FieldProgram.flattenBody, Fin.cases_zero]
      exact hh.expression_eq depth environment
    · have hN : 0 < N := by dsimp [i] at hz; omega
      have hBody : i - 1 < 3 * N := by dsimp [i]; omega
      have hBlock : (i - 1) / N < 3 :=
        (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [Nat.mul_comm] using hBody)
      have hIndex : (i - 1) % N < N := Nat.mod_lt _ hN
      have hFin : (⟨index.evalData N gs gp environment, hi⟩ : Fin (3 * N + 1)) =
          (⟨i - 1, hBody⟩ : Fin (3 * N)).succ := Fin.ext (by dsimp [i]; omega)
      have hModel := hv.expression_eq depth environment (.div (.sub index (nat 1)) n)
        (.mod (.sub index (nat 1)) n) (by simpa [Index.evalData, nat, n] using hBlock)
        (by simpa [Index.evalData, nat, n] using hIndex)
      dsimp [i] at hz
      simp only [flattenBody, Term.expression, Test.evalData, nat, Index.evalData, hz,
        ite_false, hFin, FieldProgram.flattenBody, Fin.cases_succ]
      simpa [Index.evalData, nat, n, i, finProdFinEquiv, Fin.divNat, Fin.modNat] using hModel

theorem body_model {x : Vector} {ex : Fin (3 * N + 1) → Expression (3 * N + 1)}
    (hx : VectorModel C source (3 * N + 1) x ex) (block : Fin 3) :
    VectorModel C source N (body x (nat block.val)) (FieldProgram.body ex block) where
  valid := by
    intro depth environment index hi
    have hBound : 1 + block.val * N + index.evalData N gs gp environment < 3 * N + 1 := by
      nlinarith [block.isLt]
    exact hx.valid depth environment (bodyIndex (nat block.val) index)
      (by simpa [bodyIndex, nat, n, Index.evalData] using hBound)
  expression_eq := by
    intro depth environment index hi
    have hBound : 1 + block.val * N + index.evalData N gs gp environment < 3 * N + 1 := by
      nlinarith [block.isLt]
    have hi' : (bodyIndex (nat block.val) index).evalData N gs gp environment < 3 * N + 1 := by
      simpa [bodyIndex, nat, n, Index.evalData] using hBound
    have hIndex :
        (⟨(bodyIndex (nat block.val) index).evalData N gs gp environment, hi'⟩ : Fin (3 * N + 1)) =
          SegmentField.coordinateIndex (some (block, ⟨index.evalData N gs gp environment, hi⟩)) := by
      apply Fin.ext
      simp [bodyIndex, nat, n, Index.evalData, SegmentField.coordinateIndex,
        finProdFinEquiv, Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    exact (hx.expression_eq depth environment _ hi').trans (congrArg ex hIndex)

theorem default_model : VectorModel C source (3 * N + 1) default (FieldProgram.default N) where
  valid := by
    intros
    simp only [default, Term.Valid]
    split <;> trivial
  expression_eq := by
    intro depth environment index hi
    let j : Fin (3 * N + 1) := ⟨index.evalData N gs gp environment, hi⟩
    have h : FieldProgram.default (inputs := 3 * N + 1) N j = if j.val = 0 then .literal (-1 / 2) else .literal 0 := by
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [FieldProgram.default]
    by_cases hz : index.evalData N gs gp environment = 0 <;>
      simpa only [default, Term.expression, Test.evalData, Index.evalData, nat, j, hz, ite_true, ite_false] using h.symm

theorem heightUnit_model : VectorModel C source (3 * N + 1) heightUnit (FieldProgram.heightUnit N) where
  valid := by
    intros
    simp only [heightUnit, Term.Valid]
    split <;> trivial
  expression_eq := by
    intro depth environment index hi
    let j : Fin (3 * N + 1) := ⟨index.evalData N gs gp environment, hi⟩
    have h : FieldProgram.heightUnit (inputs := 3 * N + 1) N j = if j.val = 0 then .literal 1 else .literal 0 := by
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [FieldProgram.heightUnit]
    by_cases hz : index.evalData N gs gp environment = 0 <;>
      simpa only [heightUnit, Term.expression, Test.evalData, Index.evalData, nat, j, hz, ite_true, ite_false] using h.symm

theorem entranceTangent_model :
    VectorModel C source (3 * N + 1) entranceTangent (FieldProgram.entranceTangent N) where
  valid := by
    intros
    simp only [entranceTangent, Term.Valid]
    split <;> trivial
  expression_eq := by
    intro depth environment index hi
    let j : Fin (3 * N + 1) := ⟨index.evalData N gs gp environment, hi⟩
    have h : FieldProgram.entranceTangent (inputs := 3 * N + 1) N j = if j.val = 0 then .literal (3 / 4) else .literal 0 := by
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [FieldProgram.entranceTangent]
    by_cases hz : index.evalData N gs gp environment = 0 <;>
      simpa only [entranceTangent, Term.expression, Test.evalData, Index.evalData, nat, j, hz, ite_true, ite_false] using h.symm

theorem speed_model : ScalarModel C source speed (FieldProgram.speed N) := by
  change ScalarModel C source (fun _ => Term.natural D) (FieldProgram.speed N)
  simpa [FieldProgram.speed, PhaseCornerField.speed] using
    natural_model C source D (3 * N + 1) (by intro environment; rfl)

theorem startBody_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) (phase : Phase) :
    BlockModel C source (startBody u v phase) (FieldProgram.startBody eu ev phase) where
  valid := by
    intro depth environment block index hb hi
    have hui := hu.valid depth environment index hi
    have hvi := hv.valid depth environment index hi
    cases phase <;> simp only [startBody, bit, Term.Valid]
    all_goals try split
    all_goals exact ⟨by assumption, trivial, trivial⟩
  expression_eq := by
    intro depth environment block index hb hi
    let b : Fin 3 := ⟨block.evalData N gs gp environment, hb⟩
    have hui := hu.expression_eq depth environment index hi
    have hvi := hv.expression_eq depth environment index hi
    change ((startBody u v phase block) depth index).expression C source environment =
      FieldProgram.startBody eu ev phase b ⟨index.evalData N gs gp environment, hi⟩
    have hCases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by have h := b.isLt; omega
    rcases hCases with h0 | h1 | h2
    · have hb0 : b = 0 := Fin.ext h0
      have h0' : block.evalData N gs gp environment = 0 := h0
      cases phase <;> simp [startBody, FieldProgram.startBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb0, h0', hui, hvi]
    · have hb1 : b = (Fin.succ (0 : Fin 2)) := Fin.ext h1
      have h1' : block.evalData N gs gp environment = 1 := h1
      cases phase <;> simp [startBody, FieldProgram.startBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb1, h1', hui, hvi] <;> rfl
    · have hb2 : b = (Fin.succ (Fin.succ (0 : Fin 1))) := Fin.ext h2
      have h2' : block.evalData N gs gp environment = 2 := h2
      cases phase <;> simp [startBody, FieldProgram.startBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb2, h2', hui, hvi] <;> rfl

theorem finishBody_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) (phase : Phase) :
    BlockModel C source (finishBody u v phase) (FieldProgram.finishBody eu ev phase) where
  valid := by
    intro depth environment block index hb hi
    have hui := hu.valid depth environment index hi
    have hvi := hv.valid depth environment index hi
    cases phase <;> simp only [finishBody, bit, Term.Valid]
    all_goals try split
    all_goals exact ⟨by assumption, trivial, trivial⟩
  expression_eq := by
    intro depth environment block index hb hi
    let b : Fin 3 := ⟨block.evalData N gs gp environment, hb⟩
    have hui := hu.expression_eq depth environment index hi
    have hvi := hv.expression_eq depth environment index hi
    change ((finishBody u v phase block) depth index).expression C source environment =
      FieldProgram.finishBody eu ev phase b ⟨index.evalData N gs gp environment, hi⟩
    have hCases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by have h := b.isLt; omega
    rcases hCases with h0 | h1 | h2
    · have hb0 : b = 0 := Fin.ext h0
      have h0' : block.evalData N gs gp environment = 0 := h0
      cases phase <;> simp [finishBody, FieldProgram.finishBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb0, h0', hui, hvi]
    · have hb1 : b = (Fin.succ (0 : Fin 2)) := Fin.ext h1
      have h1' : block.evalData N gs gp environment = 1 := h1
      cases phase <;> simp [finishBody, FieldProgram.finishBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb1, h1', hui, hvi] <;> rfl
    · have hb2 : b = (Fin.succ (Fin.succ (0 : Fin 1))) := Fin.ext h2
      have h2' : block.evalData N gs gp environment = 2 := h2
      cases phase <;> simp [finishBody, FieldProgram.finishBody, bit, FieldProgram.bit, Term.expression,
        Test.evalData, Index.evalData, nat, hb2, h2', hui, hvi] <;> rfl

theorem start_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) (phase : Phase) :
    VectorModel C source (3 * N + 1) (start u v phase) (FieldProgram.start eu ev phase) :=
  flattenBody_model C source (constant_model C source (3 / 4)) (startBody_model C source hu hv phase)

theorem finish_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) (phase : Phase) :
    VectorModel C source (3 * N + 1) (finish u v phase) (FieldProgram.finish eu ev phase) :=
  flattenBody_model C source (constant_model C source (3 / 4)) (finishBody_model C source hu hv phase)

theorem tangent_model {u v : Vector} {eu ev : Fin N → Expression (3 * N + 1)}
    (hu : VectorModel C source N u eu) (hv : VectorModel C source N v ev) (phase : Phase) :
    VectorModel C source (3 * N + 1) (tangent u v phase) (FieldProgram.tangent eu ev phase) :=
  difference_model C source (start_model C source hu hv phase) (finish_model C source hu hv phase)

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram.UniformFormula
