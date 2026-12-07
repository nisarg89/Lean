import Std.Sat.AIG.Lemmas
import Std.Sat.AIG.RefVec
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitBits
import Mathlib.Tactic

/-!
# Reusing Lean's verified AIG arithmetic in the certificate circuit model

Lean Std already supplies verified bit-blasters for arithmetic, comparison
and Boolean operations. Its AIG nodes have complemented references; the
manuscript's scoped circuit model has explicit negation gates. Two gates
per AIG node retain both polarities, giving an actual array translation
with exact linear size and unchanged input/output bits.

The only new proof is this representation bridge. Arithmetic correctness
continues to be the upstream Std theorem, not a local reimplementation.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGBoolCircuit

open FairDivision.FE
open Std.Sat

variable {inputs outputs : ℕ}

/-- Both polarities of node i occupy consecutive addresses. -/
def nodeRef (aig : AIG (Fin inputs)) (i : Fin aig.decls.size) (invert : Bool) :
    Fin (2 * aig.decls.size) :=
  ⟨2 * i.val + invert.toNat, by cases invert <;> simp <;> have := i.isLt <;> omega⟩

@[simp] theorem nodeRef_val (aig : AIG (Fin inputs))
    (i : Fin aig.decls.size) (invert : Bool) :
    (nodeRef aig i invert).val = 2 * i.val + invert.toNat := rfl

def nodeIndex (aig : AIG (Fin inputs)) (g : Fin (2 * aig.decls.size)) : Fin aig.decls.size :=
  ⟨g.val / 2, by have := g.isLt; omega⟩

@[simp] theorem nodeIndex_nodeRef (aig : AIG (Fin inputs))
    (i : Fin aig.decls.size) (invert : Bool) :
    nodeIndex aig (nodeRef aig i invert) = i := by
  apply Fin.ext
  cases invert <;> simp [nodeIndex, nodeRef] <;> omega

/-- An actual AIG fanin chooses one of the child's two existing gates. -/
def literalRef (aig : AIG (Fin inputs)) (f : AIG.Fanin) (h : f.gate < aig.decls.size) :
    Fin (2 * aig.decls.size) := nodeRef aig ⟨f.gate, h⟩ f.invert

/-- No new logical operation is used for an AIG body. -/
def bodyGate (aig : AIG (Fin inputs)) (i : Fin aig.decls.size) :
    BoolGate inputs (2 * aig.decls.size) :=
  match h : aig.decls[i.val] with
  | .false => .constant false
  | .atom j => .input j
  | .gate left right =>
      .conj (literalRef aig left ((aig.hdag i.isLt h).1.trans i.isLt))
        (literalRef aig right ((aig.hdag i.isLt h).2.trans i.isLt))

private theorem bodyGate_false (aig : AIG (Fin inputs)) (i : Fin aig.decls.size)
    (h : aig.decls[i.val] = .false) : bodyGate aig i = .constant false := by
  unfold bodyGate
  split <;> simp_all

private theorem bodyGate_atom (aig : AIG (Fin inputs)) (i : Fin aig.decls.size)
    (j : Fin inputs) (h : aig.decls[i.val] = .atom j) : bodyGate aig i = .input j := by
  unfold bodyGate
  split <;> simp_all

private theorem bodyGate_gate (aig : AIG (Fin inputs)) (i : Fin aig.decls.size)
    (left right : AIG.Fanin) (h : aig.decls[i.val] = .gate left right) :
    bodyGate aig i = .conj
      (literalRef aig left ((aig.hdag i.isLt h).1.trans i.isLt))
      (literalRef aig right ((aig.hdag i.isLt h).2.trans i.isLt)) := by
  unfold bodyGate
  split
  · simp_all
  · simp_all
  · rename_i actualLeft actualRight hActual
    have hGate : AIG.Decl.gate actualLeft actualRight = AIG.Decl.gate left right :=
      hActual.symm.trans h
    injection hGate with hLeft hRight
    subst actualLeft
    subst actualRight
    rfl

/-- The explicit gate list has exactly twice the original node count. -/
def toBoolCircuit (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig) :
    BoolCircuit inputs outputs (2 * aig.decls.size) where
  gate g :=
    if g.val % 2 = 0 then bodyGate aig (nodeIndex aig g)
    else .negate (nodeRef aig (nodeIndex aig g) false)
  output o := nodeRef aig ⟨(out o).gate, (out o).hgate⟩ (out o).invert

@[simp] theorem gate_at_positive (aig : AIG (Fin inputs))
    (out : Fin outputs → AIG.Ref aig) (i : Fin aig.decls.size) :
    (toBoolCircuit aig out).gate (nodeRef aig i false) = bodyGate aig i := by
  simp [toBoolCircuit, nodeRef, nodeIndex]

@[simp] theorem gate_at_negative (aig : AIG (Fin inputs))
    (out : Fin outputs → AIG.Ref aig) (i : Fin aig.decls.size) :
    (toBoolCircuit aig out).gate (nodeRef aig i true) = .negate (nodeRef aig i false) := by
  simp [toBoolCircuit, nodeRef, nodeIndex] <;> omega

theorem literalRef_before (aig : AIG (Fin inputs)) (i : Fin aig.decls.size)
    (f : AIG.Fanin) (hf : f.gate < i.val) :
    (literalRef aig f (hf.trans i.isLt)).val < (nodeRef aig i false).val := by
  cases h : f.invert <;> simp [literalRef, nodeRef, h] <;> omega

/-- The upstream AIG DAG invariant gives exactly the certificate's
strictly earlier-gate promise. -/
theorem wellScoped (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig) :
    (toBoolCircuit aig out).WellScoped := by
  intro g
  let i := nodeIndex aig g
  have hDecompose : 2 * i.val + g.val % 2 = g.val := by
    dsimp [i, nodeIndex]
    omega
  by_cases hEven : g.val % 2 = 0
  · have hg : g = nodeRef aig i false := by
      apply Fin.ext
      simp only [nodeRef_val, Bool.toNat_false, Nat.add_zero]
      omega
    rw [hg, gate_at_positive]
    cases hDecl : aig.decls[i.val] with
    | false =>
        rw [bodyGate_false aig i hDecl]
        trivial
    | atom j =>
        rw [bodyGate_atom aig i j hDecl]
        trivial
    | gate left right =>
        rcases aig.hdag i.isLt hDecl with ⟨hLeft, hRight⟩
        rw [bodyGate_gate aig i left right hDecl]
        exact And.intro (literalRef_before aig i left hLeft)
          (literalRef_before aig i right hRight)
  · have hOdd : g.val % 2 = 1 := by omega
    have hg : g = nodeRef aig i true := by
      apply Fin.ext
      simp only [nodeRef_val, Bool.toNat_true]
      omega
    rw [hg, gate_at_negative]
    simp [BoolGate.WellScoped, nodeRef]

/-- The second gate is the literal complement of the first. -/
theorem eval_negative (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig)
    (x : Fin inputs → Bool) (i : Fin aig.decls.size) :
    (toBoolCircuit aig out).evalGate x (nodeRef aig i true) =
      !((toBoolCircuit aig out).evalGate x (nodeRef aig i false)) := by
  rw [BoolCircuit.evalGate, gate_at_negative]
  simp [nodeRef]

/-- Both polarities of every physical AIG node are preserved, including
all shared subexpressions of the upstream arithmetic bit-blaster. -/
theorem eval_node (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig)
    (x : Fin inputs → Bool) (i : Fin aig.decls.size) (invert : Bool) :
    (toBoolCircuit aig out).evalGate x (nodeRef aig i invert) =
      AIG.denote x ⟨aig, ⟨i.val, invert, i.isLt⟩⟩ := by
  have hAll : ∀ k, ∀ hk : k < aig.decls.size, ∀ inv : Bool,
      (toBoolCircuit aig out).evalGate x (nodeRef aig ⟨k, hk⟩ inv) =
        AIG.denote x ⟨aig, ⟨k, inv, hk⟩⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk inv
      let node : Fin aig.decls.size := ⟨k, hk⟩
      have hPositive : (toBoolCircuit aig out).evalGate x (nodeRef aig node false) =
          AIG.denote x ⟨aig, ⟨k, false, hk⟩⟩ := by
        cases hDecl : aig.decls[k] with
        | false =>
            rw [BoolCircuit.evalGate, gate_at_positive]
            rw [bodyGate_false aig node hDecl]
            exact (AIG.denote_idx_false (assign := x) (invert := false) hDecl).symm
        | atom j =>
            rw [BoolCircuit.evalGate, gate_at_positive]
            rw [bodyGate_atom aig node j hDecl]
            simpa using (AIG.denote_idx_atom (assign := x) (invert := false) hDecl).symm
        | gate left right =>
            have hChild := aig.hdag hk hDecl
            have hLeft := literalRef_before aig node left hChild.1
            have hRight := literalRef_before aig node right hChild.2
            rw [BoolCircuit.evalGate, gate_at_positive]
            rw [bodyGate_gate aig node left right hDecl]
            simp only [dif_pos hLeft, dif_pos hRight]
            rw [AIG.denote_idx_gate hDecl]
            simp only [Bool.xor_false]
            exact congrArg₂ (fun a b => a && b)
              (ih left.gate hChild.1 (hChild.1.trans hk) left.invert)
              (ih right.gate hChild.2 (hChild.2.trans hk) right.invert)
      cases inv with
      | false => exact hPositive
      | true => simpa only [eval_negative, AIG.denote_invert_true, node] using congrArg Bool.not hPositive
  exact hAll i.val i.isLt invert

/-- All designated output bits have exactly their upstream AIG meanings. -/
theorem eval (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig)
    (x : Fin inputs → Bool) (o : Fin outputs) :
    (toBoolCircuit aig out).eval x o = AIG.denote x ⟨aig, out o⟩ :=
  eval_node aig out x ⟨(out o).gate, (out o).hgate⟩ (out o).invert

/-- The same bridge applies directly to a whole upstream word result. -/
def ofRefVec (aig : AIG (Fin inputs)) (out : AIG.RefVec aig outputs) :=
  toBoolCircuit aig (fun o => out.get o.val o.isLt)

theorem ofRefVec_eval (aig : AIG (Fin inputs)) (out : AIG.RefVec aig outputs)
    (x : Fin inputs → Bool) (o : Fin outputs) :
    (ofRefVec aig out).eval x o = AIG.denote x ⟨aig, out.get o.val o.isLt⟩ :=
  eval aig _ x o

/-- Existing binary serialization bounds apply to this actual gate array. -/
theorem bitCost (aig : AIG (Fin inputs)) (out : Fin outputs → AIG.Ref aig) :
    (toBoolCircuit aig out).bitCost ≤
      (2 * aig.decls.size) * BoolCircuit.gateBitBudget inputs (2 * aig.decls.size) +
        outputs * Nat.size (2 * aig.decls.size) :=
  (toBoolCircuit aig out).bitCost_le_budget

end FairDivision.Optimization.AIGBoolCircuit
