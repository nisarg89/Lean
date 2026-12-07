import ArithmeticPrograms.CircuitCompiler.AIGRawBuilder
import Mathlib.Tactic

/-!
# Semantics and resource contracts for raw-reference circuit construction

Each public lemma instantiates an existing Std denotation theorem or the
actual constructor's node-count bound. Old registers are preserved by
physical AIG prefix extension, so larger rational macros can reason about
ordinary address registers rather than continually recasting references.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGRawBuilder

open Std.Sat Std.Tactic.BVDecide
open BVExpr.bitblast
open FairDivision.Optimization.StdBitblastNodeBounds
open FairDivision.Optimization.StdBitblastVectorBounds
open FairDivision.Optimization.StdBitblastMultiplyBounds

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

def RepresentsBit (aig : AIG α) (assign : α → Bool) (wire : Wire) (value : Bool) : Prop :=
  validWire aig wire ∧ denoteWire aig assign wire = value

theorem bit_frame {old new : AIG α} (hPrefix : AIG.IsPrefix old.decls new.decls)
    (assign : α → Bool) (wire : Wire) (value : Bool)
    (h : RepresentsBit old assign wire value) : RepresentsBit new assign wire value :=
  ⟨(wire_frame hPrefix wire h.1 assign).1, (wire_frame hPrefix wire h.1 assign).2.trans h.2⟩

theorem booleanBinary_prefix
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    [AIG.LawfulOperator α AIG.BinaryInput f]
    (aig : AIG α) (left right : Wire) :
    AIG.IsPrefix aig.decls (booleanBinary f left right aig).2.decls ∧
      validWire (booleanBinary f left right aig).2 (booleanBinary f left right aig).1 := by
  exact ⟨AIG.LawfulOperator.isPrefix_aig (f := f) aig ⟨readRef aig left, readRef aig right⟩,
    valid_write_ref _⟩

theorem booleanBinary_correct
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    (operation : Bool → Bool → Bool)
    (hDenote : ∀ aig input assign,
      AIG.denote assign (f aig input) = operation
        (AIG.denote assign ⟨aig, input.lhs⟩) (AIG.denote assign ⟨aig, input.rhs⟩))
    (aig : AIG α) (assign : α → Bool) (left right : Wire) (l r : Bool)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (booleanBinary f left right aig).2 assign (booleanBinary f left right aig).1
      (operation l r) := by
  refine ⟨valid_write_ref _, ?_⟩
  simp only [booleanBinary, denoteWire, read_write_ref, hDenote]
  change operation (denoteWire aig assign left) (denoteWire aig assign right) = _
  rw [hl.2, hr.2]

theorem conj_correct (aig : AIG α) (assign : α → Bool) (left right : Wire) (l r : Bool)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (conj left right aig).2 assign (conj left right aig).1 (l && r) := by
  apply booleanBinary_correct AIG.mkAndCached (fun a b => a && b) _ aig assign left right l r hl hr
  intro aig input assign
  exact AIG.denote_mkAndCached

theorem disj_correct (aig : AIG α) (assign : α → Bool) (left right : Wire) (l r : Bool)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (disj left right aig).2 assign (disj left right aig).1 (l || r) := by
  apply booleanBinary_correct AIG.mkOrCached (fun a b => a || b) _ aig assign left right l r hl hr
  intro aig input assign
  exact AIG.denote_mkOrCached

theorem xor_correct (aig : AIG α) (assign : α → Bool) (left right : Wire) (l r : Bool)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (xor left right aig).2 assign (xor left right aig).1 (Bool.xor l r) := by
  apply booleanBinary_correct AIG.mkXorCached Bool.xor _ aig assign left right l r hl hr
  intro aig input assign
  exact AIG.denote_mkXorCached

theorem beq_correct (aig : AIG α) (assign : α → Bool) (left right : Wire) (l r : Bool)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (beq left right aig).2 assign (beq left right aig).1 (l == r) := by
  apply booleanBinary_correct AIG.mkBEqCached (· == ·) _ aig assign left right l r hl hr
  intro aig input assign
  exact AIG.denote_mkBEqCached

theorem constant_correct (aig : AIG α) (assign : α → Bool) (b : Bool) :
    RepresentsBit (constant b aig).2 assign (constant b aig).1 b := by
  refine ⟨valid_write_ref _, ?_⟩
  simp [constant, denoteWire, AIG.denote_mkConstCached]

theorem negate_correct (aig : AIG α) (assign : α → Bool) (wire : Wire) (b : Bool)
    (h : RepresentsBit aig assign wire b) :
    RepresentsBit (negate wire aig).2 assign (negate wire aig).1 (!b) := by
  have hValid : validWire aig (wire.flip true) := by
    simpa only [validWire, AIG.Fanin.gate_flip] using h.1
  have hRaw : AIG.denote assign
      ⟨aig, ⟨wire.gate, wire.invert, h.1⟩⟩ = b := by
    simpa only [denoteWire, readRef, dif_pos h.1] using h.2
  refine ⟨hValid, ?_⟩
  simpa only [negate, denoteWire, readRef, dif_pos hValid,
    AIG.Fanin.gate_flip, AIG.Fanin.invert_flip, Bool.xor_true,
    AIG.denote_not_invert] using congrArg Bool.not hRaw

theorem conditional_prefix (aig : AIG α) (condition left right : Wire) :
    AIG.IsPrefix aig.decls (conditional condition left right aig).2.decls ∧
      validWire (conditional condition left right aig).2 (conditional condition left right aig).1 :=
  ⟨AIG.LawfulOperator.isPrefix_aig (f := AIG.mkIfCached) aig
      ⟨readRef aig condition, readRef aig left, readRef aig right⟩,
    valid_write_ref _⟩

theorem conditional_correct (aig : AIG α) (assign : α → Bool)
    (condition left right : Wire) (c l r : Bool)
    (hc : RepresentsBit aig assign condition c)
    (hl : RepresentsBit aig assign left l) (hr : RepresentsBit aig assign right r) :
    RepresentsBit (conditional condition left right aig).2 assign (conditional condition left right aig).1
      (if c then l else r) := by
  refine ⟨valid_write_ref _, ?_⟩
  simp only [conditional, denoteWire, read_write_ref]
  change AIG.denote assign
    (aig.mkIfCached ⟨readRef aig condition, readRef aig left, readRef aig right⟩) = _
  rw [AIG.denote_mkIfCached]
  change (if denoteWire aig assign condition then denoteWire aig assign left
    else denoteWire aig assign right) = _
  rw [hc.2, hl.2, hr.2]

theorem wordPredicate_prefix
    (f : (aig : AIG α) → AIG.BinaryRefVec aig w → AIG.Entrypoint α)
    [AIG.LawfulOperator α (AIG.BinaryRefVec · w) f]
    (aig : AIG α) (left right : Word w) :
    AIG.IsPrefix aig.decls (wordPredicate f left right aig).2.decls ∧
      validWire (wordPredicate f left right aig).2 (wordPredicate f left right aig).1 :=
  ⟨AIG.LawfulOperator.isPrefix_aig (f := f) aig
      ⟨readWord aig left, readWord aig right⟩, valid_write_ref _⟩

theorem equal_correct (aig : AIG α) (assign : α → Bool)
    (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    RepresentsBit (equal left right aig).2 assign (equal left right aig).1 (l == r) := by
  refine ⟨valid_write_ref _, ?_⟩
  simp only [equal, wordPredicate, denoteWire, read_write_ref]
  change AIG.denote assign
    (BVPred.mkEq aig ⟨readWord aig left, readWord aig right⟩) = (l == r)
  refine BVPred.mkEq_denote_eq aig ⟨readWord aig left, readWord aig right⟩ assign l r ?_ ?_
  · intro i hi
    rw [readWord_get aig left ⟨i, hi⟩]
    simpa only [denoteWire] using hl.2 ⟨i, hi⟩
  · intro i hi
    rw [readWord_get aig right ⟨i, hi⟩]
    simpa only [denoteWire] using hr.2 ⟨i, hi⟩

theorem less_correct (aig : AIG α) (assign : α → Bool)
    (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    RepresentsBit (less left right aig).2 assign (less left right aig).1 (BitVec.ult l r) := by
  refine ⟨valid_write_ref _, ?_⟩
  simp only [less, wordPredicate, denoteWire, read_write_ref]
  change AIG.denote assign
    (BVPred.mkUlt aig ⟨readWord aig left, readWord aig right⟩) = BitVec.ult l r
  refine BVPred.mkUlt_denote_eq aig l r ⟨readWord aig left, readWord aig right⟩ assign ?_ ?_
  · intro i hi
    rw [readWord_get aig left ⟨i, hi⟩]
    simpa only [denoteWire] using hl.2 ⟨i, hi⟩
  · intro i hi
    rw [readWord_get aig right ⟨i, hi⟩]
    simpa only [denoteWire] using hr.2 ⟨i, hi⟩

theorem wordConditional_prefix (aig : AIG α) (condition : Wire) (left right : Word w) :
    AIG.IsPrefix aig.decls (wordConditional condition left right aig).2.decls ∧
      validWord (wordConditional condition left right aig).2 (wordConditional condition left right aig).1 :=
  ⟨AIG.LawfulVecOperator.isPrefix_aig (f := AIG.RefVec.ite) aig
      ⟨readRef aig condition, readWord aig left, readWord aig right⟩,
    valid_write_word _⟩

theorem wordConditional_correct (aig : AIG α) (assign : α → Bool)
    (condition : Wire) (left right : Word w) (c : Bool) (l r : BitVec w)
    (hc : RepresentsBit aig assign condition c)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    Represents (wordConditional condition left right aig).2 assign
      (wordConditional condition left right aig).1 (if c then l else r) := by
  let input : AIG.RefVec.IfInput aig w :=
    ⟨readRef aig condition, readWord aig left, readWord aig right⟩
  let result := AIG.RefVec.ite aig input
  change Represents result.aig assign (writeWord result.vec) (if c then l else r)
  refine ⟨valid_write_word result.vec, ?_⟩
  intro i
  have hDiscr : AIG.denote assign ⟨aig, input.discr⟩ = c := by
    change denoteWire aig assign condition = c
    exact hc.2
  have hLeft : AIG.denote assign ⟨aig, input.lhs.get i.val i.isLt⟩ =
      l.getLsbD i.val := by
    change AIG.denote assign ⟨aig, (readWord aig left).get i.val i.isLt⟩ = _
    rw [readWord_get aig left i]
    simpa only [denoteWire] using hl.2 i
  have hRight : AIG.denote assign ⟨aig, input.rhs.get i.val i.isLt⟩ =
      r.getLsbD i.val := by
    change AIG.denote assign ⟨aig, (readWord aig right).get i.val i.isLt⟩ = _
    rw [readWord_get aig right i]
    simpa only [denoteWire] using hr.2 i
  calc
    denoteWire result.aig assign (writeWord result.vec i) =
        AIG.denote assign ⟨result.aig, result.vec.get i.val i.isLt⟩ :=
      denote_write_word assign result.vec i
    _ = (if AIG.denote assign ⟨aig, input.discr⟩ then
          AIG.denote assign ⟨aig, input.lhs.get i.val i.isLt⟩
        else AIG.denote assign ⟨aig, input.rhs.get i.val i.isLt⟩) :=
      AIG.RefVec.denote_ite (aig := aig) (input := input) (assign := assign)
        i.val i.isLt
    _ = (if c then l.getLsbD i.val else r.getLsbD i.val) := by
      rw [hDiscr, hLeft, hRight]
    _ = (if c then l else r).getLsbD i.val := by
      cases c <;> rfl

/-- Resource bounds refer to the actual reused construction. -/
theorem add_size (aig : AIG α) (left right : Word w) :
    (add left right aig).2.decls.size ≤ aig.decls.size + 12 * w := blastAdd_size _ _

theorem sub_size (aig : AIG α) (left right : Word w) :
    (sub left right aig).2.decls.size ≤ aig.decls.size + 24 * w := StdBitblastVectorBounds.sub_size _ _

theorem mul_size (aig : AIG α) (left right : Word w) :
    (mul left right aig).2.decls.size ≤ aig.decls.size + 20 * (w + 1) ^ 2 := StdBitblastMultiplyBounds.mul_size _ _

theorem equal_size (aig : AIG α) (left right : Word w) :
    (equal left right aig).2.decls.size ≤ aig.decls.size + 4 * w := eq_size _ _

theorem less_size (aig : AIG α) (left right : Word w) :
    (less left right aig).2.decls.size ≤ aig.decls.size + 6 * w := by
  simpa only [less, wordPredicate] using
    (StdBitblastVectorBounds.ult_size aig
      (⟨readWord aig left, readWord aig right⟩ : AIG.BinaryRefVec aig w))

theorem wordConditional_size (aig : AIG α) (condition : Wire) (left right : Word w) :
    (wordConditional condition left right aig).2.decls.size ≤ aig.decls.size + 3 * w := ite_size _ _

end FairDivision.Optimization.AIGRawBuilder
