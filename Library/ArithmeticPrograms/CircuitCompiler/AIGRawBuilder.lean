import ArithmeticPrograms.CircuitCompiler.AIGBoolCircuit
import ArithmeticPrograms.CircuitCompiler.StdBitblastMultiplyBounds
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Add
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Sub
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Mul
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Eq
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Operations.Ult
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Const
import Mathlib.Tactic

/-!
# A raw-reference builder for the existing verified Std bit-blasters

Raw references allow a program's registers to retain their addresses as
the AIG grows. Loading a valid register returns its exact upstream Ref;
loading an invalid register returns false. The scoped program invariant
ensures only the exact branch is used. This avoids embedding a changing
AIG type in every application register while preserving the actual
upstream constructors and their correctness proofs.

Every operation is a pure finite circuit-construction function. The
state is the actual AIG, and the output registers contain literal fanins.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.AIGRawBuilder

open Std.Sat Std.Tactic.BVDecide
open BVExpr.bitblast

abbrev Wire := AIG.Fanin
abbrev Word (width : ℕ) := Fin width → Wire
abbrev Builder (α β : Type) [Hashable α] [DecidableEq α] := StateM (AIG α) β

variable {α : Type} [Hashable α] [DecidableEq α] {w : ℕ}

def validWire (aig : AIG α) (wire : Wire) : Prop := wire.gate < aig.decls.size

instance validWire_decidable (aig : AIG α) (wire : Wire) : Decidable (validWire aig wire) := by
  unfold validWire
  infer_instance
def validWord (aig : AIG α) (word : Word w) : Prop := ∀ i, validWire aig (word i)

def readRef (aig : AIG α) (wire : Wire) : AIG.Ref aig :=
  if h : validWire aig wire then ⟨wire.gate, wire.invert, h⟩
  else aig.mkConstCached false

def writeRef {aig : AIG α} (ref : AIG.Ref aig) : Wire := .mk ref.gate ref.invert

def readWord (aig : AIG α) (word : Word w) : AIG.RefVec aig w where
  refs := Vector.ofFn (fun i => writeRef (readRef aig (word i)))
  hrefs := by
    intro i hi
    simp only [Vector.getElem_ofFn, writeRef, AIG.Fanin.gate_mk]
    exact (readRef aig (word ⟨i, hi⟩)).hgate

def writeWord {aig : AIG α} (word : AIG.RefVec aig w) : Word w :=
  fun i => word.refs[i.val]

def denoteWire (aig : AIG α) (assign : α → Bool) (wire : Wire) : Bool :=
  AIG.denote assign ⟨aig, readRef aig wire⟩

def Represents (aig : AIG α) (assign : α → Bool) (word : Word w) (value : BitVec w) : Prop :=
  validWord aig word ∧ ∀ i, denoteWire aig assign (word i) = value.getLsbD i.val

@[simp] theorem read_write_ref {aig : AIG α} (ref : AIG.Ref aig) :
    readRef aig (writeRef ref) = ref := by
  simp [readRef, validWire, writeRef, ref.hgate]

@[simp] theorem readWord_get (aig : AIG α) (word : Word w) (i : Fin w) :
    (readWord aig word).get i.val i.isLt = readRef aig (word i) := by
  simp [readWord, AIG.RefVec.get, writeRef]

@[simp] theorem valid_write_ref {aig : AIG α} (ref : AIG.Ref aig) : validWire aig (writeRef ref) := by
  simpa [validWire, writeRef] using ref.hgate

@[simp] theorem valid_write_word {aig : AIG α} (word : AIG.RefVec aig w) : validWord aig (writeWord word) := by
  intro i
  exact word.hrefs i.isLt

@[simp] theorem denote_write_word {aig : AIG α} (assign : α → Bool)
    (word : AIG.RefVec aig w) (i : Fin w) :
    denoteWire aig assign (writeWord word i) = AIG.denote assign ⟨aig, word.get i.val i.isLt⟩ := by
  simp [denoteWire, writeWord, readRef, validWire, AIG.RefVec.get, word.hrefs]

/-- Literal addresses remain valid and keep their meanings in every
upstream prefix extension. -/
theorem wire_frame {old new : AIG α} (hPrefix : AIG.IsPrefix old.decls new.decls)
    (wire : Wire) (hWire : validWire old wire) (assign : α → Bool) :
    validWire new wire ∧ denoteWire new assign wire = denoteWire old assign wire := by
  have hNew : validWire new wire := hWire.trans_le hPrefix.size_le
  refine ⟨hNew, ?_⟩
  simp only [denoteWire, readRef, dif_pos hWire, dif_pos hNew]
  exact AIG.denote.eq_of_isPrefix ⟨old, ⟨wire.gate, wire.invert, hWire⟩⟩ new hPrefix

theorem word_frame {old new : AIG α} (hPrefix : AIG.IsPrefix old.decls new.decls)
    (assign : α → Bool) (word : Word w) (value : BitVec w)
    (h : Represents old assign word value) : Represents new assign word value := by
  constructor
  · intro i
    exact (wire_frame hPrefix (word i) (h.1 i) assign).1
  · intro i
    rw [(wire_frame hPrefix (word i) (h.1 i) assign).2, h.2 i]

/-- Transitivity for the upstream physical-array prefix relation. -/
theorem prefix_trans {a b c : AIG α}
    (hab : AIG.IsPrefix a.decls b.decls) (hbc : AIG.IsPrefix b.decls c.decls) :
    AIG.IsPrefix a.decls c.decls := by
  refine ⟨hab.size_le.trans hbc.size_le, ?_⟩
  intro i hi
  rw [hbc.idx_eq i (hi.trans_le hab.size_le), hab.idx_eq i hi]

/-- Store one actual cached scalar Boolean operation. -/
def booleanBinary
    (f : (aig : AIG α) → AIG.BinaryInput aig → AIG.Entrypoint α)
    (left right : Wire) : Builder α Wire := fun aig =>
  let result := f aig ⟨readRef aig left, readRef aig right⟩
  (writeRef result.ref, result.aig)

def constant (b : Bool) : Builder α Wire := fun aig => (writeRef (aig.mkConstCached b), aig)
def negate (wire : Wire) : Builder α Wire := fun aig => (wire.flip true, aig)
def conj := booleanBinary (α := α) AIG.mkAndCached
def disj := booleanBinary (α := α) AIG.mkOrCached
def xor := booleanBinary (α := α) AIG.mkXorCached
def beq := booleanBinary (α := α) AIG.mkBEqCached

def conditional (condition left right : Wire) : Builder α Wire := fun aig =>
  let result := aig.mkIfCached ⟨readRef aig condition, readRef aig left, readRef aig right⟩
  (writeRef result.ref, result.aig)

/-- Store an actual existing binary arithmetic bit-blaster result. -/
def binaryWord
    (f : (aig : AIG α) → AIG.BinaryRefVec aig w → AIG.RefVecEntry α w)
    (left right : Word w) : Builder α (Word w) := fun aig =>
  let result := f aig ⟨readWord aig left, readWord aig right⟩
  (writeWord result.vec, result.aig)

def add := binaryWord (α := α) (w := w) blastAdd
def sub := binaryWord (α := α) (w := w) blastSub
def mul := binaryWord (α := α) (w := w) blastMul

def wordConstant (value : BitVec w) : Builder α (Word w) := fun aig =>
  (writeWord (blastConst aig value), aig)

def wordPredicate
    (f : (aig : AIG α) → AIG.BinaryRefVec aig w → AIG.Entrypoint α)
    (left right : Word w) : Builder α Wire := fun aig =>
  let result := f aig ⟨readWord aig left, readWord aig right⟩
  (writeRef result.ref, result.aig)

def equal := wordPredicate (α := α) (w := w) BVPred.mkEq
def less := wordPredicate (α := α) (w := w) BVPred.mkUlt

def wordConditional (condition : Wire) (left right : Word w) : Builder α (Word w) := fun aig =>
  let result := AIG.RefVec.ite aig ⟨readRef aig condition, readWord aig left, readWord aig right⟩
  (writeWord result.vec, result.aig)

/-- Any lawful upstream word constructor extends the physical array and
returns valid literal references. -/
theorem binaryWord_prefix
    (f : {len : ℕ} → (aig : AIG α) → AIG.BinaryRefVec aig len → AIG.RefVecEntry α len)
    [AIG.LawfulVecOperator α AIG.BinaryRefVec f]
    (aig : AIG α) (left right : Word w) :
    AIG.IsPrefix aig.decls (binaryWord f left right aig).2.decls ∧
      validWord (binaryWord f left right aig).2 (binaryWord f left right aig).1 := by
  refine ⟨?_, valid_write_word _⟩
  exact AIG.LawfulVecOperator.isPrefix_aig (f := f) aig ⟨readWord aig left, readWord aig right⟩

/-- Generic semantic bridge to an existing upstream arithmetic theorem. -/
theorem binaryWord_correct
    (f : (aig : AIG α) → AIG.BinaryRefVec aig w → AIG.RefVecEntry α w)
    (operation : BitVec w → BitVec w → BitVec w)
    (hDenote : ∀ aig l r assign input,
      (∀ i hi, AIG.denote assign ⟨aig, input.lhs.get i hi⟩ = l.getLsbD i) →
      (∀ i hi, AIG.denote assign ⟨aig, input.rhs.get i hi⟩ = r.getLsbD i) →
      ∀ i hi, AIG.denote assign ⟨(f aig input).aig, (f aig input).vec.get i hi⟩ =
        (operation l r).getLsbD i)
    (aig : AIG α) (assign : α → Bool) (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    Represents (binaryWord f left right aig).2 assign (binaryWord f left right aig).1 (operation l r) := by
  refine ⟨valid_write_word _, ?_⟩
  intro i
  simp only [binaryWord, denote_write_word]
  apply hDenote aig l r assign ⟨readWord aig left, readWord aig right⟩
  · intro j hj
    rw [readWord_get aig left ⟨j, hj⟩]
    simpa only [denoteWire] using hl.2 ⟨j, hj⟩
  · intro j hj
    rw [readWord_get aig right ⟨j, hj⟩]
    simpa only [denoteWire] using hr.2 ⟨j, hj⟩

/-- The three arithmetic leaves are direct applications of upstream
verified bit-blasters, with no local arithmetic proof assumption. -/
theorem add_correct (aig : AIG α) (assign : α → Bool)
    (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    Represents (add left right aig).2 assign (add left right aig).1 (l + r) :=
  binaryWord_correct blastAdd (· + ·) denote_blastAdd aig assign left right l r hl hr

theorem sub_correct (aig : AIG α) (assign : α → Bool)
    (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    Represents (sub left right aig).2 assign (sub left right aig).1 (l - r) :=
  binaryWord_correct blastSub (· - ·) denote_blastSub aig assign left right l r hl hr

theorem mul_correct (aig : AIG α) (assign : α → Bool)
    (left right : Word w) (l r : BitVec w)
    (hl : Represents aig assign left l) (hr : Represents aig assign right r) :
    Represents (mul left right aig).2 assign (mul left right aig).1 (l * r) :=
  binaryWord_correct blastMul (· * ·) denote_blastMul aig assign left right l r hl hr

theorem wordConstant_correct (aig : AIG α) (assign : α → Bool) (value : BitVec w) :
    Represents (wordConstant value aig).2 assign (wordConstant value aig).1 value := by
  refine ⟨valid_write_word _, ?_⟩
  intro i
  simpa only [wordConstant, denote_write_word] using denote_blastConst aig value assign i.val i.isLt

end FairDivision.Optimization.AIGRawBuilder
