import Mathlib.Data.List.GetD
import ArithmeticPrograms.Rational.RationalPostorderCode
import Lax109476Proofs.RamFractionInterface
import Lax109476Proofs.RamCopy
import Lax109476Proofs.RamArrayResult
import Lax109476Proofs.RamZeroArray
import Lax109476Proofs.RamWriteVector
import Lax808846Proofs.Tactic
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# One fixed actual rational postorder RAM interpreter

The command is independent of the expression and its dimensions. It reads
six natural fields per instruction, loads earlier reduced rational values,
performs the imported exact Lax arithmetic, and stores the canonical result
in the current result cell. The zero/basis variable instruction is an exact
integer comparison. This is actual rational execution, not circuit building.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalPostorderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface Lax109476Proofs.RationalArithmeticBounds
open RationalPostorderExpressions

private def field (j : ℕ) : Lax808846Proofs.Imp.Expr :=
  .get "post.code" (.add (.lit 2) (.add (.mul (.lit 6) (.var "post.pc")) (.lit j)))

/-- Read exactly one literal fixed-width instruction record. -/
def readInstruction : Com :=
  .seq (.assign "post.tag" (field 0))
  (.seq (.assign "post.a" (field 1))
  (.seq (.assign "post.b" (field 2))
  (.seq (.assign "post.s" (field 3))
  (.seq (.assign "post.n" (field 4)) (.assign "post.d" (field 5))))))

def loadLeft : Com := .seq (.assign "vec.i" (.var "post.a"))
  (Lax109476Proofs.RamRationalArrays.loadLeft "post.values")

def loadRight : Com := .seq (.assign "vec.i" (.var "post.b"))
  (Lax109476Proofs.RamRationalArrays.loadRight "post.values")

def literal : Com := .seq (.assign "rat.s" (.var "post.s"))
  (.seq (.assign "rat.n" (.var "post.n")) (.assign "rat.d" (.var "post.d")))

def «variable» : Com :=
  .seq (.assign "rat.s" (.lit 0))
  (.seq (.assign "rat.d" (.lit 1))
    (.ite (.eq (.var "post.basis") (.add (.var "post.a") (.lit 1)))
      (.assign "rat.n" (.lit 1)) (.assign "rat.n" (.lit 0))))

def negated : Com := .seq loadLeft
  (.seq (.assign "rat.s" (.sub (.lit 1) (.var "left.s")))
    (.seq (.assign "rat.n" (.var "left.n")) (.assign "rat.d" (.var "left.d"))))

def binary (operation : Com) : Com := .seq loadLeft (.seq loadRight operation)

/-- Literal tags 0/1/2/3/4/5 implement load/basis/neg/add/sub/mul. -/
def handler : Com :=
  .ite (.eq (.var "post.tag") (.lit 0)) literal
  (.ite (.eq (.var "post.tag") (.lit 1)) «variable»
  (.ite (.eq (.var "post.tag") (.lit 2)) negated
  (.ite (.eq (.var "post.tag") (.lit 3)) (binary addFraction)
  (.ite (.eq (.var "post.tag") (.lit 4)) (binary subtractFraction)
    (binary multiplyFraction)))))

def store : Com := .seq (.assign "vec.i" (.var "post.pc"))
  (storeReduced "post.values")

def step : Com := .seq readInstruction (.seq handler
  (.seq store (.assign "post.pc" (.add (.var "post.pc") (.lit 1)))))

def loop : Com := .seq (.assign "post.pc" (.lit 0))
  (.while (.lt (.var "post.pc") (.var "post.count")) step)

def «initialize» : Com := .seq (.assign "vec.n" (.var "post.count"))
  (Lax109476Proofs.RamZeroArray.zeroRationalArray "post.values")

/-- The last result is read through the existing exact array loader. -/
def finish : Com :=
  .seq (.assign "vec.i" (.sub (.var "post.count") (.lit 1)))
    (Lax109476Proofs.RamArrayResult.load "post.values")

/-- The complete numerical evaluator on a loaded literal code bank. -/
def evaluate : Com := .seq «initialize» (.seq loop finish)

/-- Exact six scalar fields selected by readInstruction. -/
def Selected (op : Instruction) (σ : Env) : Prop :=
  σ.vars "post.tag" = op.words.getD 0 0 ∧
  σ.vars "post.a" = op.words.getD 1 0 ∧
  σ.vars "post.b" = op.words.getD 2 0 ∧
  σ.vars "post.s" = op.words.getD 3 0 ∧
  σ.vars "post.n" = op.words.getD 4 0 ∧
  σ.vars "post.d" = op.words.getD 5 0

theorem readInstruction_spec (B basis : ℕ) (ops : List Instruction) (i : Fin ops.length)
    (hLength : 6*ops.length+6 < B)
    (hWords : ∀ w ∈ inputWords basis ops, w < B) :
    Spec B (fun σ => σ.arrs "post.code"=inputWords basis ops ∧ σ.vars "post.pc"=i.val)
      readInstruction (fun _ τ => Selected ops[i] τ) 200 := by
  have hField (j : Fin 6) : (code ops).getD (6*i.val+j.val) 0 = ops[i].words.getD j.val 0 :=
    code_field ops i j
  have hIndex (j : Fin 6) : 6*i.val+j.val < (code ops).length := by
    rw [code_length]
    have h:=i.isLt
    have hj:=j.isLt
    omega
  have hBound (j : Fin 6) : ops[i].words.getD j.val 0 < B := by
    rw [← hField j, List.getD_eq_getElem _ _ (hIndex j)]
    exact hWords _ (List.mem_append_right _ (List.getElem_mem (hIndex j)))
  have hFullField (j : Fin 6) :
      (inputWords basis ops).getD (2+(6*i.val+j.val)) 0 = ops[i].words.getD j.val 0 := by
    unfold inputWords
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simpa only [List.length_cons,List.length_nil,Nat.add_zero,Nat.add_sub_cancel_left] using hField j
  rintro σ ⟨hCode,hPC⟩
  have readField (η : Env) (j : Fin 6)
      (hArray : η.arrs "post.code" = inputWords basis ops)
      (hCounter : η.vars "post.pc" = i.val) :
      (field j.val).evalB B η = some (ops[i].words.getD j.val 0) := by
    have hiB : i.val < B := by have h := i.isLt; omega
    have hTimes : 6*i.val < B := by have h := i.isLt; omega
    have hSum : 6*i.val+j.val < B := by have h := i.isLt; have hj := j.isLt; omega
    have hIndexB : 2+(6*i.val+j.val) < B := by have h := i.isLt; have hj := j.isLt; omega
    have hIndexFull : 2+(6*i.val+j.val) < (inputWords basis ops).length := by
      simp only [inputWords,List.length_append,List.length_cons,List.length_nil,code_length]
      have h := i.isLt
      have hj := j.isLt
      omega
    have ePC : (Expr.var "post.pc").evalB B η = some i.val := by
      simpa only [hCounter] using
        (evalB_var (B := B) (σ := η) (x := "post.pc") (by rw [hCounter]; exact hiB))
    have eIndex := evalB_bin (op := .add) (evalB_lit (by omega : 2 < B))
      (evalB_bin (op := .add)
        (evalB_bin (op := .mul) (evalB_lit (by omega : 6 < B)) ePC hTimes)
        (evalB_lit (by have h := j.isLt; omega)) hSum) hIndexB
    have hRead := RunStep.eval_get B η "post.code"
      (.add (.lit 2) (.add (.mul (.lit 6) (.var "post.pc")) (.lit j.val)))
      (2+(6*i.val+j.val)) eIndex (by rw [hArray]; exact hIndexFull)
      (by rw [hArray,hFullField]; exact hBound j)
    simpa only [field,hArray,hFullField] using hRead
  let τ1 := σ.setVar "post.tag" (ops[i].words.getD 0 0)
  let τ2 := τ1.setVar "post.a" (ops[i].words.getD 1 0)
  let τ3 := τ2.setVar "post.b" (ops[i].words.getD 2 0)
  let τ4 := τ3.setVar "post.s" (ops[i].words.getD 3 0)
  let τ5 := τ4.setVar "post.n" (ops[i].words.getD 4 0)
  let τ6 := τ5.setVar "post.d" (ops[i].words.getD 5 0)
  have r1 := Run.assign (x := "post.tag") (readField σ 0 hCode hPC)
  have r2 := Run.assign (x := "post.a") (readField τ1 1
    (by simpa only [τ1,Env.setVar] using hCode) (by simp [τ1,Env.setVar,hPC]))
  have r3 := Run.assign (x := "post.b") (readField τ2 2
    (by simpa only [τ2,τ1,Env.setVar] using hCode) (by simp [τ2,τ1,Env.setVar,hPC]))
  have r4 := Run.assign (x := "post.s") (readField τ3 3
    (by simpa only [τ3,τ2,τ1,Env.setVar] using hCode) (by simp [τ3,τ2,τ1,Env.setVar,hPC]))
  have r5 := Run.assign (x := "post.n") (readField τ4 4
    (by simpa only [τ4,τ3,τ2,τ1,Env.setVar] using hCode) (by simp [τ4,τ3,τ2,τ1,Env.setVar,hPC]))
  have r6 := Run.assign (x := "post.d") (readField τ5 5
    (by simpa only [τ5,τ4,τ3,τ2,τ1,Env.setVar] using hCode) (by simp [τ5,τ4,τ3,τ2,τ1,Env.setVar,hPC]))
  refine ⟨τ6,(r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).mono (by decide),?_⟩
  simp [Selected,τ6,τ5,τ4,τ3,τ2,τ1,Env.setVar]

/-- Exact left operand, loaded from the earlier-result array. -/
theorem loadLeft_spec (B H : ℕ) (rs : List ℚ) (a : Fin rs.length)
    (hB : 2*H^2+3 < B) (hCount : rs.length < B) (hHeight : Height rs[a] H) :
    Spec B (fun σ => Represents "post.values" rs σ ∧ σ.vars "post.a"=a.val)
      loadLeft (fun _ τ => LeftValue rs[a] τ) 11 := by
  have h1 : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hLoad := Lax109476Proofs.RamRationalArrays.loadLeft_spec B "post.values" rs a.val a.isLt
    h1 (a.isLt.trans hCount) (hHeight.1.trans_lt hHB) (hHeight.2.trans_lt hHB)
  intro σ ⟨hRep,hA⟩
  run_vcg [hLoad]
  all_goals simp_all [loadLeft,Env.setVar,LeftValue,Represents,LeftOutput,
    canonical_fractionValue,rationalSign_le_one]

/-- Exact right operand; its load leaves all left operand fields unchanged. -/
theorem loadRight_spec (B H : ℕ) (rs : List ℚ) (b : Fin rs.length)
    (hB : 2*H^2+3 < B) (hCount : rs.length < B) (hHeight : Height rs[b] H) :
    Spec B (fun σ => Represents "post.values" rs σ ∧ σ.vars "post.b"=b.val)
      loadRight (fun _ τ => RightValue rs[b] τ) 11 := by
  have h1 : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hLoad := Lax109476Proofs.RamRationalArrays.loadRight_spec B "post.values" rs b.val b.isLt
    h1 (b.isLt.trans hCount) (hHeight.1.trans_lt hHB) (hHeight.2.trans_lt hHB)
  intro σ ⟨hRep,hA⟩
  run_vcg [hLoad]
  all_goals simp_all [loadRight,Env.setVar,RightValue,Represents,RightOutput,
    canonical_fractionValue,rationalSign_le_one]

private theorem represented_frame {B C : ℕ} {σ τ : Env} {c : Com}
    (hRun : Run B c σ τ C) (hc : c.warrs=[]) (rs : List ℚ)
    (h : Represents "post.values" rs σ) : Represents "post.values" rs τ := by
  simpa only [Represents,hRun.frame_arrs_eqOn hc] using h

/-- The literal leaf selected by the six opcode tests. -/
private def instructionBody : Instruction → Com
  | .literal _ => literal
  | .variable _ => «variable»
  | .neg _ => negated
  | .add _ _ => binary addFraction
  | .sub _ _ => binary subtractFraction
  | .mul _ _ => binary multiplyFraction

/-- Dispatch follows only the actual selected tag. The numerical leaf's
already proved trace is retained, so no arithmetic loop is unfolded. -/
private theorem handler_dispatch {B K : ℕ} (op : Instruction) {σ τ : Env}
    (hTag : σ.vars "post.tag" = op.words.getD 0 0)
    (hTagB : op.words.getD 0 0 < B)
    (hr : Run B (instructionBody op) σ τ K) :
    Run B handler σ τ (K+20) := by
  have eTag : (Expr.var "post.tag").evalB B σ = some (op.words.getD 0 0) := by
    simpa only [hTag] using
      (evalB_var (B := B) (σ := σ) (x := "post.tag") (by rw [hTag]; exact hTagB))
  have test (j : ℕ) (hj : j < B) :
      (Cond.eq (.var "post.tag") (.lit j)).evalB B σ =
        some (op.words.getD 0 0 == j) := evalB_condEq eTag (evalB_lit hj)
  cases op with
  | literal q =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_true (by simpa [Instruction.words] using test 0 (by omega)) hr).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)
  | «variable» j =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_false (by simpa [Instruction.words] using test 0 (by omega))
        (Run.ite_true (by simpa [Instruction.words] using test 1 (by omega)) hr)).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)
  | neg a =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_false (by simpa [Instruction.words] using test 0 (by omega))
        (Run.ite_false (by simpa [Instruction.words] using test 1 (by omega))
          (Run.ite_true (by simpa [Instruction.words] using test 2 (by omega)) hr))).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)
  | add a b =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_false (by simpa [Instruction.words] using test 0 (by omega))
        (Run.ite_false (by simpa [Instruction.words] using test 1 (by omega))
          (Run.ite_false (by simpa [Instruction.words] using test 2 (by omega))
            (Run.ite_true (by simpa [Instruction.words] using test 3 (by omega)) hr)))).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)
  | sub a b =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_false (by simpa [Instruction.words] using test 0 (by omega))
        (Run.ite_false (by simpa [Instruction.words] using test 1 (by omega))
          (Run.ite_false (by simpa [Instruction.words] using test 2 (by omega))
            (Run.ite_false (by simpa [Instruction.words] using test 3 (by omega))
              (Run.ite_true (by simpa [Instruction.words] using test 4 (by omega)) hr))))).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)
  | mul a b =>
      simp only [Instruction.words,List.getD_cons_zero] at hTagB
      unfold handler
      exact (Run.ite_false (by simpa [Instruction.words] using test 0 (by omega))
        (Run.ite_false (by simpa [Instruction.words] using test 1 (by omega))
          (Run.ite_false (by simpa [Instruction.words] using test 2 (by omega))
            (Run.ite_false (by simpa [Instruction.words] using test 3 (by omega))
              (Run.ite_false (by simpa [Instruction.words] using test 4 (by omega)) hr))))).mono (by simp only [Cond.size, Lax808846Proofs.Imp.Expr.size]; omega)

/-- Execute the two existing loaders and one already verified arithmetic
routine. Frames are transported before applying the arithmetic contract. -/
private theorem binary_spec (B H : ℕ) (rs : List ℚ) (a b : Fin rs.length)
    (hB : 2*H^2+3 < B) (hCount : rs.length < B)
    (ha : Height rs[a] H) (hb : Height rs[b] H)
    (operation : Com) (q : ℚ) (K : ℕ)
    (hOperation : Spec B (fun σ => LeftValue rs[a] σ ∧ RightValue rs[b] σ)
      operation (fun _ τ => FractionOutput q τ) K) :
    Spec B (fun σ => Represents "post.values" rs σ ∧
      σ.vars "post.a" = a.val ∧ σ.vars "post.b" = b.val)
      (binary operation) (fun _ τ => FractionOutput q τ) (K+22) := by
  rintro σ ⟨hRep,hA,hBIndex⟩
  obtain ⟨τ,hrA,hLeft⟩ := loadLeft_spec B H rs a hB hCount ha σ ⟨hRep,hA⟩
  have hRepτ := represented_frame hrA (by decide) rs hRep
  have hBτ : τ.vars "post.b" = b.val :=
    (hrA.frame_var "post.b" (by decide)).trans hBIndex
  obtain ⟨υ,hrR,hRight⟩ := loadRight_spec B H rs b hB hCount hb τ ⟨hRepτ,hBτ⟩
  have hLeftυ : LeftValue rs[a] υ := by
    simpa only [LeftValue,hrR.frame_var "left.s" (by decide),
      hrR.frame_var "left.n" (by decide),hrR.frame_var "left.d" (by decide)] using hLeft
  obtain ⟨ω,hrOp,hResult⟩ := hOperation υ ⟨hLeftυ,hRight⟩
  exact ⟨ω,(hrA.seq (hrR.seq hrOp)).mono (by omega),hResult⟩

/-- All operands are read from represented numerical arrays; the result is
computed by the actual imported rational routines. No evaluator assumption
occurs in the handler contract. -/
theorem handler_spec (B H basis : ℕ) (op : Instruction) (rs : List ℚ)
    (hB : 2*H^2+3 < B) (hCount : rs.length < B) (hBasis : basis < B)
    (hScope : op.Scoped rs.length)
    (hRegisters : ∀ q ∈ rs, Height q H)
    (hLiteral : ∀ q, op=Instruction.literal q → Height q H)
    (hVariable : ∀ j, op=Instruction.variable j → j+1 < B) :
    Spec B (fun σ => Selected op σ ∧ Represents "post.values" rs σ ∧ σ.vars "post.basis"=basis)
      handler (fun _ τ => FractionOutput (op.eval basis rs) τ)
      (200*H.size+1000) := by
  have h1 : 1 < B := by nlinarith
  have hHB : H < B := by nlinarith
  have hTagB : op.words.getD 0 0 < B := by
    cases op with
    | literal q => simpa [Instruction.words] using (show 0 < B by omega)
    | «variable» j => simp only [Instruction.words,List.getD_cons_zero]; omega
    | neg a => simp only [Instruction.words,List.getD_cons_zero]; omega
    | add a b => simp only [Instruction.words,List.getD_cons_zero]; omega
    | sub a b | mul a b =>
        have ha : a < rs.length := hScope.1
        have hHeight := hRegisters _ (List.getElem_mem ha)
        have hH : 1 ≤ H := (Nat.succ_le_iff.mpr (rs[a]).den_pos).trans hHeight.2
        simp only [Instruction.words,List.getD_cons_zero]
        nlinarith
  have hBody : Spec B
      (fun σ => Selected op σ ∧ Represents "post.values" rs σ ∧ σ.vars "post.basis"=basis)
      (instructionBody op) (fun _ τ => FractionOutput (op.eval basis rs) τ)
      (200*H.size+980) := by
    cases op with
    | literal q =>
        have hq := hLiteral q rfl
        have hnB := hq.1.trans_lt hHB
        have hdB := hq.2.trans_lt hHB
        have hsB := (rationalSign_le_one q).trans_lt h1
        rintro σ ⟨hSelected,hRep,hBasisσ⟩
        have hs : σ.vars "post.s" = rationalSign q := by
          simpa [Instruction.words,Lax109476.RationalEncoding.encodeRational,rationalSign]
            using hSelected.2.2.2.1
        have hn : σ.vars "post.n" = q.num.natAbs := by
          simpa [Instruction.words,Lax109476.RationalEncoding.encodeRational]
            using hSelected.2.2.2.2.1
        have hd : σ.vars "post.d" = q.den := by
          simpa [Instruction.words,Lax109476.RationalEncoding.encodeRational]
            using hSelected.2.2.2.2.2
        let τ1 := σ.setVar "rat.s" (rationalSign q)
        let τ2 := τ1.setVar "rat.n" q.num.natAbs
        let τ3 := τ2.setVar "rat.d" q.den
        have eS : (Lax808846Proofs.Imp.Expr.var "post.s").evalB B σ = some (rationalSign q) := by
          simpa only [hs] using
            (evalB_var (B := B) (σ := σ) (x := "post.s") (by rw [hs]; exact hsB))
        have eN : (Lax808846Proofs.Imp.Expr.var "post.n").evalB B τ1 = some q.num.natAbs := by
          have hn1 : τ1.vars "post.n" = q.num.natAbs := by simpa [τ1,Env.setVar] using hn
          simpa only [hn1] using
            (evalB_var (B := B) (σ := τ1) (x := "post.n") (by rw [hn1]; exact hnB))
        have eD : (Lax808846Proofs.Imp.Expr.var "post.d").evalB B τ2 = some q.den := by
          have hd2 : τ2.vars "post.d" = q.den := by simpa [τ2,τ1,Env.setVar] using hd
          simpa only [hd2] using
            (evalB_var (B := B) (σ := τ2) (x := "post.d") (by rw [hd2]; exact hdB))
        have r1 := Run.assign (x := "rat.s") eS
        have r2 := Run.assign (x := "rat.n") eN
        have r3 := Run.assign (x := "rat.d") eD
        refine ⟨τ3,?_,?_⟩
        · exact (r1.seq (r2.seq r3)).mono (by
            simp only [Lax808846Proofs.Imp.Expr.size]
            omega)
        · simpa [FractionOutput,τ3,τ2,τ1,Env.setVar,Instruction.eval]
            using And.intro (canonical_fractionValue q) (rationalSign_le_one q)
    | «variable» j =>
        have hj:=hVariable j rfl
        rintro σ ⟨hSelected,hRep,hBasisσ⟩
        unfold instructionBody
        run_vcg
        all_goals simp_all [«variable»,Selected,Instruction.words,Instruction.eval,
          variableValue,Env.setVar,FractionOutput,fractionValue,Bop.apply_add]
        all_goals omega
    | neg a =>
        have ha : a < rs.length := hScope
        have hHeight := hRegisters _ (List.getElem_mem ha)
        rintro σ ⟨hSelected,hRep,hBasisσ⟩
        have hIndex : σ.vars "post.a" = a := by
          simpa [Instruction.words] using hSelected.2.1
        obtain ⟨υ,hrLoad,hLeft⟩ := loadLeft_spec B H rs ⟨a,ha⟩ hB hCount hHeight
          σ ⟨hRep,hIndex⟩
        have hsB := hLeft.2.2.2.trans_lt h1
        have hnB : υ.vars "left.n" < B := by rw [hLeft.2.1]; exact hHeight.1.trans_lt hHB
        have hdB : υ.vars "left.d" < B := by rw [hLeft.2.2.1]; exact hHeight.2.trans_lt hHB
        let τ1 := υ.setVar "rat.s" (1-υ.vars "left.s")
        let τ2 := τ1.setVar "rat.n" (υ.vars "left.n")
        let τ3 := τ2.setVar "rat.d" (υ.vars "left.d")
        have eS : (Lax808846Proofs.Imp.Expr.sub (.lit 1) (.var "left.s")).evalB B υ =
            some (1-υ.vars "left.s") :=
          evalB_bin (op := .sub) (evalB_lit h1) (evalB_var hsB) (by
            simp only [Bop.apply_sub]
            omega)
        have eN : (Lax808846Proofs.Imp.Expr.var "left.n").evalB B τ1 = some (υ.vars "left.n") := by
          simpa [τ1,Env.setVar] using
            (evalB_var (B := B) (σ := τ1) (x := "left.n") (by simpa [τ1,Env.setVar] using hnB))
        have eD : (Lax808846Proofs.Imp.Expr.var "left.d").evalB B τ2 = some (υ.vars "left.d") := by
          simpa [τ2,τ1,Env.setVar] using
            (evalB_var (B := B) (σ := τ2) (x := "left.d") (by simpa [τ2,τ1,Env.setVar] using hdB))
        have r1 := Run.assign (x := "rat.s") eS
        have r2 := Run.assign (x := "rat.n") eN
        have r3 := Run.assign (x := "rat.d") eD
        have hFlip := fractionValue_flip (υ.vars "left.s") (υ.vars "left.n")
          (υ.vars "left.d") hLeft.2.2.2
        rw [hLeft.1] at hFlip
        have hResult : FractionOutput (-rs[a]) τ3 := by
          refine ⟨?_,?_,?_,?_⟩
          · simpa [τ3,τ2,τ1,Env.setVar] using hFlip
          · simpa [τ3,τ2,τ1,Env.setVar,Rat.neg_num] using hLeft.2.1
          · simpa [τ3,τ2,τ1,Env.setVar,Rat.neg_den] using hLeft.2.2.1
          · simpa [τ3,τ2,τ1,Env.setVar] using
              (show 1-υ.vars "left.s" ≤ 1 from Nat.sub_le _ _)
        refine ⟨τ3,?_,?_⟩
        · exact (hrLoad.seq (r1.seq (r2.seq r3))).mono (by
            simp only [Lax808846Proofs.Imp.Expr.size]
            omega)
        · simpa only [Instruction.eval,List.getD_eq_getElem _ _ ha] using hResult
    | add a b | sub a b | mul a b =>
        rcases hScope with ⟨ha,hb⟩
        have hA := hRegisters _ (List.getElem_mem ha)
        have hBHeight := hRegisters _ (List.getElem_mem hb)
        have hAdd := binary_spec B H rs ⟨a,ha⟩ ⟨b,hb⟩ hB hCount hA hBHeight
          addFraction _ _ (add_spec B H rs[a] rs[b] hB hA hBHeight)
        have hSub := binary_spec B H rs ⟨a,ha⟩ ⟨b,hb⟩ hB hCount hA hBHeight
          subtractFraction _ _ (subtract_spec B H rs[a] rs[b] hB hA hBHeight)
        have hMul := binary_spec B H rs ⟨a,ha⟩ ⟨b,hb⟩ hB hCount hA hBHeight
          multiplyFraction _ _ (multiply_spec B H rs[a] rs[b] hB hA hBHeight)
        rintro σ ⟨hSelected,hRep,hBasisσ⟩
        have hIndexA : σ.vars "post.a" = a := by
          simpa [Instruction.words] using hSelected.2.1
        have hIndexB : σ.vars "post.b" = b := by
          simpa [Instruction.words] using hSelected.2.2.1
        first
        | obtain ⟨τ,hr,hResult⟩ := hAdd σ ⟨hRep,hIndexA,hIndexB⟩
          refine ⟨τ,hr.mono (by omega),?_⟩
          simpa only [Instruction.eval,List.getD_eq_getElem _ _ ha,
            List.getD_eq_getElem _ _ hb] using hResult
        | obtain ⟨τ,hr,hResult⟩ := hSub σ ⟨hRep,hIndexA,hIndexB⟩
          refine ⟨τ,hr.mono (by omega),?_⟩
          simpa only [Instruction.eval,List.getD_eq_getElem _ _ ha,
            List.getD_eq_getElem _ _ hb] using hResult
        | obtain ⟨τ,hr,hResult⟩ := hMul σ ⟨hRep,hIndexA,hIndexB⟩
          refine ⟨τ,hr.mono (by omega),?_⟩
          simpa only [Instruction.eval,List.getD_eq_getElem _ _ ha,
            List.getD_eq_getElem _ _ hb] using hResult

  intro σ hσ
  obtain ⟨τ,hr,hResult⟩ := hBody σ hσ
  exact ⟨τ,(handler_dispatch op hσ.1.1 hTagB hr).mono (by omega),hResult⟩

end FairDivision.Optimization.RationalPostorderRAM
