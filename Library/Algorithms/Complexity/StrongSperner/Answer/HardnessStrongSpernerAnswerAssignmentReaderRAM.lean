import Algorithms.Complexity.StrongSperner.Answer.HardnessStrongSpernerAnswerCopyAddresses
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitValueWriterRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Physical parser for the three-valued circuit assignment

Two literal input bits are converted to one numeric three-value code
and stored in the answer array. A fixed counted loop reads the entire
canonical assignment and leaves any following input untouched.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerAnswerAssignmentReaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open StrongSpernerAnswerCopyAddresses
open MarketTagArrayPrefix

private theorem assignmentBits_eq_flatMap {n : ℕ} (value : Fin n → PureValue) :
    pureAssignmentBits n value = (List.ofFn value).flatMap pureValueBits := by
  induction n with
  | zero => simp [pureAssignmentBits]
  | succ n ih =>
      simp [pureAssignmentBits, List.ofFn_succ, ih, List.flatMap_cons] <;> rfl

def readAssignmentCell : Com :=
  .seq (.read "answer.bit0")
    (.seq (.read "answer.bit1")
      (.seq
        (.assign "answer.value"
          (.add (.mul (.lit 2) (.var "answer.bit0")) (.var "answer.bit1")))
        (.store "answer.assignment" (.var "answer.cursor") (.var "answer.value"))))

/-- One actual two-bit read and physical array store. The unused `11`
record does not appear in a canonical three-valued assignment. -/
theorem readAssignmentCell_spec (B i : ℕ) (v : PureValue) (tail : List ℕ)
    (hB : 3 < B) (hiB : i < B) :
    Spec B
      (fun σ => σ.vars "answer.cursor" = i ∧
        i < (σ.arrs "answer.assignment").length ∧
        σ.inp = bitWords (pureValueBits v) ++ tail)
      readAssignmentCell
      (fun σ τ =>
        τ.arrs "answer.assignment" =
          (σ.arrs "answer.assignment").set i (valueCode v) ∧
        τ.inp = tail ∧ τ.out = σ.out ∧
        τ.vars "answer.cursor" = i)
      12 := by
  intro σ ⟨hCursor, hLength, hInput⟩
  cases v <;>
    dsimp [readAssignmentCell, pureValueBits, bitWords, bitWord, valueCode] at * <;>
    run_vcg <;> simp_all [bitWord] <;> omega

def readAssignmentStep : Com :=
  .seq readAssignmentCell
    (.assign "answer.cursor" (.add (.var "answer.cursor") (.lit 1)))

def readAssignment : Com :=
  .seq (.assign "answer.cursor" (.lit 0))
    (.while (.lt (.var "answer.cursor") (.var "answer.wires")) readAssignmentStep)

/-- Remaining unparsed assignment records after a given prefix. -/
def assignmentTail {n : ℕ} (value : Fin n → PureValue)
    (i : ℕ) (tail : List ℕ) : List ℕ :=
  bitWords (((List.ofFn value).drop i).flatMap pureValueBits) ++ tail

theorem assignmentTail_step {n : ℕ} (value : Fin n → PureValue)
    (i : Fin n) (tail : List ℕ) :
    assignmentTail value i.val tail =
      bitWords (pureValueBits (value i)) ++ assignmentTail value (i.val + 1) tail := by
  have hList : i.val < (List.ofFn value).length := by simpa using i.isLt
  have hDrop := List.cons_getElem_drop_succ (l := List.ofFn value) (n := i.val) (h := hList)
  unfold assignmentTail
  rw [← hDrop]
  simp [bitWords, List.flatMap_cons, List.map_append, List.append_assoc]

/-- Prefix array and input-suffix invariant for the fixed reader. -/
def AssignmentInvariant {n : ℕ} (value : Fin n → PureValue)
    (tail initialOutput : List ℕ) (σ : Env) : Prop :=
  σ.vars "answer.cursor" ≤ n ∧
  σ.vars "answer.wires" = n ∧
  PrefixFilled (assignmentWords value) (σ.arrs "answer.assignment")
    (σ.vars "answer.cursor") ∧
  σ.inp = assignmentTail value (σ.vars "answer.cursor") tail ∧
  σ.out = initialOutput

/-- Every assignment cell is read from the public tape, with linear
RAM cost and no preloaded assignment data. -/
theorem readAssignment_spec {n B : ℕ} (value : Fin n → PureValue)
    (tail : List ℕ) (hB : 3 < B) (hnB : n < B) :
    Spec B
      (fun σ => σ.vars "answer.wires" = n ∧
        (σ.arrs "answer.assignment").length = n ∧
        σ.inp = bitWords (pureAssignmentBits n value) ++ tail)
      readAssignment
      (fun σ τ => τ.arrs "answer.assignment" = assignmentWords value ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (20 * n + 6) := by
  intro σ ⟨hWires, hLength, hInput⟩
  let I := AssignmentInvariant value tail σ.out
  have hStep : Spec B (fun ρ => I ρ ∧ ρ.vars "answer.cursor" < n)
      readAssignmentStep
      (fun ρ τ => I τ ∧ τ.vars "answer.cursor" = ρ.vars "answer.cursor" + 1) 16 := by
    intro ρ ⟨⟨hLe, hWiresρ, hPrefix, hInputρ, hOutρ⟩, hLt⟩
    let i : Fin n := ⟨ρ.vars "answer.cursor", hLt⟩
    have hIndex : i.val < (ρ.arrs "answer.assignment").length := by
      have hh := hPrefix.1
      simp only [assignmentWords_length] at hh
      omega
    have hReadInput : ρ.inp = bitWords (pureValueBits (value i)) ++
        assignmentTail value (i.val + 1) tail := by
      rw [hInputρ, assignmentTail_step value i tail]
    obtain ⟨υ, hr, hArrayυ, hInputυ, hOutυ, hCursorυ⟩ :=
      (readAssignmentCell_spec B i.val (value i)
        (assignmentTail value (i.val + 1) tail) hB (i.isLt.trans hnB))
        ρ ⟨rfl, hIndex, hReadInput⟩
    have hPrefixυ : PrefixFilled (assignmentWords value)
        (υ.arrs "answer.assignment") (i.val + 1) := by
      rw [hArrayυ]
      have hCorrect : (assignmentWords value)[i.val] = valueCode (value i) := by
        simp [assignmentWords]
      rw [← hCorrect]
      exact PrefixFilled.step _ _ _ hPrefix (by simpa only [assignmentWords_length] using hLt)
    have hiNext : i.val + 1 < B := by omega
    have eNext : (Expr.add (.var "answer.cursor") (.lit 1)).evalB B υ =
        some (i.val + 1) := by
      apply evalB_bin
      · exact evalB_var_iff.mpr ⟨hCursorυ.symm, by rw [hCursorυ]; exact i.isLt.trans hnB⟩
      · exact evalB_lit (by omega)
      · exact hiNext
    let τ := υ.setVar "answer.cursor" (i.val + 1)
    have rInc : Run B (.assign "answer.cursor"
        (.add (.var "answer.cursor") (.lit 1))) υ τ 4 := by
      simpa [τ, Expr.size] using Run.assign eNext
    have rAll : Run B readAssignmentStep ρ τ 16 := by
      simpa [readAssignmentStep] using hr.seq rInc
    refine ⟨τ, rAll, ?_, by simp [τ, i]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [τ]
    · rw [rAll.frame_var "answer.wires" (by decide)]; exact hWiresρ
    · simpa [τ] using hPrefixυ
    · simpa [τ] using hInputυ
    · simpa [τ, hOutυ] using hOutρ
  have hLoop := Spec.forRangeZero "answer.cursor" "answer.wires" I n 16 hnB
    (fun ρ hρ => hρ.1) (fun ρ hρ => hρ.2.1) hStep
  have hInitial : I (σ.setVar "answer.cursor" 0) := by
    refine ⟨by simp, by simpa using hWires,
      PrefixFilled.zero _ _ (by simpa using hLength), ?_, by simp⟩
    simpa [assignmentTail, assignmentBits_eq_flatMap] using hInput
  obtain ⟨τ, hr, hFinal, hCursor⟩ := hLoop σ hInitial
  refine ⟨τ, by simpa [readAssignment] using hr, ?_, ?_, hFinal.2.2.2.2⟩
  · have hh := hFinal.2.2.1
    rw [hCursor] at hh
    apply PrefixFilled.finish
    simpa only [assignmentWords_length] using hh
  · have hh := hFinal.2.2.2.1
    have hd : (List.ofFn value).drop n = [] := List.drop_eq_nil_of_le (by simp)
    simpa [hCursor, assignmentTail, hd, bitWords] using hh

end StrongSpernerAnswerAssignmentReaderRAM
end FairDivision.FE.Hardness
