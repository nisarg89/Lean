import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeHeaderSemantic
import Mathlib.Tactic

/-!
# Length guard for a public natural field

The fixed reader first finds the unary terminator. If fewer physical
Boolean words remain than the declared binary count, it records an
invalid field immediately. Otherwise it invokes the capped binary
reader. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedNatHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeUnaryRAM
open CircuitCappedBinaryTotalHeaderRAM
open LiteralBitEmitterRAM

def readLengthGuardedNatHeader : Com :=
  .seq readSafeUnaryHeader
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.ite
        (.lt (.var "input.remaining")
          (.var "graph.header.len"))
        (.assign "input.valid" (.lit 0))
        readTotalCappedBinaryHeader)
      .skip)

/-- A field whose unary prefix advertises more bits than remain is
rejected before any binary-place multiplication. -/
theorem readLengthGuardedNatHeader_truncated
    (B k : ℕ) (rest : List Bool)
    (cap : ℕ)
    (hB : 1 < B)
    (hcount : k + 1 < B)
    (hshort : rest.length < k)
    (hinputB :
      (bitWords
        (List.replicate k true ++
          false :: rest)).length < B)
    (hcapB : cap < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (List.replicate k true ++
            false :: rest) ∧
        σ.vars "input.remaining" =
          (bitWords
            (List.replicate k true ++
              false :: rest)).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readLengthGuardedNatHeader
      (fun σ τ =>
        τ.vars "graph.header.len" = k ∧
        τ.vars "input.valid" = 0 ∧
        τ.inp = bitWords rest ∧
        τ.vars "input.remaining" =
          rest.length ∧
        τ.vars "input.cap" = cap ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (k + 1) + 70) := by
  intro σ ⟨hin, hremaining, hcap,
    hvalid, hbounded⟩
  have hwords :
      bitWords
        (List.replicate k true ++
          false :: rest) =
        List.replicate k 1 ++
          0 :: bitWords rest := by
    simp [bitWords, bitWord]
  have hprefix :
      σ.inp =
        List.replicate k 1 ++
          0 :: bitWords rest := by
    simpa [hwords] using hin
  have hremainingPrefix :
      σ.vars "input.remaining" =
        (List.replicate k 1 ++
          0 :: bitWords rest).length := by
    simpa [hwords] using hremaining
  obtain ⟨υ, hrUnary, hlenυ, _,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeUnaryHeader_spec B k
      (bitWords rest) hB hcount
      (by simpa [hwords] using hinputB))
      σ ⟨hprefix, hremainingPrefix,
        hvalid, hbounded⟩
  simp only [bitWords, List.length_map] at hremainingυ
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrUnary.frame_var "input.cap"
      (by decide)]
    exact hcap
  have houter :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using hB))
        (evalB_lit hB))
  have hinner :
      (Cond.lt (.var "input.remaining")
        (.var "graph.header.len")).evalB B υ =
          some true := by
    have hrestB : rest.length < B := by
      simp [bitWords] at hinputB
      omega
    simpa [hremainingυ, hlenυ,
      hshort] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ)
          (x := "input.remaining")
          (by simpa only [hremainingυ]
            using hrestB))
        (evalB_var (B := B) (σ := υ)
          (x := "graph.header.len")
          (by simpa only [hlenυ]
            using (show k < B by omega))))
  let τ := υ.setVar "input.valid" 0
  have hrInvalid : Run B
      (.assign "input.valid" (.lit 0))
      υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign
        (evalB_lit
          (by omega : 0 < B)))
  have hrInner : Run B
      (.ite
        (.lt (.var "input.remaining")
          (.var "graph.header.len"))
        (.assign "input.valid" (.lit 0))
        readTotalCappedBinaryHeader)
      υ τ 20 :=
    (Run.ite_true
      (d := readTotalCappedBinaryHeader)
      hinner hrInvalid).mono (by norm_num [Cond.size, Expr.size])
  have hrOuter : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.ite
          (.lt (.var "input.remaining")
            (.var "graph.header.len"))
          (.assign "input.valid" (.lit 0))
          readTotalCappedBinaryHeader)
        .skip) υ τ 40 :=
    (Run.ite_true (d := (.skip : Com))
      houter hrInner).mono (by norm_num [Cond.size, Expr.size])
  have hr : Run B
      readLengthGuardedNatHeader σ τ
      (100 * (k + 1) + 70) := by
    simpa [readLengthGuardedNatHeader,
      Nat.add_assoc] using
        (hrUnary.seq hrOuter).mono
          (by omega)
  refine ⟨τ, hr, ?_, ?_, ?_,
    ?_, ?_, hr.inpBounded hbounded,
    ?_⟩
  · simpa [τ, Env.setVar] using hlenυ
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hinυ
  · simpa [τ, Env.setVar,
      bitWords] using hremainingυ
  · simpa [τ, Env.setVar] using hcapυ
  · rw [hrInvalid.out_eq (by decide),
      houtυ]


/-- A unary prefix with no terminator takes the outer rejection branch
and never invokes the binary reader. -/
theorem readLengthGuardedNatHeader_missing_terminator
    (B cap : ℕ) (bits : List Bool)
    (hB : 1 < B)
    (hlength : bits.length + 1 < B)
    (hparse :
      FairDivision.FE.parseUnarySize bits = none) :
    Spec B
      (fun σ =>
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readLengthGuardedNatHeader
      (fun σ τ =>
        τ.vars "input.valid" = 0 ∧
        τ.inp = [] ∧
        τ.vars "input.remaining" = 0 ∧
        τ.vars "input.cap" = cap ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (bits.length + 1) + 34) := by
  intro σ ⟨hin, hremaining, hcap,
    hvalid, hbounded⟩
  obtain ⟨υ, hrUnary, _, _,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (CircuitSafeUnarySemantic.readSafeUnaryHeader_failed_parse
      B bits hB hlength hparse)
      σ ⟨hin, hremaining,
        hvalid, hbounded⟩
  have hcapυ : υ.vars "input.cap" = cap := by
    rw [hrUnary.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hcond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some false := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using (show 0 < B by omega)))
        (evalB_lit hB))
  have hrBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.ite
          (.lt (.var "input.remaining")
            (.var "graph.header.len"))
          (.assign "input.valid" (.lit 0))
          readTotalCappedBinaryHeader)
        .skip) υ υ 20 :=
    (Run.ite_false
      (c := (.ite
        (.lt (.var "input.remaining")
          (.var "graph.header.len"))
        (.assign "input.valid" (.lit 0))
        readTotalCappedBinaryHeader))
      hcond (Run.skip (B := B) (σ := υ))).mono
        (by norm_num [Cond.size, Expr.size])
  refine ⟨υ, ?_, hvalidυ,
    hinυ, hremainingυ, hcapυ,
    hboundedυ, houtυ⟩
  simpa [readLengthGuardedNatHeader,
    Nat.add_assoc] using
      hrUnary.seq hrBranch

end CircuitLengthGuardedNatHeaderRAM
end FairDivision.FE.Hardness
