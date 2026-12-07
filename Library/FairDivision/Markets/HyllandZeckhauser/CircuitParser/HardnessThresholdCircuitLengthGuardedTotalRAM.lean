import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeHeaderSemantic
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalHeaderRAM
import Mathlib.Tactic

/-!
# Total public natural reader on arbitrary Boolean words

The semantic parser cases line up with the physical branches: missing
unary terminator, too-short binary body, or a full body that either
fits the input-derived cap or is rejected there. A successful
physical read agrees exactly with the public pure decoder. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedTotalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeUnaryRAM
open CircuitSafeHeaderSemantic
open CircuitLengthGuardedNatHeaderRAM
open CircuitCappedBinaryTotalHeaderRAM
open LiteralBitEmitterRAM

/-- On every bounded Boolean source suffix, the fixed natural reader
terminates. Whenever it reports success, its decoded value and
remaining physical suffix are those of the public pure parser. -/
theorem readLengthGuardedNatHeader_total
    (B cap : ℕ) (bits : List Bool)
    (hB : 2 < B)
    (hcapPos : 0 < cap)
    (hwidth : 4 * cap < B)
    (hinputB : bits.length + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = bits.length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readLengthGuardedNatHeader
      (fun σ τ =>
        τ.vars "input.cap" = cap ∧
        τ.vars "input.remaining" =
          τ.inp.length ∧
        (τ.vars "input.valid" = 0 ∨
          ∃ n tail,
            FairDivision.FE.decodeLengthPrefixedNatPrefix
              bits = some (n, tail) ∧
            τ.vars "input.valid" = 1 ∧
            τ.vars "graph.header.decoded" = n ∧
            n < B ∧
            n < 4 * cap ∧
            τ.inp = bitWords tail) ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (400 * (bits.length + 1) + 400) := by
  intro σ ⟨hin, hremaining, hcap,
    hvalid, hbounded⟩
  cases hu : FairDivision.FE.parseUnarySize bits with
  | none =>
      obtain ⟨τ, hr, hvalidτ,
        hinτ, hremainingτ, hcapτ,
        hboundedτ, houtτ⟩ :=
        (readLengthGuardedNatHeader_missing_terminator
          B cap bits (by omega)
          hinputB hu)
          σ ⟨hin, hremaining,
            hcap, hvalid, hbounded⟩
      refine ⟨τ, hr.mono (by omega),
        hcapτ, ?_, Or.inl hvalidτ,
        hboundedτ, houtτ⟩
      simpa [hinτ] using hremainingτ
  | some kt =>
      rcases kt with ⟨k, rest⟩
      have hshape :
          bits = List.replicate k true ++
            false :: rest :=
        CircuitSafeUnarySemantic.parseUnarySize_success_shape
          bits k rest hu
      have hkLength : k + 1 ≤ bits.length := by
        rw [hshape]
        simp
      have hkB : k + 1 < B := by omega
      by_cases hk : k ≤ rest.length
      · have hword :
            bitWords bits =
              List.replicate k 1 ++
                0 :: bitWords rest := by
          rw [hshape]
          simp [bitWords, bitWord]
        have hwhole :
            (List.replicate k 1 ++
              0 :: bitWords rest).length < B := by
          rw [← hword]
          simpa [bitWords] using
            (show bits.length < B by omega)
        obtain ⟨υ, hrUnary, hlenυ,
          _, hinυ, hremainingυ,
          hvalidυ, hboundedυ,
          houtυ⟩ :=
          (readSafeUnaryHeader_spec B k
            (bitWords rest) (by omega)
            hkB hwhole)
            σ ⟨by simpa [hword] using hin,
              by
                rw [hremaining, hshape]
                simp [bitWords],
              hvalid, hbounded⟩
        have hcapυ :
            υ.vars "input.cap" = cap := by
          rw [hrUnary.frame_var "input.cap"
            (by decide)]
          exact hcap
        let body := rest.take k
        let tail := rest.drop k
        have hbodyLength : body.length = k := by
          exact List.length_take_of_le hk
        have hrestSplit :
            rest = body ++ tail := by
          simpa [body, tail] using
            (List.take_append_drop k rest).symm
        have hbinaryInput :
            (bitWords body ++
              bitWords tail).length < B := by
          have hrestB : rest.length < B := by
            rw [hshape] at hinputB
            simp at hinputB
            omega
          simpa [hrestSplit, bitWords,
            List.map_append] using hrestB
        have hinBinary :
            υ.inp = bitWords body ++
              bitWords tail := by
          rw [hinυ, hrestSplit]
          simp [bitWords, List.map_append]
        have hremainingBinary :
            υ.vars "input.remaining" =
              (bitWords body ++
                bitWords tail).length := by
          rw [hremainingυ]
          simpa [hrestSplit, bitWords,
            List.map_append]
        obtain ⟨τ, hrBinary,
          _, _, hcapτ, hresultτ,
          hboundedτ, houtτ⟩ :=
          (readTotalCappedBinaryHeader_boolean
            B cap body (bitWords tail)
            hB hcapPos hwidth hbinaryInput)
            υ ⟨by simpa [hbodyLength]
                using hlenυ,
              hcapυ, hinBinary,
              hremainingBinary,
              hvalidυ, hboundedυ⟩
        have houter :
            (Cond.eq (.var "input.valid")
              (.lit 1)).evalB B υ =
                some true := by
          simpa [hvalidυ] using
            (evalB_condEq
              (evalB_var (B := B) (σ := υ)
                (x := "input.valid")
                (by simpa only [hvalidυ]
                  using (show 1 < B by omega)))
              (evalB_lit
                (by omega : 1 < B)))
        have hinner :
            (Cond.lt (.var "input.remaining")
              (.var "graph.header.len")).evalB B υ =
                some false := by
          have hrestB : rest.length < B := by
            rw [hshape] at hinputB
            simp at hinputB
            omega
          have hnot : ¬ rest.length < k := by
            omega
          simpa [hremainingυ, bitWords,
            hlenυ, hnot] using
            (evalB_condLt
              (evalB_var (B := B) (σ := υ)
                (x := "input.remaining")
                (by simpa [hremainingυ,
                  bitWords] using hrestB))
              (evalB_var (B := B) (σ := υ)
                (x := "graph.header.len")
                (by simpa only [hlenυ]
                  using (show k < B by omega))))
        have hrInner : Run B
            (.ite
              (.lt (.var "input.remaining")
                (.var "graph.header.len"))
              (.assign "input.valid" (.lit 0))
              readTotalCappedBinaryHeader)
            υ τ (100 * body.length + 140) :=
          (Run.ite_false
            (c := (.assign "input.valid"
              (.lit 0))) hinner hrBinary).mono
              (by norm_num [Cond.size, Expr.size] <;> omega)
        have hrOuter : Run B
            (.ite (.eq (.var "input.valid")
                (.lit 1))
              (.ite
                (.lt (.var "input.remaining")
                  (.var "graph.header.len"))
                (.assign "input.valid" (.lit 0))
                readTotalCappedBinaryHeader)
              .skip)
            υ τ (100 * body.length + 180) :=
          (Run.ite_true (d := (.skip : Com))
            houter hrInner).mono (by norm_num [Cond.size, Expr.size] <;> omega)
        have hrWhole : Run B
            readLengthGuardedNatHeader
            σ τ
            (400 * (bits.length + 1) + 400) := by
          simpa [readLengthGuardedNatHeader]
            using
              (hrUnary.seq hrOuter).mono
                (by simp only [hbodyLength]; omega)
        have hdecode :
            FairDivision.FE.decodeLengthPrefixedNatPrefix
              bits =
                some (Computability.decodeNat body,
                  tail) := by
          simp [FairDivision.FE.decodeLengthPrefixedNatPrefix,
            hu, hk, body, tail]
        rcases hresultτ with hgood | hbad
        · rcases hgood with
            ⟨hgoodValid, hdecoded,
              hdecodedBound, hdecodedCap,
              hinTail, hremainingTail⟩
          refine ⟨τ, hrWhole, hcapτ,
            ?_, Or.inr ⟨_, _, hdecode,
              hgoodValid, hdecoded,
              by simpa [hdecoded] using
                hdecodedBound,
              by simpa [hdecoded] using
                hdecodedCap, hinTail⟩,
            hboundedτ, houtτ.trans houtυ⟩
          simpa [hinTail, bitWords] using
            hremainingTail
        · rcases hbad with
            ⟨hbadValid, hbadRemaining,
              _⟩
          exact ⟨τ, hrWhole, hcapτ,
            hbadRemaining,
            Or.inl hbadValid,
            hboundedτ, houtτ.trans houtυ⟩
      · have hshort : rest.length < k := by
          omega
        have hwords :
            bitWords bits =
              bitWords
                (List.replicate k true ++
                  false :: rest) := by
          rw [hshape]
        have hremainingWords :
            bits.length =
              (bitWords
                (List.replicate k true ++
                  false :: rest)).length := by
          rw [hshape]
          simp [bitWords]
        obtain ⟨τ, hr, _,
          hvalidτ, hinτ, hremainingτ,
          hcapτ, hboundedτ,
          houtτ⟩ :=
          (readLengthGuardedNatHeader_truncated
            B k rest cap (by omega)
            hkB hshort
            (by simpa [hremainingWords]
              using (show bits.length < B by omega))
            (by omega))
            σ ⟨by simpa [hwords] using hin,
              by simpa [hremainingWords]
                using hremaining,
              hcap, hvalid, hbounded⟩
        refine ⟨τ, hr.mono (by omega),
          hcapτ, ?_, Or.inl hvalidτ,
          hboundedτ, houtτ⟩
        simpa [hinτ, bitWords] using
          hremainingτ

end CircuitLengthGuardedTotalRAM
end FairDivision.FE.Hardness
