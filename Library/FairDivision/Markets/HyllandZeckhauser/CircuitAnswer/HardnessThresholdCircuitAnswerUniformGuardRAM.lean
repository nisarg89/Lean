import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerUniformCoreRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitAnswer.HardnessThresholdCircuitAnswerShortRecord

/-!
# Malformed-metadata guard for the fixed answer machine

The physical program rejects a claimed original-wire count greater
than the coordinate count, or a coordinate count greater than the
remaining payload length, before allocating or scanning any rational
array. The latter branch agrees with the public answer function because
each rational coordinate needs at least one Boolean bit. The command
is fixed across all source circuits and answer lengths.

The theorem here identifies exact output for canonical numeric metadata
and every Boolean threshold-answer word. A total all-natural-word
runtime proof and word-RAM-to-TM transfer remain to be written.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerUniformGuardRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open CircuitAnswerUniformMetadataRAM
open CircuitAnswerUniformCoreRAM
open CircuitAnswerWordBound

/-- One fixed guarded physical answer decoder. The two preflight tests
prevent malformed numeric metadata from driving a large array scan. -/
def guardedUniformCircuitAnswerCore : Com :=
  .seq readCircuitAnswerMetadata
    (.ite
      (.lt (.var "circuit.coord.count")
        (.var "circuit.count"))
      .skip
      (.ite
        (.lt (.var "input.remaining")
          (.var "circuit.coord.count"))
        .skip
        uniformCircuitAnswerBody))

/-- Exact canonical-source output on every Boolean threshold answer,
including a payload too short for its advertised coordinate count. -/
theorem guardedUniformCircuitAnswerCore_spec
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    Spec B
      (fun σ =>
        σ.arrs "circuit.coord.s" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.n" =
          List.replicate N 0 ∧
        σ.arrs "circuit.coord.d" =
          List.replicate N 0 ∧
        σ.inp = (bits.length + 2) ::
          n :: N :: bitWords bits ∧
        σ.InpBounded B)
      guardedUniformCircuitAnswerCore
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (thresholdToPureCircuitAnswerWord
            (pureCircuitBits C, bits)))
      (1000 * bits.length + 100) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  obtain ⟨hparser, _, hN, _, _, _⟩ :=
    circuitAnswerWordBound_conditions N bits
  have hsmall : 1 < B := by omega
  have hlen : bits.length + 2 < B := by
    have hself : bits.length + 1 <
        2 ^ (bits.length + 1) :=
      Nat.lt_two_pow_self
    omega
  dsimp only
  intro σ ⟨hs, hn, hd, hinp, hbounded⟩
  obtain ⟨υ, hmeta, hcountυ,
    hcoordCountυ, hinpυ, hremainingυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    readCircuitAnswerMetadata_spec
      B n N bits hsmall hlen σ
      ⟨hinp, hbounded⟩
  have hsυ : υ.arrs "circuit.coord.s" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.s"
      (by decide)]
    exact hs
  have hnυ : υ.arrs "circuit.coord.n" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.n"
      (by decide)]
    exact hn
  have hdυ : υ.arrs "circuit.coord.d" =
      List.replicate N 0 := by
    rw [hmeta.frame_arr "circuit.coord.d"
      (by decide)]
    exact hd
  have hfirst :
      (Cond.lt (.var "circuit.coord.count")
        (.var "circuit.count")).evalB B υ =
        some false := by
    have hnot : ¬ N < n := by omega
    simpa [hcoordCountυ, hcountυ, hnot] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcoordCountυ]
          using hN))
        (evalB_var (B := B) (σ := υ) (x := "circuit.count")
          (by simpa only [hcountυ]
          using (show n < B by omega))))
  have hbitsB : (bitWords bits).length < B := by
    have hself : bits.length <
        2 ^ (bits.length + 1) := by
      exact (Nat.lt_two_pow_self (n := _)).trans_le
        (Nat.pow_le_pow_right
          (by decide) (Nat.le_succ _))
    simpa [bitWords] using hself.trans hparser
  by_cases hshort : bits.length < N
  · have hsecond :
        (Cond.lt (.var "input.remaining")
          (.var "circuit.coord.count")).evalB B υ =
          some true := by
      have hlt : (bitWords bits).length < N := by
        simpa [bitWords] using hshort
      simpa [hremainingυ, hcoordCountυ, hlt]
        using (evalB_condLt
          (evalB_var (B := B) (σ := υ) (x := "input.remaining")
          (by simpa only [hremainingυ]
            using hbitsB))
          (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcoordCountυ]
            using hN)))
    have hinner : Run B
        (.ite (.lt (.var "input.remaining")
          (.var "circuit.coord.count"))
          .skip uniformCircuitAnswerBody)
        υ υ 5 := by
      simpa [Cond.size, Expr.size] using
        (Run.ite_true
          (d := uniformCircuitAnswerBody)
          hsecond (Run.skip (B := B) (σ := υ)))
    have houter : Run B
        (.ite (.lt (.var "circuit.coord.count")
          (.var "circuit.count"))
          .skip
          (.ite (.lt (.var "input.remaining")
            (.var "circuit.coord.count"))
            .skip uniformCircuitAnswerBody))
        υ υ 9 := by
      simpa [Cond.size, Expr.size] using
        (Run.ite_false
          (c := (.skip : Com)) hfirst hinner)
    have hdefault :=
      CircuitAnswerShortRecord.circuitAnswer_empty_of_short_record
        C bits hshort
    refine ⟨υ, ?_, ?_⟩
    · simpa [guardedUniformCircuitAnswerCore]
        using (hmeta.seq houter).mono (by omega)
    · simp [houtυ, hdefault, bitWords]
  · have hsecond :
        (Cond.lt (.var "input.remaining")
          (.var "circuit.coord.count")).evalB B υ =
          some false := by
      have hnot : ¬ (bitWords bits).length < N := by
        simpa [bitWords] using hshort
      simpa [hremainingυ, hcoordCountυ, hnot]
        using (evalB_condLt
          (evalB_var (B := B) (σ := υ) (x := "input.remaining")
          (by simpa only [hremainingυ]
            using hbitsB))
          (evalB_var (B := B) (σ := υ) (x := "circuit.coord.count")
          (by simpa only [hcoordCountυ]
            using hN)))
    obtain ⟨τ, hbody, houtBody⟩ :=
      uniformCircuitAnswerBody_spec C bits υ
        ⟨hsυ, hnυ, hdυ, hcoordCountυ,
          hcountυ, hinpυ, hremainingυ,
          hvalidυ, hboundedυ⟩
    have hinner : Run B
        (.ite (.lt (.var "input.remaining")
          (.var "circuit.coord.count"))
          .skip uniformCircuitAnswerBody)
        υ τ
        (4 + ((11 * N + 18) +
          ((250 * bits.length + 300 * N + 12) +
            (161 * n + 26)))) := by
      simpa [Cond.size, Expr.size] using
        (Run.ite_false (c := (.skip : Com))
          hsecond hbody)
    have houter : Run B
        (.ite (.lt (.var "circuit.coord.count")
          (.var "circuit.count"))
          .skip
          (.ite (.lt (.var "input.remaining")
            (.var "circuit.coord.count"))
            .skip uniformCircuitAnswerBody))
        υ τ
        (8 + ((11 * N + 18) +
          ((250 * bits.length + 300 * N + 12) +
            (161 * n + 26)))) := by
      simpa [Cond.size, Expr.size, ← Nat.add_assoc]
        using (Run.ite_false
          (c := (.skip : Com)) hfirst hinner)
    refine ⟨τ, ?_, ?_⟩
    · simpa [guardedUniformCircuitAnswerCore]
        using (hmeta.seq houter).mono (by omega)
    · simpa only [houtυ] using houtBody

/-- Exact execution of the one fixed guarded program from a fresh
zero-memory IMP+ environment and canonical numeric metadata. -/
theorem guardedUniformCircuitAnswerCore_from_initEnv
    {n gates : ℕ} (C : PureCircuit n gates)
    (bits : List Bool) (ext : String → ℕ)
    (hs : ext "circuit.coord.s" = n + gates * 4)
    (hn : ext "circuit.coord.n" = n + gates * 4)
    (hd : ext "circuit.coord.d" = n + gates * 4) :
    let N := n + gates * 4
    let B := circuitAnswerWordBound N bits
    ∃ τ,
      Run B guardedUniformCircuitAnswerCore
        (initEnv ext
          ((bits.length + 2) ::
            n :: N :: bitWords bits)) τ
        (1000 * bits.length + 100) ∧
      τ.out = bitWords
        (thresholdToPureCircuitAnswerWord
          (pureCircuitBits C, bits)) := by
  let N := n + gates * 4
  let B := circuitAnswerWordBound N bits
  let tape := (bits.length + 2) ::
    n :: N :: bitWords bits
  let σ := initEnv ext tape
  obtain ⟨hparser, _, hN, _, _, _⟩ :=
    circuitAnswerWordBound_conditions N bits
  have hsmall : 1 < B := by omega
  have hlen : bits.length + 2 < B := by
    have hself : bits.length + 1 <
        2 ^ (bits.length + 1) :=
      Nat.lt_two_pow_self
    omega
  have hinput : σ.InpBounded B := by
    intro v hv
    simp only [σ, tape, initEnv,
      List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact hlen
    · omega
    · exact hN
    · obtain ⟨b, _, rfl⟩ :=
        List.mem_map.mp hv
      cases b <;> simp [bitWord] <;> omega
  have hpre :
      σ.arrs "circuit.coord.s" =
        List.replicate N 0 ∧
      σ.arrs "circuit.coord.n" =
        List.replicate N 0 ∧
      σ.arrs "circuit.coord.d" =
        List.replicate N 0 ∧
      σ.inp = tape ∧ σ.InpBounded B := by
    exact ⟨by simp [σ, initEnv, N, hs], by simp [σ, initEnv, N, hn],
      by simp [σ, initEnv, N, hd], rfl, hinput⟩
  obtain ⟨τ, hrun, hout⟩ :=
    guardedUniformCircuitAnswerCore_spec
      C bits σ hpre
  refine ⟨τ, hrun, ?_⟩
  simpa [σ, initEnv] using hout

end CircuitAnswerUniformGuardRAM
end FairDivision.FE.Hardness
