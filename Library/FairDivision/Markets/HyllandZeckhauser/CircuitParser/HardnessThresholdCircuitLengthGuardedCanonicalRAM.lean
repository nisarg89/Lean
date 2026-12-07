import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedNatHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalCanonicalRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import Mathlib.Tactic

/-!
# Canonical path through the length-guarded natural reader

A genuine public natural header has its zero terminator, enough
binary bits, and a binary place below the input-derived cap. Both
fixed guards therefore enter the exact capped decoder. Source staged
without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeUnaryRAM
open CircuitLengthGuardedNatHeaderRAM
open CircuitCappedBinaryTotalCanonicalRAM
open CircuitCappedBinaryTotalHeaderRAM
open CircuitCappedBinaryLoopRAM
open GraphBitHeaderRAM LiteralBitEmitterRAM

/-- The total length-guarded fixed command decodes a canonical
natural field exactly. -/
theorem readLengthGuardedNatHeader_canonical
    (B n cap : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size n + 1) < B)
    (hcapB : cap < B)
    (hcapFit :
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat n))
    (hinputB :
      (bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (FairDivision.FE.lengthPrefixedNatBits n) ++
            tail ∧
        σ.vars "input.remaining" =
          (bitWords
            (FairDivision.FE.lengthPrefixedNatBits n) ++
            tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readLengthGuardedNatHeader
      (fun σ τ =>
        τ.vars "graph.header.decoded" = n ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (Nat.size n + 1) + 14 +
        64 * Nat.size n + 142) := by
  intro σ ⟨hin, hremaining,
    hcap, hvalid, hbounded⟩
  have hone : 1 < B := by
    have hpow : 2 ^ 1 ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right
        (by decide) (by omega)
    norm_num at hpow
    omega
  have hsizeB :
      Nat.size n + 1 < B := by
    have hself :
        Nat.size n + 1 <
          2 ^ (Nat.size n + 1) :=
      Nat.lt_two_pow_self
    omega
  have hunaryInput :
      σ.inp =
        List.replicate (Nat.size n) 1 ++
          0 :: (bitWords
            (Computability.encodeNat n) ++
              tail) := by
    rw [hin]
    exact bitWords_lengthPrefixedNatBits n tail
  have hunaryRemaining :
      σ.vars "input.remaining" =
        (List.replicate (Nat.size n) 1 ++
          0 :: (bitWords
            (Computability.encodeNat n) ++
              tail)).length := by
    rw [hremaining]
    rw [bitWords_lengthPrefixedNatBits]
  have hunaryLength :
      (List.replicate (Nat.size n) 1 ++
        0 :: (bitWords
          (Computability.encodeNat n) ++
            tail)).length < B := by
    rw [← bitWords_lengthPrefixedNatBits]
    exact hinputB
  obtain ⟨υ, hrUnary, hlenυ, _,
    hinυ, hremainingυ, hvalidυ,
    hboundedυ, houtυ⟩ :=
    (readSafeUnaryHeader_spec B
      (Nat.size n)
      (bitWords (Computability.encodeNat n) ++
        tail) hone hsizeB hunaryLength)
      σ ⟨hunaryInput,
        hunaryRemaining,
        hvalid, hbounded⟩
  have hcapυ :
      υ.vars "input.cap" = cap := by
    rw [hrUnary.frame_var "input.cap"
      (by decide)]
    exact hcap
  have hbinaryInput :
      (bitWords (Computability.encodeNat n) ++
        tail).length < B := by
    simp only [List.length_append,
      List.length_replicate,
      List.length_cons] at hunaryLength
    simp only [List.length_append]
    omega
  obtain ⟨τ, hrBinary, hdecodedτ,
    _, hcapτ, hinτ, hremainingτ,
    hvalidτ, hboundedτ, houtτ⟩ :=
    (readTotalCappedBinaryHeader_canonical
      B n cap tail hbinaryB hcapB
      hcapFit hbinaryInput)
      υ ⟨hlenυ, hcapυ, hinυ,
        hremainingυ, hvalidυ, hboundedυ⟩
  have houter :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ =
          some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using hone))
        (evalB_lit hone))
  have hinner :
      (Cond.lt (.var "input.remaining")
        (.var "graph.header.len")).evalB B υ =
          some false := by
    have hremainB :
        (bitWords (Computability.encodeNat n) ++
          tail).length < B := hbinaryInput
    have hnot :
        ¬ (bitWords (Computability.encodeNat n) ++
          tail).length < Nat.size n := by
      simp [bitWords, encodeNat_length]
    simpa only [hremainingυ, hlenυ, decide_eq_false hnot] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ)
          (x := "input.remaining")
          (by simpa only [hremainingυ]
            using hremainB))
        (evalB_var (B := B) (σ := υ)
          (x := "graph.header.len")
          (by simpa only [hlenυ]
            using (show Nat.size n < B by omega))))
  have hrInner : Run B
      (.ite
        (.lt (.var "input.remaining")
          (.var "graph.header.len"))
        (.assign "input.valid" (.lit 0))
        readTotalCappedBinaryHeader)
      υ τ (64 * Nat.size n + 82) :=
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
      υ τ (64 * Nat.size n + 142) :=
    (Run.ite_true (d := (.skip : Com))
      houter hrInner).mono (by norm_num [Cond.size, Expr.size] <;> omega)
  refine ⟨τ, ?_, hdecodedτ, hinτ,
    hremainingτ, hcapτ, hvalidτ,
    hboundedτ, ?_⟩
  · simpa [readLengthGuardedNatHeader,
      Nat.add_assoc] using
        hrUnary.seq hrOuter
  · exact houtτ.trans houtυ

end CircuitLengthGuardedCanonicalRAM
end FairDivision.FE.Hardness
