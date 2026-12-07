import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeWireIndexRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedCanonicalRAM
import Mathlib.Tactic

/-!
# Canonical bounded wire-index read

The total wire reader agrees with the public index codec on a genuine
field. This lemma is the canonical branch used by the fixed gate-record
parser. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeWireIndexCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeWireIndexRAM
open CircuitLengthGuardedCanonicalRAM
open CircuitCappedBinaryLoopRAM
open LiteralBitEmitterRAM

/-- A genuine finite wire field passes both the self-delimiting header
and the declared wire-bound check. -/
theorem readSafeWireIndex_canonical
    {n B cap : ℕ} (u : Fin n)
    (tail : List ℕ)
    (hB : 2 ^ (Nat.size u.val + 1) < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hfit : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hinputB :
      (bitWords (pureWireIndexBits u) ++ tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWords (pureWireIndexBits u) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureWireIndexBits u) ++ tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeWireIndex
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "graph.header.decoded" = u.val ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (100 * (Nat.size u.val + 1) + 14 +
        64 * Nat.size u.val + 182) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  obtain ⟨υ, hrHeader, hdecoded,
    hinυ, hremainingυ, hcapυ,
    hvalidυ, hboundedυ, houtυ⟩ :=
    (readLengthGuardedNatHeader_canonical
      B u.val cap tail hB hcapB
      hfit (by simpa [pureWireIndexBits]
        using hinputB)) σ
      ⟨by simpa [pureWireIndexBits] using hin,
       by simpa [pureWireIndexBits] using
         hremaining,
       hcap, hvalid, hbounded⟩
  have hnυ : υ.vars "circuit.n" = n := by
    rw [hrHeader.frame_var "circuit.n"
      (by decide)]
    exact hn
  have houter :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ = some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hinner :
      (Cond.lt (.var "graph.header.decoded")
        (.var "circuit.n")).evalB B υ =
          some true := by
    simpa [hdecoded, hnυ, u.isLt] using
      (evalB_condLt
        (evalB_var (B := B) (σ := υ)
          (x := "graph.header.decoded")
          (by simpa only [hdecoded]
            using (show u.val < B by omega)))
        (evalB_var (B := B) (σ := υ)
          (x := "circuit.n")
          (by simpa only [hnυ] using hnB)))
  have hrInner : Run B
      (.ite
        (.lt (.var "graph.header.decoded")
          (.var "circuit.n"))
        .skip
        (.assign "input.valid" (.lit 0)))
      υ υ 20 :=
    (Run.ite_true
      (d := (.assign "input.valid" (.lit 0)))
      hinner (Run.skip (B := B) (σ := υ))).mono
        (by norm_num [Cond.size, Expr.size])
  have hrOuter : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.ite
          (.lt (.var "graph.header.decoded")
            (.var "circuit.n"))
          .skip
          (.assign "input.valid" (.lit 0)))
        .skip)
      υ υ 40 :=
    (Run.ite_true (d := (.skip : Com))
      houter hrInner).mono (by norm_num [Cond.size, Expr.size])
  refine ⟨υ, ?_, hnυ, hdecoded,
    hcapυ, hvalidυ, hinυ,
    hremainingυ, hboundedυ, ?_⟩
  · simpa [readSafeWireIndex,
      Nat.add_assoc] using hrHeader.seq hrOuter
  · exact houtυ

end CircuitSafeWireIndexCanonicalRAM
end FairDivision.FE.Hardness
