import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketBitGraphHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateTagRAM

/-!
# Physical length-prefixed wire-index field reader

Each Pure-Circuit gate field uses the same public self-delimiting
natural-number encoding as the threshold graph header. This fixed
wrapper reuses the unary and binary header steps and saves the decoded
number in the requested gate register. The bounded-index test belongs to the gate
record guard.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitWireFieldRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open GraphUnaryHeaderRAM GraphBinaryHeaderRAM LiteralBitEmitterRAM

/-- Read one framed natural and save it under a gate-field name. -/
def readWireField (dest : String) : Com :=
  .seq readUnaryHeader
    (.seq readBinaryHeader (.assign dest (.var "graph.header.decoded")))

/-- Canonical field values are read exactly, with a preserved suffix. -/
theorem readWireField_spec
    (dest : String) (k B : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size k + 1) < B)
    (hgraphB : k * k + k + 1 < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords
          (FairDivision.FE.lengthPrefixedNatBits k) ++ tail)
      (readWireField dest)
      (fun σ τ =>
        τ.vars dest = k ∧
        τ.inp = tail ∧ τ.out = σ.out)
      (((9 * (Nat.size k + 1) + 8) +
        (25 * Nat.size k + 22) + 2 + 4) + 2) := by
  intro σ hin
  have hsizeB : Nat.size k + 1 < B :=
    Nat.lt_two_pow_self.trans hbinaryB
  have hunary : σ.inp = List.replicate (Nat.size k) 1 ++
      0 :: (bitWords (Computability.encodeNat k) ++ tail) := by
    rw [hin]
    exact GraphBitHeaderRAM.bitWords_lengthPrefixedNatBits k tail
  obtain ⟨υ, hrUnary, hlen, _, hinυ, houtυ⟩ :=
    readUnaryHeader_spec B (Nat.size k) (bitWords (Computability.encodeNat k) ++ tail)
      (by omega) hsizeB σ hunary
  obtain ⟨θ, hrBinary, hdecoded, _, hinθ, houtθ⟩ :=
    readBinaryHeader_spec B k tail hbinaryB υ ⟨hlen, hinυ⟩
  have hkB : k < B := by omega
  have heval :
      (Expr.var "graph.header.decoded").evalB B θ = some k := by
    rw [← hdecoded]
    apply evalB_var
    rwa [hdecoded]
  let τ := θ.setVar dest k
  have hrCopy : Run B
      (.assign dest (.var "graph.header.decoded")) θ τ 2 := by
    simpa [τ, Expr.size] using (Run.assign heval)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · unfold readWireField
    exact (hrUnary.seq (hrBinary.seq hrCopy)).mono (by omega)
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hinθ
  · simpa [τ, Env.setVar] using houtθ.trans houtυ

end CircuitWireFieldRAM
end FairDivision.FE.Hardness
