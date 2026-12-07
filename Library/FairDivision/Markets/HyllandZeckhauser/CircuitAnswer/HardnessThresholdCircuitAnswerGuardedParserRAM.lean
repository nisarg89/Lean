import FairDivision.Markets.HyllandZeckhauser.GraphAnswer.HardnessHZGuardedPricesRAM

/-!
# Total guarded threshold-answer coordinate parser

The accepted parser in `HardnessThresholdCircuitAnswerParserRAM` is
sufficient for canonical rational answers. The complete `FPn` answer
map must also terminate on malformed Boolean words. Reusing the FE
validated entry reader gives exactly that parser behavior: an
incomplete entry sets the validity register to zero, while a complete
record leaves the unconsumed tail visible to the output guard.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitAnswerGuardedParserRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM
open HZEntryTrace HZPriceTableRAM HZGuardedPricesRAM

/-- Read exactly the public threshold coordinate count, validating each
framed rational entry before committing its value. -/
def guardedReadThresholdCoordinates (N : ℕ) : Com :=
  guardedReadPrices "circuit.coord" 0 N

/-- Exact all-word parser behavior and an instruction allowance linear
in the answer length and coordinate count. -/
theorem guardedReadThresholdCoordinates_spec
    (B N : ℕ) (bits : List Bool)
    (hB : 2 ^ (bits.length + 1) < B)
    (hN : N < B) :
    Spec B
      (fun σ =>
        Represents "circuit.coord"
          (List.replicate N 0) σ ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" =
          (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (guardedReadThresholdCoordinates N)
      (fun σ τ =>
        (match decodeEntryTrace N bits with
          | none =>
              τ.inp = [] ∧
              τ.vars "input.remaining" = 0 ∧
              τ.vars "input.valid" = 0
          | some trace =>
              Represents "circuit.coord"
                (trace.symbols.map
                  decodeRationalSymbolsDirect) τ ∧
              τ.inp = bitWords trace.rest ∧
              τ.vars "input.remaining" =
                (bitWords trace.rest).length ∧
              τ.vars "input.valid" = 1) ∧
        τ.out = σ.out)
      (200 * bits.length + 300 * N + 5) := by
  have hbase := guardedReadPrices_spec B 0 N
    "circuit.coord" (List.replicate N 0)
    bits hB (by simpa using hN) (by simp)
  intro σ hpre
  obtain ⟨τ, hrun, hresult, hout⟩ := hbase σ hpre
  refine ⟨τ, (by simpa [guardedReadThresholdCoordinates] using hrun), ?_, hout⟩
  cases htrace : decodeEntryTrace N bits with
  | none => simpa [htrace] using hresult
  | some trace =>
      have hcount : trace.symbols.length = N :=
        decodeEntryTrace_count N bits trace htrace
      have hlist : List.replicate N (0 : ℚ) =
          List.replicate
            (trace.symbols.map decodeRationalSymbolsDirect).length
            0 := by simp [hcount]
      simp only [htrace] at hresult
      rw [hlist, overwritePrices_zeroArray] at hresult
      exact hresult

end CircuitAnswerGuardedParserRAM
end FairDivision.FE.Hardness
