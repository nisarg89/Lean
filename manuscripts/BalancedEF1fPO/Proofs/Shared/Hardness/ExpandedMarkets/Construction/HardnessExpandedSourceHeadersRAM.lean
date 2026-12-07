import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDimensionHeadersRAM
import ArithmeticPrograms.Rational.RationalTableBitstream
import Mathlib.Tactic

/-!
# Physical header reader for a square FE source instance

An outer self-delimiting length field gives the table reader its safe
remaining-input count. The next two public fields are the source agent
and good counts; for the square source both are `n`. This uses the
same fixed three-header program as the FE grid-query reader.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedSourceHeadersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM

/-- Framed physical source tape accepted by the fixed parser. -/
def framedSquareSourceBits {n : ℕ}
    (u : Fin n → Fin n → ℚ) (tail : List Bool) :
    List Bool :=
  FairDivision.FE.lengthPrefixedNatBits
      (FairDivision.FE.rationalInstanceBits u).length ++
    FairDivision.FE.rationalInstanceBits u ++ tail

set_option maxHeartbeats 2000000 in
/-- The shared three-header command recovers the square dimensions and
leaves the first rational entry at the tape head. -/
theorem readSquareSourceHeaders_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ) (tail : List Bool)
    (hOuter : 2 ^
      (Nat.size (FairDivision.FE.rationalInstanceBits u).length + 1) < B)
    (hN : 2 ^ (Nat.size n + 1) < B) :
    Spec B
      (fun σ =>
        σ.inp = bitWords (framedSquareSourceBits u tail))
      readThreeRawHeaders
      (fun σ τ =>
        τ.vars "raw.bodyLength" =
          (FairDivision.FE.rationalInstanceBits u).length ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧
        τ.inp = bitWords
          (FairDivision.FE.rationalTableBits u ++ tail) ∧
        τ.out = σ.out)
      (headerCost (FairDivision.FE.rationalInstanceBits u).length +
        2 + headerCost n + 2 + headerCost n + 2) := by
  intro σ hinp
  let body := FairDivision.FE.rationalInstanceBits u
  let table := FairDivision.FE.rationalTableBits u
  have houterInput : σ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits body.length) ++
        bitWords (body ++ tail) := by
    simpa [framedSquareSourceBits, body, bitWords,
      List.map_append, List.append_assoc] using hinp
  obtain ⟨υ, houterRun, houterLength,
    hbodyInput, houtυ⟩ :=
    (FairDivision.FE.SpernerRawGridLengthFieldRAM.readRawLengthField_spec
      B body.length (bitWords (body ++ tail)) hOuter)
      σ houterInput
  have hbodyB : body.length < B := by
    have hs := Nat.lt_size_self body.length
    have hp : 2 ^ (Nat.size body.length) ≤
        2 ^ (Nat.size body.length + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hs.trans_le hp).trans hOuter
  let θ := υ.setVar "raw.bodyLength" body.length
  have hsaveBody : Run B
      (.assign "raw.bodyLength" (.var "raw.instance.length"))
      υ θ 2 := by
    simpa only [θ, Expr.size, houterLength] using
      (Run.assign (x := "raw.bodyLength")
        (evalB_var (B := B) (σ := υ)
          (x := "raw.instance.length")
          (by simpa [houterLength] using hbodyB)))
  have hnInput : θ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
      bitWords (FairDivision.FE.lengthPrefixedNatBits n ++
        table ++ tail) := by
    rw [hsaveBody.frame_inp (by decide), hbodyInput]
    simp [body, FairDivision.FE.rationalInstanceBits,
      table, bitWords, List.map_append, List.append_assoc]
  obtain ⟨ξ, hnRun, hnValue, hnTail, houtξ⟩ :=
    (FairDivision.FE.SpernerRawGridLengthFieldRAM.readRawLengthField_spec
      B n
      (bitWords (FairDivision.FE.lengthPrefixedNatBits n ++
        table ++ tail)) hN) θ hnInput
  have hnB : n < B := by
    have hs := Nat.lt_size_self n
    have hp : 2 ^ (Nat.size n) ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hs.trans_le hp).trans hN
  let ζ := ξ.setVar "fe.n" n
  have hsaveN : Run B
      (.assign "fe.n" (.var "raw.instance.length"))
      ξ ζ 2 := by
    simpa only [ζ, Expr.size, hnValue] using
      (Run.assign (x := "fe.n")
        (evalB_var (B := B) (σ := ξ)
          (x := "raw.instance.length")
          (by simpa [hnValue] using hnB)))
  have hmInput : ζ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords (table ++ tail) := by
    rw [hsaveN.frame_inp (by decide), hnTail]
    simp [bitWords, List.map_append, List.append_assoc]
  obtain ⟨η, hmRun, hmValue, hmTail, houtη⟩ :=
    (FairDivision.FE.SpernerRawGridLengthFieldRAM.readRawLengthField_spec
      B n (bitWords (table ++ tail)) hN) ζ hmInput
  let τ := η.setVar "fe.m" n
  have hsaveM : Run B
      (.assign "fe.m" (.var "raw.instance.length"))
      η τ 2 := by
    simpa only [τ, Expr.size, hmValue] using
      (Run.assign (x := "fe.m")
        (evalB_var (B := B) (σ := η)
          (x := "raw.instance.length")
          (by simpa [hmValue] using hnB)))
  have hRun := houterRun.seq (hsaveBody.seq
    (hnRun.seq (hsaveN.seq (hmRun.seq hsaveM))))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [readThreeRawHeaders] using
      hRun.mono (K' := headerCost (FairDivision.FE.rationalInstanceBits u).length +
        2 + headerCost n + 2 + headerCost n + 2)
        (by dsimp only [headerCost, body]; omega)
  · rw [hsaveM.frame_var "raw.bodyLength" (by decide),
      hmRun.frame_var "raw.bodyLength" (by decide),
      hsaveN.frame_var "raw.bodyLength" (by decide),
      hnRun.frame_var "raw.bodyLength" (by decide)]
    simp [θ, body]
  · rw [hsaveM.frame_var "fe.n" (by decide),
      hmRun.frame_var "fe.n" (by decide)]
    simp [ζ]
  · simp [τ]
  · rw [hsaveM.frame_inp (by decide)]
    exact hmTail
  · calc
      τ.out = η.out := hsaveM.out_eq (by decide)
      _ = ζ.out := houtη
      _ = ξ.out := hsaveN.out_eq (by decide)
      _ = θ.out := houtξ
      _ = υ.out := hsaveBody.out_eq (by decide)
      _ = σ.out := houtυ

end ExpandedSourceHeadersRAM
end FairDivision.FE.Hardness
