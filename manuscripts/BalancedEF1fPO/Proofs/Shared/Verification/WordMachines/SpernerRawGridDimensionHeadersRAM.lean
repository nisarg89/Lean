import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDimensionHeaderCoreRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridLengthFieldRAM
import ArithmeticPrograms.Rational.RationalTableBitstream
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.CircuitWitnesses.SpernerKuhnTopPointQueryWord
import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnUniformLabelOracle
import Mathlib.Tactic

/-!
# Three length-prefixed fields of a raw FE grid query

The same fixed natural-header reader is called for the outer instance
length, the agent count, and the item count. Once those fields have
been consumed, the physical tape starts with exactly the row-major
rational table; the padded point field remains after it.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridDimensionHeadersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open SpernerRawGridLengthFieldRAM
open CRNT.Analysis.SpernerN

set_option maxHeartbeats 2000000 in

/-- Exact public-header parse; no table entry or point bit is consumed
by these three calls. -/
theorem readThreeRawHeaders_spec
    (B : ℕ) {d q m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ) (p : Pt d q)
    (hOuter : 2 ^
      (Nat.size (rationalInstanceBits v).length + 1) < B)
    (hN : 2 ^ (Nat.size (d + 1) + 1) < B)
    (hM : 2 ^ (Nat.size m + 1) < B) :
    Spec B
      (fun σ => σ.inp = bitWords
        (kuhnLabelQueryInputWord
          (rationalInstanceBits v)
          (kuhnTopPointQueryList p)))
      readThreeRawHeaders
      (fun σ τ =>
        τ.vars "raw.bodyLength" =
          (rationalInstanceBits v).length ∧
        τ.vars "fe.n" = d + 1 ∧
        τ.vars "fe.m" = m ∧
        τ.inp = bitWords
          (rationalTableBits v ++ kuhnTopPointQueryList p) ∧
        τ.out = σ.out)
      (headerCost (rationalInstanceBits v).length + 2 +
        headerCost (d + 1) + 2 + headerCost m + 2) := by
  intro σ hinp
  let point := kuhnTopPointQueryList p
  let table := rationalTableBits v
  let body := rationalInstanceBits v
  have houterInput : σ.inp =
      bitWords (lengthPrefixedNatBits body.length) ++
        bitWords (body ++ point) := by
    simpa [kuhnLabelQueryInputWord, bitWords,
      List.map_append] using hinp
  obtain ⟨υ, houterRun, houterLength,
    hbodyInput, houtυ⟩ :=
    (readRawLengthField_spec B body.length
      (bitWords (body ++ point)) hOuter)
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
    simpa [θ, Expr.size, houterLength] using
      (Run.assign
        (evalB_var (B := B) (σ := υ)
          (x := "raw.instance.length")
          (by simpa [houterLength] using hbodyB)))
  have hnInput : θ.inp =
      bitWords (lengthPrefixedNatBits (d + 1)) ++
      bitWords (lengthPrefixedNatBits m ++
        table ++ point) := by
    rw [hsaveBody.frame_inp (by decide), hbodyInput]
    simp [body, rationalInstanceBits, table,
      bitWords, List.map_append, List.append_assoc]
  obtain ⟨ξ, hnRun, hnValue, hnTail, houtξ⟩ :=
    (readRawLengthField_spec B (d + 1)
      (bitWords (lengthPrefixedNatBits m ++
        table ++ point)) hN) θ hnInput
  have hnB : d + 1 < B := by
    have hs := Nat.lt_size_self (d + 1)
    have hp : 2 ^ (Nat.size (d + 1)) ≤
        2 ^ (Nat.size (d + 1) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hs.trans_le hp).trans hN
  let ζ := ξ.setVar "fe.n" (d + 1)
  have hsaveN : Run B
      (.assign "fe.n" (.var "raw.instance.length"))
      ξ ζ 2 := by
    simpa [ζ, Expr.size, hnValue] using
      (Run.assign
        (evalB_var (B := B) (σ := ξ)
          (x := "raw.instance.length")
          (by simpa [hnValue] using hnB)))
  have hmInput : ζ.inp =
      bitWords (lengthPrefixedNatBits m) ++
        bitWords (table ++ point) := by
    rw [hsaveN.frame_inp (by decide), hnTail]
    simp [bitWords, List.map_append, List.append_assoc]
  obtain ⟨η, hmRun, hmValue, hmTail, houtη⟩ :=
    (readRawLengthField_spec B m
      (bitWords (table ++ point)) hM) ζ hmInput
  have hmB : m < B := by
    have hs := Nat.lt_size_self m
    have hp : 2 ^ (Nat.size m) ≤
        2 ^ (Nat.size m + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hs.trans_le hp).trans hM
  let τ := η.setVar "fe.m" m
  have hsaveM : Run B
      (.assign "fe.m" (.var "raw.instance.length"))
      η τ 2 := by
    simpa [τ, Expr.size, hmValue] using
      (Run.assign
        (evalB_var (B := B) (σ := η)
          (x := "raw.instance.length")
          (by simpa [hmValue] using hmB)))
  have hRun := houterRun.seq (hsaveBody.seq
    (hnRun.seq (hsaveN.seq (hmRun.seq hsaveM))))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [readThreeRawHeaders] using
      hRun.mono (K' := headerCost (rationalInstanceBits v).length + 2 +
        headerCost (d + 1) + 2 + headerCost m + 2)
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

end FairDivision.FE.SpernerRawGridDimensionHeadersRAM

#print axioms FairDivision.FE.SpernerRawGridDimensionHeadersRAM.readThreeRawHeaders_spec
