import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketNaturalHeaderCoreRAM
import Mathlib.Tactic

/-!
# Costed outer length field of an FE grid-label request

This reuses the already unary and binary header readers.
The generic command consumes exactly one `lengthPrefixedNatBits` field and
retains the remaining valuation and grid-point bits. It does not square the
length, unlike the graph-specific wrapper.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridLengthFieldRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.Hardness.GraphUnaryHeaderRAM
open FairDivision.FE.Hardness.GraphBinaryHeaderRAM
open FairDivision.FE.Hardness.GraphBitHeaderRAM
open FairDivision.FE.Hardness.LiteralBitEmitterRAM

/-- Fixed syntax: count unary length, decode the binary number, copy it to
a register reserved for the outer FE query frame. -/
def readRawLengthField : Com :=
  .seq readUnaryHeader
    (.seq readBinaryHeader
      (.assign "raw.instance.length"
        (.var "graph.header.decoded")))

theorem readRawLengthField_spec
    (B length : ℕ) (tail : List ℕ)
    (hbinaryB : 2 ^ (Nat.size length + 1) < B) :
    Spec B
      (fun σ => σ.inp = bitWords
        (FairDivision.FE.lengthPrefixedNatBits length) ++ tail)
      readRawLengthField
      (fun σ τ => τ.vars "raw.instance.length" = length ∧
        τ.inp = tail ∧ τ.out = σ.out)
      ((9 * (Nat.size length + 1) + 8) +
        (25 * Nat.size length + 22) + 2) := by
  intro σ hin
  have hsizeB : Nat.size length + 1 < B := by
    have hself : Nat.size length + 1 <
        2 ^ (Nat.size length + 1) := Nat.lt_two_pow_self
    omega
  have hunaryPre : σ.inp =
      List.replicate (Nat.size length) 1 ++
        0 :: (bitWords (Computability.encodeNat length) ++ tail) := by
    rw [hin]
    exact bitWords_lengthPrefixedNatBits length tail
  obtain ⟨υ, hrUnary, hlenυ, _, hinυ, houtυ⟩ :=
    readUnaryHeader_spec B (Nat.size length)
      (bitWords (Computability.encodeNat length) ++ tail)
      (by omega) hsizeB σ hunaryPre
  obtain ⟨θ, hrBinary, hdecodedθ, _, hinθ, houtθ⟩ :=
    readBinaryHeader_spec B length tail hbinaryB υ
      ⟨hlenυ, hinυ⟩
  have hlengthB : length < B := by
    have hlt := Nat.lt_size_self length
    have hpow : 2 ^ Nat.size length ≤
        2 ^ (Nat.size length + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hread : (Expr.var "graph.header.decoded").evalB B θ =
      some length := by
    simpa only [hdecodedθ] using
      (evalB_var (B := B) (σ := θ)
        (x := "graph.header.decoded")
        (by rw [hdecodedθ]; exact hlengthB))
  let τ := θ.setVar "raw.instance.length" length
  have hrCopy : Run B
      (.assign "raw.instance.length" (.var "graph.header.decoded"))
      θ τ 2 := by
    simpa [τ, Expr.size] using Run.assign hread
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · simpa [readRawLengthField, Nat.add_assoc] using
      hrUnary.seq (hrBinary.seq hrCopy)
  · simp [τ]
  · rw [hrCopy.frame_inp (by decide)]
    exact hinθ
  · rw [hrCopy.out_eq (by decide)]
    exact houtθ.trans houtυ

end FairDivision.FE.SpernerRawGridLengthFieldRAM
