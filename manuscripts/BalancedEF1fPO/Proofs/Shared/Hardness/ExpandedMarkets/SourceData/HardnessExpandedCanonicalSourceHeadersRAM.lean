import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalHeadersCoreRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceHeadersRAM
import Mathlib.Tactic

/-!
# Direct header reader for the canonical FE rational source word

The compiled RAM tape already begins with its physical input length.
Using that cell as `raw.bodyLength` avoids an additional public framing
pass. The next two fields are the canonical square source dimensions.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ExpandedCanonicalSourceHeadersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open FairDivision.FE.SpernerRawGridDimensionHeadersRAM
open FairDivision.FE.SpernerRawGridLengthFieldRAM

/-- The direct reader leaves exactly the rational table suffix. -/
theorem readCanonicalSquareHeaders_spec
    (B : ℕ) {n : ℕ}
    (u : Fin n → Fin n → ℚ)
    (hN : 2 ^ (Nat.size n + 1) < B) :
    let body := FairDivision.FE.rationalInstanceBits u
    Spec B
      (fun σ =>
        σ.inp = body.length :: bitWords body)
      readCanonicalSquareHeaders
      (fun σ τ =>
        τ.vars "raw.bodyLength" = body.length ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = n ∧
        τ.inp = bitWords (FairDivision.FE.rationalTableBits u) ∧
        τ.out = σ.out)
      (1 + headerCost n + 2 + headerCost n + 2) := by
  dsimp
  intro σ hinp
  let body := FairDivision.FE.rationalInstanceBits u
  let table := FairDivision.FE.rationalTableBits u
  let L := body.length
  let υ : Env := { σ.setVar "raw.bodyLength" L with
    inp := bitWords body }
  have hread : Run B (.read "raw.bodyLength") σ υ 1 := by
    simpa [υ, L, body] using Run.read hinp
  have hnInput : υ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords (FairDivision.FE.lengthPrefixedNatBits n ++
          table) := by
    simp [υ, body, table,
      FairDivision.FE.rationalInstanceBits,
      bitWords, List.map_append,
      List.append_assoc]
  obtain ⟨θ, hnRun, hnValue, hnTail, houtθ⟩ :=
    (readRawLengthField_spec B n
      (bitWords (FairDivision.FE.lengthPrefixedNatBits n ++
        table)) hN) υ hnInput
  have hnB : n < B := by
    have hs := Nat.lt_size_self n
    have hp : 2 ^ (Nat.size n) ≤
        2 ^ (Nat.size n + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (hs.trans_le hp).trans hN
  let κ := θ.setVar "fe.n" n
  have hsaveN : Run B
      (.assign "fe.n" (.var "raw.instance.length"))
      θ κ 2 := by
    simpa [κ, Expr.size, hnValue] using
      (Run.assign
        (evalB_var (B := B) (σ := θ)
          (x := "raw.instance.length")
          (by simpa [hnValue] using hnB)))
  have hmInput : κ.inp =
      bitWords (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords table := by
    rw [hsaveN.frame_inp (by decide), hnTail]
    simp [bitWords, List.map_append]
  obtain ⟨θM, hmRun, hmValue, hmTail, hMOut⟩ :=
    (readRawLengthField_spec B n
      (bitWords table) hN) κ hmInput
  let τ := θM.setVar "fe.m" n
  have hsaveM : Run B
      (.assign "fe.m" (.var "raw.instance.length"))
      θM τ 2 := by
    simpa [τ, Expr.size, hmValue] using
      (Run.assign
        (evalB_var (B := B) (σ := θM)
          (x := "raw.instance.length")
          (by simpa [hmValue] using hnB)))
  have hbodyτ : τ.vars "raw.bodyLength" = L := by
    rw [hsaveM.frame_var "raw.bodyLength" (by decide),
      hmRun.frame_var "raw.bodyLength" (by decide),
      hsaveN.frame_var "raw.bodyLength" (by decide),
      hnRun.frame_var "raw.bodyLength" (by decide)]
    simp [υ]
  refine ⟨τ, ?_, hbodyτ, ?_, ?_, ?_, ?_⟩
  · exact (hread.seq (hnRun.seq
      (hsaveN.seq (hmRun.seq hsaveM)))).mono (by
        dsimp only [headerCost]
        omega)
  · rw [hsaveM.frame_var "fe.n" (by decide),
      hmRun.frame_var "fe.n" (by decide)]
    simp [κ]
  · simp [τ]
  · rw [hsaveM.frame_inp (by decide)]
    simpa [table] using hmTail
  · calc
      τ.out = θM.out := hsaveM.out_eq (by decide)
      _ = κ.out := hMOut
      _ = θ.out := hsaveN.out_eq (by decide)
      _ = υ.out := houtθ
      _ = σ.out := by simp [υ]

end ExpandedCanonicalSourceHeadersRAM
end FairDivision.FE.Hardness
