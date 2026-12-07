import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryPrefixConditionalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryFinishGrammar
import Lax109476Proofs.RamReadBody

/-!
# Conditional-cost ordinary FE query reader and acceptance flag

The physical header guard, all eight rational fields, and the final
trailing-word check form one fixed IMP+ command. On arbitrary input words it
terminates within the displayed polynomial cost. Its final validity bit is
one exactly when the pure full FE query decoder returns a query.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawQueryConditionalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPPaddedKKTRawPayloadTotalRAM
open SpernerQPPaddedKKTRawQueryPrefixConditionalRAM

private theorem final_flag_one_iff (xs : List ℕ) :
    (if (expectedRest xs).length = 0 then expectedFlag xs else 0) = 1 ↔
      SpernerQPPaddedKKTRawQueryFinishGrammar.finalAccept xs := by
  by_cases ha : SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs
  · simp only [expectedRest, expectedFlag, if_pos ha,
      SpernerQPPaddedKKTRawQueryFinishGrammar.finalAccept, ha, true_and]
    change
      (if (afterAll (rest xs) (n xs) (m xs)).length = 0 then
        flagAll (rest xs) (n xs) (m xs) 1 else 0) = 1 ↔
      flagAll (rest xs) (n xs) (m xs) 1 = 1 ∧
        afterAll (rest xs) (n xs) (m xs) = []
    by_cases hrest : afterAll (rest xs) (n xs) (m xs) = [] <;>
      simp [hrest, List.length_eq_zero_iff]
  · simp [expectedRest, expectedFlag,
      SpernerQPPaddedKKTRawQueryFinishGrammar.finalAccept, ha]

theorem readQuery_raw_total_conditional_spec
    (B M : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hLengthB : xs.length < B)
    (hnB : xs.headD 0 < B)
    (hmB : xs.tail.headD 0 < B)
    (hSquareB : (xs.drop 4).length * (xs.drop 4).length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => RawExtents (xs.headD 0) (xs.tail.headD 0) σ ∧
        σ.inp = xs.length :: xs ∧ σ.InpBounded B)
      SpernerQPPaddedKKTQueryReaderRAM.readQuery
      (fun σ τ =>
        (τ.vars "input.valid" = 1 ↔
          ∃ q : SpernerQPPaddedKKTQuery,
            decodeSpernerQPPaddedKKTQuery xs = some q) ∧
        τ.vars "input.valid" ≤ 1 ∧
        τ.out = σ.out ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = xs.headD 0 ∧
        τ.vars "fe.m" = xs.tail.headD 0)
      (139 + (if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
        payloadCost M (xs.headD 0) (xs.tail.headD 0) else 0) + 16) := by
  intro σ hσ
  obtain ⟨τ₁, hr₁, hin₁, hrem₁, hflag₁,
      hflagBound₁, hbound₁, hn₁, hm₁⟩ :=
    (readQueryPrefix_raw_total_conditional_spec B M xs h2 hMB hM
      hLengthB hnB hmB hSquareB hwords)
      σ hσ
  have hrestB : (expectedRest xs).length < B := by
    by_cases ha : SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs
    · simp [expectedRest, ha, afterAll, afterWXi,
        afterScalars, afterV, List.length_drop,
        SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.rest]
      omega
    · simp [expectedRest, ha,
        SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.rest,
        List.length_drop]
      omega
  obtain ⟨τ₂, hr₂, _, hflag₂⟩ :=
    (Lax109476Proofs.RamReadBody.finishInput_spec
      B (expectedRest xs).length (expectedFlag xs) hrestB)
      τ₁ ⟨hrem₁, hflag₁⟩
  have hflagIff :
      τ₂.vars "input.valid" = 1 ↔
        ∃ q : SpernerQPPaddedKKTQuery,
          decodeSpernerQPPaddedKKTQuery xs = some q := by
    rw [hflag₂]
    exact (final_flag_one_iff xs).trans
      (SpernerQPPaddedKKTRawQueryFinishGrammar.finalAccept_iff_decode_exists xs)
  have hflagBound₂ : τ₂.vars "input.valid" ≤ 1 := by
    rw [hflag₂]
    split_ifs <;> omega
  have hout : τ₂.out = σ.out :=
    (hr₂.out_eq (by decide)).trans (hr₁.out_eq (by decide))
  refine ⟨τ₂, ?_, hflagIff, hflagBound₂,
    hout, hr₂.inpBounded hbound₁, ?_, ?_⟩
  · simpa only [SpernerQPPaddedKKTQueryReaderRAM.readQuery,
      SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.n,
      SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.m,
      Nat.add_assoc] using hr₁.seq hr₂
  · exact (hr₂.frame_var "fe.n" (by decide)).trans hn₁
  · exact (hr₂.frame_var "fe.m" (by decide)).trans hm₁

end FairDivision.FE.SpernerQPPaddedKKTRawQueryConditionalRAM
