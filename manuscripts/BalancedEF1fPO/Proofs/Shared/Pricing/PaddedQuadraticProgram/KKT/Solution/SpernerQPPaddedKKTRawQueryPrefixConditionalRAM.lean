import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawGuardedHeaderRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadTotalRAM
import ArithmeticPrograms.LinearProgramming.LaxRunSeqAssoc

/-!
# Conditional-cost FE query-prefix reader on arbitrary physical words

A short header or oversized dimension skips every payload loop. Otherwise
the fixed payload scan runs, leaving an exact physical suffix and monotone
validity flag. This proves uniform termination and a conditional cost before
the separate pure-decoder equivalence is applied.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawQueryPrefixConditionalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPPaddedKKTRawPayloadTotalRAM

def n (xs : List ℕ) : ℕ := xs.headD 0
def m (xs : List ℕ) : ℕ := xs.tail.headD 0
def rest (xs : List ℕ) : List ℕ := xs.drop 4

def payloadCost (M n m : ℕ) : ℕ :=
  ((36 * M.size + 115) * (n * m) + 26) +
    3 * ((36 * M.size + 115) + 28) +
    2 * ((36 * M.size + 115) * n + 26) +
    ((36 * M.size + 115) * m + 26) +
    ((36 * M.size + 115) * n + 26)

def expectedRest (xs : List ℕ) : List ℕ :=
  if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
    afterAll (rest xs) (n xs) (m xs)
  else rest xs

def expectedFlag (xs : List ℕ) : ℕ :=
  if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
    flagAll (rest xs) (n xs) (m xs) 1
  else 0

theorem readQueryPrefix_raw_total_conditional_spec
    (B M : ℕ) (xs : List ℕ)
    (h2 : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hLengthB : xs.length < B)
    (hnB : n xs < B) (hmB : m xs < B)
    (hSquareB : (rest xs).length * (rest xs).length < B)
    (hwords : ∀ z ∈ xs, z ≤ M) :
    Spec B
      (fun σ => RawExtents (n xs) (m xs) σ ∧
        σ.inp = xs.length :: xs ∧ σ.InpBounded B)
      SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix
      (fun _ τ =>
        τ.inp = expectedRest xs ∧
        τ.vars "input.remaining" = (expectedRest xs).length ∧
        τ.vars "input.valid" = expectedFlag xs ∧
        τ.vars "input.valid" ≤ 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.n" = n xs ∧ τ.vars "fe.m" = m xs)
      (139 + (if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
        payloadCost M (n xs) (m xs) else 0) + 10) := by
  rintro σ ⟨hExt, hin, hbound⟩
  obtain ⟨τ₁, hr₁, hn₁, hm₁, _, _,
      hin₁, hrem₁, hvalid₁, hbound₁⟩ :=
    (SpernerQPPaddedKKTRawGuardedHeaderRAM.readGuardedHeader_spec
      B xs (by omega) hLengthB hnB hmB hSquareB)
      σ ⟨hin, hbound⟩
  change τ₁.vars "fe.n" = n xs at hn₁
  change τ₁.vars "fe.m" = m xs at hm₁
  change τ₁.inp = rest xs at hin₁
  change τ₁.vars "input.remaining" = (rest xs).length at hrem₁
  have harray : τ₁.arrs = σ.arrs := by
    funext a
    exact hr₁.frame_arr a (by
      change a ∉ ([] : List String)
      simp)
  have hExt₁ : RawExtents (n xs) (m xs) τ₁ := by
    simpa [RawExtents, Lax109476Proofs.RamEllipsoidStep.Extents,
      harray] using hExt
  have hrestB : (rest xs).length < B := by
    simp [rest, List.length_drop]
    omega
  have hrestWords : ∀ z ∈ rest xs, z ≤ M := by
    intro z hz
    exact hwords z (List.mem_of_mem_drop hz)
  by_cases ha : SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs
  · have hdim : n xs ≤ (rest xs).length ∧
        m xs ≤ (rest xs).length ∧
        n xs * m xs ≤ (rest xs).length := by
      change 4 ≤ xs.length ∧
        n xs ≤ (rest xs).length ∧
        m xs ≤ (rest xs).length ∧
        n xs * m xs ≤ (rest xs).length at ha
      exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2⟩
    have hnmB : n xs * m xs < B := by omega
    have hvalid₁' : τ₁.vars "input.valid" = 1 := by
      simpa [ha] using hvalid₁
    obtain ⟨τ₂, hr₂, hin₂, hrem₂, hvalid₂,
        hbound₂, hn₂, hm₂⟩ :=
      (readPayload_raw_total_spec B M (n xs) (m xs) 1
        (rest xs) h2 hMB hM hnB hmB hnmB
        hrestB (by decide) hrestWords)
        τ₁ ⟨hExt₁, by simpa [rest] using hin₁,
          by simpa [rest] using hrem₁,
          hvalid₁', hbound₁, hn₁, hm₁⟩
    change Run B SpernerQPPaddedKKTQueryReaderRAM.readPayload τ₁ τ₂
      (((36 * M.size + 115) * (n xs * m xs) + 28) +
        3 * ((36 * M.size + 115) + 28) +
        2 * ((36 * M.size + 115) * n xs + 26) +
        ((36 * M.size + 115) * m xs + 26) +
        ((36 * M.size + 115) * n xs + 26)) at hr₂
    have hb :
        (Cond.eq (.var "input.valid") (.lit 1)).evalB B τ₁ =
          some true := by
      simpa [hvalid₁'] using evalB_condEq
        (evalB_var (B := B) (σ := τ₁) (x := "input.valid")
          (by rw [hvalid₁']; omega))
        (evalB_lit (by omega : 1 < B))
    have hr := hr₁.seq
      (Run.ite_true (d := Com.skip) hb hr₂)
    have hr' := FairDivision.Optimization.LaxRunSeqAssoc.left_to_right hr
    refine ⟨τ₂, ?_, ?_, ?_, ?_, ?_, hbound₂, hn₂, hm₂⟩
    · simpa only [SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix,
        SpernerQPPaddedKKTRawGuardedHeaderRAM.readGuardedHeader,
        if_pos ha] using (hr'.mono
          (K' := 139 + payloadCost M (n xs) (m xs) + 10)
          (by simp only [Cond.size, Expr.size, payloadCost]; omega))
    · simpa [expectedRest, ha, rest] using hin₂
    · simpa [expectedRest, ha, rest] using hrem₂
    · simpa [expectedFlag, ha, rest] using hvalid₂
    · rw [hvalid₂]
      exact flagAll_le_one (rest xs) (n xs) (m xs) 1 (by decide)
  · have hvalid₁' : τ₁.vars "input.valid" = 0 := by
      simpa [ha] using hvalid₁
    have hb :
        (Cond.eq (.var "input.valid") (.lit 1)).evalB B τ₁ =
          some false := by
      simpa [hvalid₁'] using evalB_condEq
        (evalB_var (B := B) (σ := τ₁) (x := "input.valid")
          (by rw [hvalid₁']; omega))
        (evalB_lit (by omega : 1 < B))
    have hr := hr₁.seq
      (Run.ite_false
        (c := SpernerQPPaddedKKTQueryReaderRAM.readPayload)
        hb Run.skip)
    have hr' := FairDivision.Optimization.LaxRunSeqAssoc.left_to_right hr
    refine ⟨τ₁, ?_, ?_, ?_, ?_, ?_, hbound₁, hn₁, hm₁⟩
    · simpa only [SpernerQPPaddedKKTQueryReaderRAM.readQueryPrefix,
        SpernerQPPaddedKKTRawGuardedHeaderRAM.readGuardedHeader,
        if_neg ha] using (hr'.mono (K' := 139 + 0 + 10)
          (by simp only [Cond.size, Expr.size]; omega))
    · simpa [expectedRest, ha, rest] using hin₁
    · simpa [expectedRest, ha, rest] using hrem₁
    · simpa [expectedFlag, ha] using hvalid₁'
    · omega

end FairDivision.FE.SpernerQPPaddedKKTRawQueryPrefixConditionalRAM
