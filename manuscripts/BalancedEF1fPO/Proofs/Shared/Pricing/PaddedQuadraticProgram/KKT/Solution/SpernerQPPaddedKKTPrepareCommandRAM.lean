import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareWords
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPreparationCountersRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawMaskAllocation
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawAllExtents
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryValidRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawQueryConditionalRAM
import Lax109476Proofs.RamReadFraction
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryReaderBounds
import Mathlib.Tactic

/-!
# One fixed RAM command for FE query-to-padded-LP preprocessing

The successful branch reads an arbitrary accepted spelling, initializes
all mask/data counters, and emits exactly the canonical padded LP tape.
The command is independent of the dimensions and rational entries.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTPrepareCommandRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax109476Proofs.RamEllipsoidStep
open Lax759944.BinaryWordEncoding
open FairDivision.Optimization
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def N (q : SpernerQPPaddedKKTQuery) :=
  spernerQPRowCount q.n q.m
private def F (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q
private def H (xs : List ℕ) := 2 ^ bitSize xs
private def M (xs : List ℕ) :=
  SpernerQPConcreteMaskOperandHeight.operandCap (H xs) (H xs)
private def P (q : SpernerQPPaddedKKTQuery) :
    Program ℚ (R q) (S q) :=
  spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
      q.x q.D q.C)

def prepareWordsCommand : Com :=
  .seq SpernerQPPaddedKKTQueryReaderRAM.readQuery
    (.ite (.eq (.var "input.valid") (.lit 1))
      (.seq
        SpernerQPPaddedKKTPreparationCountersRAM.initializePreparationCounters
        SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic)
      .skip)

def validReaderCost (xs : List ℕ) (q : SpernerQPPaddedKKTQuery) : ℕ :=
  let A := 36 * (H xs).size + 115
  39 + 100 +
    ((A * (q.n * q.m) + 26) +
      (3 * (A + 28) +
        (2 * (A * q.n + 26) +
          (A * (q.m + q.n) + 52)))) + 10 + 6

def prepareCost (xs : List ℕ) (q : SpernerQPPaddedKKTQuery) : ℕ :=
  (SpernerQPConcreteMaskBitTotalRAM.maskCostTotal (H xs) (M xs) + 11) *
      N q +
    (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost (H xs) + 91) *
      F q + 144

private theorem raw_word_bounds (xs : List ℕ) :
    xs.length < H xs ∧ 1 ≤ H xs ∧
      ∀ z ∈ xs, z ≤ H xs := by
  have hlen : xs.length ≤ bitSize xs :=
    Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have hpow : bitSize xs < H xs := by
    dsimp [H]
    exact Nat.lt_two_pow_self
  have hbase : 1 ≤ H xs := by
    dsimp [H]
    exact Nat.one_le_pow (bitSize xs) 2 (by omega)
  have hw :=
    (SpernerQPPaddedKKTQueryReaderBounds.raw_query_word_bounds xs).2.2
  exact ⟨by omega, hbase, by simpa [H] using hw⟩

theorem accepted_run (xs : List ℕ) (q : SpernerQPPaddedKKTQuery)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = some q)
    (B : ℕ)
    (hReaderGuard : 100 * (H xs + 4) ^ 2 < B)
    (hPrepGuard :
      SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound xs q < B) :
    ∃ τ,
      Run B prepareWordsCommand
        (initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs)
          (xs.length :: xs)) τ
        (validReaderCost xs q + 178 + prepareCost xs q + 5) ∧
      τ.out = q.programWords := by
  let σ := initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs)
    (xs.length :: xs)
  obtain ⟨hlen, hH, hwords⟩ := raw_word_bounds xs
  have hHB : H xs < B := by nlinarith [hReaderGuard]
  have h2 : 2 < B := by nlinarith [hReaderGuard]
  have hinput : σ.InpBounded B := by
    apply initEnv_inpBounded
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hlen.trans hHB
    · exact (hwords z hz).trans_lt hHB
  have hprefix :=
    SpernerQPPaddedKKTRawQueryFinishGrammar.decode_some_implies_prefix_nil
      xs q hdecode
  have hInputExtent : q.InputExtents σ :=
    SpernerQPPaddedKKTRawAllocation.query_extents_of_prefix
      xs (xs.length :: xs) [] q hprefix
  have hMaskExtent : (σ.arrs "fe.mask").length = N q :=
    SpernerQPPaddedKKTRawMaskAllocation.mask_extent_of_prefix
      xs (xs.length :: xs) [] q hprefix
  have hLPExtent : Extents "fe.lp" (F q) σ := by
    simpa [F, R, S] using
      (SpernerQPPaddedKKTRawAllocation.flat_lp_extent_of_prefix
        xs (xs.length :: xs) [] q hprefix)
  have hFlatLen : (flatProgramData (P q)).length = F q := by
    simp [P, F, R, S, flatProgramData_length]
  have hBitsCap : bitSize xs < H xs := by
    dsimp only [H]
    exact Nat.lt_two_pow_self
  have hn : q.n ≤ H xs := by
    have hcan := spernerQPPaddedKKTQuery_decode_bitSize_le xs q hdecode
    have hdim := q.dimensions_le_bitSize
    omega
  have hm : q.m ≤ H xs := by
    have hcan := spernerQPPaddedKKTQuery_decode_bitSize_le xs q hdecode
    have hdim := q.dimensions_le_bitSize
    omega
  have hPrepTerms :
      10 + q.D + q.C + F q +
        100 * (H xs + 4) ^ 2 +
        (2 * (4 * H xs ^ 5) ^ 2 + 3) +
        4 * H xs ^ 6 + (2 * M xs ^ 2 + 3) +
        (2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
          (2 * M xs ^ 2 + 1) + 3) < B := by
    exact hPrepGuard
  have hBaseCount : F q < B := by
    omega
  have hCountGuard : 100 * (H xs + 4) ^ 2 < B := hReaderGuard
  match hxs : xs with
  | n :: m :: D :: C :: payload =>
      subst xs
      have hPayloadCap : payload.length ≤ H (n :: m :: D :: C :: payload) := by
        have hlen' := hlen
        simp only [List.length_cons] at hlen'
        omega
      have hPayloadLen : payload.length < B := hPayloadCap.trans_lt hHB
      have hPayloadSquare : payload.length * payload.length < B := by
        have hsquare := Nat.mul_le_mul hPayloadCap hPayloadCap
        nlinarith [hReaderGuard]
      have hnB : n < B := by
        have hmem : n ∈ ([n, m, D, C] ++ payload) := by simp
        exact (hwords n hmem).trans_lt hHB
      have hmB : m < B := by
        have hmem : m ∈ ([n, m, D, C] ++ payload) := by simp
        exact (hwords m hmem).trans_lt hHB
      have hPayloadWords : ∀ z ∈ payload, z ≤ H (n :: m :: D :: C :: payload) := by
        intro z hz
        exact hwords z (by simp [hz])
      obtain ⟨υ, hrRead, hqυ, _, _, hvalidυ, _⟩ :=
        (SpernerQPPaddedKKTRawQueryValidRAM.readQuery_raw_valid_spec
          B (H (n :: m :: D :: C :: payload)) n m D C payload q
          hdecode h2 hHB hH hnB hmB hPayloadLen
          hPayloadSquare hPayloadWords)
          σ ⟨hInputExtent, rfl, hinput⟩
      let aRead := 36 * (H (n :: m :: D :: C :: payload)).size + 115
      let readPayload :=
        (aRead * (q.n * q.m) + 26) +
          (3 * (aRead + 28) +
            (2 * (aRead * q.n + 26) +
              (aRead * (q.m + q.n) + 52)))
      have hrReadBound : Run B SpernerQPPaddedKKTQueryReaderRAM.readQuery σ υ
          (validReaderCost (n :: m :: D :: C :: payload) q) := by
        apply hrRead.mono
        change 39 + 100 + (readPayload + 10) + 6 ≤
          39 + 100 + readPayload + 10 + 6
        omega
      have hMaskυ : (υ.arrs "fe.mask").length = N q := by
        rw [hrRead.frame_arr "fe.mask" (by decide)]
        exact hMaskExtent
      have hLPυ : Extents "fe.lp" (flatProgramData (P q)).length υ := by
        have hfr := extents_frame hrRead "fe.lp" (F q)
          hLPExtent (by
            intro suffix hsuf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
            rcases hsuf with rfl | rfl | rfl <;> decide)
        simpa only [hFlatLen] using hfr
      obtain ⟨ω, hrCount, hqω, hMaskCountω, hBuildCountω⟩ :=
        (SpernerQPPaddedKKTPreparationCountersRAM.initializePreparationCounters_spec
          B (H (n :: m :: D :: C :: payload)) q hn hm hCountGuard hBaseCount)
          υ hqυ
      have hMaskω : (ω.arrs "fe.mask").length = N q := by
        rw [hrCount.frame_arr "fe.mask" (by decide)]
        exact hMaskυ
      have hLPω : Extents "fe.lp" (flatProgramData (P q)).length ω :=
        extents_frame hrCount "fe.lp" (flatProgramData (P q)).length
          hLPυ (by
            intro suffix hsuf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
            rcases hsuf with rfl | rfl | rfl <;> decide)
      have hBuildω : ω.vars "build.count" =
          (flatProgramData (P q)).length := by
        have hcount : ω.vars "build.count" = F q := hBuildCountω
        exact hcount.trans hFlatLen.symm
      have hMaskCountω' : ω.vars "mask.count" = N q :=
        hMaskCountω
      have hDB : q.D < B := by
        omega
      have hCB : q.C < B := by
        omega
      have h7 : 7 < B := by nlinarith [hReaderGuard]
      have hRhs : 2 * (4 * H (n :: m :: D :: C :: payload) ^ 5) ^ 2 + 3 < B := by
        omega
      have hLP : 4 * H (n :: m :: D :: C :: payload) ^ 6 < B := by
        omega
      have hAdd : 2 * M (n :: m :: D :: C :: payload) ^ 2 + 3 < B := by
        omega
      have hMaskWord : 0 < q.D → 0 < q.C →
          2 * (SpernerQPSlackThresholdCompareRAM.scale q.D q.C) ^ 2 *
            (2 * M (n :: m :: D :: C :: payload) ^ 2 + 1) + 3 < B := by
        intro _ _
        omega
      obtain ⟨τ, hrPrep, houtPrep⟩ :=
        (SpernerQPPaddedKKTPrepareDecodedBitsDynamicRAM.prepare_decoded_dynamic_spec
          (n :: m :: D :: C :: payload) q hdecode B hDB hCB hBaseCount h7 hCountGuard
          hRhs hLP hAdd hMaskWord)
          ω ⟨hqω, hMaskω, hMaskCountω', hLPω, hBuildω⟩
      have hrPrepBound : Run B
          SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic ω τ
          (prepareCost (n :: m :: D :: C :: payload) q) := by
        apply hrPrep.mono
        change (SpernerQPConcreteMaskBitTotalRAM.maskCostTotal
            (H (n :: m :: D :: C :: payload))
            (M (n :: m :: D :: C :: payload)) + 11) * N q +
          (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost
            (H (n :: m :: D :: C :: payload)) + 91) *
            (flatProgramData (P q)).length + 144 ≤
          prepareCost (n :: m :: D :: C :: payload) q
        rw [hFlatLen]
        exact le_rfl
      have hCondSize : (Cond.eq (.var "input.valid") (.lit 1)).size = 3 := rfl
      have hbranch :
          (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
            some true := by
        simpa [hvalidυ] using evalB_condEq
          (evalB_var (B := B) (σ := υ) (x := "input.valid")
            (by rw [hvalidυ]; omega))
          (evalB_lit (by omega : 1 < B))
      have hrun : Run B prepareWordsCommand σ τ
          (validReaderCost (n :: m :: D :: C :: payload) q + 178 +
            prepareCost (n :: m :: D :: C :: payload) q + 5) := by
        exact (hrReadBound.seq
          (Run.ite_true (d := Com.skip) hbranch
            (hrCount.seq hrPrepBound))).mono (by omega)
      refine ⟨τ, hrun, ?_⟩
      · have houtPrep' : τ.out = ω.out ++ encodeProgram (P q) := houtPrep
        rw [houtPrep',
          hrCount.out_eq (by decide :
            SpernerQPPaddedKKTPreparationCountersRAM.initializePreparationCounters.NoWrite),
          hrRead.out_eq (by decide :
            SpernerQPPaddedKKTQueryReaderRAM.readQuery.NoWrite)]
        rfl
  | [] | [_] | [_, _] | [_, _, _] =>
      simp [decodeSpernerQPPaddedKKTQuery] at hdecode

/-- The total reader pays for the payload only after its header guard accepts. -/
def conditionalReaderCost (xs : List ℕ) : ℕ :=
  139 +
    (if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
      SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.payloadCost
        (H xs) (xs.headD 0) (xs.tail.headD 0)
    else 0) + 16

def totalCost (xs : List ℕ) : ℕ :=
  conditionalReaderCost xs +
    match decodeSpernerQPPaddedKKTQuery xs with
    | some q => validReaderCost xs q + 178 + prepareCost xs q + 5
    | none => 5

theorem rejected_run (xs : List ℕ)
    (hdecode : decodeSpernerQPPaddedKKTQuery xs = none)
    (B : ℕ) (hReaderGuard : 100 * (H xs + 4) ^ 2 < B) :
    ∃ τ,
      Run B prepareWordsCommand
        (initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs)
          (xs.length :: xs)) τ
        (conditionalReaderCost xs + 5) ∧
      τ.out = [] := by
  let σ := initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs)
    (xs.length :: xs)
  obtain ⟨hlen, hH, hwords⟩ := raw_word_bounds xs
  have hHB : H xs < B := by nlinarith [hReaderGuard]
  have h2 : 2 < B := by nlinarith [hReaderGuard]
  have hinput : σ.InpBounded B := by
    apply initEnv_inpBounded
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hlen.trans hHB
    · exact (hwords z hz).trans_lt hHB
  have hnB : xs.headD 0 < B :=
    (Lax109476Proofs.RamReadFraction.headD_le xs (H xs) hwords).trans_lt hHB
  have hmWords : ∀ z ∈ xs.tail, z ≤ H xs := by
    intro z hz
    exact hwords z (List.mem_of_mem_tail hz)
  have hmB : xs.tail.headD 0 < B :=
    (Lax109476Proofs.RamReadFraction.headD_le xs.tail (H xs) hmWords).trans_lt hHB
  have hSquare :
      (xs.drop 4).length * (xs.drop 4).length < B := by
    have hd : (xs.drop 4).length ≤ H xs := by
      simp only [List.length_drop]
      omega
    nlinarith [hReaderGuard]
  obtain ⟨υ, hrRead, hflag, hflagBound, houtRead, _, _, _⟩ :=
    (SpernerQPPaddedKKTRawQueryConditionalRAM.readQuery_raw_total_conditional_spec
      B (H xs) xs h2 hHB hH (hlen.trans hHB) hnB hmB hSquare hwords)
      σ ⟨SpernerQPPaddedKKTRawAllExtents.raw_extents
          xs (xs.length :: xs), rfl, hinput⟩
  have hzero : υ.vars "input.valid" = 0 := by
    have hnot : υ.vars "input.valid" ≠ 1 := by
      intro he
      obtain ⟨q, hq⟩ := hflag.mp he
      rw [hdecode] at hq
      cases hq
    omega
  have hcond :
      (Cond.eq (.var "input.valid") (.lit 1)).evalB B υ =
        some false := by
    simpa [hzero] using evalB_condEq
      (evalB_var (B := B) (σ := υ) (x := "input.valid")
        (by rw [hzero]; omega))
      (evalB_lit (by omega : 1 < B))
  have hbranch := Run.ite_false
    (c := .seq
      SpernerQPPaddedKKTPreparationCountersRAM.initializePreparationCounters
      SpernerQPPaddedKKTConcretePrepareDynamicRAM.prepareConcreteDynamic)
    hcond (Run.skip (B := B) (σ := υ))
  have hCondSize : (Cond.eq (.var "input.valid") (.lit 1)).size = 3 := rfl
  have hrun : Run B prepareWordsCommand σ υ
      (conditionalReaderCost xs + 5) := by
    exact (hrRead.seq hbranch).mono (by
      change 139 +
        (if SpernerQPPaddedKKTRawGuardedHeaderRAM.accepted xs then
          SpernerQPPaddedKKTRawQueryPrefixConditionalRAM.payloadCost
            (H xs) (xs.headD 0) (xs.tail.headD 0)
        else 0) + 16 + (1 +
          (Cond.eq (.var "input.valid") (.lit 1)).size + 1) ≤
        conditionalReaderCost xs + 5
      dsimp only [conditionalReaderCost]
      omega)
  refine ⟨υ, hrun, ?_⟩
  · simpa [σ, initEnv] using houtRead

theorem total_run (xs : List ℕ) (B : ℕ)
    (hReaderGuard : 100 * (H xs + 4) ^ 2 < B)
    (hPrepGuard : ∀ q : SpernerQPPaddedKKTQuery,
      decodeSpernerQPPaddedKKTQuery xs = some q →
      SpernerQPPaddedKKTPrepareExplicitBoundDynamicRAM.valueBound xs q < B) :
    ∃ τ,
      Run B prepareWordsCommand
        (initEnv (SpernerQPPaddedKKTRawAllocation.rawExtent xs)
          (xs.length :: xs)) τ (totalCost xs) ∧
      τ.out = spernerQPPaddedKKTPrepareWords xs := by
  cases hdecode : decodeSpernerQPPaddedKKTQuery xs with
  | none =>
      obtain ⟨τ, hr, hout⟩ := rejected_run xs hdecode B hReaderGuard
      refine ⟨τ, ?_, ?_⟩
      · simpa [totalCost, hdecode] using hr
      · simpa [spernerQPPaddedKKTPrepareWords, hdecode] using hout
  | some q =>
      obtain ⟨τ, hr, hout⟩ :=
        accepted_run xs q hdecode B hReaderGuard
          (hPrepGuard q hdecode)
      refine ⟨τ, ?_, ?_⟩
      · apply hr.mono
        simp [totalCost, hdecode]
      · simpa [spernerQPPaddedKKTPrepareWords, hdecode] using hout

end FairDivision.FE.SpernerQPPaddedKKTPrepareCommandRAM
