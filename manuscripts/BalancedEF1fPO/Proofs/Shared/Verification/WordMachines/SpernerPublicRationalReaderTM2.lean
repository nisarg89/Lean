import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCanonicalHeadersCoreRAM
import Algorithms.Complexity.BooleanCircuits.HardnessBooleanBitIOCoreTM2
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridTableCountersRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTableDynamicCanonicalRAM
import ArithmeticPrograms.Rational.RationalTableEntryCountBits
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentGroupedRationalWriter
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import Lax109476Proofs.RamZeroArray
import Complexitylib.Interop.Mathlib.TM2.FP

/-!
# Actual ordinary public rational file to the Section 3 numerical input

This is the rectangular extension of the existing direct square reader.
It reuses the same two-field header command, table counters, canonical
rational parser and grouped rational writer. Dimensions are data, not
parameters of the program. In the empty-item case the agent count is
handled through its binary header and the table loop has zero iterations.
Malformed-word validation is supplied separately; the clocked extension
here provides actual FP and exact agreement on every ordinary instance.

-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicRationalReaderTM2

open FairDivision.FE FairDivision.Optimization FiniteTM2
open Hardness.LiteralBitEmitterRAM Hardness.BooleanPairFrameTM2
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RationalArithmeticBounds
open SpernerRawGridDimensionHeadersRAM SpernerRawGridLengthFieldRAM
open SpernerRawGridTableCountersRAM SpernerRawRationalTableDynamicRAM
open SpernerRawRationalTableDynamicCanonicalRAM BooleanWordCodecsTM2 Polynomial

abbrev Input := SpernerPublicAllocationRelation.Instance

def inputBits (a : Input) := rationalInstanceBits a.values
def inputWords (a : Input) := bitWords (inputBits a)
def outputWords (a : Input) := a.n :: fixedAgentValuationWordTape a.values

/-- The existing fixed header command already reads two independent
natural fields; only its older square specialization was restricted. -/
abbrev headers := Hardness.ExpandedCanonicalSourceHeadersRAM.readCanonicalSquareHeaders

theorem headers_spec (B : ℕ) (a : Input)
    (hn : 2^(a.n.size+1)<B) (hm : 2^(a.m.size+1)<B) :
    Spec B (fun σ => σ.inp=(inputBits a).length::bitWords (inputBits a)) headers
      (fun σ τ => τ.vars "raw.bodyLength"=(inputBits a).length ∧
        τ.vars "fe.n"=a.n ∧ τ.vars "fe.m"=a.m ∧
        τ.inp=bitWords (rationalTableBits a.values) ∧ τ.out=σ.out)
      (1+headerCost a.n+2+headerCost a.m+2) := by
  have hN := readRawLengthField_spec B a.n
    (bitWords (lengthPrefixedNatBits a.m++rationalTableBits a.values)) hn
  have hM := readRawLengthField_spec B a.m (bitWords (rationalTableBits a.values)) hm
  have hnB : a.n<B := (Nat.lt_size_self _).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans_lt hn)
  have hmB : a.m<B := (Nat.lt_size_self _).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_succ _)).trans_lt hm)
  intro σ hσ
  let υ : Env := {σ.setVar "raw.bodyLength" (inputBits a).length with
    inp := bitWords (inputBits a)}
  have hrBody : Run B (.read "raw.bodyLength") σ υ 1 := by
    simpa only [υ] using (Run.read hσ)
  obtain ⟨θ, hrN, hNθ, hinpθ, houtθ⟩ := hN υ (by
    simp [υ, inputBits, rationalInstanceBits, bitWords, List.map_append,
      List.append_assoc])
  let ξ := θ.setVar "fe.n" a.n
  have heN : (Expr.var "raw.instance.length").evalB B θ = some a.n := by
    simpa only [hNθ] using
      (evalB_var (B := B) (σ := θ) (x := "raw.instance.length")
        (by simpa only [hNθ] using hnB))
  have hrCopyN : Run B (.assign "fe.n" (.var "raw.instance.length")) θ ξ 2 := by
    simpa only [ξ, Expr.size] using Run.assign heN
  obtain ⟨ζ, hrM, hMζ, hinpζ, houtζ⟩ := hM ξ (by
    simpa [ξ, bitWords, List.map_append] using hinpθ)
  let τ := ζ.setVar "fe.m" a.m
  have heM : (Expr.var "raw.instance.length").evalB B ζ = some a.m := by
    simpa only [hMζ] using
      (evalB_var (B := B) (σ := ζ) (x := "raw.instance.length")
        (by simpa only [hMζ] using hmB))
  have hrCopyM : Run B (.assign "fe.m" (.var "raw.instance.length")) ζ τ 2 := by
    simpa only [τ, Expr.size] using Run.assign heM
  have hRun := hrBody.seq (hrN.seq (hrCopyN.seq (hrM.seq hrCopyM)))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [headers, Hardness.ExpandedCanonicalSourceHeadersRAM.readCanonicalSquareHeaders]
      using hRun.mono (K' := 1+headerCost a.n+2+headerCost a.m+2)
        (by dsimp only [headerCost]; omega)
  · rw [hrCopyM.frame_var "raw.bodyLength" (by decide),
      hrM.frame_var "raw.bodyLength" (by decide),
      hrCopyN.frame_var "raw.bodyLength" (by decide),
      hrN.frame_var "raw.bodyLength" (by decide)]
    simp [υ]
  · rw [hrCopyM.frame_var "fe.n" (by decide), hrM.frame_var "fe.n" (by decide)]
    simp [ξ]
  · simp [τ]
  · rw [hrCopyM.frame_inp (by decide)]
    exact hinpζ
  · rw [hrCopyM.out_eq (by decide), houtζ, hrCopyN.out_eq (by decide),
      houtθ, hrBody.out_eq (by decide)]


def prepare : Com := List.foldr Com.seq .skip [headers,computeTableCounters,
  .assign "input.remaining" (.var "raw.tableLength"),.assign "input.valid" (.lit 1)]

def readTable : Com := .seq prepare (.seq
  (Lax109476Proofs.RamZeroArray.zeroRationalArray "fe.v") readTableDynamic)

def finish : Com := List.foldr Com.seq .skip [
  .write (.var "fe.n"),.write (.var "fe.m"),.write (.var "raw.entryCount"),
  .assign "coordinate.n" (.var "raw.entryCount"),fixedAgentWriteGroupedRationals "fe.v"]

def program : Com := .seq readTable finish

def extent (a : Input) (name : String) :=
  if name="fe.v.s" ∨ name="fe.v.n" ∨ name="fe.v.d" then a.n*a.m else 0

noncomputable def exponent : Polynomial ℕ := C 16*(X+1)+C 100
noncomputable def instructions : Polynomial ℕ := C 20000*(X+1)^3
noncomputable def wordBase (a : Input) := PolynomialBaseProgramTM2.base exponent (inputWords a)
def height (a : Input) := 2^(bitSize (inputWords a)+1)

def readerCost (a : Input) :=
  (1+headerCost a.n+2+headerCost a.m+2)+(12*a.n.size+12*a.m.size+100)+4+
    (33*(a.n*a.m)+18)+((136*(rationalTableBits a.values).length+143)*(a.n*a.m)+6)

def cost (a : Input) := readerCost a+33*(a.n*a.m)+40

/-- Bounds use binary dimensions rather than their magnitude when the
rectangular valuation table is empty. -/
theorem source_components (a : Input) :
    a.n.size≤bitSize (inputWords a) ∧ a.m.size≤bitSize (inputWords a) ∧
    a.n*a.m≤bitSize (inputWords a) ∧
    (inputBits a).length≤bitSize (inputWords a) ∧
    (rationalTableBits a.values).length≤bitSize (inputWords a) := by
  have hword := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hlength : (inputBits a).length≤bitSize (inputWords a) := by
    simpa [inputWords,bitWords] using hword
  have hcount := SpernerRawGridDirectStreamWordBound.table_count_le_bits a.values
  have hheader := rationalInstanceBits_length a.values
  rw [←rationalTableBits_length] at hheader
  simp only [inputBits] at hlength ⊢
  omega

theorem entry_height (a : Input) :
    ∀ q∈rationalTableEntries a.values,Height q (height a) := by
  intro q hq
  rw [rationalTableEntries_eq_ofFn] at hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  let i := (finProdFinEquiv.symm j).1
  let g := (finProdFinEquiv.symm j).2
  have hqbits : (a.values i g).num.natAbs.size+(a.values i g).den.size≤
      rationalTableInputBits a.values := by
    unfold rationalTableInputBits
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin a.n × Fin a.m)))
      (f := fun p : Fin a.n × Fin a.m =>
        (a.values p.1 p.2).num.natAbs.size + (a.values p.1 p.2).den.size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,g))
  have htable := rationalTableInputBits_le_instanceBits_length a.values
  have hinput := (source_components a).2.2.2.1
  have hEntrySize : (a.values i g).num.natAbs.size+(a.values i g).den.size≤
      bitSize (inputWords a) := hqbits.trans (htable.trans hinput)
  have hNumeratorSize : (a.values i g).num.natAbs.size≤bitSize (inputWords a)+1 :=
    ((Nat.le_add_right _ _).trans hEntrySize).trans (Nat.le_succ _)
  have hDenominatorSize : (a.values i g).den.size≤bitSize (inputWords a)+1 :=
    ((Nat.le_add_left _ _).trans hEntrySize).trans (Nat.le_succ _)
  constructor
  · exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) hNumeratorSize)
  · exact (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) hDenominatorSize)

theorem numeric (a : Input) :
    let B:=wordBase a
    3<B ∧ height a<B ∧ a.n<B ∧ a.m<B ∧ a.n*a.m<B ∧
      (inputBits a).length<B ∧ a.n.size<B ∧ a.m.size<B ∧
      2*a.n.size+1<B ∧ 2*a.m.size+1<B ∧
      (2*a.n.size+1)+(2*a.m.size+1)<B ∧
      (rationalTableBits a.values).length<B ∧
      2^(a.n.size+1)<B ∧ 2^(a.m.size+1)<B ∧
      2^((rationalTableBits a.values).length+1)<B := by
  dsimp only
  let L:=bitSize (inputWords a)
  have hc:=source_components a
  have hp (k : ℕ) (hk : k≤L+2) : 2^k<wordBase a := by
    apply Nat.pow_lt_pow_right (by decide)
    simp [wordBase,PolynomialBaseProgramTM2.base,exponent,L]
    omega
  have hs (k : ℕ) (hk : k≤4*(L+1)+20) : k<wordBase a := by
    exact (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_right (by decide) (by
      simp [wordBase,PolynomialBaseProgramTM2.base,exponent,L]
      omega))
  have hn : a.n<wordBase a := (Nat.lt_size_self _).trans (hp _ (by omega))
  have hm : a.m<wordBase a := (Nat.lt_size_self _).trans (hp _ (by omega))
  exact ⟨hs _ (by omega),hp _ (by simp [height,L]),hn,hm,
    hs _ (by omega),hs _ (by omega),hs _ (by omega),hs _ (by omega),
    hs _ (by omega),hs _ (by omega),hs _ (by omega),hs _ (by omega),
    hp _ (by omega),hp _ (by omega),hp _ (by omega)⟩

theorem readTable_spec (a : Input) :
    Spec (wordBase a)
      (fun σ => σ=initEnv (extent a) ((inputWords a).length::inputWords a)) readTable
      (fun σ τ => Represents "fe.v" (rationalTableEntries a.values) τ ∧
        τ.vars "fe.n"=a.n ∧ τ.vars "fe.m"=a.m ∧
        τ.vars "raw.entryCount"=a.n*a.m ∧ τ.out=[]) (readerCost a) := by
  obtain ⟨h3,hHeight,hn,hm,hcount,hBody,hNwidth,hMwidth,hNheader,hMheader,hHeaders,
    hTable,hNpow,hMpow,hTablePow⟩ := numeric a
  let B:=wordBase a
  have hHeadersSpec := headers_spec B a hNpow hMpow
  have hCounters := computeTableCounters_sharp_spec B a.values (by omega) hn hm hBody
    hNwidth hMwidth hNheader hMheader hHeaders hcount
  have hZero := Lax109476Proofs.RamZeroArray.zeroRationalArray_spec B (a.n*a.m) "fe.v" hcount (by omega)
  have hRead := readTableDynamic_canonical_spec B a.values []
    (by simpa using hTablePow) hcount
  intro σ hσ
  subst σ
  let initial := initEnv (extent a) ((inputWords a).length::inputWords a)
  have hInitialBound : initial.InpBounded B := by
    intro w hw
    change w ∈ (inputWords a).length::inputWords a at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simpa [B, inputWords, bitWords] using hBody
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
      change bitWord b < wordBase a
      cases b <;> simp [bitWord] <;> omega
  obtain ⟨η, hrHeaders, hBodyη, hNη, hMη, hinpη, houtη⟩ :=
    hHeadersSpec initial (by simp [initial, initEnv, inputWords, bitWords])
  obtain ⟨θ, hrCounters, hTableθ, hCountθ, hVecθ, hNθ, hMθ⟩ :=
    hCounters η ⟨hNη, hMη, hBodyη⟩
  have hinpθ : θ.inp = bitWords (rationalTableBits a.values) := by
    rw [hrCounters.frame_inp (by decide)]
    exact hinpη
  let κ := θ.setVar "input.remaining" (rationalTableBits a.values).length
  have heRemaining : (Expr.var "raw.tableLength").evalB B θ =
      some (rationalTableBits a.values).length := by
    simpa only [hTableθ] using
      (evalB_var (B := B) (σ := θ) (x := "raw.tableLength")
        (by simpa only [hTableθ] using hTable))
  have hrRemaining : Run B (.assign "input.remaining" (.var "raw.tableLength")) θ κ 2 := by
    simpa only [κ, Expr.size] using Run.assign heRemaining
  let ready := κ.setVar "input.valid" 1
  have hrValid : Run B (.assign "input.valid" (.lit 1)) κ ready 2 := by
    simpa only [ready, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := κ) (by omega : 1 < B)))
  have hrPrepare : Run B prepare initial ready
      ((1+headerCost a.n+2+headerCost a.m+2)+
        ((12*a.n.size+12*a.m.size+40)+(2+(2+1)))) := by
    simpa only [prepare, List.foldr_cons, List.foldr_nil] using
      hrHeaders.seq (hrCounters.seq (hrRemaining.seq
        (hrValid.seq (Run.skip (B := B) (σ := ready)))))
  have hS : (ready.arrs "fe.v.s").length = a.n*a.m := by
    change (θ.arrs "fe.v.s").length = a.n*a.m
    rw [hrCounters.frame_arr "fe.v.s" (by decide), hrHeaders.frame_arr "fe.v.s" (by decide)]
    simp [initial, initEnv, extent]
  have hN : (ready.arrs "fe.v.n").length = a.n*a.m := by
    change (θ.arrs "fe.v.n").length = a.n*a.m
    rw [hrCounters.frame_arr "fe.v.n" (by decide), hrHeaders.frame_arr "fe.v.n" (by decide)]
    simp [initial, initEnv, extent]
  have hD : (ready.arrs "fe.v.d").length = a.n*a.m := by
    change (θ.arrs "fe.v.d").length = a.n*a.m
    rw [hrCounters.frame_arr "fe.v.d" (by decide), hrHeaders.frame_arr "fe.v.d" (by decide)]
    simp [initial, initEnv, extent]
  obtain ⟨ξ, hrZero, hRepξ, hVecξ, _⟩ := hZero ready
    ⟨hS, hN, hD, by simpa [ready, κ] using hVecθ⟩
  have hCountξ : ξ.vars "raw.entryCount" = a.n*a.m := by
    rw [hrZero.frame_var "raw.entryCount" (by decide)]
    simpa [ready, κ] using hCountθ
  have hinpξ : ξ.inp = bitWords (rationalTableBits a.values ++ []) := by
    rw [hrZero.frame_inp (by decide)]
    simpa [ready, κ] using hinpθ
  have hRemainingξ : ξ.vars "input.remaining" =
      (bitWords (rationalTableBits a.values ++ [])).length := by
    rw [hrZero.frame_var "input.remaining" (by decide)]
    simp [ready, κ, bitWords]
  have hValidξ : ξ.vars "input.valid" = 1 := by
    rw [hrZero.frame_var "input.valid" (by decide)]
    simp [ready]
  obtain ⟨τ, hrTable, hRepτ, _, hCountτ, _, _, _, houtτ⟩ := hRead ξ
    ⟨hRepξ, hCountξ, hinpξ, hRemainingξ, hValidξ,
      hrZero.inpBounded (hrPrepare.inpBounded hInitialBound)⟩
  have hNτ : τ.vars "fe.n" = a.n := by
    rw [hrTable.frame_var "fe.n" (by decide), hrZero.frame_var "fe.n" (by decide)]
    simpa [ready, κ] using hNθ
  have hMτ : τ.vars "fe.m" = a.m := by
    rw [hrTable.frame_var "fe.m" (by decide), hrZero.frame_var "fe.m" (by decide)]
    simpa [ready, κ] using hMθ
  have hRun := hrPrepare.seq (hrZero.seq hrTable)
  refine ⟨τ, ?_, hRepτ, hNτ, hMτ, hCountτ, ?_⟩
  · simpa only [readTable] using hRun.mono (K' := readerCost a)
      (by simp only [readerCost, List.append_nil]; omega)
  · rw [houtτ, hrZero.out_eq (by decide), hrPrepare.out_eq (by decide)]
    rfl


theorem program_spec (a : Input) :
    Spec (wordBase a)
      (fun σ => σ=initEnv (extent a) ((inputWords a).length::inputWords a)) program
      (fun _ τ => τ.out=outputWords a) (cost a) := by
  have hnum:=numeric a
  have hw := fixedAgentWriteGroupedRationals_spec (wordBase a) (height a) "fe.v"
    (rationalTableEntries a.values) (by omega) hnum.2.1
    (by simpa [rationalTableEntries_length] using hnum.2.2.2.2.1) (entry_height a)
  intro σ hσ
  obtain ⟨υ, hrRead, hRepυ, hNυ, hMυ, hCountυ, houtυ⟩ := readTable_spec a σ hσ
  let σN : Env := {υ with out := υ.out ++ [a.n]}
  have heN : (Expr.var "fe.n").evalB (wordBase a) υ = some a.n := by
    simpa only [hNυ] using
      (evalB_var (B := wordBase a) (σ := υ) (x := "fe.n")
        (by rw [hNυ]; exact hnum.2.2.1))
  have hrN : Run (wordBase a) (.write (.var "fe.n")) υ σN 2 := by
    simpa only [σN, Expr.size] using Run.write heN
  let σM : Env := {σN with out := σN.out ++ [a.m]}
  have heM : (Expr.var "fe.m").evalB (wordBase a) σN = some a.m := by
    have hM : σN.vars "fe.m" = a.m := hMυ
    simpa only [hM] using
      (evalB_var (B := wordBase a) (σ := σN) (x := "fe.m")
        (by rw [hM]; exact hnum.2.2.2.1))
  have hrM : Run (wordBase a) (.write (.var "fe.m")) σN σM 2 := by
    simpa only [σM, Expr.size] using Run.write heM
  let σC : Env := {σM with out := σM.out ++ [a.n*a.m]}
  have heCount : (Expr.var "raw.entryCount").evalB (wordBase a) σM = some (a.n*a.m) := by
    have hC : σM.vars "raw.entryCount" = a.n*a.m := hCountυ
    simpa only [hC] using
      (evalB_var (B := wordBase a) (σ := σM) (x := "raw.entryCount")
        (by rw [hC]; exact hnum.2.2.2.2.1))
  have hrCount : Run (wordBase a) (.write (.var "raw.entryCount")) σM σC 2 := by
    simpa only [σC, Expr.size] using Run.write heCount
  let coordinate := σC.setVar "coordinate.n" (a.n*a.m)
  have heCoordinate : (Expr.var "raw.entryCount").evalB (wordBase a) σC = some (a.n*a.m) := by
    have hC : σC.vars "raw.entryCount" = a.n*a.m := hCountυ
    simpa only [hC] using
      (evalB_var (B := wordBase a) (σ := σC) (x := "raw.entryCount")
        (by rw [hC]; exact hnum.2.2.2.2.1))
  have hrCoordinate : Run (wordBase a)
      (.assign "coordinate.n" (.var "raw.entryCount")) σC coordinate 2 := by
    simpa only [coordinate, Expr.size] using Run.assign heCoordinate
  obtain ⟨τ, hrGrouped, houtτ, _, _⟩ := hw coordinate
    ⟨by simpa only [coordinate, σC, σM, σN, Represents, Env.setVar] using hRepυ,
      by simp [coordinate, rationalTableEntries_length]⟩
  have hrFinish := hrN.seq (hrM.seq (hrCount.seq (hrCoordinate.seq
    (hrGrouped.seq (Run.skip (B := wordBase a) (σ := τ))))))
  have hRun := hrRead.seq hrFinish
  have hEntries : rationalTableEntries a.values =
      List.ofFn (fixedAgentFlatRationalValues a.values) := by
    rw [rationalTableEntries_eq_ofFn]
    rfl
  refine ⟨τ, ?_, ?_⟩
  · simpa only [program, finish, List.foldr_cons, List.foldr_nil] using
      hRun.mono (K' := cost a)
        (by simp only [cost, rationalTableEntries_length]; omega)
  · simpa [coordinate, σC, σM, σN, houtυ, outputWords,
      fixedAgentValuationWordTape, hEntries, List.append_assoc] using houtτ


theorem numeric_finitePolytime : FinitePolytime
    (fun a : Input=>encode (inputWords a)) encode outputWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id outputWords program extent
    exponent instructions cost
  · intro a; simp [exponent]
  · exact program_spec
  · intro a w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have hl:=Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
      exact (Nat.lt_two_pow_self (n := _)).trans_le (Nat.pow_le_pow_right (by decide) (by simp [exponent]; omega))
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hw
      change bitWord b < wordBase a
      have hThree := (numeric a).1
      cases b <;> simp [bitWord] <;> omega
  · intro a
    have hc:=source_components a
    have hprod:=Nat.mul_le_mul hc.2.2.2.2 hc.2.2.1
    change cost a ≤ instructions.eval (bitSize (inputWords a))
    simp only [cost,readerCost,instructions,headerCost,eval_mul,eval_C,
      eval_pow,eval_add,eval_X,eval_one]
    nlinarith [Nat.zero_le (bitSize (inputWords a)^3)]

/-- The actual finite source reader, starting from ordinary Boolean values. -/
theorem finitePolytime : FinitePolytime inputBits encode outputWords := by
  simpa [inputWords,Function.comp_def] using
    TM2HeterogeneousComposition.finite_comp (encode_bits_finitePolytime inputBits) numeric_finitePolytime

noncomputable def computer := Classical.choice finitePolytime
noncomputable def run (input : List Bool) : List Bool :=
  encodeSymbols (FiniteTM2Totalization.total computer input)

theorem run_finitePolytime : FinitePolytime (id : List Bool→List Bool) id run := by
  exact TM2HeterogeneousComposition.finite_comp
    (FiniteTM2Totalization.total_finitePolytime computer) encodeSymbols_finitePolytime

theorem run_mem_FP : run∈Complexity.FP := by
  obtain ⟨M⟩:=run_finitePolytime
  letI : ∀ k,Fintype (M.tm.Γ k):=M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

theorem run_on_input (a : Input) :
    run (rationalInstanceBits a.values)=encodeSymbols (encode (outputWords a)) := by
  simpa only [run, inputBits] using
    congrArg encodeSymbols (FiniteTM2Totalization.total_agreement computer a)

end FairDivision.FE.SpernerPublicRationalReaderTM2

#print axioms FairDivision.FE.SpernerPublicRationalReaderTM2.numeric_finitePolytime
#print axioms FairDivision.FE.SpernerPublicRationalReaderTM2.run_mem_FP
#print axioms FairDivision.FE.SpernerPublicRationalReaderTM2.run_on_input
