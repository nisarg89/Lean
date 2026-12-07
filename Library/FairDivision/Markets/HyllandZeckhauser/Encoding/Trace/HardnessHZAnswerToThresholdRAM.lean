import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetAnswerBits
import Mathlib.Data.List.GetD
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceOnlyRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetVertexLoopRAM
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetAnswerTraversal

/-!
# Accepted HZ answer word to FE threshold answer in one costed RAM run

The parser stores the accepted HZ prices in canonical arrays. The existing
vertex loop then scans each 32-good high-price block and emits the public
rational threshold word. The shared height is obtained from the actual HZ
answer-word length and the two fixed market constants. This theorem still
assumes initialized input counters, zeroed price arrays, source-graph base
offsets, and constant registers. The malformed-word/default branch is
separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RationalArithmeticBounds
open LiteralBitEmitterRAM
open HZEntryTrace HZPriceOnlyRAM
open HZPriceTableRAM HZAllocationSkipRAM

private theorem priceReader_var_frame (count : ℕ) (var : String)
    (hread : var ∉ HZTaggedSymbolInputRAM.readRationalEntrySymbols.wvars)
    (hstore : var ∉ (HZPriceEntryRAM.readAndStorePrice "hz.price").wvars)
    (hindex : var ≠ "vec.i") :
    var ∉ (readHZPricesOnly "hz.price" count).wvars := by
  have hskip (entries : ℕ) : var ∉ (skipHZAllocationEntries entries).wvars := by
    induction entries with
    | zero => simp [skipHZAllocationEntries]
    | succ entries ih => simpa [skipHZAllocationEntries, Com.wvars, hread] using ih
  have hprices (entries start : ℕ) :
      var ∉ (readPriceEntries "hz.price" start entries).wvars := by
    induction entries generalizing start with
    | zero => simp [readPriceEntries]
    | succ entries ih =>
        simpa [readPriceEntries, Com.wvars, hstore, hindex] using ih (start + 1)
  simpa [readHZPricesOnly, Com.wvars, hskip] using hprices count 0

private theorem priceReader_highBases_frame (count : ℕ) :
    "hz.highBases" ∉ (readHZPricesOnly "hz.price" count).warrs := by
  have hread : "hz.highBases" ∉ HZTaggedSymbolInputRAM.readRationalEntrySymbols.warrs := by
    decide
  have hstore : "hz.highBases" ∉ (HZPriceEntryRAM.readAndStorePrice "hz.price").warrs := by
    decide
  have hskip (entries : ℕ) : "hz.highBases" ∉ (skipHZAllocationEntries entries).warrs := by
    induction entries with
    | zero => simp [skipHZAllocationEntries]
    | succ entries ih => simpa [skipHZAllocationEntries, Com.warrs, hread] using ih
  have hprices (entries start : ℕ) :
      "hz.highBases" ∉ (readPriceEntries "hz.price" start entries).warrs := by
    induction entries generalizing start with
    | zero => simp [readPriceEntries]
    | succ entries ih =>
        simpa [readPriceEntries, Com.warrs, hstore] using ih (start + 1)
  simpa [readHZPricesOnly, Com.warrs, hskip] using hprices count 0

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- One common rational height for arbitrary accepted HZ prices and the
fixed affine constants of the threshold decoder. -/
def hzAnswerMachineHeight (bits : List Bool) : ℕ :=
  max (2 ^ (bits.length + 1))
    (max s.decoderEndpointHeight (2 * s.k))

theorem ofFn_getD_eq
    {A : ℕ} (qs : List ℚ) (h : qs.length = A) :
    List.ofFn (fun g : Fin A => qs.getD g.val 0) = qs := by
  subst A
  simpa [List.getD_eq_getElem] using
    (List.ofFn_getElem qs)

/-- The source list of decoded prices determines the exact function used
by the manuscript's price-block decoder. -/
def priceFunctionFromTrace
    (trace : PriceTrace) (A : ℕ) : Fin A → ℚ :=
  fun g =>
    (trace.priceSymbols.map
      decodeRationalSymbolsDirect).getD g.val 0

/-- The complete accepted-answer program: two input passes followed by
one source-vertex output loop. -/
def decodeThresholdAnswerRAM : Com :=
  .seq (HZPriceOnlyRAM.readHZPricesOnly
      "hz.price" (s.marketSize G))
    (s.emitAllThresholdVertices G hG)

/-- An accepted HZ answer runs through the entire RAM parser and vertex
writer, producing exactly the public FE threshold answer bits. The
instruction allowance is explicit and additive. -/
theorem decodeThresholdAnswerRAM_spec
    (B : ℕ) (bits : List Bool)
    (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace)
    (hparserB : 2 ^ (bits.length + 1) < B)
    (hB₀ :
      2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B)
    (hB₁ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hB₂ :
      2 * (2 * (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits) *
        (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B)
    (hN : s.marketSize G < B)
    (hnB : n < B) :
    let p := priceFunctionFromTrace trace
      (s.marketSize G)
    let M := s.hzAnswerMachineHeight bits
    Spec B
      (fun σ =>
        Represents "hz.price"
          (List.replicate (s.marketSize G) 0) σ ∧
        σ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        CoordinateConstants s σ ∧
        σ.vars "answer.count" = n ∧
        σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      (s.decodeThresholdAnswerRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++ bitWords
          (s.scanThresholdAnswerBits G hG p))
      (allocationSkipBudget trace.allocationSymbols +
        priceEntriesBudget trace.priceSymbols +
        ((s.vertexInstructionBudget M + 4) * n + 6)) := by
  dsimp
  let A := s.marketSize G
  let qs := trace.priceSymbols.map
    decodeRationalSymbolsDirect
  let p : Fin A → ℚ := fun g => qs.getD g.val 0
  let M := s.hzAnswerMachineHeight bits
  obtain ⟨_, _, hpriceCount⟩ :=
    decodeHZPriceTrace_shape A bits trace htrace
  have hqsLength : qs.length = A := by
    simpa [qs] using hpriceCount
  have hlist : List.ofFn p = qs := by
    exact ofFn_getD_eq qs hqsLength
  have hMone : 1 ≤ M := by
    have hpow : 1 ≤ 2 ^ (bits.length + 1) := Nat.one_le_two_pow
    exact hpow.trans (by
      simp [M, hzAnswerMachineHeight])
  have hp : ∀ g : Fin A, Height (p g) M := by
    intro g
    have hi : g.val < qs.length := by
      simpa [hqsLength] using g.isLt
    have hmem : p g ∈ qs := by
      change qs.getD g.val 0 ∈ qs
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have hheight := acceptedPriceTrace_height
      A bits trace htrace (p g) hmem
    exact height_mono (p g) hheight
      (by simp [M, hzAnswerMachineHeight])
  have hlower : Height s.lowerEndpoint M :=
    height_mono _ s.lowerEndpoint_height
      (by simp [M, hzAnswerMachineHeight])
  have hscale : Height (2 * (s.k : ℚ)) M := by
    have hnat : 2 * s.k ≤ M := by
      simp [M, hzAnswerMachineHeight]
    have h := height_nat (2 * s.k) M hnat hMone
    simpa [Nat.cast_mul] using h
  intro σ ⟨hrep, hbases, hconst, hcount,
    hinp, hremaining, hvalid, hbounded⟩
  obtain ⟨υ, hparse, hrepυ, hinpυ,
    hremainingυ, hvalidυ, houtυ⟩ :=
    readHZPricesOnly_spec B A "hz.price"
      bits trace htrace hparserB σ
      ⟨hrep, hinp, hremaining, hvalid,
        hbounded⟩
  have hbasesυ : υ.arrs "hz.highBases" =
      s.highBlockBaseArray G := by
    rw [hparse.frame_arr "hz.highBases" (priceReader_highBases_frame A)]
    exact hbases
  have hconstυ : CoordinateConstants s υ := by
    rcases hconst with ⟨hl, hs, hz, ho⟩
    exact ⟨value_frame hparse
      (priceReader_var_frame A _ (by decide) (by decide) (by decide))
      (priceReader_var_frame A _ (by decide) (by decide) (by decide))
      (priceReader_var_frame A _ (by decide) (by decide) (by decide)) hl,
      value_frame hparse
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide)) hs,
      value_frame hparse
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide)) hz,
      value_frame hparse
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide))
        (priceReader_var_frame A _ (by decide) (by decide) (by decide)) ho⟩
  have hcountυ : υ.vars "answer.count" = n := by
    rw [hparse.frame_var "answer.count"
      (priceReader_var_frame A _ (by decide) (by decide) (by decide))]
    exact hcount
  have hrepPrice : Represents "hz.price"
      (List.ofFn p) υ := by
    simpa [hlist] using hrepυ
  obtain ⟨τ, houtput, houtτ, _⟩ :=
    s.emitAllThresholdVertices_spec G hG
      B M p hMone hB₀ hB₁ hB₂
      hN hnB hp hlower hscale
      υ ⟨hrepPrice, hbasesυ, hconstυ,
        hcountυ⟩
  have hrun : Run B (s.decodeThresholdAnswerRAM G hG)
      σ τ
      (allocationSkipBudget trace.allocationSymbols +
        priceEntriesBudget trace.priceSymbols +
        ((s.vertexInstructionBudget M + 4) * n + 6)) := by
    simpa [decodeThresholdAnswerRAM,
      Nat.add_assoc] using hparse.seq houtput
  refine ⟨τ, hrun, ?_⟩
  change τ.out = σ.out ++ bitWords (s.scanThresholdAnswerBits G hG p)
  rw [houtτ, houtυ, s.scanThresholdAnswerBits_eq G hG p]

/-- On accepted words, the machine's output is the original total FE
threshold-to-HZ answer map's value, not merely an extensionally similar
price-block encoding. -/
theorem decodeThresholdAnswerRAM_publicMap
    (bits : List Bool) (trace : PriceTrace)
    (htrace : decodeHZPriceTrace (s.marketSize G) bits =
      some trace) :
    s.thresholdAnswerWordOfHZOffset G hG bits =
      some (s.scanThresholdAnswerBits G hG
        (priceFunctionFromTrace trace
          (s.marketSize G))) := by
  have hprice := acceptedPriceTrace_publicParser
    (s.marketSize G) bits trace htrace
  rw [← s.scanThresholdAnswerOfHZWord_eq G hG bits]
  unfold scanThresholdAnswerOfHZWord
  rw [hprice]
  rfl

end ThresholdMarketScale
end FairDivision.FE.Hardness
