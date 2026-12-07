import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerTaggedNatBitsRAM
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalEntryMachineGrammar
import ArithmeticPrograms.Rational.RationalTableFlatValues
import ArithmeticPrograms.Rational.RationalTableEntryStream
import ArithmeticPrograms.Rational.RationalTableReconstruction
import Lax109476Proofs.RamRationalArrays
import Lax109476Proofs.RationalArithmeticBounds
import Lax109476Proofs.RationalSizeBounds
import Mathlib.Tactic

/-!
# Actual canonical FE valuation-bitstream serialization

The source emits exactly `rationalInstanceBits`, including Mathlib's zigzag
integer numerator, tagged numerator/denominator bits and self-delimiting
rational terminators. Input values remain in the grouped rational arrays.
The binary loops reuse the existing exact low-bit/header arithmetic.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRationalInstanceWriterRAM

open FairDivision.FE
open FairDivision.FE.Hardness
open LiteralBitEmitterRAM
open SpernerTaggedNatBitsRAM SpernerRawRationalEntryMachineGrammar
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RationalSizeBounds

/-- The natural code physically formed from a canonical sign/magnitude. -/
def numeratorCode (q : ℚ) : ℕ :=
  if rationalSign q = 1 then 2 * q.num.natAbs - 1 else 2 * q.num.natAbs

theorem numeratorCode_eq (q : ℚ) : numeratorCode q = Equiv.intEquivNat q.num := by
  cases hz : q.num with
  | ofNat k =>
      have hsign : rationalSign q=0 := by simp [rationalSign,hz]
      rw [numeratorCode,hsign,if_neg (by decide : (0 : ℕ)≠1),hz]
      rfl
  | negSucc k =>
      have hsign : rationalSign q=1 := by simp [rationalSign,hz]
      rw [numeratorCode,hsign,if_pos rfl,hz]
      change 2*(k+1)-1=2*k+1
      omega

def prepareNumerator : Com :=
  .ite (.eq (.var "left.s") (.lit 1))
    (.assign "hdr.v" (.sub (.mul (.lit 2) (.var "left.n")) (.lit 1)))
    (.assign "hdr.v" (.mul (.lit 2) (.var "left.n")))

def writeEntry : Com :=
  .seq prepareNumerator (.seq (SpernerTaggedNatBitsRAM.emit false)
    (.seq (.assign "hdr.v" (.var "left.d"))
      (.seq (SpernerTaggedNatBitsRAM.emit true) (.write (.lit 0)))))

theorem prepareNumerator_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B) (hnum : 2 * q.num.natAbs < B) (hden : q.den < B) :
    Spec B (LeftOutput q) prepareNumerator
      (fun σ τ => τ.vars "hdr.v" = numeratorCode q ∧ LeftOutput q τ ∧
        τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧ τ.out = σ.out) 10 := by
  intro σ hq
  have hcode : numeratorCode q < B := by
    unfold numeratorCode
    split_ifs <;> omega
  unfold prepareNumerator
  run_vcg <;> simp_all [numeratorCode, LeftOutput]
  all_goals have hsign := rationalSign_le_one q
  all_goals omega

theorem writeEntry_exact_spec (B : ℕ) (q : ℚ)
    (hB : 2 < B) (hnum : 2 * q.num.natAbs < B) (hden : q.den < B) :
    Spec B (LeftOutput q) writeEntry
      (fun σ τ => τ.out = σ.out ++ bitWords (rationalEntryBits q) ∧
        LeftOutput q τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (23 * (numeratorCode q).size + 23 * q.den.size + 22) := by
  intro σ hq
  obtain ⟨υ, hprep, hcode, hleft, _, _, houtPrep⟩ :=
    (prepareNumerator_spec B q hB hnum hden) σ hq
  have hcodeB : numeratorCode q < B := by
    unfold numeratorCode
    split_ifs <;> omega
  obtain ⟨ρ, hnumBits, houtNum, _⟩ :=
    (SpernerTaggedNatBitsRAM.emit_spec false B (numeratorCode q) hB hcodeB) υ hcode
  have hleftρ : LeftOutput q ρ := by
    simpa only [LeftOutput,
      hnumBits.frame_var "left.s" (by decide),
      hnumBits.frame_var "left.n" (by decide),
      hnumBits.frame_var "left.d" (by decide)] using hleft
  let ξ := ρ.setVar "hdr.v" q.den
  have hdenEval : (Expr.var "left.d").evalB B ρ=some q.den := by
    simpa only [hleftρ.2.2] using
      (evalB_var (B:=B) (σ:=ρ) (x:="left.d")
        (by simpa only [hleftρ.2.2] using hden))
  have hdenRead : Run B (.assign "hdr.v" (.var "left.d")) ρ ξ 2 := by
    simpa only [ξ,Expr.size] using Run.assign hdenEval
  obtain ⟨η, hdenBits, houtDen, _⟩ :=
    (SpernerTaggedNatBitsRAM.emit_spec true B q.den hB hden) ξ (by simp [ξ])
  let τ : Env := {η with out := η.out ++ [0]}
  have hend : Run B (.write (.lit 0)) η τ 2 := by
    simpa [τ, Expr.size] using Run.write (evalB_lit (by omega : 0 < B))
  have hall := hprep.seq (hnumBits.seq (hdenRead.seq (hdenBits.seq hend)))
  refine ⟨τ, hall.mono (by omega), ?_, ?_,
    hall.frame_arrs_eqOn (by decide), hall.frame_inp (by decide)⟩
  · rw [rationalEntry_bitWords_eq_fields]
    simp [τ, houtDen, ξ, houtNum, houtPrep, words, numeratorCode_eq,
      encodeNat_eq_bits, block, numeratorBitWords, denominatorBitWords,
      bitWord, List.append_assoc] <;> rfl
  · simpa only [LeftOutput, hall.frame_var "left.s" (by decide),
      hall.frame_var "left.n" (by decide), hall.frame_var "left.d" (by decide)] using hq

/-- A convenient ordinary-height instruction bound for the exact writer. -/
theorem writeEntry_spec (B M : ℕ) (q : ℚ)
    (hM : 1 ≤ M) (hq : Height q M) (hB : 2 * M ^ 2 + 3 < B) :
    Spec B (LeftOutput q) writeEntry
      (fun σ τ => τ.out = σ.out ++ bitWords (rationalEntryBits q) ∧
        LeftOutput q τ ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (46 * M.size + 100) := by
  have hn : 2 * q.num.natAbs < B := by nlinarith [hq.1]
  have hd : q.den < B := by nlinarith [hq.2]
  have hcode : numeratorCode q ≤ 2 * M := by
    unfold numeratorCode
    split_ifs
    · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 hq.1)
    · exact Nat.mul_le_mul_left 2 hq.1
  have hs := Nat.size_le_size hcode
  have hmul := size_mul_le 2 M
  have hden := Nat.size_le_size hq.2
  have htwo : Nat.size 2=2 := by decide
  intro σ hleft
  obtain ⟨τ, hr, hpost⟩ := writeEntry_exact_spec B q (by nlinarith) hn hd σ hleft
  exact ⟨τ, hr.mono (by omega), hpost⟩

/-- Emit one represented table coordinate and advance its counted index. -/
def entryStep (name : String) : Com :=
  .seq (.assign "vec.i" (.var "entry.i"))
    (.seq (loadLeft name) (.seq writeEntry
      (.assign "entry.i" (.add (.var "entry.i") (.lit 1)))))

def EntriesInvariant (name : String) (xs : List ℚ) (O : List ℕ) (σ : Env) : Prop :=
  Represents name xs σ ∧ σ.vars "entry.count" = xs.length ∧
    σ.vars "entry.i" ≤ xs.length ∧
    σ.out = O ++ ((xs.take (σ.vars "entry.i")).flatMap
      fun q => bitWords (rationalEntryBits q))

theorem entryStep_spec (name : String) (xs : List ℚ) (O : List ℕ) (B M : ℕ)
    (hM : 1 ≤ M) (hB : 2 * M ^ 2 + 3 < B) (hLength : xs.length < B)
    (hxs : ∀ q ∈ xs, Height q M) :
    Spec B
      (fun σ => EntriesInvariant name xs O σ ∧ σ.vars "entry.i" < xs.length)
      (entryStep name)
      (fun σ τ => EntriesInvariant name xs O τ ∧
        τ.vars "entry.i" = σ.vars "entry.i" + 1) (46 * M.size + 115) := by
  intro σ ⟨⟨hrep, hcount, hi, hout⟩, hlt⟩
  let i := σ.vars "entry.i"
  have hiB : i < B := hlt.trans hLength
  have hnext : i + 1 < B := by omega
  have hq := hxs xs[i] (List.getElem_mem hlt)
  have hMB : M < B := by nlinarith
  let υ := σ.setVar "vec.i" i
  have hindex : Run B (.assign "vec.i" (.var "entry.i")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.assign (evalB_var hiB)
  obtain ⟨ρ, hload, hleft⟩ :=
    (loadLeft_spec B name xs i hlt (by nlinarith) hiB
      (hq.1.trans_lt hMB) (hq.2.trans_lt hMB)) υ
      ⟨by simpa [Represents, υ, Env.setVar] using hrep, by simp [υ]⟩
  obtain ⟨ξ, hentry, houtEntry, _, _, _⟩ := (writeEntry_spec B M xs[i] hM hq hB) ρ hleft
  have hbefore := hindex.seq (hload.seq hentry)
  have hiξ : ξ.vars "entry.i" = i :=
    (hbefore.frame_var _ (by
      simp [loadLeft,writeEntry,prepareNumerator,SpernerTaggedNatBitsRAM.emit,
        SpernerTaggedNatBitsRAM.step,emitLiteralBits,
        NatHeaderBinaryStepRAM.emitBinaryStep,Com.wvars])).trans rfl
  let τ := ξ.setVar "entry.i" (i + 1)
  have hindexEval : (Expr.var "entry.i").evalB B ξ=some i := by
    simpa only [hiξ] using
      (evalB_var (B:=B) (σ:=ξ) (x:="entry.i") (by simpa only [hiξ] using hiB))
  have hnextEval : (Expr.add (.var "entry.i") (.lit 1)).evalB B ξ=some (i+1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op:=.add) hindexEval
        (evalB_lit (by nlinarith : 1<B))
        (by simpa only [Bop.apply_add] using hnext))
  have hinc : Run B (.assign "entry.i" (.add (.var "entry.i") (.lit 1))) ξ τ 4 := by
    simpa only [τ,Expr.size] using Run.assign hnextEval
  have hall := hindex.seq (hload.seq (hentry.seq hinc))
  have hArrays : τ.arrs=σ.arrs := hall.frame_arrs_eqOn (by
    simp [loadLeft,writeEntry,prepareNumerator,SpernerTaggedNatBitsRAM.emit,
      SpernerTaggedNatBitsRAM.step,emitLiteralBits,
      NatHeaderBinaryStepRAM.emitBinaryStep,Com.warrs])
  have hIndexτ : τ.vars "entry.i"=i+1 := by simp [τ]
  refine ⟨τ, hall.mono (by omega), ?_, by simpa only [i] using hIndexτ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Represents,hArrays] using hrep
  · exact (hall.frame_var _ (by
      simp [loadLeft,writeEntry,prepareNumerator,SpernerTaggedNatBitsRAM.emit,
        SpernerTaggedNatBitsRAM.step,emitLiteralBits,
        NatHeaderBinaryStepRAM.emitBinaryStep,Com.wvars])).trans hcount
  · rw [hIndexτ]
    exact Nat.succ_le_of_lt hlt
  · rw [hIndexτ,hinc.out_eq (by decide),houtEntry,
      (hindex.seq hload).out_eq (by simp [loadLeft,Com.NoWrite]),hout]
    rw [List.take_succ_eq_append_getElem (show i<xs.length from hlt)]
    simp only [i,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

def emitEntries (name : String) : Com :=
  .seq (.assign "entry.count" (.var "coordinate.n"))
    (.seq (.assign "entry.i" (.lit 0))
      (.while (.lt (.var "entry.i") (.var "entry.count")) (entryStep name)))

theorem emitEntries_spec (name : String) (xs : List ℚ) (B M : ℕ)
    (hM : 1 ≤ M) (hB : 2 * M ^ 2 + 3 < B) (hLength : xs.length < B)
    (hxs : ∀ q ∈ xs, Height q M) :
    Spec B (fun σ => Represents name xs σ ∧ σ.vars "coordinate.n" = xs.length)
      (emitEntries name)
      (fun σ τ => τ.out = σ.out ++ xs.flatMap (fun q => bitWords (rationalEntryBits q)) ∧
        τ.arrs = σ.arrs)
      ((46 * M.size + 119) * xs.length + 8) := by
  intro σ ⟨hrep, hN⟩
  let υ := σ.setVar "entry.count" xs.length
  have hcountEval : (Expr.var "coordinate.n").evalB B σ=some xs.length := by
    simpa only [hN] using
      (evalB_var (B:=B) (σ:=σ) (x:="coordinate.n")
        (by simpa only [hN] using hLength))
  have hcount : Run B (.assign "entry.count" (.var "coordinate.n")) σ υ 2 := by
    simpa only [υ,Expr.size] using Run.assign hcountEval
  let I := EntriesInvariant name xs σ.out
  have hloop := Spec.forRangeZero "entry.i" "entry.count" I xs.length
    (46 * M.size + 115) hLength (fun _ h => h.2.2.1) (fun _ h => h.2.1)
    (entryStep_spec name xs σ.out B M hM hB hLength hxs)
  have hpre : I (υ.setVar "entry.i" 0) := by
    exact ⟨by simpa [I, EntriesInvariant, Represents, υ, Env.setVar] using hrep,
      by simp [υ, Env.setVar], by simp, by simp [υ, Env.setVar]⟩
  obtain ⟨τ, hr, hI, hi⟩ := hloop υ hpre
  have hall := hcount.seq hr
  have hBodyCost : 46*M.size+115+4=46*M.size+119 := by omega
  refine ⟨τ, hall.mono (by rw [hBodyCost]; omega), ?_,
    hall.frame_arrs_eqOn (by
      simp [entryStep,loadLeft,writeEntry,prepareNumerator,SpernerTaggedNatBitsRAM.emit,
        SpernerTaggedNatBitsRAM.step,emitLiteralBits,
        NatHeaderBinaryStepRAM.emitBinaryStep,Com.warrs])⟩
  simpa [I, EntriesInvariant, hi] using hI.2.2.2

/-- Complete canonical instance writer on a represented flat table. -/
def emitInstance (name : String) : Com :=
  .seq (.assign "hdr.v" (.var "instance.n"))
    (.seq NatHeaderWriterRAM.emitNatHeader
      (.seq (.assign "hdr.v" (.var "family.m"))
        (.seq NatHeaderWriterRAM.emitNatHeader (emitEntries name))))

theorem flat_entries {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    List.ofFn (fixedAgentFlatRationalValues v) = rationalTableEntries v := by
  change List.ofFn (fun k : Fin (n*m)=>
    v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)=rationalTableEntries v
  exact (rationalTableEntries_eq_ofFn v).symm

theorem emitInstance_spec {n m : ℕ} (name : String)
    (v : Fin n → Fin m → ℚ) (B M : ℕ)
    (hM : 1 ≤ M) (hB : 2 * M ^ 2 + 3 < B)
    (hn : n < B) (hm : m < B) (hN : n * m < B)
    (hv : ∀ i g, Height (v i g) M) :
    Spec B
      (fun σ => Represents name (List.ofFn (fixedAgentFlatRationalValues v)) σ ∧
        σ.vars "instance.n" = n ∧ σ.vars "family.m" = m ∧
        σ.vars "coordinate.n" = n * m)
      (emitInstance name)
      (fun σ τ => τ.out = σ.out ++ bitWords (rationalInstanceBits v) ∧
        τ.arrs = σ.arrs)
      (40 * n.size + 40 * m.size + (46 * M.size + 119) * (n * m) + 56) := by
  have hHeaderN := NatHeaderWriterRAM.emitNatHeader_spec B n (by nlinarith) hn
  have hHeaderM := NatHeaderWriterRAM.emitNatHeader_spec B m (by nlinarith) hm
  have hEntries := emitEntries_spec name
    (List.ofFn (fixedAgentFlatRationalValues v)) B M hM hB
    (by simpa using hN) (by
      intro q hq
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
      exact hv _ _)
  intro σ ⟨hrep,hnσ,hmσ,hNσ⟩
  let υ:=σ.setVar "hdr.v" n
  have hnEval : (Expr.var "instance.n").evalB B σ=some n := by
    simpa only [hnσ] using
      (evalB_var (B:=B) (σ:=σ) (x:="instance.n")
        (by simpa only [hnσ] using hn))
  have hreadN : Run B (.assign "hdr.v" (.var "instance.n")) σ υ 2 := by
    simpa only [υ,Expr.size] using Run.assign hnEval
  obtain ⟨ρ,hrN,houtN⟩:=hHeaderN υ (by simp [υ])
  have hmρ : ρ.vars "family.m"=m := by
    rw [hrN.frame_var "family.m" (by decide)]
    simpa [υ,Env.setVar] using hmσ
  let ξ:=ρ.setVar "hdr.v" m
  have hmEval : (Expr.var "family.m").evalB B ρ=some m := by
    simpa only [hmρ] using
      (evalB_var (B:=B) (σ:=ρ) (x:="family.m")
        (by simpa only [hmρ] using hm))
  have hreadM : Run B (.assign "hdr.v" (.var "family.m")) ρ ξ 2 := by
    simpa only [ξ,Expr.size] using Run.assign hmEval
  obtain ⟨η,hrM,houtM⟩:=hHeaderM ξ (by simp [ξ])
  have hbefore:=hreadN.seq (hrN.seq (hreadM.seq hrM))
  have hArrays : η.arrs=σ.arrs := hbefore.frame_arrs_eqOn (by decide)
  have hrepη : Represents name (List.ofFn (fixedAgentFlatRationalValues v)) η := by
    simpa only [Represents,hArrays] using hrep
  have hNη : η.vars "coordinate.n"=n*m :=
    (hbefore.frame_var "coordinate.n" (by decide)).trans hNσ
  obtain ⟨τ,hrEntries,houtEntries,hArrEntries⟩:=hEntries η ⟨hrepη,by simpa using hNη⟩
  have hall:=hreadN.seq (hrN.seq (hreadM.seq (hrM.seq hrEntries)))
  refine ⟨τ,hall.mono (by simp only [List.length_ofFn]; omega),?_,
    hArrEntries.trans hArrays⟩
  have hEntryBits :
      (List.ofFn (fixedAgentFlatRationalValues v)).flatMap
        (fun q=>bitWords (rationalEntryBits q))=bitWords (rationalTableBits v) := by
    rw [flat_entries v,rationalTableBits_eq_entriesBits]
    simp only [rationalEntriesBits,bitWords,List.map_flatMap]
  rw [houtEntries,hEntryBits,houtM]
  change (ρ.out++bitWords (lengthPrefixedNatBits m))++bitWords (rationalTableBits v)=_
  rw [houtN]
  simp only [υ,Env.setVar,rationalInstanceBits,bitWords,List.map_append,List.append_assoc]

end FairDivision.FE.SpernerRationalInstanceWriterRAM
