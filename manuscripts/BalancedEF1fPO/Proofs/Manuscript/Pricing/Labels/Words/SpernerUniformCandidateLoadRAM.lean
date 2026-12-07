import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.ComparisonPrefixLaxCandidatePhysicalLoaderLeaves
import Lax109476Proofs.RamInput
import Lax109476Proofs.RamReadArray
import Mathlib.Tactic

/-! A single literal source loader for varying agent and item counts.
It consumes `[n,m] ++ encodeRows values ++ owners`. Existing exact rational
and owner readers are reused unchanged; only the two numeric headers are
read dynamically. Source writing only. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerUniformCandidateLoadRAM

open FairDivision.FE Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamMatrixStorage Lax109476Proofs.RationalArithmeticBounds

structure Input where
  n : ℕ
  m : ℕ
  positive : 0 < n
  nonempty : 0 < m
  values : Fin n → Fin m → ℚ
  allocation : Allocation n m

def words (a : Input):List ℕ:=[a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords a.allocation

def header : Com:=List.foldr Com.seq .skip [startInput,safeRead "fe.n",safeRead "fe.m",
  .assign "vec.n" (.mul (.var "fe.n") (.var "fe.m")),
  .assign "minor.n" (.var "fe.m")]

def program : Com:=.seq header (.seq (Lax109476Proofs.RamReadArray.readArray "fe.scaled")
  (sparseReadWordArray "fe.owner"))

theorem header_spec (a : Input) (B:ℕ) (h2:2<B)
    (hn:a.n<B) (hm:a.m<B) (hcount:a.n*a.m<B) (hlen:(words a).length<B) :
    Spec B (fun σ=>σ.inp=(words a).length::words a ∧ σ.InpBounded B) header
      (fun _ τ=>τ.inp=encodeRows a.values++rationalParetoOwnerWords a.allocation ∧
        τ.vars "input.remaining"=(encodeRows a.values++rationalParetoOwnerWords a.allocation).length ∧
        τ.vars "input.valid"=1 ∧ τ.vars "fe.n"=a.n ∧ τ.vars "fe.m"=a.m ∧
        τ.vars "vec.n"=a.n*a.m ∧ τ.vars "minor.n"=a.m ∧ τ.InpBounded B) 32 := by
  have hs:=startInput_spec B (words a) (by omega)
  have hN:=safeRead_spec B "fe.n" (words a) 1 (by omega) hlen
    (by decide) (by decide) (by decide)
  have hM:=safeRead_spec B "fe.m" (a.m::encodeRows a.values++rationalParetoOwnerWords a.allocation)
    1 (by omega) (by
      simp only [words, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega) (by decide) (by decide) (by decide)
  have hSetup:Spec B
      (fun σ=>σ.vars "fe.n"=a.n ∧ σ.vars "fe.m"=a.m)
      (.seq (.assign "vec.n" (.mul (.var "fe.n") (.var "fe.m")))
        (.seq (.assign "minor.n" (.var "fe.m")) .skip))
      (fun σ τ=>τ.vars "fe.n"=a.n ∧ τ.vars "fe.m"=a.m ∧
        τ.vars "vec.n"=a.n*a.m ∧ τ.vars "minor.n"=a.m ∧
        τ.inp=σ.inp ∧ τ.vars "input.remaining"=σ.vars "input.remaining" ∧
        τ.vars "input.valid"=σ.vars "input.valid") 7:=by
    intro σ ⟨hN,hM⟩
    run_vcg
    all_goals simp_all [Bop.apply_mul,Env.setVar]
  intro σ hσ
  obtain ⟨υ,hrStart,hInpυ,hRemυ,hValidυ,hBoundυ,_⟩:=hs σ hσ
  obtain ⟨η,hrN,hNη,hInpη,hRemη,hValidη⟩:=hN υ
    ⟨hInpυ,hRemυ,hValidυ,hBoundυ⟩
  obtain ⟨ξ,hrM,hMξ,hInpξ,hRemξ,hValidξ⟩:=hM η
    ⟨by simpa [words,List.append_assoc] using hInpη,
      by simpa [words,List.append_assoc] using hRemη,
      by simpa [words] using hValidη,
      hrN.inpBounded hBoundυ⟩
  have hNξ:ξ.vars "fe.n"=a.n:=by
    have hf:ξ.vars "fe.n"=η.vars "fe.n":=hrM.frame_var _ (by decide)
    exact hf.trans (by simpa [words] using hNη)
  have hMξ':ξ.vars "fe.m"=a.m:=by simpa using hMξ
  obtain ⟨τ,hrSetup,hNτ,hMτ,hVecτ,hMinorτ,hInpτ,hRemτ,hValidτ⟩:=
    hSetup ξ ⟨hNξ,hMξ'⟩
  have hRun:=hrStart.seq (hrN.seq (hrM.seq hrSetup))
  refine ⟨τ,?_,?_,?_,?_,hNτ,hMτ,hVecτ,hMinorτ,hRun.inpBounded hσ.2⟩
  · simpa only [header,List.foldr_cons,List.foldr_nil] using hRun.mono (by omega)
  · exact hInpτ.trans (by simpa using hInpξ)
  · exact hRemτ.trans (by simpa using hRemξ)
  · exact hValidτ.trans (by simpa using hValidξ)

/-- Literal canonical values and owners, retaining all other arrays. -/
theorem program_spec (a:Input) (B M:ℕ) (h2:2<B)
    (hn:a.n<B) (hm:a.m<B) (hcount:a.n*a.m<B) (hMB:M<B) (hM:1≤M)
    (hlen:(words a).length<B) (hwords:∀z∈words a,z≤M) :
    Spec B (fun σ=>σ.inp=(words a).length::words a ∧ σ.InpBounded B ∧
      (σ.arrs "fe.scaled.s").length=a.n*a.m ∧
      (σ.arrs "fe.scaled.n").length=a.n*a.m ∧
      (σ.arrs "fe.scaled.d").length=a.n*a.m ∧
      σ.arrs "fe.owner"=List.replicate a.m 0) program
      (fun _ τ=>Represents "fe.scaled" (List.ofFn (fixedAgentFlatRationalValues a.values)) τ ∧
        τ.arrs "fe.owner"=rationalParetoOwnerWords a.allocation ∧
        τ.inp=[] ∧ τ.vars "fe.n"=a.n ∧ τ.vars "fe.m"=a.m ∧
        τ.vars "vec.n"=a.n*a.m ∧ τ.InpBounded B)
      (32+((36*M.size+115)*(a.n*a.m)+24)+(12*a.m+8)) := by
  have hheader:=header_spec a B h2 hn hm hcount hlen
  have hread:=comparisonCandidateReadValuationRows_spec a.values a.allocation B M h2 hMB hM hcount
    (by
      simp only [words, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      omega) (fun z hz=>hwords z (by simp [words,hz]))
  have howner:=comparisonCandidateReadOwnerWords_spec a.allocation B hm hn
  intro σ ⟨hInp,hBounded,hS,hN,hD,hOwner⟩
  obtain ⟨υ,hrHeader,hInpυ,hRemainingυ,hValidυ,hNυ,hMυ,hVecυ,hMinorυ,hBoundedυ⟩:=
    hheader σ ⟨hInp,hBounded⟩
  obtain ⟨η,hrRead,hValuesη,hInpη,hRemainingη,hValidη,hBoundedη,hVecη⟩:=hread υ
    ⟨by rw [hrHeader.frame_arr _ (by decide)];exact hS,
      by rw [hrHeader.frame_arr _ (by decide)];exact hN,
      by rw [hrHeader.frame_arr _ (by decide)];exact hD,
      hInpυ,hRemainingυ,hValidυ,hBoundedυ,hVecυ⟩
  have hOwnerη:η.arrs "fe.owner"=List.replicate a.m 0:=by
    rw [hrRead.frame_arr _ (by decide),hrHeader.frame_arr _ (by decide)]
    exact hOwner
  have hMinorη:η.vars "minor.n"=a.m:=
    (hrRead.frame_var _ (by decide)).trans hMinorυ
  obtain ⟨τ,hrOwner,hOwnerτ,hInpτ,_,hOtherτ⟩:=howner η ⟨hOwnerη,hMinorη,hInpη⟩
  have hValuesτ:Represents "fe.scaled" (flatten a.values) τ:=by
    rcases hValuesη with ⟨hs,hn,hd⟩
    exact ⟨(hOtherτ "fe.scaled.s" (by decide)).trans hs,
      (hOtherτ "fe.scaled.n" (by decide)).trans hn,
      (hOtherτ "fe.scaled.d" (by decide)).trans hd⟩
  refine ⟨τ,?_,?_,hOwnerτ,hInpτ,?_,?_,?_,hrOwner.inpBounded hBoundedη⟩
  · simpa only [program,Nat.add_assoc] using
      hrHeader.seq (hrRead.seq hrOwner)
  · simpa only [ordinaryValuationFlat_eq_flatten] using hValuesτ
  · exact (hrOwner.frame_var _ (by decide)).trans
      ((hrRead.frame_var _ (by decide)).trans hNυ)
  · exact (hrOwner.frame_var _ (by decide)).trans
      ((hrRead.frame_var _ (by decide)).trans hMυ)
  · exact (hrOwner.frame_var _ (by decide)).trans hVecη

/-- Positive items make both dimensions at most the literal table length. -/
theorem components (a:Input) :
    a.n≤(words a).length ∧ a.m≤(words a).length ∧ a.n*a.m≤(words a).length := by
  have hn:=Nat.le_mul_of_pos_right a.n a.nonempty
  have hm:=Nat.le_mul_of_pos_left a.m a.positive
  simp only [words, List.length_append, List.length_cons, List.length_nil,
    encodeRows_length, rationalParetoOwnerWords_length, Nat.mul_assoc]
  omega

end FairDivision.FE.SpernerUniformCandidateLoadRAM
