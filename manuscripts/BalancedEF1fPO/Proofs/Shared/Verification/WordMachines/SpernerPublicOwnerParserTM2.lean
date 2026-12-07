import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicOwnerParser
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnPublicFPCodecs
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import ArithmeticPrograms.WordPrograms.NaturalWordFrameFP
import Complexitylib.Tactic.PolyTime
import Lax808846Proofs.Tactic
import Lax808846Proofs.Frame
import Lax808846Proofs.Spec
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords
import Lax109476Proofs.WordDecoding
import Lax109476Proofs.WordSolverSize
import Lax759944Proofs.Encoding
import Mathlib.Data.List.GetD

/-!
# Actual arbitrary-word canonical owner validator

A fixed scan visits every supplied owner bit once, retaining one bounded
natural accumulator and an item cursor. Array stores are guarded before
use. Complete exact unary fields with owners<n and exactly m terminators
produce the original valuation/owner frame; every malformed word produces
only the zero flag. No agent-count loop occurs for an empty item set.
Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicOwnerParserTM2

open FairDivision.FE FairDivision.Optimization FiniteTM2 FiniteNaturalWordFP
open SpernerPublicOwnerParser BooleanWordCodecsTM2 SpernerKuhnPublicFPCodecs
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding Polynomial
open Lax109476Proofs.WordDecoding

abbrev Input:=SpernerPublicOwnerParser.Input

def context (a : Input):List ℕ:=[a.source.n,a.source.m]++encodeRows a.source.values

def inputWords (a : Input):List ℕ:=context a++a.answer.length::naturalBits a.answer

def state (a : Input) (k : ℕ):Scan:=scan a.source.n a.source.m (a.answer.take k)

def outputWords (a : Input):List ℕ:=
  if passed a.source.n a.source.m (state a a.answer.length) then
    [1]++context a++(state a a.answer.length).complete else [0]

private def V (s:String):Expr:=.var ("ownerparse."++s)
private def A (s:String) (e:Expr):Com:=.assign ("ownerparse."++s) e
private def cell (e:Expr):Expr:=.get "ownerparse.frame" e
private def seqs (xs:List Com):Com:=List.foldr Com.seq .skip xs

private def invalidate : Com:=A "valid" (.lit 0)

def trueStep : Com:=seqs [A "current" (.add (V "current") (.lit 1)),
  .ite (.lt (V "current") (V "n")) .skip invalidate]

def falseStep : Com:=seqs [
  .ite (.lt (V "count") (V "m"))
    (.ite (.lt (V "current") (V "n"))
      (.store "ownerparse.owners" (V "count") (V "current")) invalidate) invalidate,
  A "count" (.add (V "count") (.lit 1)),A "current" (.lit 0)]

def scanStep : Com:=seqs [
  .ite (.eq (cell (.add (V "start") (V "i"))) (.lit 1)) trueStep falseStep,
  A "i" (.add (V "i") (.lit 1))]

def setup : Com:=seqs [A "n" (cell (.lit 0)),A "m" (cell (.lit 1)),
  A "prefix" (.add (.lit 2) (.mul (.lit 3) (.mul (V "n") (V "m")))),
  A "length" (cell (V "prefix")),A "start" (.add (V "prefix") (.lit 1)),
  A "count" (.lit 0),A "current" (.lit 0),A "valid" (.lit 1),A "i" (.lit 0)]

def writeAccepted : Com:=seqs [.write (.lit 1),
  .assign "slice.start" (.lit 0),.assign "slice.count" (V "prefix"),
  CandidateFrameSliceRAM.writeSlice "ownerparse.frame",
  .assign "slice.start" (.lit 0),.assign "slice.count" (V "m"),
  CandidateFrameSliceRAM.writeSlice "ownerparse.owners"]

def finish : Com:=.ite (.eq (V "valid") (.lit 1))
  (.ite (.eq (V "current") (.lit 0))
    (.ite (.eq (V "count") (V "m")) writeAccepted (.write (.lit 0))) (.write (.lit 0)))
  (.write (.lit 0))

def program : Com:=seqs [CandidateFrameSliceRAM.loadFrame "ownerparse.frame",setup,
  .while (.lt (V "i") (V "length")) scanStep,finish]

def extent (a : Input) (name:String):ℕ:=
  if name="ownerparse.frame" then (inputWords a).length
  else if name="ownerparse.owners" then a.source.m else 0

private def Invariant (a : Input) (σ:Env):Prop:=
  σ.arrs "ownerparse.frame"=inputWords a ∧
  σ.vars "ownerparse.n"=a.source.n ∧ σ.vars "ownerparse.m"=a.source.m ∧
  σ.vars "ownerparse.prefix"=(context a).length ∧
  σ.vars "ownerparse.start"=(context a).length+1 ∧
  σ.vars "ownerparse.length"=a.answer.length ∧
  σ.vars "ownerparse.i"≤a.answer.length ∧
  σ.vars "ownerparse.count"=(state a (σ.vars "ownerparse.i")).complete.length ∧
  σ.vars "ownerparse.current"=(state a (σ.vars "ownerparse.i")).current ∧
  σ.vars "ownerparse.valid"=(if (state a (σ.vars "ownerparse.i")).valid then 1 else 0) ∧
  (σ.arrs "ownerparse.owners").length=a.source.m ∧
  ((state a (σ.vars "ownerparse.i")).valid=true →
    (σ.arrs "ownerparse.owners").take (state a (σ.vars "ownerparse.i")).complete.length=
      (state a (σ.vars "ownerparse.i")).complete) ∧ σ.out=[]

private theorem step_spec (a : Input) (B:ℕ)
    (hlarge : 100*((inputWords a).length+1)<B) (hwords : ∀w∈inputWords a,w<B) :
    Spec B (fun σ=>Invariant a σ ∧ σ.vars "ownerparse.i"<a.answer.length) scanStep
      (fun σ τ=>Invariant a τ ∧ τ.vars "ownerparse.i"=σ.vars "ownerparse.i"+1) 80 := by
  intro σ ⟨hI,hi⟩
  rcases hI with ⟨hFrame,hn,hm,hFramePrefix,hStart,hLength,hCursor,
    hCount,hCurrent,hValid,hOwnerLength,hOwnerPrefix,hOut⟩
  let k:=σ.vars "ownerparse.i"
  have hk : k < a.answer.length := hi
  have hPrefix := List.take_succ_eq_append_getElem (l:=a.answer) hk
  have hState : state a (k+1)=step a.source.n a.source.m (state a k) a.answer[k] := by
    unfold state scan
    rw [hPrefix,List.foldl_append]
    rfl
  have hCell : (inputWords a).getD ((context a).length+1+k) 0=
      if a.answer[k] then 1 else 0 := by
    rw [inputWords,List.getD_append_right (context a)
      (a.answer.length::naturalBits a.answer) 0 ((context a).length+1+k) (by omega)]
    have hOffset : (context a).length+1+k-(context a).length=k+1 := by omega
    rw [hOffset]
    change (naturalBits a.answer).getD k 0 = if a.answer[k] then 1 else 0
    rw [List.getD_eq_getElem (naturalBits a.answer) 0 (by
      simpa only [naturalBits,List.length_map] using hk)]
    simp only [naturalBits,List.getElem_map]
  have hnB:=hwords a.source.n (by simp [inputWords,context])
  have hmB:=hwords a.source.m (by simp [inputWords,context])
  have hlen : a.answer.length≤(inputWords a).length := by
    simp only [inputWords,List.length_append,List.length_cons,naturalBits,List.length_map]
    omega
  have hInputLength : (inputWords a).length = (context a).length + 1 + a.answer.length := by
    simp only [inputWords, List.length_append, List.length_cons, naturalBits, List.length_map]
    omega
  have hStartB : σ.vars "ownerparse.start" < B := by rw [hStart]; omega
  have hReadIndex : σ.vars "ownerparse.start" + σ.vars "ownerparse.i" <
      (σ.arrs "ownerparse.frame").length := by
    rw [hFrame, hStart, hInputLength]
    omega
  have hReadIndexB : σ.vars "ownerparse.start" + σ.vars "ownerparse.i" < B := by
    rw [hStart]
    omega
  have hRead : (σ.arrs "ownerparse.frame").getD
      (σ.vars "ownerparse.start" + σ.vars "ownerparse.i") 0 =
        if a.answer[k] then 1 else 0 := by
    rw [hFrame, hStart]
    exact hCell
  have hCellOpt : ((inputWords a)[(context a).length+1+k]?).getD 0 =
      if a.answer[k] then 1 else 0 := by
    simpa only [List.getD_eq_getElem?_getD] using hCell
  have hReadB : (σ.arrs "ownerparse.frame").getD
      (σ.vars "ownerparse.start" + σ.vars "ownerparse.i") 0 < B := by
    rw [hRead]
    split_ifs <;> omega
  have hReadOptB : ((σ.arrs "ownerparse.frame")[
      σ.vars "ownerparse.start" + σ.vars "ownerparse.i"]?).getD 0 < B := by
    simpa only [List.getD_eq_getElem?_getD] using hReadB
  have hCursorB : σ.vars "ownerparse.i" < B := by omega
  have hCursorNextB : σ.vars "ownerparse.i" + 1 < B := by omega
  have hOwnerLengthB : (σ.arrs "ownerparse.owners").length < B := by
    rw [hOwnerLength]
    exact hmB
  have hs:=scan_invariant a.source.n a.source.m a.source.positive (a.answer.take k)
  have hStateBounds : (state a k).complete.length+(state a k).current ≤ k :=
    hs.2.1.trans (List.length_take_le _ _)
  have hValidBounds : (state a k).valid=true →
      (state a k).complete.length ≤ a.source.m ∧ (state a k).current < a.source.n ∧
        ∀ w ∈ (state a k).complete,w < a.source.n := hs.2.2
  clear hs
  have hCountB : σ.vars "ownerparse.count" < B := by
    rw [hCount]
    change (state a k).complete.length < B
    omega
  have hCountNextB : σ.vars "ownerparse.count" + 1 < B := by
    rw [hCount]
    change (state a k).complete.length + 1 < B
    omega
  have hCurrentB : σ.vars "ownerparse.current" < B := by
    rw [hCurrent]
    change (state a k).current < B
    omega
  have hCurrentNextB : σ.vars "ownerparse.current" + 1 < B := by
    rw [hCurrent]
    change (state a k).current + 1 < B
    omega
  have hValidB : σ.vars "ownerparse.valid" < B := by
    rw [hValid]
    split_ifs <;> omega
  dsimp (config := { failIfUnchanged := false }) only [k] at hk hState hCell hCellOpt hStateBounds hValidBounds hRead
  have hNameN : ("ownerparse." ++ "n") = "ownerparse.n" := by decide
  have hNameM : ("ownerparse." ++ "m") = "ownerparse.m" := by decide
  have hNamePrefix : ("ownerparse." ++ "prefix") = "ownerparse.prefix" := by decide
  have hNameStart : ("ownerparse." ++ "start") = "ownerparse.start" := by decide
  have hNameLength : ("ownerparse." ++ "length") = "ownerparse.length" := by decide
  have hNameCount : ("ownerparse." ++ "count") = "ownerparse.count" := by decide
  have hNameCurrent : ("ownerparse." ++ "current") = "ownerparse.current" := by decide
  have hNameValid : ("ownerparse." ++ "valid") = "ownerparse.valid" := by decide
  have hNameI : ("ownerparse." ++ "i") = "ownerparse.i" := by decide
  cases hb : a.answer[k] with
  | true =>
      dsimp (config := { failIfUnchanged := false }) only [k] at hb
      unfold scanStep trueStep falseStep invalidate seqs V A cell
      simp only [hNameN, hNameM, hNamePrefix, hNameStart, hNameLength, hNameCount, hNameCurrent, hNameValid, hNameI]
      run_vcg
      all_goals simp (config := { failIfUnchanged := false }) [Invariant, hState, step, Env.setVar, Env.setArr,
        hFrame, hn, hm, hFramePrefix, hStart, hLength, hCount, hCurrent,
        hValid, hOwnerLength, hOwnerPrefix, hOut, hCell, hCellOpt, hRead, hb]
      all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar, Env.setArr]
      all_goals omega
  | false =>
      dsimp (config := { failIfUnchanged := false }) only [k] at hb
      by_cases hc : (state a k).complete.length<a.source.m
      · dsimp (config := { failIfUnchanged := false }) only [k] at hc
        by_cases hcur : (state a k).current<a.source.n
        · dsimp (config := { failIfUnchanged := false }) only [k] at hcur
          have hStoredPrefix (hvalid : (state a k).valid=true) :
              ((σ.arrs "ownerparse.owners").set (state a k).complete.length
                (state a k).current).take ((state a k).complete.length+1) =
                  (state a k).complete ++ [(state a k).current] := by
            have hcap : (state a k).complete.length < (σ.arrs "ownerparse.owners").length := by
              rw [hOwnerLength]
              exact hc
            rw [List.take_succ_eq_append_getElem (by
              simpa only [List.length_set] using hcap)]
            rw [List.take_set_of_le (Nat.le_refl _)]
            simp only [List.getElem_set_self]
            have hOld : (σ.arrs "ownerparse.owners").take (state a k).complete.length =
                (state a k).complete := hOwnerPrefix hvalid
            rw [hOld]
          dsimp (config := { failIfUnchanged := false }) only [k] at hStoredPrefix
          unfold scanStep trueStep falseStep invalidate seqs V A cell
          simp only [hNameN, hNameM, hNamePrefix, hNameStart, hNameLength, hNameCount, hNameCurrent, hNameValid, hNameI]
          run_vcg
          all_goals simp (config := { failIfUnchanged := false }) [Invariant, hState, step, Env.setVar, Env.setArr,
            hFrame, hn, hm, hFramePrefix, hStart, hLength, hCount, hCurrent,
            hValid, hOwnerLength, hOwnerPrefix, hOut, hCell, hCellOpt, hRead, hb, hc, hcur,
            hStoredPrefix, List.length_set, List.append_assoc]
          all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar, Env.setArr]
          all_goals omega
        · dsimp (config := { failIfUnchanged := false }) only [k] at hcur
          unfold scanStep trueStep falseStep invalidate seqs V A cell
          simp only [hNameN, hNameM, hNamePrefix, hNameStart, hNameLength, hNameCount, hNameCurrent, hNameValid, hNameI]
          run_vcg
          all_goals simp (config := { failIfUnchanged := false }) [Invariant, hState, step, Env.setVar, Env.setArr,
            hFrame, hn, hm, hFramePrefix, hStart, hLength, hCount, hCurrent,
            hValid, hOwnerLength, hOwnerPrefix, hOut, hCell, hCellOpt, hRead, hb, hc, hcur]
          all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar, Env.setArr]
          all_goals omega
      · dsimp (config := { failIfUnchanged := false }) only [k] at hc
        unfold scanStep trueStep falseStep invalidate seqs V A cell
        simp only [hNameN, hNameM, hNamePrefix, hNameStart, hNameLength, hNameCount, hNameCurrent, hNameValid, hNameI]
        run_vcg
        all_goals simp (config := { failIfUnchanged := false }) [Invariant, hState, step, Env.setVar, Env.setArr,
          hFrame, hn, hm, hFramePrefix, hStart, hLength, hCount, hCurrent,
          hValid, hOwnerLength, hOwnerPrefix, hOut, hCell, hCellOpt, hRead, hb, hc]
        all_goals simp_all (config := { failIfUnchanged := false }) [Env.setVar, Env.setArr]
        all_goals omega

/-- The final accepted scan contains exactly the physical owner row that
will be serialized. Both slices use the shared proved physical writer. -/
private theorem finish_spec (a : Input) (B : ℕ)
    (hlarge : 100 * ((inputWords a).length + 1) < B)
    (hwords : ∀ w ∈ inputWords a, w < B) :
    Spec B
      (fun σ => Invariant a σ ∧ σ.vars "ownerparse.i" = a.answer.length)
      finish (fun _ τ => τ.out = outputWords a)
      (100 * ((inputWords a).length + 1)) := by
  intro σ ⟨hI, hi⟩
  rcases hI with ⟨hFrame, hn, hm, hPrefix, hStart, hLength, hCursor,
    hCount, hCurrent, hValid, hOwnerLength, hOwnerPrefix, hOut⟩
  let s := state a a.answer.length
  have hCount' : σ.vars "ownerparse.count" = s.complete.length := by
    simpa [s, hi] using hCount
  have hCurrent' : σ.vars "ownerparse.current" = s.current := by
    simpa [s, hi] using hCurrent
  have hValid' : σ.vars "ownerparse.valid" = (if s.valid then 1 else 0) := by
    simpa [s, hi] using hValid
  have hnB := hwords a.source.n (by simp [inputWords, context])
  have hmB := hwords a.source.m (by simp [inputWords, context])
  have hContext : (context a).length ≤ (inputWords a).length := by
    simp [inputWords]
  have hmLength : a.source.m ≤ (inputWords a).length := by
    have hnPos := a.source.positive
    simp only [inputWords, context, List.length_append, List.length_cons,
      List.length_nil, encodeRows_length] at *
    nlinarith
  have hContextB : (context a).length < B := by omega
  have hCopyBase := CandidateFrameSliceRAM.writeSlice_spec B "ownerparse.frame"
    (inputWords a) 0 (context a).length (by omega) (by omega) hwords
  have hCopy : Spec B
      (fun ρ => ρ.arrs "ownerparse.frame" = inputWords a ∧
        ρ.vars "slice.start" = 0 ∧ ρ.vars "slice.count" = (context a).length ∧
        ρ.vars "ownerparse.m" = a.source.m)
      (CandidateFrameSliceRAM.writeSlice "ownerparse.frame")
      (fun ρ τ => τ.out = ρ.out ++ ((inputWords a).drop 0).take (context a).length ∧
        τ.arrs = ρ.arrs ∧ τ.vars "slice.start" = 0 ∧
        τ.vars "slice.count" = (context a).length ∧ τ.vars "ownerparse.m" = a.source.m)
      (13*(context a).length+6) := by
    intro ρ ⟨hArray,hStart,hCount,hM⟩
    obtain ⟨τ,hRun,hOut,hArrays,hStart',hCount'⟩ := hCopyBase ρ ⟨hArray,hStart,hCount⟩
    refine ⟨τ,hRun,hOut,hArrays,hStart',hCount',?_⟩
    exact (hRun.frame_var "ownerparse.m" (by
      simp [CandidateFrameSliceRAM.writeSlice,CandidateFrameSliceRAM.writeStep,Com.wvars])).trans hM
  have hTakeContext : (inputWords a).take (context a).length = context a := by
    simp [inputWords, List.take_append]
  cases hp : passed a.source.n a.source.m s with
  | false =>
      have hStateSize : s.complete.length+s.current ≤ a.answer.length := by
        have hs:=scan_invariant a.source.n a.source.m a.source.positive a.answer
        simpa only [s,state,List.take_length] using hs.2.1
      have hAnswerLength : a.answer.length ≤ (inputWords a).length := by
        simp only [inputWords,List.length_append,List.length_cons,naturalBits,List.length_map]
        omega
      have hValidB : σ.vars "ownerparse.valid" < B := by
        rw [hValid']
        split_ifs <;> omega
      have hCurrentB : σ.vars "ownerparse.current" < B := by rw [hCurrent']; omega
      have hCountB : σ.vars "ownerparse.count" < B := by rw [hCount']; omega
      let τ : Env := {σ with out:=σ.out++[0]}
      have hZero : Run B (.write (.lit 0)) σ τ 2 := by
        simpa [τ] using Run.write
          (evalB_lit (B:=B) (σ:=σ) (by omega : 0<B))
      have hOutput : τ.out=outputWords a := by
        have hp' : passed a.source.n a.source.m (state a a.answer.length)=false := hp
        simp [τ,hOut,outputWords,hp']
      have hVEval := evalB_var (B:=B) (σ:=σ) (x:="ownerparse.valid") hValidB
      have hCEval := evalB_var (B:=B) (σ:=σ) (x:="ownerparse.current") hCurrentB
      have hNEval := evalB_var (B:=B) (σ:=σ) (x:="ownerparse.count") hCountB
      have hMEval := evalB_var (B:=B) (σ:=σ) (x:="ownerparse.m")
        (by simpa only [hm] using hmB)
      refine ⟨τ,?_,hOutput⟩
      by_cases hv : s.valid=true
      · have hVT : (Cond.eq (V "valid") (.lit 1)).evalB B σ=some true := by
          simpa [V,hValid',hv] using evalB_condEq hVEval
            (evalB_lit (B:=B) (σ:=σ) (by omega : 1<B))
        by_cases hc : s.current=0
        · have hCT : (Cond.eq (V "current") (.lit 0)).evalB B σ=some true := by
            simpa [V,hCurrent',hc] using evalB_condEq hCEval
              (evalB_lit (B:=B) (σ:=σ) (by omega : 0<B))
          have hbad : s.complete.length ≠ a.source.m := by
            intro heq
            have hpass : passed a.source.n a.source.m s=true := by
              simp [passed,hv,hc,heq]
            simp [hp] at hpass
          have hNF : (Cond.eq (V "count") (V "m")).evalB B σ=some false := by
            simpa [V,hCount',hm,hbad] using evalB_condEq hNEval hMEval
          have hr : Run B finish σ τ 14 := by
            simpa [finish,V] using
              (Run.ite_true (d:=.write (.lit 0)) hVT
                (Run.ite_true (d:=.write (.lit 0)) hCT
                  (Run.ite_false (c:=writeAccepted) hNF hZero)))
          exact hr.mono (by omega)
        · have hCF : (Cond.eq (V "current") (.lit 0)).evalB B σ=some false := by
            simpa [V,hCurrent',hc] using evalB_condEq hCEval
              (evalB_lit (B:=B) (σ:=σ) (by omega : 0<B))
          have hr : Run B finish σ τ 10 := by
            simpa [finish,V] using
              (Run.ite_true (d:=.write (.lit 0)) hVT
                (Run.ite_false
                  (c:=.ite (.eq (V "count") (V "m")) writeAccepted (.write (.lit 0)))
                  hCF hZero))
          exact hr.mono (by omega)
      · have hVF : (Cond.eq (V "valid") (.lit 1)).evalB B σ=some false := by
          simpa [V,hValid',hv] using evalB_condEq hVEval
            (evalB_lit (B:=B) (σ:=σ) (by omega : 1<B))
        have hr : Run B finish σ τ 6 := by
          simpa [finish,V] using
            (Run.ite_false
              (c:=.ite (.eq (V "current") (.lit 0))
                (.ite (.eq (V "count") (V "m")) writeAccepted (.write (.lit 0)))
                (.write (.lit 0))) hVF hZero)
        exact hr.mono (by omega)
  | true =>
      have hSuccess : s.valid = true ∧ s.current = 0 ∧ s.complete.length = a.source.m := by
        simpa only [passed, Bool.and_eq_true, decide_eq_true_eq] using hp
      have hOwners : σ.arrs "ownerparse.owners" = s.complete := by
        have hTaken : (σ.arrs "ownerparse.owners").take s.complete.length = s.complete := by
          have hRaw := hOwnerPrefix (by simpa [s, hi] using hSuccess.1)
          simpa [s, hi] using hRaw
        simpa only [hSuccess.2.2, ←hOwnerLength, List.take_length] using hTaken
      have hOwnerBound : ∀ w ∈ s.complete, w < B := by
        have hs := scan_invariant a.source.n a.source.m a.source.positive a.answer
        have hsValid : (scan a.source.n a.source.m a.answer).valid = true := by
          simpa [s, state] using hSuccess.1
        intro w hw
        have hw' : w ∈ (scan a.source.n a.source.m a.answer).complete := by
          simpa [s, state] using hw
        exact ((hs.2.2 hsValid).2.2 w hw').trans hnB
      have hOwnerCopy := CandidateFrameSliceRAM.writeSlice_spec B "ownerparse.owners"
        s.complete 0 a.source.m (by simp [hSuccess.2.2]) (by omega) hOwnerBound
      unfold finish writeAccepted seqs V
      run_vcg [hCopy, hOwnerCopy]
      all_goals simp_all [V, A, outputWords, s, passed, Env.setVar,
        List.drop_zero, List.take_length, hTakeContext, List.append_assoc]
      all_goals omega

theorem program_spec (a:Input) (B:ℕ)
    (hlarge : 100*((inputWords a).length+1)<B) (hwords : ∀w∈inputWords a,w<B) :
    Spec B (fun σ=>σ=initEnv (extent a) ((inputWords a).length::inputWords a)) program
      (fun _ τ=>τ.out=outputWords a) (500*(inputWords a).length+500) := by
  have hlen : (inputWords a).length < B := by omega
  have hnB := hwords a.source.n (by simp [inputWords, context])
  have hmB := hwords a.source.m (by simp [inputWords, context])
  have hAnswerLe : a.answer.length ≤ (inputWords a).length := by
    simp only [inputWords, List.length_append, List.length_cons, naturalBits, List.length_map]
    omega
  have hAnswerLength : a.answer.length < B := hAnswerLe.trans_lt hlen
  have hContextLength : (context a).length = 2 + 3 * a.source.n * a.source.m := by
    simp only [context, List.length_append, List.length_cons, List.length_nil, encodeRows_length] <;> omega
  have hInputLength : (inputWords a).length = (context a).length + 1 + a.answer.length := by
    simp only [inputWords, List.length_append, List.length_cons, naturalBits, List.length_map]
    omega
  have hPrefixSize : 2 + 3 * (a.source.n * a.source.m) = (context a).length := by
    rw [hContextLength]
    simp only [Nat.mul_assoc]
  have hNCell : (inputWords a).getD 0 0 = a.source.n := by rfl
  have hMCell : (inputWords a).getD 1 0 = a.source.m := by rfl
  have hLengthCell : (inputWords a).getD (context a).length 0 = a.answer.length := by
    rw [inputWords, List.getD_append_right (context a)
      (a.answer.length :: naturalBits a.answer) 0 (context a).length (by omega)]
    simp
  have hNCellOpt : ((inputWords a)[0]?).getD 0 = a.source.n := by
    simpa only [List.getD_eq_getElem?_getD] using hNCell
  have hMCellOpt : ((inputWords a)[1]?).getD 0 = a.source.m := by
    simpa only [List.getD_eq_getElem?_getD] using hMCell
  have hLengthCellOpt : ((inputWords a)[(context a).length]?).getD 0 =
      a.answer.length := by
    simpa only [List.getD_eq_getElem?_getD] using hLengthCell
  have hNameN : ("ownerparse." ++ "n") = "ownerparse.n" := by decide
  have hNameM : ("ownerparse." ++ "m") = "ownerparse.m" := by decide
  have hNamePrefix : ("ownerparse." ++ "prefix") = "ownerparse.prefix" := by decide
  have hNameStart : ("ownerparse." ++ "start") = "ownerparse.start" := by decide
  have hNameLength : ("ownerparse." ++ "length") = "ownerparse.length" := by decide
  have hNameCount : ("ownerparse." ++ "count") = "ownerparse.count" := by decide
  have hNameCurrent : ("ownerparse." ++ "current") = "ownerparse.current" := by decide
  have hNameValid : ("ownerparse." ++ "valid") = "ownerparse.valid" := by decide
  have hNameI : ("ownerparse." ++ "i") = "ownerparse.i" := by decide
  have hSetup : Spec B
      (fun ρ => ρ.arrs "ownerparse.frame" = inputWords a ∧
        (ρ.arrs "ownerparse.owners").length = a.source.m ∧ ρ.out = [])
      setup (fun _ τ => Invariant a τ) 50 := by
    intro ρ ⟨hFrame, hOwners, hOut⟩
    unfold setup seqs V A cell
    simp only [hNameN, hNameM, hNamePrefix, hNameStart, hNameLength, hNameCount, hNameCurrent, hNameValid, hNameI]
    run_vcg
    all_goals simp (config := { failIfUnchanged := false }) [Invariant, Env.setVar, hFrame, hOwners, hOut,
      hNCell, hNCellOpt, hMCell, hMCellOpt, hPrefixSize, hLengthCell, hLengthCellOpt, state, scan, initial]
    all_goals omega
  have hLoop : Spec B (Invariant a)
      (.while (.lt (V "i") (V "length")) scanStep)
      (fun _ τ => Invariant a τ ∧ τ.vars "ownerparse.i" = a.answer.length)
      (84 * a.answer.length + 4) := by
    apply Spec.forRange "ownerparse.i" "ownerparse.length" (Invariant a)
      a.answer.length 80 (84 * a.answer.length + 4)
    · intro σ h
      have hi := h.2.2.2.2.2.2.1
      omega
    · intro σ h
      have hl := h.2.2.2.2.2.1
      omega
    · intro σ h
      exact h.2.2.2.2.2.1
    · intro σ h
      exact h.2.2.2.2.2.2.1
    · exact step_spec a B hlarge hwords
    · intro σ h
      exact h
    · intro σ h
      have hSub := Nat.sub_le a.answer.length (σ.vars "ownerparse.i")
      omega
  intro σ hσ
  subst σ
  obtain ⟨ρ, hLoad, hFrame, hInput, hOut, hCount⟩ :=
    CandidateFrameSliceRAM.loadFrame_spec B "ownerparse.frame" (inputWords a) hlen hwords
      (initEnv (extent a) ((inputWords a).length :: inputWords a))
      ⟨by simp [initEnv, extent], by rfl⟩
  have hOwnerLength : (ρ.arrs "ownerparse.owners").length = a.source.m := by
    obtain ⟨K, hK, hBigStep⟩ := hLoad.bigStep
    have hArrayLength := Lax109476Proofs.RamAdvanceState.array_length_of_bigStep
      hBigStep "ownerparse.owners"
    simpa [initEnv, extent] using hArrayLength
  obtain ⟨η, hSetupRun, hInvariant⟩ := hSetup ρ
    ⟨hFrame, hOwnerLength, by simpa only [initEnv] using hOut⟩
  obtain ⟨θ, hLoopRun, hInvariant', hCursor⟩ := hLoop η hInvariant
  obtain ⟨τ, hFinishRun, hOutput⟩ := (finish_spec a B hlarge hwords) θ ⟨hInvariant', hCursor⟩
  have hRun := hLoad.seq (hSetupRun.seq
    (hLoopRun.seq (hFinishRun.seq (Run.skip (B := B) (σ := τ)))))
  refine ⟨τ, ?_, hOutput⟩
  simpa only [program, seqs, List.foldr_cons, List.foldr_nil] using hRun.mono
    (by omega : 12 * (inputWords a).length + 9 + (50 +
      ((84 * a.answer.length + 4) + (100 * ((inputWords a).length + 1) + 1))) ≤
        500 * (inputWords a).length + 500)

theorem finitePolytime : FinitePolytime (fun a:Input=>encode (inputWords a)) encode outputWords := by
  let exponent : Polynomial ℕ:=C 512*(X+1)
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id outputWords program extent
    exponent (C 4096*(X+1)) (fun a=>500*(inputWords a).length+500)
  · intro a
    simp only [exponent,eval_mul,eval_C,eval_add,eval_X,eval_one]
    omega
  · intro a
    apply program_spec
    · have hl:=Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
      have hSmall : 100*((inputWords a).length+1)≤512*(bitSize (inputWords a)+1) := by omega
      have hPow:=Nat.lt_two_pow_self (n:=512*(bitSize (inputWords a)+1))
      simpa only [PolynomialBaseProgramTM2.base,exponent,eval_mul,eval_C,
        eval_add,eval_X,eval_one] using hSmall.trans_lt hPow
    · intro w hw
      have hs:=Lax109476Proofs.WordSolverSize.member_size_le hw
      have hExp : w.size≤512*(bitSize (inputWords a)+1) := by omega
      simpa only [PolynomialBaseProgramTM2.base,exponent,eval_mul,eval_C,
        eval_add,eval_X,eval_one] using
          (Nat.lt_size_self w).trans_le (Nat.pow_le_pow_right (by decide) hExp)
  · intro a w hw
    have hs : w.size≤bitSize (inputWords a)+1 := by
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (Lax109476Proofs.RationalSizeBounds.size_le_self _).trans
          ((Lax759944Proofs.Encoding.length_le_bitSize _).trans (by omega))
      · exact (Lax109476Proofs.WordSolverSize.member_size_le hw).trans (by omega)
    have hExp : w.size≤512*(bitSize (inputWords a)+1) := by omega
    simpa only [PolynomialBaseProgramTM2.base,exponent,eval_mul,eval_C,
      eval_add,eval_X,eval_one] using
        (Nat.lt_size_self w).trans_le (Nat.pow_le_pow_right (by decide) hExp)
  · intro a
    have hl:=Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    simp only [eval_mul,eval_C,eval_add,eval_X,eval_one]
    omega

noncomputable def computer:=Classical.choice finitePolytime
noncomputable def rawRun : List Bool→List Bool:=symbolRun computer

theorem rawRun_mem_FP : rawRun∈Complexity.FP:=symbolRun_mem_FP computer

noncomputable def prepare (z:List Bool):List Bool:=SpernerPublicValuationRowsFP.run (Complexity.pairFst z)++
  numberCode (Complexity.pairSnd z).length++bitWordCode (Complexity.pairSnd z)

theorem prepare_mem_FP : prepare∈Complexity.FP := by
  open Complexity in
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (mem_FP_comp Cobham.fstBlock_mem_FP SpernerPublicValuationRowsFP.run_mem_FP)
    (numberCode_mem_FP (UnaryFn.length Cobham.sndBlock_mem_FP)))
    (mem_FP_comp Cobham.sndBlock_mem_FP bitWordCode_mem_FP)

noncomputable def run (z:List Bool):List Bool:=rawRun (prepare z)

theorem run_mem_FP : run∈Complexity.FP:=Complexity.mem_FP_comp prepare_mem_FP rawRun_mem_FP

theorem run_on_input (a:Input) :
    run (Complexity.pair (SpernerPublicAllocationRelation.source a.source) a.answer)=
      encodeSymbols (encode (outputWords a)) := by
  rw [run]
  have hp : prepare (Complexity.pair (SpernerPublicAllocationRelation.source a.source) a.answer)=
      encodeSymbols (encode (inputWords a)) := by
    have hBitWord : Hardness.LiteralBitEmitterRAM.bitWord =
        (fun b : Bool => if b then 1 else 0) := by
      funext b
      cases b <;> rfl
    simp [prepare,SpernerPublicValuationRowsFP.run_on_source,inputWords,context,
      numberCode_eq,bitWordCode,naturalBits,Hardness.LiteralBitEmitterRAM.bitWords,
      hBitWord,encodeSymbols,encode,List.flatMap_append,List.append_assoc]
  rw [hp]
  exact symbolRun_agreement computer a

/-- The successful physical frame retains exactly the canonical allocation's
natural owners, rather than a chosen alternative decoding. -/
theorem outputWords_on_code (a:SpernerPublicAllocationRelation.Instance)
    (B:Allocation a.n a.m) : outputWords ⟨a,allocationBits B⟩=
      [1,a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords B := by
  let owners:=List.ofFn (fun g=>(B g).val)
  have hbits : allocationBits B=ownerListBits owners := by
    simp only [owners,allocationBits,ownerBits,ownerListBits,List.flatMap_def,List.map_ofFn]
    rfl
  have hs:=scan_ownerList a.n a.m a.positive owners (by simp [owners]) (by
    intro k hk
    obtain ⟨g,rfl⟩:=List.mem_ofFn.mp hk
    exact (B g).isLt)
  simp [outputWords,state,List.take_length,hbits,hs,passed,context,
    owners,rationalParetoOwnerWords,List.append_assoc]

open NaturalWordFrame in
def ownerPlan : Plan:=
  [.emitWord (.cell 1),.emitWord (.cell 2),
    .emitSlice (.add (.literal 3) (.mul (.literal 3) (.mul (.cell 1) (.cell 2)))) (.cell 2)]

noncomputable def owners (z:List Bool):List Bool:=NaturalWordFrame.source ownerPlan (run z)

theorem owners_mem_FP : owners∈Complexity.FP:=Complexity.mem_FP_comp run_mem_FP
  (NaturalWordFrame.source_mem_FP ownerPlan)

theorem owners_on_code (a:SpernerPublicAllocationRelation.Instance)
    (B:Allocation a.n a.m) :
    owners (Complexity.pair (SpernerPublicAllocationRelation.source a) (allocationBits B))=
      encodeSymbols (encode ([a.n,a.m]++rationalParetoOwnerWords B)) := by
  rw [owners,run_on_input ⟨a, allocationBits B⟩,outputWords_on_code]
  have hOffset : 3+3*(a.n*a.m) = ([1,a.n,a.m]++encodeRows a.values).length := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      encodeRows_length, Nat.mul_assoc] <;> omega
  have hDrop : ([1,a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords B).drop
      (3+3*(a.n*a.m)) = rationalParetoOwnerWords B := by
    rw [hOffset]
    simpa only [List.append_assoc] using
      (List.drop_left (l₁ := [1,a.n,a.m]++encodeRows a.values)
        (l₂ := rationalParetoOwnerWords B))
  have hTake : (rationalParetoOwnerWords B).take a.m = rationalParetoOwnerWords B := by
    exact List.take_of_length_le (by
      simpa only [rationalParetoOwnerWords_length] using (Nat.le_refl a.m))
  have hv : NaturalWordFrame.Valid
      ([1,a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords B) ownerPlan := by
    simp [ownerPlan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,
      NaturalWordFrame.Expr.eval,encodeRows_length,rationalParetoOwnerWords_length,
      Nat.mul_assoc]
    all_goals omega
  rw [NaturalWordFrame.source_on_words _ _ hv]
  have hOutput : NaturalWordFrame.output ownerPlan
      ([1,a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords B) =
        [a.n,a.m]++rationalParetoOwnerWords B := by
    change [a.n] ++ ([a.m] ++
      ((([1,a.n,a.m]++encodeRows a.values++rationalParetoOwnerWords B).drop
        (3+3*(a.n*a.m))).take a.m ++ [])) =
          [a.n,a.m]++rationalParetoOwnerWords B
    rw [hDrop, hTake]
    simp only [List.append_nil, List.singleton_append, List.cons_append, List.nil_append]
  exact congrArg (fun w : List ℕ => encodeSymbols (encode w)) hOutput

end FairDivision.FE.SpernerPublicOwnerParserTM2
