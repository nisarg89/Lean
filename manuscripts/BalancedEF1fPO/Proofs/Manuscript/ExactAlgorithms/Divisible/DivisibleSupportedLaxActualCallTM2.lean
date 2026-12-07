import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Divisible.DivisibleSupportedLaxQueryTM2
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.WordPrograms.TypedExactLPCall
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport

/-!
# Actual divisible supported-face solve and literal primal extraction

The published solver is called on the exact request. Since the objective
is zero, the reply is optimal or infeasible. The parser reads the actual
certificate tag and copies the primal's literal canonical rational triples.
An infeasible face produces `[0]`; a feasible face produces `1 :: rows x`.
-/

set_option autoImplicit false

namespace FairDivision.FE.DivisibleSupportedLaxActualCallTM2

open DivisibleSupportedLaxProgram
open FairDivision.Optimization FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax759944.BinaryWordEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CandidateFrameSliceRAM Polynomial

inductive Outcome (a : Input) where
  | optimal (primal : Fin (columnCount a) → ℚ) (dual : Fin (rowCount a) → ℚ)
      (words_eq : Lax109476Proofs.RamUniformSolver.solve
        (DivisibleSupportedLaxQueryTM2.queryWords a) = encodeCertificate (.optimal primal dual))
      (valid : IsValidCertificate (program a) (.optimal primal dual))
  | infeasible (dual : Fin (rowCount a) → ℚ)
      (words_eq : Lax109476Proofs.RamUniformSolver.solve
        (DivisibleSupportedLaxQueryTM2.queryWords a) =
          encodeCertificate (n := columnCount a) (.infeasible dual))
      (valid : IsValidCertificate (program a) (.infeasible dual))

private theorem outcome_nonempty (a : Input) : Nonempty (Outcome a) := by
  obtain ⟨reply, hWords, hValid⟩ := Lax109476Proofs.RamUniformSolver.correct
    (rowCount a) (columnCount a) (program a)
  cases reply with
  | optimal x y => exact ⟨.optimal x y hWords hValid⟩
  | infeasible y => exact ⟨.infeasible y hWords hValid⟩
  | unbounded x d =>
      exact False.elim ((Lax109476Proofs.Certificates.certificate_soundness _ _ _
        (.unbounded x d) hValid).2 (bounded a))

noncomputable def actual (a : Input) : Outcome a := Classical.choice (outcome_nonempty a)

noncomputable def solution (a : Input) : Option (Fin (columnCount a) → ℚ) :=
  match actual a with
  | .optimal x _ _ _ => some x
  | .infeasible _ _ _ => none

noncomputable def answerWords (a : Input) : List ℕ :=
  match solution a with
  | some x => 1 :: encodeVector x
  | none => [0]

def inputWords : Input → List ℕ := words

def queryWords : Input → List ℕ := DivisibleSupportedLaxQueryTM2.queryWords

noncomputable def frameWords (a : Input) := TypedExactLPCall.frame inputWords queryWords a

theorem solution_feasible (a : Input) (x : Fin (columnCount a) → ℚ)
    (hx : solution a = some x) : PrimalFeasible (program a) x := by
  cases h : actual a with
  | optimal y dual hWords hValid =>
      simp [solution, h] at hx
      subst y
      exact hValid.1
  | infeasible dual hWords hValid => simp [solution, h] at hx

theorem solution_complete (a : Input) (hFeasible : IsFeasible (toReal (program a))) :
    solution a ≠ none := by
  cases h : actual a with
  | optimal x y hWords hValid => simp [solution, h]
  | infeasible y hWords hValid =>
      exact False.elim ((Lax109476Proofs.Certificates.certificate_soundness _ _ _
        (.infeasible y) hValid) hFeasible)

def sourceLength : Expr := .add (.lit 5)
  (.mul (.lit 4) (.mul (.var "div.parse.n") (.var "div.parse.m")))

def parserTail : Com := SpernerCommonLPClassifierRAM.commands
  [.assign "div.parse.n" (.get "div.reply" (.lit 0)),
    .assign "div.parse.m" (.get "div.reply" (.lit 1)),
    .assign "div.parse.N" (.mul (.var "div.parse.n") (.var "div.parse.m")),
    .assign "div.parse.start" sourceLength,
    .ite (.eq (.get "div.reply" (.var "div.parse.start")) (.lit 0))
      (SpernerCommonLPClassifierRAM.commands [.write (.lit 1),
        .assign "slice.start" (.add (.var "div.parse.start") (.lit 1)),
        .assign "slice.count" (.mul (.lit 3) (.var "div.parse.N")), writeSlice "div.reply"])
      (.write (.lit 0))]

def parserProgram : Com := .seq (loadFrame "div.reply") parserTail

theorem frame_dimensions (a : Input) : a.n ≤ (frameWords a).length ∧
    a.m ≤ (frameWords a).length ∧ columnCount a ≤ (frameWords a).length ∧
    (inputWords a).length ≤ (frameWords a).length := by
  have hN := Nat.le_mul_of_pos_right a.n a.nonempty
  have hM := Nat.le_mul_of_pos_left a.m a.positive
  have hLength := words_length a
  simp only [Nat.mul_assoc] at hLength
  simp only [frameWords, TypedExactLPCall.frame, List.length_append]
  dsimp [inputWords, columnCount] at *
  omega

/-- The original four header assignments, without an added terminal skip. -/
private def parserInitialize : Com :=
  .seq (.assign "div.parse.n" (.get "div.reply" (.lit 0)))
    (.seq (.assign "div.parse.m" (.get "div.reply" (.lit 1)))
      (.seq (.assign "div.parse.N" (.mul (.var "div.parse.n") (.var "div.parse.m")))
        (.assign "div.parse.start" sourceLength)))

private theorem parserInitialize_spec (a : Input) (B : ℕ)
    (h6 : 6<B) (hLength : (frameWords a).length<B) :
    Spec B (fun σ=>σ.arrs "div.reply"=frameWords a) parserInitialize
      (fun _ τ=>τ.vars "div.parse.N"=columnCount a ∧
        τ.vars "div.parse.start"=(inputWords a).length) 18 := by
  have hD:=frame_dimensions a
  have hN : columnCount a<B:=hD.2.2.1.trans_lt hLength
  have hn : a.n<B:=hD.1.trans_lt hLength
  have hm : a.m<B:=hD.2.1.trans_lt hLength
  have hSource : (inputWords a).length=5+4*columnCount a:=by
    simpa only [inputWords,columnCount,Nat.mul_assoc] using words_length a
  have hStart : 5+4*columnCount a<B:=by
    rw [←hSource]
    exact hD.2.2.2.trans_lt hLength
  intro σ hArray
  have hHead : (σ.arrs "div.reply")[0]?=some a.n:=by
    simp only [hArray,frameWords,TypedExactLPCall.frame,inputWords,words,
      List.cons_append,List.nil_append,List.getElem?_cons_zero]
  let σ1:=σ.setVar "div.parse.n" a.n
  have rN : Run B (.assign "div.parse.n" (.get "div.reply" (.lit 0))) σ σ1 3:=by
    simpa only [σ1,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="div.parse.n") (evalB_get (evalB_lit (by omega)) hHead hn))
  have hSecond : (σ1.arrs "div.reply")[1]?=some a.m:=by
    simp only [σ1,arrs_setVar,hArray,frameWords,TypedExactLPCall.frame,inputWords,words,
      List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem?_cons_zero]
  let σ2:=σ1.setVar "div.parse.m" a.m
  have rM : Run B (.assign "div.parse.m" (.get "div.reply" (.lit 1))) σ1 σ2 3:=by
    simpa only [σ2,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="div.parse.m") (evalB_get (evalB_lit (by omega)) hSecond hm))
  have eN : (Expr.var "div.parse.n").evalB B σ2=some a.n:=by
    simpa only [σ2,σ1,vars_setVar,String.reduceEq,ite_false,ite_true] using
      (evalB_var (B:=B) (σ:=σ2) (x:="div.parse.n") (by
        simpa only [σ2,σ1,vars_setVar,String.reduceEq,ite_false,ite_true] using hn))
  have eM : (Expr.var "div.parse.m").evalB B σ2=some a.m:=by
    simpa only [σ2,vars_setVar,ite_true] using
      (evalB_var (B:=B) (σ:=σ2) (x:="div.parse.m") (by
        simpa only [σ2,vars_setVar,ite_true] using hm))
  have eProduct : (Expr.mul (.var "div.parse.n") (.var "div.parse.m")).evalB B σ2=
      some (columnCount a):=evalB_bin (op:=.mul) eN eM hN
  let σ3:=σ2.setVar "div.parse.N" (columnCount a)
  have rProduct : Run B (.assign "div.parse.N"
      (.mul (.var "div.parse.n") (.var "div.parse.m"))) σ2 σ3 4:=by
    simpa only [σ3,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="div.parse.N") eProduct)
  have eN3 : (Expr.var "div.parse.n").evalB B σ3=some a.n:=by
    simpa only [σ3,σ2,σ1,vars_setVar,String.reduceEq,ite_false,ite_true] using
      (evalB_var (B:=B) (σ:=σ3) (x:="div.parse.n") (by
        simpa only [σ3,σ2,σ1,vars_setVar,String.reduceEq,ite_false,ite_true] using hn))
  have eM3 : (Expr.var "div.parse.m").evalB B σ3=some a.m:=by
    simpa only [σ3,σ2,vars_setVar,String.reduceEq,ite_false,ite_true] using
      (evalB_var (B:=B) (σ:=σ3) (x:="div.parse.m") (by
        simpa only [σ3,σ2,vars_setVar,String.reduceEq,ite_false,ite_true] using hm))
  have eProduct3 : (Expr.mul (.var "div.parse.n") (.var "div.parse.m")).evalB B σ3=
      some (columnCount a):=evalB_bin (op:=.mul) eN3 eM3 hN
  have eStart : sourceLength.evalB B σ3=some (5+4*columnCount a):=
    evalB_bin (op:=.add) (evalB_lit (by omega))
      (evalB_bin (op:=.mul) (evalB_lit (by omega)) eProduct3 (by
        simpa only [Bop.apply_mul] using (show 4*columnCount a<B by omega))) hStart
  have eStart' : sourceLength.evalB B σ3=some (inputWords a).length:=by
    rw [hSource]
    exact eStart
  let τ:=σ3.setVar "div.parse.start" (inputWords a).length
  have rStart : Run B (.assign "div.parse.start" sourceLength) σ3 τ 8:=by
    simpa only [τ,sourceLength,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="div.parse.start") eStart')
  refine ⟨τ,?_,?_,?_⟩
  · simpa only [parserInitialize] using rN.seq (rM.seq (rProduct.seq rStart))
  · simp only [τ,σ3,vars_setVar,String.reduceEq,ite_false,ite_true]
  · simp only [τ,vars_setVar,ite_true]

/-- The original successful branch copies the literal canonical primal. -/
private def parserAccept : Com := SpernerCommonLPClassifierRAM.commands
  [.write (.lit 1),
    .assign "slice.start" (.add (.var "div.parse.start") (.lit 1)),
    .assign "slice.count" (.mul (.lit 3) (.var "div.parse.N")),writeSlice "div.reply"]

private theorem parserAccept_spec (a : Input) (B : ℕ) (x : Fin (columnCount a)→ℚ)
    (h6 : 6<B) (hLength : (frameWords a).length<B)
    (hWords : ∀u∈frameWords a,u<B)
    (hEnd : (inputWords a).length+1+3*columnCount a≤(frameWords a).length)
    (hSlice : ((frameWords a).drop ((inputWords a).length+1)).take (3*columnCount a)=
      encodeVector x) :
    Spec B (fun σ=>σ.arrs "div.reply"=frameWords a ∧
        σ.vars "div.parse.start"=(inputWords a).length ∧
        σ.vars "div.parse.N"=columnCount a) parserAccept
      (fun σ τ=>τ.out=σ.out++(1::encodeVector x)) (13*(3*columnCount a)+17) := by
  have hStart : (inputWords a).length+1<B:=by omega
  have hCount : 3*columnCount a<B:=by omega
  intro σ ⟨hArray,hStartσ,hNσ⟩
  let σ1 : Env := {σ with out:=σ.out++[1]}
  have rTag : Run B (.write (.lit 1)) σ σ1 2:=by
    simpa only [σ1,Lax808846Proofs.Imp.Expr.size] using
      (Run.write (evalB_lit (by omega : 1<B)))
  have eStartVar : (Expr.var "div.parse.start").evalB B σ1=
      some (inputWords a).length:=by
    simpa only [σ1,hStartσ] using
      (evalB_var (B:=B) (σ:=σ1) (x:="div.parse.start") (by
        simpa only [σ1,hStartσ] using (show (inputWords a).length<B by omega)))
  have eStart : (Expr.add (.var "div.parse.start") (.lit 1)).evalB B σ1=
      some ((inputWords a).length+1):=
    evalB_bin (op:=.add) eStartVar (evalB_lit (n:=1) (by omega)) hStart
  let σ2:=σ1.setVar "slice.start" ((inputWords a).length+1)
  have rStart : Run B (.assign "slice.start" (.add (.var "div.parse.start") (.lit 1)))
      σ1 σ2 4:=by
    simpa only [σ2,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="slice.start") eStart)
  have eN : (Expr.var "div.parse.N").evalB B σ2=some (columnCount a):=by
    simpa only [σ2,σ1,vars_setVar,String.reduceEq,ite_false,hNσ] using
      (evalB_var (B:=B) (σ:=σ2) (x:="div.parse.N") (by
        simpa only [σ2,σ1,vars_setVar,String.reduceEq,ite_false,hNσ] using
          (show columnCount a<B by omega)))
  have eCount : (Expr.mul (.lit 3) (.var "div.parse.N")).evalB B σ2=
      some (3*columnCount a):=evalB_bin (op:=.mul) (evalB_lit (by omega)) eN hCount
  let σ3:=σ2.setVar "slice.count" (3*columnCount a)
  have rCount : Run B (.assign "slice.count" (.mul (.lit 3) (.var "div.parse.N"))) σ2 σ3 4:=by
    simpa only [σ3,Lax808846Proofs.Imp.Expr.size] using
      (Run.assign (x:="slice.count") eCount)
  obtain ⟨τ,rSlice,hOut,hArrays,hStartτ,hCountτ⟩:=
    writeSlice_spec B "div.reply" (frameWords a) ((inputWords a).length+1)
      (3*columnCount a) hEnd (hEnd.trans_lt hLength) hWords σ3
      ⟨by simpa only [σ3,σ2,σ1,arrs_setVar] using hArray,
        by simp only [σ3,σ2,vars_setVar,String.reduceEq,ite_false,ite_true],
        by simp only [σ3,vars_setVar,ite_true]⟩
  have rAll : Run B parserAccept σ τ (2+(4+(4+((13*(3*columnCount a)+6)+1)))):=by
    simpa only [parserAccept,SpernerCommonLPClassifierRAM.commands,
      List.foldr_cons,List.foldr_nil] using rTag.seq (rStart.seq (rCount.seq (rSlice.seq Run.skip)))
  refine ⟨τ,rAll.mono (by omega),?_⟩
  change τ.out=σ.out++(1::encodeVector x)
  rw [hOut,hSlice]
  simp only [σ3,σ2,σ1,Env.setVar,List.append_assoc,List.cons_append,List.nil_append]

private theorem parserTail_spec (a : Input) (B : ℕ) (h6 : 6<B)
    (hLength : (frameWords a).length<B) (hWords : ∀u∈frameWords a,u<B) :
    Spec B (fun σ=>σ.arrs "div.reply"=frameWords a) parserTail
      (fun σ τ=>τ.out=σ.out++answerWords a) (13*(3*columnCount a)+50) := by
  intro σ hArray
  obtain ⟨υ,rInitialize,hN,hStart⟩:=parserInitialize_spec a B h6 hLength σ hArray
  have hArrayυ : υ.arrs "div.reply"=frameWords a:=
    (rInitialize.frame_arr _ (by decide)).trans hArray
  have hOutυ : υ.out=σ.out:=rInitialize.out_eq (by decide)
  have eStart : (Expr.var "div.parse.start").evalB B υ=some (inputWords a).length:=by
    have hSourceB : (inputWords a).length<B:=(frame_dimensions a).2.2.2.trans_lt hLength
    simpa only [hStart] using
      (evalB_var (B:=B) (σ:=υ) (x:="div.parse.start") (by simpa only [hStart] using hSourceB))
  let branch : Com := .ite (.eq (.get "div.reply" (.var "div.parse.start")) (.lit 0))
    parserAccept (.write (.lit 0))
  have hSplit : RunStep.SeqSplit parserInitialize (.seq branch .skip) parserTail:=by
    dsimp only [parserInitialize,branch,parserAccept,parserTail,
      SpernerCommonLPClassifierRAM.commands,List.foldr_cons,List.foldr_nil]
    exact .cons _ _ _ _ (.cons _ _ _ _ (.cons _ _ _ _ (.one _ _)))
  cases h : actual a with
  | optimal x y hReply hValid =>
      have hAnswer : answerWords a=1::encodeVector x:=by
        simp only [answerWords,solution,h]
      have hFrame : frameWords a=inputWords a++(0::(encodeVector x++encodeVector y)):=by
        simp only [frameWords,TypedExactLPCall.frame,queryWords,hReply,encodeCertificate,
          List.cons_append,List.nil_append,List.append_assoc]
      clear h hReply hValid
      have hSlice : ((frameWords a).drop ((inputWords a).length+1)).take (3*columnCount a)=
          encodeVector x:=by
        rw [hFrame,List.drop_length_add_append]
        simp only [List.drop_succ_cons,List.drop_zero]
        exact List.take_left' (Lax109476Proofs.WordDecoding.encodeVector_length _ x)
      have hEnd : (inputWords a).length+1+3*columnCount a≤(frameWords a).length:=by
        rw [hFrame]
        simp only [List.length_append,List.length_cons,Lax109476Proofs.WordDecoding.encodeVector_length]
        omega
      have hTag : (frameWords a).getD (inputWords a).length 0=0:=by
        rw [hFrame]
        rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
        simp only [Nat.sub_self,List.getD_cons_zero]
      have hIndex : (inputWords a).length<(frameWords a).length:=by
        rw [hFrame,List.length_append,List.length_cons]
        omega
      have hCell : (υ.arrs "div.reply")[(inputWords a).length]?=some 0:=by
        rw [hArrayυ,List.getElem?_eq_getElem hIndex]
        rw [List.getD_eq_getElem _ 0 hIndex] at hTag
        exact congrArg some hTag
      have hGuard : (Cond.eq (.get "div.reply" (.var "div.parse.start")) (.lit 0)).evalB B υ=
          some true:=evalB_condEq (evalB_get eStart hCell (by omega)) (evalB_lit (by omega))
      obtain ⟨τ,rAccept,hOutput⟩:=parserAccept_spec a B x h6 hLength hWords hEnd hSlice υ
        ⟨hArrayυ,hStart,hN⟩
      have rBranch : Run B branch υ τ (5+(13*(3*columnCount a)+17)):=by
        simpa only [branch,Cond.size,Lax808846Proofs.Imp.Expr.size] using
          Run.ite_true hGuard rAccept
      have rTail : Run B parserTail σ τ (18+(5+(13*(3*columnCount a)+17)+1)):=
        RunStep.seq_split B _ _ _ hSplit σ υ τ _ _ rInitialize (rBranch.seq Run.skip)
      refine ⟨τ,rTail.mono (by omega),?_⟩
      change τ.out=σ.out++answerWords a
      simpa only [hAnswer,hOutυ] using hOutput
  | infeasible y hReply hValid =>
      have hAnswer : answerWords a=[0]:=by
        simp only [answerWords,solution,h]
      have hFrame : frameWords a=inputWords a++(1::encodeVector y):=by
        simp only [frameWords,TypedExactLPCall.frame,queryWords,hReply,encodeCertificate,
          List.cons_append,List.nil_append,List.append_assoc]
      clear h hReply hValid
      have hTag : (frameWords a).getD (inputWords a).length 0=1:=by
        rw [hFrame]
        rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
        simp only [Nat.sub_self,List.getD_cons_zero]
      have hIndex : (inputWords a).length<(frameWords a).length:=by
        rw [hFrame,List.length_append,List.length_cons]
        omega
      have hCell : (υ.arrs "div.reply")[(inputWords a).length]?=some 1:=by
        rw [hArrayυ,List.getElem?_eq_getElem hIndex]
        rw [List.getD_eq_getElem _ 0 hIndex] at hTag
        exact congrArg some hTag
      have hGuard : (Cond.eq (.get "div.reply" (.var "div.parse.start")) (.lit 0)).evalB B υ=
          some false:=evalB_condEq (evalB_get eStart hCell (by omega)) (evalB_lit (by omega))
      let τ : Env := {υ with out:=υ.out++[0]}
      have rWrite : Run B (.write (.lit 0)) υ τ 2:=by
        simpa only [τ,Lax808846Proofs.Imp.Expr.size] using
          (Run.write (evalB_lit (by omega : 0<B)))
      have rBranch : Run B branch υ τ 7:=by
        simpa only [branch,Cond.size,Lax808846Proofs.Imp.Expr.size] using
          Run.ite_false hGuard rWrite
      have rTail : Run B parserTail σ τ (18+(7+1)):=
        RunStep.seq_split B _ _ _ hSplit σ υ τ _ _ rInitialize (rBranch.seq Run.skip)
      refine ⟨τ,rTail.mono (by omega),?_⟩
      change τ.out=σ.out++answerWords a
      simp only [τ,hOutυ,hAnswer]

theorem parser_spec (a : Input) (B : ℕ) (h6 : 6 < B)
    (hLength : (frameWords a).length < B) (hWords : ∀ u ∈ frameWords a, u < B) :
    Spec B (fun σ => σ = initEnv
      (fun name => if name = "div.reply" then (frameWords a).length else 0)
      ((frameWords a).length :: frameWords a)) parserProgram
      (fun _ τ => τ.out = answerWords a) (25 * (frameWords a).length + 100) := by
  have hCopy : 3*columnCount a≤(frameWords a).length:=by
    have hInput:=(frame_dimensions a).2.2.2
    change (words a).length≤(frameWords a).length at hInput
    rw [words_length] at hInput
    simp only [Nat.mul_assoc] at hInput
    dsimp only [columnCount]
    omega
  intro σ hInit
  obtain ⟨υ,hLoad,hArray,hInput,hOut,hCount⟩:=
    loadFrame_spec B "div.reply" (frameWords a) hLength hWords σ
      ⟨by simp only [hInit,initEnv,ite_true],by simp only [hInit,initEnv]⟩
  obtain ⟨τ,hTail,hResult⟩:=parserTail_spec a B h6 hLength hWords υ hArray
  refine ⟨τ,?_,?_⟩
  · have hBudget : (12*(frameWords a).length+9)+(13*(3*columnCount a)+50)≤
        25*(frameWords a).length+100:=by omega
    simpa only [parserProgram] using (hLoad.seq hTail).mono hBudget
  · change τ.out=answerWords a
    rw [hResult,hOut]
    simp only [hInit,initEnv,List.nil_append]

/-- The parser performs no rational arithmetic; the optimal primal already
has exactly the canonical encoding produced by the published LP solver. -/
theorem parser_finitePolytime :
    FinitePolytime (fun a : Input => encode (frameWords a)) encode answerWords := by
  apply BoundedWordProgramTM2.finitePolytime_of_spec_outputBound frameWords id answerWords
    parserProgram (fun a name => if name = "div.reply" then (frameWords a).length else 0)
    6 (fun a => 25 * (frameWords a).length + 100) (25 * X + 100)
  · intro a B h3 hFixed hLength hWords
    exact parser_spec a B (by omega) hLength hWords
  · intro a
    have h := Lax759944Proofs.Encoding.length_le_bitSize (frameWords a)
    simp; omega

/-- Actual request writer, actual published LP solver, actual literal
feasible-primal parser: no LP or implementation hypothesis remains. -/
theorem finitePolytime :
    FinitePolytime (fun a : Input => encode (inputWords a)) encode answerWords :=
  TypedExactLPCall.finitePolytime inputWords queryWords answerWords
    DivisibleSupportedLaxQueryTM2.finitePolytime parser_finitePolytime

end FairDivision.FE.DivisibleSupportedLaxActualCallTM2
