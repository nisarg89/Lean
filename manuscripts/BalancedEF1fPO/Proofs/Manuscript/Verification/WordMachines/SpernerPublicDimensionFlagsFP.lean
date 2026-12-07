import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicRationalReaderTM2
import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import Complexitylib.Tactic.PolyTime

/-! Two actual uniform public case flags. Dimension values are compared as
binary natural words; even an empty table never causes an agent-count
loop. The first bit selects the positive-dimensional n≤m graph case and
the second selects the nonempty m<n welfare case. Source writing only. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicDimensionFlagsFP

open FairDivision.FE FairDivision.Optimization FiniteTM2 FiniteNaturalWordFP
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding BooleanWordCodecsTM2 Polynomial

abbrev Input:=SpernerPublicAllocationRelation.Instance

def inputWords (a : Input):=a.n::fixedAgentValuationWordTape a.values

def bits (a : Input):List Bool:=[decide (1<a.n ∧ a.n≤a.m),decide (0<a.m ∧ a.m<a.n)]
def outputWords (a : Input):=naturalBits (bits a)

def program : Com:=List.foldr Com.seq .skip [
  CandidateFrameSliceRAM.loadFrame "case.frame",
  .assign "case.n" (.get "case.frame" (.lit 0)),
  .assign "case.m" (.get "case.frame" (.lit 1)),
  .ite (.lt (.lit 1) (.var "case.n"))
    (.ite (.lt (.var "case.m") (.var "case.n")) (.write (.lit 0)) (.write (.lit 1)))
    (.write (.lit 0)),
  .ite (.lt (.lit 0) (.var "case.m"))
    (.ite (.lt (.var "case.m") (.var "case.n")) (.write (.lit 1)) (.write (.lit 0)))
    (.write (.lit 0))]

def extent (a : Input) (name : String):=if name="case.frame" then (inputWords a).length else 0

theorem program_spec (a : Input) (B : ℕ) (h20 : 20<B)
    (hlen : (inputWords a).length<B) (hwords : ∀w∈inputWords a,w<B) :
    Spec B (fun σ=>σ=initEnv (extent a) ((inputWords a).length::inputWords a)) program
      (fun _ τ=>τ.out=outputWords a) (20*(inputWords a).length+100) := by
  have hnB : a.n < B := hwords a.n (by simp [inputWords])
  have hmB : a.m < B := hwords a.m (by simp [inputWords, fixedAgentValuationWordTape])
  have hZeroB : 0 < B := by omega
  have hOneB : 1 < B := by omega
  let first : Com := .ite (.lt (.lit 1) (.var "case.n"))
    (.ite (.lt (.var "case.m") (.var "case.n")) (.write (.lit 0)) (.write (.lit 1)))
    (.write (.lit 0))
  let second : Com := .ite (.lt (.lit 0) (.var "case.m"))
    (.ite (.lt (.var "case.m") (.var "case.n")) (.write (.lit 1)) (.write (.lit 0)))
    (.write (.lit 0))
  let firstTag : ℕ := if 1 < a.n then if a.m < a.n then 0 else 1 else 0
  let secondTag : ℕ := if 0 < a.m then if a.m < a.n then 1 else 0 else 0
  have hFirst (ρ : Env) (hn : ρ.vars "case.n" = a.n) (hm : ρ.vars "case.m" = a.m) :
      Run B first ρ {ρ with out := ρ.out ++ [firstTag]} 10 := by
    have heN : (Expr.var "case.n").evalB B ρ = some a.n := by
      exact evalB_var_iff.mpr ⟨hn.symm, by omega⟩
    have heM : (Expr.var "case.m").evalB B ρ = some a.m := by
      exact evalB_var_iff.mpr ⟨hm.symm, by omega⟩
    have heOne : (Expr.lit 1).evalB B ρ = some 1 := evalB_lit hOneB
    by_cases hLarge : 1 < a.n
    · by_cases hLess : a.m < a.n
      · simp only [first, firstTag, if_pos hLarge, if_pos hLess]
        refine Run.ite_true ?_ (Run.ite_true ?_ (Run.write (evalB_lit hZeroB)))
        · simpa only [hLarge, decide_true] using evalB_condLt heOne heN
        · simpa only [hLess, decide_true] using evalB_condLt heM heN
      · simp only [first, firstTag, if_pos hLarge, if_neg hLess]
        refine Run.ite_true ?_ (Run.ite_false ?_ (Run.write (evalB_lit hOneB)))
        · simpa only [hLarge, decide_true] using evalB_condLt heOne heN
        · simpa only [hLess, decide_false] using evalB_condLt heM heN
    · have hr : Run B first ρ {ρ with out := ρ.out ++ [0]} 6 := by
        dsimp only [first]
        refine Run.ite_false ?_ (Run.write (evalB_lit hZeroB))
        simpa only [hLarge, decide_false] using evalB_condLt heOne heN
      simpa only [firstTag, if_neg hLarge] using hr.mono (by decide : 6 ≤ 10)
  have hSecond (ρ : Env) (hn : ρ.vars "case.n" = a.n) (hm : ρ.vars "case.m" = a.m) :
      Run B second ρ {ρ with out := ρ.out ++ [secondTag]} 10 := by
    have heN : (Expr.var "case.n").evalB B ρ = some a.n := by
      exact evalB_var_iff.mpr ⟨hn.symm, by omega⟩
    have heM : (Expr.var "case.m").evalB B ρ = some a.m := by
      exact evalB_var_iff.mpr ⟨hm.symm, by omega⟩
    have heZero : (Expr.lit 0).evalB B ρ = some 0 := evalB_lit hZeroB
    by_cases hPositive : 0 < a.m
    · by_cases hLess : a.m < a.n
      · simp only [second, secondTag, if_pos hPositive, if_pos hLess]
        refine Run.ite_true ?_ (Run.ite_true ?_ (Run.write (evalB_lit hOneB)))
        · simpa only [hPositive, decide_true] using evalB_condLt heZero heM
        · simpa only [hLess, decide_true] using evalB_condLt heM heN
      · simp only [second, secondTag, if_pos hPositive, if_neg hLess]
        refine Run.ite_true ?_ (Run.ite_false ?_ (Run.write (evalB_lit hZeroB)))
        · simpa only [hPositive, decide_true] using evalB_condLt heZero heM
        · simpa only [hLess, decide_false] using evalB_condLt heM heN
    · have hr : Run B second ρ {ρ with out := ρ.out ++ [0]} 6 := by
        dsimp only [second]
        refine Run.ite_false ?_ (Run.write (evalB_lit hZeroB))
        simpa only [hPositive, decide_false] using evalB_condLt heZero heM
      simpa only [secondTag, if_neg hPositive] using hr.mono (by decide : 6 ≤ 10)
  have hTags : outputWords a = [firstTag, secondTag] := by
    have hOrder : (a.n ≤ a.m) ↔ ¬ a.m < a.n := by omega
    by_cases hLarge : 1 < a.n <;> by_cases hLess : a.m < a.n <;>
      by_cases hPositive : 0 < a.m <;>
      simp [outputWords, bits, naturalBits, firstTag, secondTag,
        hOrder, hLarge, hLess, hPositive]
  intro σ hσ
  subst σ
  obtain ⟨ρ, hLoad, hArray, hInput, hOutput, hCount⟩ :=
    CandidateFrameSliceRAM.loadFrame_spec B "case.frame" (inputWords a) hlen hwords
      (initEnv (extent a) ((inputWords a).length :: inputWords a))
      ⟨by simp [initEnv, extent], by rfl⟩
  have hReadN : (ρ.arrs "case.frame")[0]? = some a.n := by
    rw [hArray]
    rfl
  have hEvalN : (Expr.get "case.frame" (.lit 0)).evalB B ρ = some a.n :=
    evalB_get (evalB_lit hZeroB) hReadN hnB
  let η := ρ.setVar "case.n" a.n
  have hAssignN : Run B (.assign "case.n" (.get "case.frame" (.lit 0))) ρ η 3 :=
    Run.assign hEvalN
  have hReadM : (η.arrs "case.frame")[1]? = some a.m := by
    change (ρ.arrs "case.frame")[1]? = some a.m
    rw [hArray]
    rfl
  have hEvalM : (Expr.get "case.frame" (.lit 1)).evalB B η = some a.m :=
    evalB_get (evalB_lit hOneB) hReadM hmB
  let θ := η.setVar "case.m" a.m
  have hAssignM : Run B (.assign "case.m" (.get "case.frame" (.lit 1))) η θ 3 :=
    Run.assign hEvalM
  have hN : θ.vars "case.n" = a.n := by simp [θ, η, Env.setVar]
  have hM : θ.vars "case.m" = a.m := by simp [θ, Env.setVar]
  let υ := {θ with out := θ.out ++ [firstTag]}
  let τ := {υ with out := υ.out ++ [secondTag]}
  have hRunFirst : Run B first θ υ 10 := hFirst θ hN hM
  have hRunSecond : Run B second υ τ 10 := hSecond υ hN hM
  have hRun := hLoad.seq (hAssignN.seq (hAssignM.seq
    (hRunFirst.seq (hRunSecond.seq (Run.skip (B := B) (σ := τ))))))
  refine ⟨τ, ?_, ?_⟩
  · simpa only [program, List.foldr_cons, List.foldr_nil, first, second] using
      hRun.mono (by omega : 12 * (inputWords a).length + 9 +
        (3 + (3 + (10 + (10 + 1)))) ≤ 20 * (inputWords a).length + 100)
  · rw [hTags]
    simp [τ, υ, θ, η, Env.setVar, hOutput, initEnv, List.append_assoc]

theorem finitePolytime : FinitePolytime (fun a : Input=>encode (inputWords a)) encode outputWords := by
  apply BoundedWordProgramTM2.finitePolytime_of_spec_outputBound inputWords id outputWords program extent 20
    (fun a=>20*(inputWords a).length+100) (C 256*(X+1))
  · intro a B h3 h20 hlen hwords
    exact program_spec a B h20 hlen hwords
  · intro a
    have hl := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    simp only [eval_mul, eval_C, eval_add, eval_X, eval_one]
    omega

noncomputable def computer:=Classical.choice finitePolytime
noncomputable def run : List Bool→List Bool:=bitsRun computer

theorem run_mem_FP : run∈Complexity.FP:=bitsRun_mem_FP computer

theorem run_on_input (a : Input) :
    run (encodeSymbols (encode (inputWords a)))=bits a:=bitsRun_agreement computer a _ rfl

noncomputable def «public» (input : List Bool):=run (SpernerPublicRationalReaderTM2.run input)

theorem public_mem_FP : «public»∈Complexity.FP:=Complexity.mem_FP_comp
  SpernerPublicRationalReaderTM2.run_mem_FP run_mem_FP

theorem public_on_source (a : Input) : «public» (SpernerPublicAllocationRelation.source a)=bits a := by
  change run (SpernerPublicRationalReaderTM2.run (rationalInstanceBits a.values)) = bits a
  rw [SpernerPublicRationalReaderTM2.run_on_input a]
  exact run_on_input a

end FairDivision.FE.SpernerPublicDimensionFlagsFP
