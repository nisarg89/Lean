import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductInputLoader
import ArithmeticPrograms.RAM.FixedAgentCandidateFrameSliceRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import Lax808846Proofs.Tactic
import Lax109476Proofs.RamReadMatrix
import Lax759944Proofs.Encoding
import Mathlib.Data.List.GetD

/-! Uniform literal reformatting of the public grouped rational valuation
word into interleaved matrix triples. Zero items do not cause any loop over
the potentially large binary agent count. Source writing only. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerValuationRowsTM2

open FairDivision.FE FairDivision.Optimization FiniteTM2
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding
open Lax109476Proofs.WordDecoding Lax109476Proofs.RamRationalArrays
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Polynomial

structure Input where
  n : ℕ
  m : ℕ
  values : Fin n → Fin m → ℚ

def inputWords (a : Input) := a.n :: fixedAgentValuationWordTape a.values

def outputWords (a : Input) := [a.n,a.m] ++ encodeRows a.values

def entries (a : Input) := List.ofFn (fixedAgentFlatRationalValues a.values)

def «prefix» (a : Input) (k : ℕ) := ((entries a).take k).flatMap encodeRational

theorem rows_eq_flat (a : Input) : encodeRows a.values = (entries a).flatMap encodeRational := by
  rw [Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  change (List.ofFn (fun k : Fin (a.n*a.m) => a.values k.divNat k.modNat)).flatMap
    encodeRational = (entries a).flatMap encodeRational
  apply congrArg (fun xs : List ℚ => xs.flatMap encodeRational)
  apply congrArg List.ofFn
  funext k
  rfl

private theorem entries_length (a : Input) : (entries a).length=a.n*a.m := by
  simp only [entries,List.length_ofFn]

private theorem input_grouped (a : Input) :
    inputWords a = [a.n,a.m,a.n*a.m] ++
      (entries a).map rationalSign ++
      (entries a).map (fun q => q.num.natAbs) ++ (entries a).map (fun q => q.den) := by
  change a.n :: ([a.m,(entries a).length] ++ (entries a).map rationalSign ++
    (entries a).map (fun q => q.num.natAbs) ++ (entries a).map (fun q => q.den)) = _
  rw [entries_length]
  rfl

private theorem input_length (a : Input) : (inputWords a).length=3+3*(a.n*a.m) := by
  simp only [input_grouped,List.length_append,List.length_cons,List.length_nil,
    List.length_map,entries_length]
  omega

private theorem input_fields (a : Input) (i : ℕ) (hi : i<a.n*a.m) :
    (inputWords a).getD (3+i) 0 = rationalSign ((entries a)[i]'(by rw [entries_length];exact hi)) ∧
    (inputWords a).getD (3+a.n*a.m+i) 0 = ((entries a)[i]'(by rw [entries_length];exact hi)).num.natAbs ∧
    (inputWords a).getD (3+2*(a.n*a.m)+i) 0 = ((entries a)[i]'(by rw [entries_length];exact hi)).den := by
  have hi' : i<(entries a).length := by rw [entries_length];exact hi
  have hHeader (k : ℕ) :
      (inputWords a).getD (3+k) 0 =
        ((entries a).map rationalSign ++
          ((entries a).map (fun q => q.num.natAbs) ++ (entries a).map (fun q => q.den))).getD k 0 := by
    rw [input_grouped]
    simp only [List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_sub_cancel_left]
  constructor
  · rw [hHeader,List.getD_append _ _ _ _ (by simpa only [List.length_map] using hi')]
    exact map_getD _ _ _ hi'
  constructor
  · rw [show 3+a.n*a.m+i=3+(a.n*a.m+i) by omega,hHeader]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map,entries_length];omega)]
    simp only [List.length_map,entries_length,Nat.add_sub_cancel_left]
    rw [List.getD_append _ _ _ _ (by simpa only [List.length_map] using hi')]
    exact map_getD _ _ _ hi'
  · rw [show 3+2*(a.n*a.m)+i=3+(a.n*a.m+(a.n*a.m+i)) by omega,hHeader]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map,entries_length];omega)]
    simp only [List.length_map,entries_length,Nat.add_sub_cancel_left]
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_map,entries_length];omega)]
    simp only [List.length_map,entries_length,Nat.add_sub_cancel_left]
    exact map_getD _ _ _ hi'

private def getAt (offset : ℕ) : Expr := .get "rows.input"
  (.add (.lit 3) (.add (.mul (.lit offset) (.var "rows.count")) (.var "rows.i")))

def step : Com := List.foldr Com.seq .skip [
  .write (getAt 0),.write (getAt 1),.write (getAt 2),
  .assign "rows.i" (.add (.var "rows.i") (.lit 1))]

def program : Com := List.foldr Com.seq .skip [
  CandidateFrameSliceRAM.loadFrame "rows.input",
  .assign "rows.count" (.get "rows.input" (.lit 2)),
  .write (.get "rows.input" (.lit 0)),.write (.get "rows.input" (.lit 1)),
  .assign "rows.i" (.lit 0),.while (.lt (.var "rows.i") (.var "rows.count")) step]

def extent (a : Input) (name : String) := if name = "rows.input" then (inputWords a).length else 0

noncomputable def exponent : Polynomial ℕ := C 128 * (X+1)
noncomputable def instructions : Polynomial ℕ := C 512 * (X+1)

private def Invariant (a : Input) (σ : Env) : Prop :=
  σ.arrs "rows.input" = inputWords a ∧ σ.vars "rows.count" = a.n*a.m ∧
    σ.vars "rows.i" ≤ a.n*a.m ∧ σ.out = [a.n,a.m] ++ «prefix» a (σ.vars "rows.i")

private theorem step_spec (a : Input) (B : ℕ)
    (hLength : (inputWords a).length < B) (hWords : ∀ u ∈ inputWords a,u < B) :
    Spec B (fun σ => Invariant a σ ∧ σ.vars "rows.i" < a.n*a.m) step
      (fun σ τ => Invariant a τ ∧ τ.vars "rows.i" = σ.vars "rows.i" + 1) 40 := by
  intro σ ⟨hI,hi⟩
  rcases hI with ⟨hArray,hCount,hLe,hOut⟩
  have hi' : σ.vars "rows.i" < (entries a).length := by rw [entries_length];exact hi
  let q := (entries a)[σ.vars "rows.i"]'hi'
  obtain ⟨hs,hn,hd⟩ := input_fields a (σ.vars "rows.i") hi
  change (inputWords a).getD (3+σ.vars "rows.i") 0=rationalSign q at hs
  change (inputWords a).getD (3+a.n*a.m+σ.vars "rows.i") 0=q.num.natAbs at hn
  change (inputWords a).getD (3+2*(a.n*a.m)+σ.vars "rows.i") 0=q.den at hd
  have hsIndex : 3+σ.vars "rows.i" < (inputWords a).length := by rw [input_length];omega
  have hnIndex : 3+a.n*a.m+σ.vars "rows.i" < (inputWords a).length := by rw [input_length];omega
  have hdIndex : 3+2*(a.n*a.m)+σ.vars "rows.i" < (inputWords a).length := by rw [input_length];omega
  have hsB : rationalSign q < B := by
    rw [←hs,List.getD_eq_getElem _ _ hsIndex]
    exact hWords _ (List.getElem_mem hsIndex)
  have hnB : q.num.natAbs < B := by
    rw [←hn,List.getD_eq_getElem _ _ hnIndex]
    exact hWords _ (List.getElem_mem hnIndex)
  have hdB : q.den < B := by
    rw [←hd,List.getD_eq_getElem _ _ hdIndex]
    exact hWords _ (List.getElem_mem hdIndex)
  have hTake : (entries a).take (σ.vars "rows.i"+1) =
      (entries a).take (σ.vars "rows.i")++[q] := List.take_succ_eq_append_getElem hi'
  have hp : «prefix» a (σ.vars "rows.i"+1)=«prefix» a (σ.vars "rows.i")++encodeRational q := by
    simpa only [«prefix»,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using congrArg (fun xs : List ℚ => xs.flatMap encodeRational) hTake
  have hInputLength := input_length a
  clear hWords hTake
  dsimp only [step,getAt,Expr.add,Expr.mul,Expr.size]
  run_vcg
  all_goals simp_all [Invariant,Env.setVar,encodeRational,rationalSign,
    List.append_assoc,Nat.add_assoc]
  all_goals omega

theorem program_spec (a : Input) :
    Spec (PolynomialBaseProgramTM2.base exponent (inputWords a))
      (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a)) program
      (fun _ τ => τ.out = outputWords a) (100*(inputWords a).length+100) := by
  let B := PolynomialBaseProgramTM2.base exponent (inputWords a)
  have hl := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
  have hlarge : 10 * ((inputWords a).length + 1) < B := by
    unfold B PolynomialBaseProgramTM2.base exponent
    simp only [eval_mul,eval_add,eval_C,eval_X,eval_one]
    exact (by omega : _ ≤ 128 * (bitSize (inputWords a)+1)).trans_lt (Nat.lt_two_pow_self (n := _))
  have hw : ∀ u ∈ inputWords a,u < B := by
    intro u hu
    apply (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [exponent,eval_mul,eval_add,eval_C,eval_X,eval_one]
    omega
  have hInputLength := input_length a
  have hHeaderN : (inputWords a).getD 0 0=a.n := by simp [input_grouped]
  have hHeaderM : (inputWords a).getD 1 0=a.m := by simp [input_grouped]
  have hHeaderCount : (inputWords a).getD 2 0=a.n*a.m := by simp [input_grouped]
  have hLength : (inputWords a).length < B := by omega
  have hcount : a.n*a.m < B := by omega
  have hn := hw a.n (by simp [inputWords])
  have hm := hw a.m (by simp [inputWords,fixedAgentValuationWordTape])
  have hload := CandidateFrameSliceRAM.loadFrame_spec B "rows.input" (inputWords a) hLength hw
  have hloop := Spec.forRangeZero "rows.i" "rows.count" (Invariant a) (a.n*a.m) 40 hcount
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (step_spec a B hLength hw)
  have hZero : «prefix» a 0=[] := by simp only [«prefix»,List.take_zero,List.flatMap_nil]
  have hFull : «prefix» a (a.n*a.m)=encodeRows a.values := by
    dsimp only [«prefix»]
    rw [←entries_length a,List.take_length,←rows_eq_flat]
  intro σ hσ
  subst σ
  clear hl hlarge hw
  unfold program
  run_vcg [hload,hloop]
  all_goals try clear hload hloop
  all_goals simp_all [Invariant,hZero,hFull,outputWords,extent,initEnv,
    List.append_assoc,Env.setVar]
  all_goals omega

/-- The same actual finite machine handles all dimensions, including an
empty table and an empty set of agents. -/
theorem finitePolytime : FinitePolytime (fun a : Input => encode (inputWords a)) encode outputWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec inputWords id outputWords program extent
    exponent instructions (fun a => 100*(inputWords a).length+100)
  · intro a
    simp only [exponent,eval_mul,eval_add,eval_C,eval_X,eval_one]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  · exact program_spec
  · intro a u hu
    have hWord : u < 2^(bitSize (inputWords a)+1) := by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one _
      · exact Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu
    apply hWord.trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [exponent,eval_mul,eval_add,eval_C,eval_X,eval_one]
    omega
  · intro a
    have hlen := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    simp only [instructions,eval_mul,eval_add,eval_C,eval_X,eval_one]
    omega

end FairDivision.FE.SpernerValuationRowsTM2
