import BalancedEF1fPO.Proofs.Manuscript.Pricing.Labels.Words.SpernerUniformCandidateLoadRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentOrdinaryBalanceFullRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-! Uniform exact balance verification using the existing counted owner
checker. The positive-item branch pays for every agent loop through its
explicit valuation table. Source writing only. -/

set_option autoImplicit false

namespace FairDivision.FE.SpernerUniformBalanceTM2

open FairDivision.FE FairDivision.Optimization FiniteTM2 FiniteNaturalWordFP
open SpernerUniformCandidateLoadRAM Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax759944.BinaryWordEncoding Polynomial

abbrev Input:=SpernerUniformCandidateLoadRAM.Input

def balanced (a:Input):Bool:=by
  letI : Decidable (IsBalanced a.allocation):=by unfold IsBalanced; infer_instance
  exact decide (IsBalanced a.allocation)

def outputWords (a:Input):List ℕ:=[if balanced a then 1 else 0]

def finish : Com:=.ite (.eq (.var "balance.bad") (.lit 0)) (.write (.lit 1)) (.write (.lit 0))
def program : Com:=.seq SpernerUniformCandidateLoadRAM.program
  (.seq OrdinaryBalanceFullRAM.checkOrdinaryBalance finish)

def extent (a:Input) (name:String):ℕ:=
  if name∈["fe.scaled.s","fe.scaled.n","fe.scaled.d"] then a.n*a.m
  else if name="fe.owner" then a.m else 0

def readHeight (a:Input):ℕ:=2^(bitSize (words a)+4)
def cost (a:Input):ℕ:=32+((36*(readHeight a).size+115)*(a.n*a.m)+24)+(12*a.m+8)+
  20+((17*a.m+26)*a.n+8)+20

theorem program_spec (a:Input) (B:ℕ) (hLarge:100*((words a).length+1)<B)
    (hHeight:readHeight a<B) (hWords:∀z∈words a,z≤readHeight a) :
    Spec B (fun σ=>σ=initEnv (extent a) ((words a).length::words a)) program
      (fun _ τ=>τ.out=outputWords a) (cost a) := by
  have hc:=components a
  have hLoad:=SpernerUniformCandidateLoadRAM.program_spec a B (readHeight a)
    (by omega) (by omega) (by omega) (by omega) hHeight (Nat.succ_le_of_lt (by unfold readHeight; positivity))
    (by omega) hWords
  have hBalance:=OrdinaryBalanceFullRAM.checkOrdinaryBalance_spec a.allocation B a.positive
    (by omega) (by omega) (by omega)
  have hLength : (words a).length < B := by omega
  have hBoundedWords : ∀ z ∈ words a, z < B := by
    intro z hz
    exact (hWords z hz).trans_lt hHeight
  have hLoadNoWrite : SpernerUniformCandidateLoadRAM.program.NoWrite := by decide
  have hBalanceNoWrite : OrdinaryBalanceFullRAM.checkOrdinaryBalance.NoWrite := by decide
  have hLoadFramed := hLoad.frame.post
    (fun σ τ _ hτ => And.intro hτ.1 (hτ.2.2.2.2 hLoadNoWrite))
  have hBalanceFramed := hBalance.frame.post
    (fun σ τ _ hτ => And.intro hτ.1 (hτ.2.2.2.2 hBalanceNoWrite))
  intro σ hσ
  subst σ
  unfold program cost finish
  run_vcg [hLoadFramed,hBalanceFramed]
  all_goals simp_all [extent,initEnv,Env.InpBounded,balanced,outputWords]
  all_goals omega

theorem finitePolytime : FinitePolytime (fun a:Input=>encode (words a)) encode outputWords := by
  let exponent : Polynomial ℕ:=C 1024*(X+1)
  have hExponent (a : Input) : exponent.eval (bitSize (words a)) =
      1024 * (bitSize (words a) + 1) := by
    simp only [exponent, eval_mul, eval_C, eval_add, eval_X, eval_one]
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec words id outputWords program extent
    exponent (C 100000*(X+1)^3) cost
  · intro a
    rw [hExponent]
    positivity
  · intro a
    apply program_spec
    · change 100*((words a).length+1) < 2^exponent.eval (bitSize (words a))
      rw [hExponent]
      have hl := Lax759944Proofs.Encoding.length_le_bitSize (words a)
      exact (by omega : 100*((words a).length+1) ≤
        1024*(bitSize (words a)+1)).trans_lt
        (Nat.lt_two_pow_self (n := 1024*(bitSize (words a)+1)))
    · change 2^(bitSize (words a)+4) < 2^exponent.eval (bitSize (words a))
      rw [hExponent]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    · intro z hz
      change z ≤ 2^(bitSize (words a)+4)
      exact (Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hz).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
  · intro a w hw
    change w < 2^exponent.eval (bitSize (words a))
    rw [hExponent]
    have hWord : w < 2^(bitSize (words a)+1) := by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one (words a)
      · exact Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hw
    exact hWord.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro a
    have hc := components a
    have hl := Lax759944Proofs.Encoding.length_le_bitSize (words a)
    have hN := hc.1.trans hl
    have hM := hc.2.1.trans hl
    have hNM := hc.2.2.trans hl
    have hRead := Nat.mul_le_mul_left
      (36*(bitSize (words a)+4+1)+115) hNM
    have hCost : cost a ≤ 1000*(bitSize (words a)+1)^2 := by
      simp only [cost, readHeight, Nat.size_pow]
      nlinarith
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    apply hCost.trans
    calc
      1000*(bitSize (words a)+1)^2 ≤ 100000*(bitSize (words a)+1)^2 :=
        Nat.mul_le_mul_right _ (by decide)
      _ ≤ 100000*(bitSize (words a)+1)^3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

noncomputable def computer:=Classical.choice finitePolytime
noncomputable def flag : List Bool→List Bool:=bitsRun computer

theorem flag_mem_FP : flag∈Complexity.FP:=bitsRun_mem_FP computer

theorem flag_on_input (a:Input) :
    flag (BooleanWordCodecsTM2.encodeSymbols (encode (words a)))=[balanced a] :=
  bitsRun_agreement computer a _ (by simp [outputWords,BooleanWordCodecsTM2.naturalBits])

theorem balanced_iff (a:Input):balanced a=true ↔ IsBalanced a.allocation:=by
  simp [balanced]

end FairDivision.FE.SpernerUniformBalanceTM2
