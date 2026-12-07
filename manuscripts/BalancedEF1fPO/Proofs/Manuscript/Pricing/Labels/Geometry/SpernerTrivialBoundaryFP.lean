import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerValuationRowsTM2
import FairDivision.Markets.FiniteAllocations.AllocationEncoding
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.AllocationDecoding
import ArithmeticPrograms.Machines.FixedAgentBoundedWordProgramTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP
import Lax808846Proofs.Tactic
import Lax759944Proofs.Encoding

/-!
# Uniform one-agent and empty-item public algorithms

The only possible allocation assigns every existing item to agent zero.
The actual program emits one zero bit per item. For an empty table it
emits the empty public allocation without iterating over the agent count.
The very same rational valuation source codec is used as in the general
algorithm. Source writing only.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerTrivialBoundaryFP

open FairDivision.FE FairDivision.Optimization FiniteTM2 FiniteNaturalWordFP
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding Lax759944.BinaryWordEncoding Polynomial
open BooleanWordCodecsTM2

structure Input where
  n : ℕ
  m : ℕ
  positive : 0 < n
  values : Fin n → Fin m → ℚ
  boundary : n = 1 ∨ m = 0

def inputWords (a : Input) :=
  SpernerValuationRowsTM2.inputWords ⟨a.n,a.m,a.values⟩

def allocation (a : Input) : Allocation a.n a.m := fun _=>⟨0,a.positive⟩

def outputWords (a : Input) : List ℕ := List.replicate a.m 0

@[simp] theorem outputWords_public (a : Input) :
    outputWords a = naturalBits (allocationBits (allocation a)) := by
  simp [outputWords,naturalBits,allocationBits,ownerBits,allocation,
    List.ofFn_const,List.flatten_replicate_singleton,List.map_replicate]

theorem allocation_unique (a : Input) (B : Allocation a.n a.m) : B = allocation a := by
  funext g
  rcases a.boundary with hone | hempty
  · apply Fin.ext
    have hB := (B g).isLt
    simp only [allocation,Fin.val_mk]
    omega
  · exact False.elim (by have hg := g.isLt; omega)

theorem allocation_balanced (a : Input) : IsBalanced (allocation a) := by
  intro i
  rcases a.boundary with hone | hempty
  · left
    have hi : i.val = 0 := by have h := i.isLt; omega
    have hbundle : bundle (allocation a) i = Finset.univ := by
      ext g
      simp [bundle,allocation,Fin.ext_iff,hi]
    rw [hbundle]
    simp [hone]
  · left
    have hbundle : bundle (allocation a) i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g _
      have hg := g.isLt
      omega
    simp [hbundle,hempty]

theorem allocation_swapEF (a : Input) :
    IsSwapEF (fun i g => (a.values i g : ℝ)) (allocation a) := by
  intro i j
  left
  rcases a.boundary with hone | hempty
  · have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    subst j
    exact le_rfl
  · have hbundle : ∀ k : Fin a.n,bundle (allocation a) k = ∅ := by
      intro k
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g _
      have hg := g.isLt
      omega
    simp [hbundle,additiveValue]

theorem allocation_EF11 (a : Input) :
    IsEF11 (additiveAsBundleValue (fun i g => (a.values i g : ℝ))) (allocation a) := by
  intro i j
  refine ⟨∅,∅,⟨Finset.empty_subset _,by simp⟩,⟨Finset.empty_subset _,by simp⟩,?_⟩
  have h := allocation_swapEF a i j
  rcases h with hle | ⟨h,hh,g,hg,_⟩
  · simpa [additiveAsBundleValue] using hle
  · rcases a.boundary with hone | hempty
    · have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
      subst j
      simp
    · have hx := h.isLt
      omega

theorem guarantees (a : Input) :
    IsBalanced (allocation a) ∧
    IsEF11 (additiveAsBundleValue (fun i g => (a.values i g : ℝ))) (allocation a) ∧
    IsConstrainedFPO (fun i g => (a.values i g : ℝ)) (allocation a) ∧
    IsSwapEF (fun i g => (a.values i g : ℝ)) (allocation a) := by
  refine ⟨allocation_balanced a,allocation_EF11 a,?_,allocation_swapEF a⟩
  intro x hx himprovement
  obtain ⟨_, i, hi⟩ := himprovement
  rcases a.boundary with hone | hempty
  · have hxi (g : Fin a.m) : x i g = 1 := by
      have hcol := hx.2.1 g
      have hsingle : (∑ j : Fin a.n, x j g) = x i g := by
        apply Finset.sum_eq_single i
        · intro j _ hne
          apply False.elim
          apply hne
          apply Fin.ext
          have hj := j.isLt
          have hi' := i.isLt
          omega
        · simp
      exact hsingle.symm.trans hcol
    have hbundle : bundle (allocation a) i = Finset.univ := by
      ext g
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      apply Fin.ext
      have hi' := i.isLt
      have hg := (allocation a g).isLt
      omega
    have hval : fractionalValue (fun i g => (a.values i g : ℝ)) x i =
        additiveValue (fun i g => (a.values i g : ℝ)) i (bundle (allocation a) i) := by
      simp [fractionalValue, additiveValue, hbundle, hxi]
    exact (lt_irrefl _) (hval ▸ hi)
  · have hbundle : bundle (allocation a) i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g _
      have hg := g.isLt
      omega
    have hfrac : fractionalValue (fun i g => (a.values i g : ℝ)) x i = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      exact False.elim (by have hg := g.isLt; omega)
    simpa [additiveValue, hbundle, hfrac] using hi

/-- The actual writer traverses the item count, never the agent count. -/
def step : Com := .seq (.write (.lit 0))
  (.assign "boundary.i" (.add (.var "boundary.i") (.lit 1)))

def program : Com := List.foldr Com.seq .skip [
  CandidateFrameSliceRAM.loadFrame "boundary.frame",
  .assign "boundary.m" (.get "boundary.frame" (.lit 1)),
  .assign "boundary.i" (.lit 0),
  .while (.lt (.var "boundary.i") (.var "boundary.m")) step]

def extent (a : Input) (name : String) :=
  if name = "boundary.frame" then (inputWords a).length else 0

theorem items_le_length (a : Input) : a.m ≤ (inputWords a).length := by
  have h := Nat.le_mul_of_pos_left a.m a.positive
  simp [inputWords,SpernerValuationRowsTM2.inputWords,fixedAgentValuationWordTape]
  omega

theorem program_spec (a : Input) (B : ℕ) (h20 : 20 < B)
    (hlen : (inputWords a).length < B) (hwords : ∀ w ∈ inputWords a,w < B) :
    Spec B (fun σ => σ = initEnv (extent a) ((inputWords a).length :: inputWords a))
      program (fun _ τ => τ.out = outputWords a) (100*(inputWords a).length+100) := by
  have hItemLength := items_le_length a
  have hm := hwords a.m (by simp [inputWords,SpernerValuationRowsTM2.inputWords,fixedAgentValuationWordTape])
  let I := fun σ : Env => σ.vars "boundary.m" = a.m ∧
    σ.vars "boundary.i" ≤ a.m ∧ σ.out = List.replicate (σ.vars "boundary.i") 0
  have hs : Spec B (fun σ => I σ ∧ σ.vars "boundary.i" < a.m) step
      (fun σ τ => I τ ∧ τ.vars "boundary.i" = σ.vars "boundary.i"+1) 8 := by
    intro σ hσ
    unfold step
    run_vcg
    all_goals simp_all [I,Env.setVar,List.replicate_succ',List.append_assoc]
    all_goals omega
  have hl := Spec.forRangeZero "boundary.i" "boundary.m" I a.m 8 hm
    (fun _ h=>h.2.1) (fun _ h=>h.1) hs
  have hload := CandidateFrameSliceRAM.loadFrame_spec B "boundary.frame" (inputWords a) hlen hwords
  intro σ hσ
  subst σ
  unfold program
  run_vcg [hload,hl]
  all_goals simp_all [I,extent,initEnv,inputWords,SpernerValuationRowsTM2.inputWords,
    fixedAgentValuationWordTape,outputWords,Env.setVar]
  all_goals have hi := items_le_length a
  all_goals omega

theorem finitePolytime : FinitePolytime (fun a : Input => encode (inputWords a)) encode outputWords := by
  apply BoundedWordProgramTM2.finitePolytime_of_spec inputWords id outputWords program extent 20
    (fun a=>100*(inputWords a).length+100) (C 256*(X+1))
  · intro a B h3 h20 hlen hwords
    exact program_spec a B h20 hlen hwords
  · intro a w hw
    right
    simp [outputWords] at hw
    omega
  · intro a
    have hl := Lax759944Proofs.Encoding.length_le_bitSize (inputWords a)
    simp
    omega

noncomputable def computer := Classical.choice finitePolytime
noncomputable def run : List Bool → List Bool := bitsRun computer

theorem run_mem_FP : run ∈ Complexity.FP := bitsRun_mem_FP computer

theorem run_on_input (a : Input) :
    run (encodeSymbols (encode (inputWords a))) = allocationBits (allocation a) :=
  bitsRun_agreement computer a _ (outputWords_public a)

theorem public_certificate (a : Input) :
    decodeAllocationPrefix a.n a.m (run (encodeSymbols (encode (inputWords a)))) =
      some (allocation a,[]) ∧
    IsBalanced (allocation a) ∧
    IsEF11 (additiveAsBundleValue (fun i g => (a.values i g : ℝ))) (allocation a) ∧
    IsConstrainedFPO (fun i g => (a.values i g : ℝ)) (allocation a) ∧
    IsSwapEF (fun i g => (a.values i g : ℝ)) (allocation a) := by
  rw [run_on_input]
  exact ⟨by simpa using decodeAllocationPrefix_append (allocation a) [],guarantees a⟩

end FairDivision.FE.SpernerTrivialBoundaryFP
