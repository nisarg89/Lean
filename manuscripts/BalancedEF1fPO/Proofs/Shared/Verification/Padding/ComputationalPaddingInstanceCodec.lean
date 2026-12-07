import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInstanceData
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentProductInputLoader
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRationalInstanceWriterRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Lax109476Proofs.WordSolverSize

/-!
# One uniform grouped-table to public-instance serializer

Read the dimensions and the original grouped rational table, then invoke the
existing canonical instance writer. The agent count is runtime binary data;
when there are no items the machine emits only the two dimension headers.
The input-length ruler bounds the actual table pass and binary header loops.
-/

set_option autoImplicit false

namespace FairDivision.FE.ComputationalPaddingInstanceCodec

open FairDivision.FE FairDivision.Optimization FiniteTM2 PolytimeDomainTransport
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays Lax109476Proofs.RationalArithmeticBounds
open Lax759944.BinaryWordEncoding Polynomial
open Hardness.LiteralBitEmitterRAM

abbrev Input := SpernerPublicAllocationRelation.Instance

def words (a : Input) : List ℕ := a.n :: fixedAgentValuationWordTape a.values

def outputBits (a : Input) : List Bool := rationalInstanceBits a.values

def outputWords (a : Input) : List ℕ := bitWords (outputBits a)

def extent (a : Input) (name : String) : ℕ :=
  if name ∈ ["fe.reference.s", "fe.reference.n", "fe.reference.d"] then a.n*a.m else 0

def program : Com := .seq (.read "codec.length")
  (.seq (.read "instance.n")
    (.seq fixedAgentReadValuationBlocks
      (SpernerRationalInstanceWriterRAM.emitInstance "fe.reference")))

noncomputable def exponent : Polynomial ℕ := C 64 * (X+1)
noncomputable def instructions : Polynomial ℕ := C 2000 * (X+1)^2

def height (a : Input) : ℕ := 2^(bitSize (words a)+1)
noncomputable def base (a : Input) : ℕ := PolynomialBaseProgramTM2.base exponent (words a)

theorem word_height (a : Input) : ∀ u ∈ words a, u < height a := by
  intro u hu
  exact Lax759944Proofs.Encoding.mem_lt_two_pow_bitSize_add_one hu

theorem resources (a : Input) :
    1 ≤ height a ∧ 2*height a^2+3 < base a ∧ height a < base a ∧
    a.n < height a ∧ a.m < height a ∧ a.n*a.m < height a ∧
    (∀ i g, Height (a.values i g) (height a)) := by
  have hH : 1 ≤ height a := Nat.one_le_pow _ _ (by decide)
  have hn : a.n < height a := word_height a _ (by simp [words])
  have hm : a.m < height a := word_height a _ (by simp [words, fixedAgentValuationWordTape])
  have hN : a.n*a.m < height a := word_height a _ (by simp [words, fixedAgentValuationWordTape])
  have hB : 2*height a^2+3 < base a := by
    calc
      2*height a^2+3 < 8*height a^2 := by nlinarith
      _ = 2^(2*(bitSize (words a)+1)+3) := by
        rw [height,←Nat.pow_mul,Nat.mul_comm (bitSize (words a)+1) 2,Nat.pow_add]
        change 8*2^(2*(bitSize (words a)+1))=
          2^(2*(bitSize (words a)+1))*8
        exact Nat.mul_comm _ _
      _ ≤ base a := by
        unfold base PolynomialBaseProgramTM2.base exponent
        simp only [eval_mul, eval_C, eval_add, eval_X, eval_one]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hHB : height a < base a := by nlinarith
  refine ⟨hH,hB,hHB,hn,hm,hN,?_⟩
  intro i g
  have hEntry : a.values i g ∈ List.ofFn (fixedAgentFlatRationalValues a.values) := by
    exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i,g), by simp [fixedAgentFlatRationalValues]⟩
  constructor
  · have hNumerator : (a.values i g).num.natAbs∈
        (List.ofFn (fixedAgentFlatRationalValues a.values)).map (fun q=>q.num.natAbs) :=
      List.mem_map.mpr ⟨a.values i g,hEntry,rfl⟩
    apply (word_height a (a.values i g).num.natAbs ?_).le
    simp only [words,fixedAgentValuationWordTape,List.mem_cons,List.mem_append,
      hNumerator,or_true,true_or]
  · have hDenominator : (a.values i g).den∈
        (List.ofFn (fixedAgentFlatRationalValues a.values)).map (fun q=>q.den) :=
      List.mem_map.mpr ⟨a.values i g,hEntry,rfl⟩
    apply (word_height a (a.values i g).den ?_).le
    simp only [words,fixedAgentValuationWordTape,List.mem_cons,List.mem_append,
      hDenominator,or_true,true_or]

def runCost (a : Input) : ℕ :=
  40*a.n.size + 40*a.m.size + (46*(height a).size+155)*(a.n*a.m)+100

/-- The same loader and writer composed at their actual instruction counts. -/
theorem program_spec (a : Input) :
    Spec (base a) (fun σ => σ=initEnv (extent a) ((words a).length::words a))
      program (fun _ τ => τ.out=outputWords a) (runCost a) := by
  obtain ⟨hH,hB,hHB,hn,hm,hN,hv⟩ := resources a
  have h2 : 2 < base a := by nlinarith
  let σ₀ := initEnv (extent a) ((words a).length::words a)
  let σ₁ : Env := { σ₀.setVar "codec.length" (words a).length with inp:=words a }
  let σ₂ : Env := { σ₁.setVar "instance.n" a.n with inp:=fixedAgentValuationWordTape a.values }
  have r₁ : Run (base a) (.read "codec.length") σ₀ σ₁ 1 := Run.read rfl
  have r₂ : Run (base a) (.read "instance.n") σ₁ σ₂ 1 := Run.read rfl
  obtain ⟨τ,hr,hrep,hM,hNτ,_⟩ :=
    fixedAgentReadValuationBlocks_spec a.values (base a) (height a)
      (by omega) hHB (hm.trans hHB) (hN.trans hHB)
      (by intro q hq; obtain ⟨t,rfl⟩:=List.mem_ofFn.mp hq; exact hv _ _) σ₂
      (by simp [σ₂,σ₁,σ₀,extent,initEnv,Env.setVar])
  have hAgent : τ.vars "instance.n"=a.n := by
    rw [hr.frame_var "instance.n" (by decide)]
    simp [σ₂,Env.setVar]
  obtain ⟨ρ,hw,hout,_⟩ := SpernerRationalInstanceWriterRAM.emitInstance_spec
    "fe.reference" a.values (base a) (height a) hH hB (hn.trans hHB)
    (hm.trans hHB) (hN.trans hHB) hv τ ⟨hrep,hAgent,hM,hNτ⟩
  have hall := r₁.seq (r₂.seq (hr.seq hw))
  rintro σ rfl
  refine ⟨ρ,?_,?_⟩
  · have hClock : runCost a=40*a.n.size+40*a.m.size+36*(a.n*a.m)+
        (46*(height a).size+119)*(a.n*a.m)+100 := by
      unfold runCost
      ring
    simpa only [program] using hall.mono (K':=runCost a) (by rw [hClock]; omega)
  · change ρ.out=outputWords a
    rw [hout,hr.out_eq (by decide)]
    rfl

theorem numeric_finitePolytime :
    FinitePolytime (fun a : Input => encode (words a)) encode outputWords := by
  apply PolynomialBaseProgramTM2.finitePolytime_of_spec words id outputWords
    program extent exponent instructions runCost
  · intro a; simp [exponent]
  · exact program_spec
  · intro a u hu
    obtain ⟨hH,hB,hHB,hn,hm,hN,hv⟩ := resources a
    rcases List.mem_cons.mp hu with rfl | hu
    · have hHeader : (words a).length<height a :=
        Lax759944Proofs.Encoding.length_lt_two_pow_bitSize_add_one (words a)
      exact hHeader.trans hHB
    · exact (word_height a u hu).trans hHB
  · intro a
    let L:=bitSize (words a)
    have hLength:=Lax759944Proofs.Encoding.length_le_bitSize (words a)
    have hWords : (words a).length=3+3*(a.n*a.m) := by
      simp only [words,List.length_cons,fixedAgentValuationWordTape_length]
      omega
    have hN : a.n*a.m ≤ L := by dsimp [L]; omega
    have hns : a.n.size ≤ L+1 := Nat.size_le.mpr (resources a).2.2.2.1
    have hms : a.m.size ≤ L+1 := Nat.size_le.mpr (resources a).2.2.2.2.1
    have hhs : (height a).size=L+2 := by simp [height,Nat.size_pow,L]
    simp only [instructions,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
    change runCost a ≤ 2000*(L+1)^2
    unfold runCost
    rw [hhs]
    nlinarith

/-- Actual finite Boolean serializer, including numeric-bit decoding. -/
theorem finitePolytime :
    FinitePolytime (fun a : Input => encode (words a))
      (id : List Bool → List Bool) outputBits := by
  have hDecoder := finiteReindex BooleanWordCodecsTM2.decodeNaturalBits_finitePolytime
    (encode : List ℕ → List Symbol)
  have h := TM2HeterogeneousComposition.finite_comp numeric_finitePolytime hDecoder
  apply finiteChangeOutput h
  intro a
  change BooleanWordCodecsTM2.decodeNaturalBits (encode (outputWords a))=outputBits a
  have hNumeric : outputWords a=BooleanWordCodecsTM2.naturalBits (outputBits a) := rfl
  rw [hNumeric,BooleanWordCodecsTM2.decodeNaturalBits_encode]

end FairDivision.FE.ComputationalPaddingInstanceCodec
