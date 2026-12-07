import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.IndexedCandidateSearch
import ArithmeticPrograms.RAM.UniformMixedRulerTokensRAM
import FairDivision.Computation.Optimization.Convexity.ImpInputReservoir
import ArithmeticPrograms.Machines.CanonicalWordTime

/-! Original fractional input, empty-column normalization, physical search budget and exact rational answers. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.DivisiblePaddedSearch
open Complexity Complexity.Tactic.PolyTime Optimization RationalWordOpsFP BoundedLaxFieldsFP
open FixedAgentUniformWorkBounds Lax759944.BinaryWordEncoding Lax109476Proofs.WordDecoding DivisibleUniformRuntime
abbrev W := List Bool
def normalized (a : Input) : List ℕ := if a.table.m=0 then [1,0] else words a
noncomputable def prepare (w : W) := if get 1 w=0 then block [1,0] else w
def plan : NaturalWordFrame.Plan := [.emitSlice (.literal 1) (.cell 0)]
noncomputable def extract := NaturalWordFrame.source plan
noncomputable def finish (w : W) := if get 1 (extract w)=0 then block [1] else IndexedCandidateSearch.run (pair (extract w) w)
private theorem nmb (a : Input) (hm : 0<a.table.m) : a.n≤bitSize (words a) ∧ a.table.m≤bitSize (words a) := by
  have hlen := Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have hn := Nat.le_mul_of_pos_right a.n hm
  have hm' := Nat.le_mul_of_pos_left a.table.m a.positive
  have hnm : a.n*a.table.m≤(words a).length := by
    simp only [words,DivisibleFixedAgentSeedTM2.words,List.length_cons,encodeRows_length,Nat.mul_assoc]
    omega
  omega
private theorem item (a : Input) : get 1 (block (words a))=a.table.m := by
  by_cases hm : a.table.m=0
  · apply BoundedLaxFieldsFP.get_agrees 1 (words a)
    change a.table.m≤_; simp [hm]
  · exact (ComparisonRawInput.dims a (by omega)).2
def token (a : Input) : UniformMixedRulerTokensRAM.Input 0 1 := ⟨normalized a,by
  by_cases hm : a.table.m=0
  · simp only [normalized,if_pos hm]; decide
  · simp only [normalized,if_neg hm]
    obtain ⟨hn,hg⟩ := nmb a (by omega)
    exact ⟨by simp [words,DivisibleFixedAgentSeedTM2.words],by simp [words,DivisibleFixedAgentSeedTM2.words],hn,hg⟩⟩
def width (a : Input) := UniformMixedRulerTokensRAM.ruler 1 16 0 (token a)
def padded (a : Input) := ImpInputReservoir.paddedWords (normalized a) (width a)
theorem preparation : prepare∈FP ∧ ∀a : Input,prepare (block (words a))=block (normalized a) := by
  refine ⟨(FPPred.eq (get_unary 1) (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP _) id_mem_FP,?_⟩
  intro a
  simp only [prepare,item,normalized]
  split <;> rfl

private theorem extract_exact (xs : List ℕ) (w : ℕ) : extract (block (ImpInputReservoir.paddedWords xs w))=block xs := by
  have h := NaturalWordFrame.source_on_words plan (ImpInputReservoir.paddedWords xs w) (by
    simp [plan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords]; omega)
  simpa [extract,block,plan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords] using h
private theorem enough {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) :
    Fintype.card (IndexedComparisonCoverage.Code p a.m) ≤ (block (padded (IndexedMiddleWord.instanceOf a))).length := by
  let I := IndexedMiddleWord.instanceOf a
  have n : UniformMixedRulerTokensRAM.agents (token I)=p+1 := by
    change (normalized I)[0]! =p+1
    simp [normalized,I,IndexedMiddleWord.instanceOf,hm.ne',words]
  have m : UniformMixedRulerTokensRAM.items (token I)=a.m := by
    change (normalized I)[1]! =a.m
    simp [normalized,I,IndexedMiddleWord.instanceOf,hm.ne',words,DivisibleFixedAgentSeedTM2.words]
  have b : base (p+1) a.m≤((p+1)+2)*(a.m+1) := by unfold base; nlinarith
  have count : Fintype.card (IndexedComparisonCoverage.Code p a.m) ≤ width I := by
    rw [width,UniformMixedRulerTokensRAM.ruler,n,m]
    simp only [one_mul,pow_zero,mul_one,Fintype.card_fin]
    exact (IndexedComparisonCoverage.count p a.m).trans (Nat.pow_le_pow_left b _)
  have size := ImpInputReservoir.width_le_bitSize (normalized I) (width I)
  change _≤(block (padded I)).length
  rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
  change _≤2*bitSize (padded I)
  change width I+1≤bitSize (padded I) at size
  omega
theorem check : finish∈FP ∧ ∀ a : Input, ∃ y : Fin a.n→Fin a.table.m→ℚ, finish (block (padded a))=block (1::encodeRows y) ∧ DivisibleGridSolution.Good a y := by
  have hx : extract∈FP := NaturalWordFrame.source_mem_FP plan
  refine ⟨(FPPred.eq ((get_unary 1).comp hx) (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP _)
    (mem_FP_comp (Cobham.pairFn_mem_FP hx id_mem_FP) IndexedCandidateSearch.run_fp),?_⟩
  intro a
  have ex := extract_exact (normalized a) (width a)
  change extract (block (padded a))=block (normalized a) at ex
  by_cases hz : a.table.m=0
  · have z : normalized a=[1,0] := if_pos hz
    have gz : get 1 (block [1,0])=0 := get_agrees 1 [1,0] (by decide)
    let y : Fin a.n→Fin a.table.m→ℚ := fun _ _=>0
    have emp : encodeRows y=[] := List.eq_nil_of_length_eq_zero (by simp [encodeRows_length,hz])
    refine ⟨y,by simp [finish,ex,z,gz,emp],?_⟩
    obtain ⟨v,mass,ef,po⟩ := exists_divisibleEFPO a.positive (fun i g=>(a.table.values i g:ℝ))
    have he : (fun i g=>(y i g:ℝ))=v := by funext i g; have := g.isLt; omega
    unfold DivisibleGridSolution.Good
    rw [he]; exact ⟨mass,ef,po⟩
  · have norm : normalized a=words a := if_neg hz
    have out : finish (block (padded a))=IndexedCandidateSearch.run (pair (block (words a)) (block (padded a))) := by
      simp [finish,ex,norm,item,hz]
    rw [out]
    obtain ⟨n,hn,t⟩ := a
    cases n with
    | zero => omega
    | succ p =>
      change t.m≠0 at hz
      exact IndexedCandidateSearch.run_exact t (Nat.pos_of_ne_zero hz) _ (enough t (Nat.pos_of_ne_zero hz))

theorem sizes (a : Input) : UniformMixedRulerTokensRAM.agents (token a)≤a.n ∧ UniformMixedRulerTokensRAM.items (token a)=a.table.m ∧ bitSize (normalized a)≤bitSize (words a)+8 := by
  by_cases hm : a.table.m=0
  · have hi : 1≤a.n := a.positive
    change (normalized a)[0]!≤a.n ∧ (normalized a)[1]! =a.table.m ∧ _
    simp only [normalized,if_pos hm]
    refine ⟨hi,hm.symm,?_⟩
    exact (show bitSize [1,0]≤8 by decide).trans (by omega)
  · change (normalized a)[0]!≤a.n ∧ (normalized a)[1]! =a.table.m ∧ _
    simp [normalized,hm,words,DivisibleFixedAgentSeedTM2.words]

end FairDivision.FE.MixedManna.DivisiblePaddedSearch
