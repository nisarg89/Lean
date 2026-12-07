import BalancedEF1fPO.Proofs.Manuscript.Verification.Encoding.IndexedComparisonCoverage
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.UniformIndivisibleRuntimeData
import ArithmeticPrograms.RAM.UniformMixedRulerTokensRAM
import FairDivision.Computation.Optimization.Convexity.ImpInputReservoir

/-! Finance the product of the number of sampled faces and sparse owner override codes on the original grouped file. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndivisibleSearchBudget
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open FixedAgentUniformWorkBounds UniformIndivisibleRuntime Lax759944.BinaryWordEncoding
abbrev W := List Bool
def normalized (a : Input) := if a.m=0 then [1,0] else words a
noncomputable def prepare (z : W) := if get 1 z=0 then block [1,0] else z
private theorem nmb (a : Input) (hm : 0 < a.m) : a.n≤bitSize (words a) ∧ a.m≤bitSize (words a) := by
  have length:=Lax759944Proofs.Encoding.length_le_bitSize (words a)
  have h : (words a).length=1+(2+3*(a.n*a.m)) := by rw [words,List.length_cons,fixedAgentValuationWordTape_length];omega
  have ha:=Nat.le_mul_of_pos_right a.n hm
  have hg:=Nat.le_mul_of_pos_left a.m a.positive
  omega
theorem item (a : Input) : get 1 (block (words a))=a.m := by
  have hd : (words a).getD 1 0=a.m := by simp [words,fixedAgentValuationWordTape]
  apply (get_agrees 1 _ _).trans hd
  rw [hd]
  change a.m≤(block (words a)).length
  rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
  change a.m≤2*bitSize (words a)
  by_cases h : a.m=0
  · omega
  · have :=(nmb a (by omega)).2;omega
def token (a : Input) : UniformMixedRulerTokensRAM.Input 0 1 := ⟨normalized a,by
  by_cases h : a.m=0
  · simp only [normalized,if_pos h];decide
  · have dims:=nmb a (by omega)
    simp only [normalized,if_neg h]
    exact ⟨by simp [words,fixedAgentValuationWordTape],by simp [words,fixedAgentValuationWordTape],dims.1,dims.2⟩⟩
def width (a : Input) := UniformMixedRulerTokensRAM.ruler 1 20 0 (token a)
def padded (a : Input) := ImpInputReservoir.paddedWords (normalized a) (width a)
theorem preparation : prepare∈FP ∧ ∀a,prepare (block (words a))=block (normalized a) := by
  refine ⟨(FPPred.eq (get_unary 1) (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP _) id_mem_FP,?_⟩
  intro a; simp only [prepare,item,normalized];split <;> rfl
theorem sizes (a : Input) : UniformMixedRulerTokensRAM.agents (token a)≤a.n ∧
    UniformMixedRulerTokensRAM.items (token a)=a.m ∧ bitSize (normalized a)≤bitSize (words a)+8 := by
  by_cases hm : a.m=0
  · change (normalized a)[0]!≤a.n ∧ (normalized a)[1]! =a.m ∧ _
    simp only [normalized,if_pos hm]
    exact ⟨a.positive,hm.symm,(show bitSize [1,0]≤8 by decide).trans (by omega)⟩
  · change (normalized a)[0]!≤a.n ∧ (normalized a)[1]! =a.m ∧ _
    simp [normalized,hm,words,fixedAgentValuationWordTape]
theorem funded {p m : ℕ} (v : Fin (p+1)→Fin m→ℚ) (hm : 0 < m) :
    let a : Input:=⟨p+1,Nat.zero_lt_succ _,m,v⟩
    let L:=(block (padded a)).length
    (m+1)^(p+1)≤L ∧ Fintype.card (IndexedComparisonCoverage.Code p m)*((p+1)*m+1)^(2*(p+1))≤L := by
  let n:=p+1
  let a : Input:=⟨p+1,Nat.zero_lt_succ _,m,v⟩
  let B:=(n+2)*(m+1)
  have nn : UniformMixedRulerTokensRAM.agents (token a)=n := by
    change (normalized a)[0]! =n;simp [a,normalized,hm.ne',words,n]
  have gg : UniformMixedRulerTokensRAM.items (token a)=m := (sizes a).2.1
  have widthEq : width a=B^(20*(n+1)) := by simp [width,UniformMixedRulerTokensRAM.ruler,nn,gg,B]
  have cap : width a≤(block (padded a)).length := by
    have size:=ImpInputReservoir.width_le_bitSize (normalized a) (width a)
    rw [block,BooleanWordCodecsTM2.encodeSymbols_length]
    change _≤2*bitSize (padded a);change width a+1≤bitSize (padded a) at size; omega
  rw [widthEq] at cap
  have b : base n m≤B := by unfold base B; nlinarith
  have prod : n*m+1≤B := by unfold B; nlinarith
  have lo : 1≤B := by unfold B; nlinarith
  have fm : Fintype.card (IndexedComparisonCoverage.Code p m)≤B^(16*(n+1)) := by
    simpa only [Fintype.card_fin] using (IndexedComparisonCoverage.count p m).trans (Nat.pow_le_pow_left b _)
  refine ⟨(le_trans (Nat.pow_le_pow_left (show m+1≤B by unfold B;nlinarith) n)
    (Nat.pow_le_pow_right lo (by omega : n≤20*(n+1)))).trans cap,?_⟩
  apply le_trans (Nat.mul_le_mul fm (Nat.pow_le_pow_left prod (2*n)))
  rw [←pow_add]
  exact (Nat.pow_le_pow_right lo (by omega)).trans cap
end FairDivision.FE.MixedManna.IndivisibleSearchBudget
