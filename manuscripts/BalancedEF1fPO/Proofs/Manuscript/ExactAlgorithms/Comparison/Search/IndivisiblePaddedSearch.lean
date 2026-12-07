import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.OriginalAllocationSearch
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Search.IndivisibleSearchBudget

/-! Physical search on the original finite-word tape, including a constant-size output for an empty item set. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace FairDivision.FE.MixedManna.IndivisiblePaddedSearch
open Complexity Complexity.Tactic.PolyTime Optimization RationalWordOpsFP BoundedLaxFieldsFP
open UniformIndivisibleRuntime IndivisibleSearchBudget
abbrev W := List Bool
def plan : NaturalWordFrame.Plan := [.emitSlice (.literal 1) (.cell 0)]
noncomputable def extract := NaturalWordFrame.source plan
noncomputable def args (w : W) := pair (extract w) w
noncomputable def scanned := OriginalAllocationSearch.search ∘ args
noncomputable def finish (w : W) := if get 1 (extract w)=0 then block [1]
  else field 1 ++ scanned w
private theorem extract_exact (xs : List ℕ) (w : ℕ) : extract (block (ImpInputReservoir.paddedWords xs w))=block xs := by
  have h:=NaturalWordFrame.source_on_words plan (ImpInputReservoir.paddedWords xs w) (by
    simp [plan,NaturalWordFrame.Valid,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords];omega)
  simpa [extract,block,plan,NaturalWordFrame.output,NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,ImpInputReservoir.paddedWords] using h
private theorem ex_fp : extract∈FP := NaturalWordFrame.source_mem_FP plan
private theorem args_fp : args∈FP := Cobham.pairFn_mem_FP (a:=extract) (b:=id) ex_fp id_mem_FP
private theorem scanned_fp : scanned∈FP := mem_FP_comp (f:=args) (g:=OriginalAllocationSearch.search) args_fp OriginalAllocationSearch.search_fp
private theorem body_fp : (fun w=>field 1 ++ scanned w)∈FP := Cobham.appendFn_mem_FP (a:=fun _=>field 1) (b:=scanned) (constFn_mem_FP _) scanned_fp
theorem physical : finish∈FP := by
  unfold finish
  exact (FPPred.eq ((get_unary 1).comp ex_fp) (UnaryFn.const 0)).ite_mem_FP (constFn_mem_FP (block [1])) body_fp
theorem correct (a : Input) : ∃ A : Allocation a.n a.m, finish (block (padded a))=block (1::rationalParetoOwnerWords A) ∧
    OriginalAllocationChecks.good a.values A := by
  have ex:=extract_exact (normalized a) (width a)
  change extract (block (padded a))=block (normalized a) at ex
  by_cases hz : a.m=0
  · have z : normalized a=[1,0]:=if_pos hz
    have g : get 1 (block [1,0])=0:=get_agrees 1 [1,0] (by decide)
    obtain ⟨A,good⟩:=Main.balanced_existence a.n a.m a.positive (fun i j=>(a.values i j:ℝ))
    have nil : rationalParetoOwnerWords A=[]:=List.eq_nil_of_length_eq_zero (by rw [rationalParetoOwnerWords_length,hz])
    exact ⟨A,by simp [finish,ex,z,g,nil],good⟩
  · have nrm : normalized a=words a:=if_neg hz
    have arg : args (block (padded a))=IndivisibleProfilePreparation.input a.values (block (padded a)) := by
      simp [args,ex,nrm,IndivisibleProfilePreparation.input,words]
    have go : finish (block (padded a))=field 1++OriginalAllocationSearch.search
        (IndivisibleProfilePreparation.input a.values (block (padded a))) := by
      rw [finish,ex,nrm,item,if_neg hz,scanned,Function.comp_apply,arg]
    obtain ⟨n,hn,m,v⟩:=a
    cases n with
    | zero => omega
    | succ p =>
      let a : Input:=⟨p+1,Nat.zero_lt_succ _,m,v⟩
      change m≠0 at hz
      have room:=funded v (Nat.pos_of_ne_zero hz)
      obtain ⟨A,ans,ok⟩:=OriginalAllocationSearch.correct v (Nat.pos_of_ne_zero hz) (block (padded a)) room.1 room.2
      refine ⟨A,?_,ok⟩
      change finish (block (padded a))=block (1::rationalParetoOwnerWords A)
      change finish (block (padded a))=field 1++OriginalAllocationSearch.search (IndivisibleProfilePreparation.input v (block (padded a))) at go
      rw [go,ans]
      simp [block,field,BooleanWordCodecsTM2.encodeSymbols,Lax759944.BinaryWordEncoding.encode,List.flatMap_append]
end FairDivision.FE.MixedManna.IndivisiblePaddedSearch
