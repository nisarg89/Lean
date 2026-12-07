import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.ParetoImprovementWords
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.QuantifiedFairness
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedWordLinear

/-! A shared physical Pareto test on the same valued owner file used by the direct fairness verifier. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.PublicParetoTest
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP
open Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
abbrev W := List Bool
def matrixCount : NaturalWordFrame.Expr := .mul (.literal 3) (.mul (.cell 0) (.cell 1))
def valuePlan : NaturalWordFrame.Plan := [.emitSlice (.literal 2) matrixCount]
def ownerPlan : NaturalWordFrame.Plan := [.emitSlice (.add (.literal 2) matrixCount) (.cell 1)]
noncomputable def prepare (z : W) :=
  let file:=pairSnd z
  pair (pair (List.replicate (get 0 file) true) (List.replicate (get 1 file) true))
    (pair (pairFst z) (pair (NaturalWordFrame.source valuePlan file) (NaturalWordFrame.source ownerPlan file)))
noncomputable def test (z : W) : Prop := get 1 (pairSnd z)=0 ∨ ParetoImprovementWords.accept (prepare z)
noncomputable def balanced (z : W) := let a:=get 0 z; let b:=get 1 z
  test (pair (pair (FoldedWordLinear.natRat (b/a)) (FoldedWordLinear.natRat (b/a+1))) z)
def file {n m : ℕ} (v : Fin n → Fin m → ℚ) (A : Allocation n m) :=
  block ([n,m]++encodeRows v++rationalParetoOwnerWords A)
private def body {n m : ℕ} (v : Fin n → Fin m → ℚ) (A : Allocation n m) :=
  [n,m]++encodeRows v++rationalParetoOwnerWords A
theorem file_dimensions {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    get 1 (file v A) = m ∧ (∀ _ : 0 < m, get 0 (file v A) = n) := by
  let xs := body v A
  have width : n*m≤xs.length := by
    simp only [xs,body,List.length_append,List.length_cons,List.length_nil,encodeRows_length,Nat.mul_assoc]
    omega
  have hlen := Lax109476Proofs.WordSolverSize.length_le_bitSize xs
  have bound : n*m≤(file v A).length := by
    change n*m≤(BooleanWordCodecsTM2.encodeSymbols (Lax759944.BinaryWordEncoding.encode xs)).length
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    change n*m≤2*Lax759944.BinaryWordEncoding.bitSize xs; omega
  constructor
  · exact get_agrees 1 xs ((Nat.le_mul_of_pos_left m hn).trans bound)
  · intro hm; exact get_agrees 0 xs ((Nat.le_mul_of_pos_right n hm).trans bound)

theorem split_file {n m : ℕ} (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    NaturalWordFrame.source valuePlan (file v A)=block (encodeRows v) ∧
    NaturalWordFrame.source ownerPlan (file v A)=block (rationalParetoOwnerWords A) := by
  let xs:=body v A
  have c : NaturalWordFrame.Expr.eval xs matrixCount=(encodeRows v).length := by
    rw [encodeRows_length]; change 3*(n*m)=3*n*m; ring
  have m0 : NaturalWordFrame.Expr.eval xs (.cell 1)=m := rfl
  have len : xs.length=2+(encodeRows v).length+m := by simp [xs,body,rationalParetoOwnerWords_length]; omega
  have vv : NaturalWordFrame.Valid xs valuePlan := by
    simp only [valuePlan,NaturalWordFrame.Valid,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,
      and_true,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,c]
    omega
  have ov : NaturalWordFrame.Valid xs ownerPlan := by
    simp only [ownerPlan,NaturalWordFrame.Valid,List.forall_mem_cons,List.not_mem_nil,forall_false,implies_true,
      and_true,NaturalWordFrame.Piece.Valid,NaturalWordFrame.Expr.eval,c]
    change 2+(encodeRows v).length+m≤xs.length; omega
  have valOut : NaturalWordFrame.output valuePlan xs=encodeRows v := by
    simp only [valuePlan,NaturalWordFrame.output,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,c]
    change ((([n,m]++encodeRows v)++rationalParetoOwnerWords A).drop 2).take (encodeRows v).length=_
    rw [List.append_assoc]; simp
  have ownOut : NaturalWordFrame.output ownerPlan xs=rationalParetoOwnerWords A := by
    simp only [ownerPlan,NaturalWordFrame.output,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      NaturalWordFrame.Piece.output,NaturalWordFrame.Expr.eval,c]
    change ((([n,m]++encodeRows v)++rationalParetoOwnerWords A).drop (2+(encodeRows v).length)).take m=_
    have d : ([n,m]++encodeRows v).length=2+(encodeRows v).length := by simp; omega
    rw [←d,List.drop_left]
    simpa only [rationalParetoOwnerWords_length] using List.take_length (l:=rationalParetoOwnerWords A)
  exact ⟨(NaturalWordFrame.source_on_words valuePlan xs vv).trans (congrArg block valOut),
    (NaturalWordFrame.source_on_words ownerPlan xs ov).trans (congrArg block ownOut)⟩

private theorem empty {n : ℕ} (l h : ℚ) (v : Fin n → Fin 0 → ℚ) (A : Allocation n 0) :
    ParetoOptimal l h (Interval.toReal v) (integralFractional A) := by
  rintro y _ ⟨_,i,hi⟩; simp [fractionalValue] at hi

theorem test_pred : FPPred test := by
  have f:=Cobham.sndBlock_mem_FP
  have n:=(get_unary 0).comp f
  have m:=(get_unary 1).comp f
  have h : prepare∈FP := mem_FP_pair (mem_FP_pair n.mem_FP m.mem_FP)
    (mem_FP_pair Cobham.fstBlock_mem_FP (mem_FP_pair (mem_FP_comp f (NaturalWordFrame.source_mem_FP valuePlan))
      (mem_FP_comp f (NaturalWordFrame.source_mem_FP ownerPlan))))
  exact (FPPred.eq m (UnaryFn.const 0)).or (ParetoImprovementWords.accept_fp.comp h)
theorem balanced_pred : FPPred balanced := by
  have q:=(get_unary 1).div (get_unary 0)
  exact test_pred.comp (mem_FP_pair (mem_FP_pair (FoldedWordLinear.nat_fp q) (FoldedWordLinear.nat_fp (q.add (UnaryFn.const 1)))) id_mem_FP)
theorem test_agrees {n m : ℕ} (hn : 0<n) (lo hi : ℚ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    test (pair (pair (rat lo) (rat hi)) (file v A)) ↔ ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
  have hd:=file_dimensions hn v A
  by_cases hm : m=0
  · subst m; simp [test,hd.1,empty]
  · have hp := Nat.pos_of_ne_zero hm
    have dat:=split_file v A
    let z:=pair (pair (rat lo) (rat hi)) (file v A)
    have prep : prepare z=ParetoImprovementWords.source lo hi v A := by simp [z,prepare,hd.1,hd.2 hp,
      dat.1,dat.2,ParetoImprovementWords.source]
    change test z ↔ _
    unfold test; rw [prep]
    simpa only [z,pairSnd_pair,hd.1,hm,false_or] using ParetoImprovementWords.correct lo hi v A
theorem balanced_agrees {n m : ℕ} (hn : 0<n) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    balanced (file v A) ↔ IsConstrainedFPO (Interval.toReal v) A := by
  have hd:=file_dimensions hn v A
  have bridge (l : ℕ) (h : l=m/n) :
      ParetoOptimal (l:ℚ) ((l+1:ℕ):ℚ) (Interval.toReal v) (integralFractional A) ↔ IsConstrainedFPO (Interval.toReal v) A := by
    subst l
    simp only [ParetoOptimal,IsConstrainedFPO,FractionalFeasible,IsBalancedFractional,
      fractionalValue_integral,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
  by_cases hm : m=0
  · subst m; have e:= (bridge (0/n) rfl).mp (empty _ _ v A)
    simp [balanced,test,hd.1,e]
  · have hn' := hd.2 (Nat.pos_of_ne_zero hm)
    simp only [balanced,hd.1,hn',FoldedWordLinear.nat_word,test_agrees hn]
    exact bridge _ rfl
end FairDivision.FE.MixedManna.Interval.PublicParetoTest
