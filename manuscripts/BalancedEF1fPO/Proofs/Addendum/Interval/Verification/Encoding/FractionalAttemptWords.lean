import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleAllocationProgram
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FractionalReplyBytes
import ArithmeticPrograms.LinearProgramming.UniformLaxSolverFP
import ArithmeticPrograms.Machines.FPWordPredicates

/-! One complete fractional face test and original answer word from its actual LP reply. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace FairDivision.FE.MixedManna.Interval.FractionalAttemptWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP BoundedLaxFieldsFP
open Lax109476.RationalEncoding Lax109476.RationalCertificates LaxCertificateDecoder
abbrev W := List Bool
noncomputable def reply:=UniformLaxSolverFP.run ∘ SampleAllocationProgram.program
noncomputable def weight (z : W) := SampleRecipients.beta
  (fun x => SampleAllocationProgram.s (pairFst x)) (fun x => (pairSnd x).length) z
noncomputable def positive (z : W) : Prop := ∀ i < SampleAllocationProgram.n z,
  RationalWordOrderFP.positive (weight (child z i))
noncomputable def accept (z:W):Prop:=positive z ∧ get 0 (reply z)=0
noncomputable def answer (z:W):=FractionalReplyBytes.output
  (FractionalReplyBytes.input (SampleAllocationProgram.n z) (SampleAllocationProgram.m z) (reply z))
theorem physical : FPPred accept ∧ answer∈FP := by
  have f := Cobham.fstBlock_mem_FP
  have nn : UnaryFn SampleAllocationProgram.n := (get_unary 0).comp (mem_FP_comp f f)
  have mm : UnaryFn SampleAllocationProgram.m := (get_unary 1).comp (mem_FP_comp f f)
  have hreply : reply∈FP := mem_FP_comp SampleAllocationProgram.program_fp UniformLaxSolverFP.run_fp
  have hweight : weight∈FP := (SampleRecipients.fields (g:=fun _=>0)
    (mem_FP_comp f f) UnaryFn.index (UnaryFn.const 0)).1
  have hpos : FPPred positive := FPPred.forall_lt nn (RationalWordOrderFP.positive_pred.comp hweight)
  have opt := FPPred.eq ((get_unary 0).comp hreply) (UnaryFn.const 0)
  have arg := Cobham.pairFn_mem_FP (Cobham.pairFn_mem_FP (nn.replicate_mem_FP true)
    (mm.replicate_mem_FP true)) hreply
  exact ⟨hpos.and opt,mem_FP_comp arg FractionalReplyBytes.physical⟩
theorem exact_test (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) (lo hi:ℚ) (y:Fin (a.n+a.n+1)→ℚ) :
    let z:=SampleAllocationProgram.input a lo hi y
    let w:=SampleRecipients.β y
    let ξ:=SampleRecipients.ζ y
    (accept z ↔ (∀i,0<w i) ∧ ∃x,SampleLPReply.reply lo hi a.table.values w ξ=some x) ∧
    (accept z → ∃x,answer z=fractionalOutput x ∧ DivisibleSolution lo hi (Interval.toReal a.table.values) (Interval.toReal x)) := by
  let z := SampleAllocationProgram.input a lo hi y
  let w := SampleRecipients.β y
  let ξ := SampleRecipients.ζ y
  let P := SampleLPReply.program lo hi a.table.values w ξ
  have nd : SampleAllocationProgram.n z=a.n := by
    simp [z,SampleAllocationProgram.n,SampleAllocationProgram.s,SampleAllocationProgram.input,
      SampleRecipients.state,(ComparisonRawInput.dims a hm).1]
  have md : SampleAllocationProgram.m z=a.table.m := by
    simp [z,SampleAllocationProgram.m,SampleAllocationProgram.s,SampleAllocationProgram.input,
      SampleRecipients.state,(ComparisonRawInput.dims a hm).2]
  have value (i : Fin a.n) : weight (child z i)=rat (w i) := by
    apply (SampleRecipients.read (q:=fun x => SampleAllocationProgram.s (pairFst x))
      (i:=fun x => (pairSnd x).length) (g:=fun _=>0) (child z i) a hm y i ⟨0,hm⟩
      (by simp [z,child,SampleAllocationProgram.input,SampleAllocationProgram.s]) (by simp [child]) rfl).1
  have pos : positive z ↔ ∀ i,0<w i := by
    unfold positive
    rw [nd]
    constructor
    · intro h i
      exact (RationalWordOrderFP.positive_exact _).mp (value i ▸ h i.val i.isLt)
    · intro h i hi
      rw [show weight (child z i)=rat (w ⟨i,hi⟩) from value ⟨i,hi⟩,RationalWordOrderFP.positive_exact]
      exact h ⟨i,hi⟩
  obtain ⟨c,output,valid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have raw : reply z=block (encodeCertificate c) := by
    change UniformLaxSolverFP.run (SampleAllocationProgram.program (SampleAllocationProgram.input a lo hi y)) = _
    rw [SampleAllocationProgram.spells a hm lo hi y]
    change UniformLaxSolverFP.run (block (encodeProgram P))=_
    exact (UniformLaxSolverFP.run_exact _).trans (congrArg block output)
  have parsed : readCertificate (SampleLPReply.numRows a.n a.table.m) (a.n*a.table.m)
      (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P))=some c := by
    rw [output, FairDivision.Optimization.LaxCertificateDecoder.readCertificate_encode]
  have tag (j : ℕ) (tail : List ℕ) (hj : j ≤ 2) : get 0 (block (j::tail))=j := by
    apply get_agrees 0 (j::tail)
    have l := Lax759944Proofs.Encoding.length_le_bitSize (j::tail)
    rw [BooleanWordCodecsTM2.encodeSymbols_length]
    change j ≤ 2*Lax759944.BinaryWordEncoding.bitSize (j::tail)
    simp only [List.length_cons] at l
    omega
  change (accept z ↔ (∀ i,0<w i) ∧ ∃ x, SampleLPReply.reply lo hi a.table.values w ξ=some x) ∧
    (accept z → _)
  unfold accept
  rw [pos,raw]
  cases c with
  | optimal x dual =>
    let sol (i : Fin a.n) (g : Fin a.table.m) := x (finProdFinEquiv (i,g))
    have got : SampleLPReply.reply lo hi a.table.values w ξ=some sol := by
      unfold SampleLPReply.reply
      rw [parsed]
    have htag : get 0 (block (encodeCertificate (.optimal x dual)))=0 := tag _ _ (by decide)
    rw [htag]
    refine ⟨by simp [got],?_⟩
    intro h
    have feasible := (Lax109476Proofs.Certificates.certificate_soundness _ _ P (.optimal x dual) valid).1
    have nonnegative (k : Fin (a.n*a.table.m)) : 0 ≤ x k := by
      have hx := feasible.1 k
      change (0:ℝ) ≤ (x k:ℝ) at hx
      exact_mod_cast hx
    refine ⟨sol,?_,(SampleLPReply.correct a.positive lo hi a.table.values w ξ h.1).1 sol got⟩
    rw [answer,nd,md,raw]
    exact FractionalReplyBytes.spells x dual nonnegative
  | infeasible dual =>
    have got : SampleLPReply.reply lo hi a.table.values w ξ=none := by
      unfold SampleLPReply.reply
      rw [parsed]
    have htag : get 0 (block (encodeCertificate (.infeasible (n:=a.n*a.table.m) dual)))=1 := tag _ _ (by decide)
    simp [htag,got]
  | unbounded x d =>
    have got : SampleLPReply.reply lo hi a.table.values w ξ=none := by
      unfold SampleLPReply.reply
      rw [parsed]
    have htag : get 0 (block (encodeCertificate (.unbounded (m:=SampleLPReply.numRows a.n a.table.m) x d)))=2 := tag _ _ (by decide)
    simp [htag,got]
end FairDivision.FE.MixedManna.Interval.FractionalAttemptWords
