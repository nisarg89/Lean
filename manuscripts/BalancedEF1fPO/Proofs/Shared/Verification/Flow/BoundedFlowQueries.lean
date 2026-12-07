import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowProgram
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowRadix

/-! The literal two encoded Lax calls return an integral primary-optimal bounded flow. -/
set_option autoImplicit false
namespace FairDivision.FE.BoundedFlowQueries
open FairDivision.Optimization BoundedFlowProgram LaxFiniteLP
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open Lax109476Proofs.RamUniformSolver SpernerRecordedSlotLPEdgeZeroing
variable {n k : ℕ}
def named (x : Fin (k+2) → ℚ) : Col k → ℚ := fromFin finSumFinEquiv x
theorem solve_once (D : Data n k) (t : Option ℚ) (hf : ∃ z, feasible D t z) :
    ∃ x : Fin (k+2) → ℚ, ∃ d : Fin (nr n k) → ℚ,
      solve (encodeProgram (program D t))=encodeCertificate (.optimal x d) ∧ feasible D t (named x) ∧
      ∀ z, feasible D t z →
        (if t.isSome then boundedFlowObjective D.secondary (flow z) else result z) ≤
        (if t.isSome then boundedFlowObjective D.secondary (flow (named x)) else result (named x)) := by
  let P:=program D t
  obtain ⟨z,hz⟩ := hf
  have feasibleP : ∃ u,PrimalFeasible P u :=
    ⟨toFin finSumFinEquiv z,(feasible_iff D t z).mpr hz⟩
  let c:=if t.isSome then D.secondary else D.primary
  have hbound : ∃ B,∀ u, PrimalFeasible P u → primalValue P u ≤ B := by
    refine ⟨∑ e, |c e| *(D.cap e:ℚ),?_⟩
    intro u hu
    have wire : toFin finSumFinEquiv (named u)=u := toFin_fromFin _ _
    have h := (feasible_iff D t (named u)).mp (wire.symm ▸ hu)
    have obj : primalValue P u=boundedFlowObjective c (flow (named u)) := by
      have o := objective D t (named u)
      rw [wire] at o
      cases t <;> simp_all only [P,c,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
      exact h.2.2.2.1
    rw [obj]
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul (le_abs_self _) (h.1.1 e).2 (h.1.1 e).1 (abs_nonneg _)
  obtain ⟨x,d,hread,hvalid⟩ := solveCertificate_optimal_of_rational_feasible_bounded solve correct P feasibleP hbound
  obtain ⟨cert,hw,_⟩ := correct _ _ P
  unfold solveCertificate at hread
  rw [hw,LaxCertificateDecoder.readCertificate_encode] at hread
  have best := optimalCertificate_maxBound P x d hvalid
  have wire : toFin finSumFinEquiv (named x)=x := toFin_fromFin _ _
  refine ⟨x,d,hw.trans (congrArg encodeCertificate (Option.some.inj hread)),
    (feasible_iff D t (named x)).mp (wire.symm ▸ best.1),?_⟩
  intro u hu
  have cmp:=best.2 _ ((feasible_iff D t u).mpr hu)
  have out := objective D t (named x)
  rw [wire] at out
  simpa only [P,objective,out] using cmp

theorem two_calls (D : Data n k) (b : ℕ) (hb : 1 < b) (hc : ∀ e, D.cap e < b)
    (hd : D.secondary=BoundedFlowRadix.tie b)
    (hf : ∃ y, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y) :
    ∃ x y : Fin (k+2) → ℚ, ∃ d f : Fin (nr n k) → ℚ,
      solve (encodeProgram (program D none))=encodeCertificate (.optimal x d) ∧
      solve (encodeProgram (program D (some (result (named x)))))=encodeCertificate (.optimal y f) ∧
      let z := flow (named y)
      BoundedRationalFlowFeasible D.tail D.head D.supply D.cap z ∧ BoundedFlowUniqueOptimum.IntegralFlow z ∧
      ∀ a, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap a →
        boundedFlowObjective D.primary a ≤ boundedFlowObjective D.primary z := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨z,_,hz⟩ := lift D none a ha (by simp)
  obtain ⟨x,d,hx,hf,first⟩ := solve_once D none ⟨z,hz⟩
  let opt:=result (named x)
  have hxopt : boundedFlowObjective D.primary (flow (named x))=opt := hf.2.2.2.1.symm
  have maxFirst (g) (hg : BoundedRationalFlowFeasible D.tail D.head D.supply D.cap g) :
      boundedFlowObjective D.primary g ≤ opt := by
    obtain ⟨u,hu,hit⟩ := lift D none g hg (by simp)
    have cmp:=first u hit
    change result u≤opt at cmp
    rw [hit.2.2.2.1,hu] at cmp
    exact cmp
  obtain ⟨p,_,hp⟩ := lift D (some opt) (flow (named x)) hf.1 (by simpa using hxopt)
  obtain ⟨y,f,hy,fy,second⟩:= solve_once D (some opt) ⟨p,hp⟩
  let g:=flow (named y)
  have eq : boundedFlowObjective D.primary g=opt := fy.2.2.2.1.symm.trans (fy.2.2.2.2 opt rfl)
  have best (a) (ha : BoundedRationalFlowFeasible D.tail D.head D.supply D.cap a) :
      boundedFlowObjective D.primary a≤boundedFlowObjective D.primary g := (maxFirst a ha).trans_eq eq.symm
  refine ⟨x,y,d,f,hx,hy,fy.1,?_,best⟩
  apply BoundedFlowRadix.integral D.tail D.head D.supply D.cap b hb hc g D.primary fy.1 best
  intro a ha e
  obtain ⟨u,hu,hit⟩ := lift D (some opt) a ha (by simpa using e.trans eq)
  have cmp:=second u hit
  change boundedFlowObjective D.secondary (flow u) ≤ boundedFlowObjective D.secondary g at cmp
  simpa only [hu,hd] using cmp
end FairDivision.FE.BoundedFlowQueries
