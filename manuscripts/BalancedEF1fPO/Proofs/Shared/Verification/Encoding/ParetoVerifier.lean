import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SampleLPReply
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Geometry.SpernerDirectFairness
import Lax109476Proofs.RamUniformSolver

/-! Verify all real fractional competitors by an ordinary rational LP with individual utility floors. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.ParetoVerifier
open Lax109476.LinearProgram Lax109476.RationalEncoding Lax109476.RationalCertificates
open FairDivision.Optimization.LaxCertificateDecoder

abbrev Row (n m : ℕ) := QuotaRow n m ⊕ Fin n

def rowCode (n m : ℕ) : Row n m ≃ Fin (SampleLPReply.qRows n m + n) :=
  (Equiv.sumCongr (SampleLPReply.qCode n m) (Equiv.refl _)).trans finSumFinEquiv

def coeff {n m : ℕ} (v : Fin n → Fin m → ℚ) (r : Row n m) (j : Fin n × Fin m) : ℚ :=
  match r with
  | .inl r => quotaCoeff r j
  | .inr i => if j.1=i then -(v i j.2) else 0

def rhs {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (r : Row n m) : ℚ :=
  match r with
  | .inl r => quotaRhs (lo:ℚ) (hi:ℚ) r
  | .inr i => -rationalCandidateValue v A i

def program {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) :
    Program ℚ (SampleLPReply.qRows n m+n) (n*m) where
  A r t := coeff v ((rowCode n m).symm r) (finProdFinEquiv.symm t)
  b r := rhs lo hi v A ((rowCode n m).symm r)
  c := flat v

theorem feasible {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (x : Fin n → Fin m → ℝ) :
    PrimalFeasible (Lax109476.RationalCertificates.toReal (program lo hi v A)) (flat x) ↔
    FractionalFeasible lo hi x ∧ ∀ i, (rationalCandidateValue v A i:ℝ) ≤ fractionalValue (Interval.toReal v) x i := by
  let P := program lo hi v A
  let e := rowCode n m
  let R := Lax109476.RationalCertificates.toReal P
  have row (r : Row n m) : rowValue R (flat x) (e r) = ∑ j : Fin n × Fin m, (coeff v r j:ℝ)*x j.1 j.2 := by
    unfold rowValue
    rw [← finProdFinEquiv.sum_comp (fun j : Fin (n*m) => R.A (e r) j * flat x j)]
    simp only [R,P,program,Lax109476.RationalCertificates.toReal,flat,e,Equiv.symm_apply_apply]
  have right (r : Row n m) : R.b (e r)=(rhs lo hi v A r:ℝ) := by simp [R,P,program,Lax109476.RationalCertificates.toReal,e]
  have qcoef (r : QuotaRow n m) (j : Fin n × Fin m) : ((quotaCoeff r j:ℚ):ℝ) = quotaCoeff r j := by
    rcases r with ⟨i,g⟩ | ((g|g)|(i|i)) <;> simp only [quotaCoeff] <;> split_ifs <;> norm_num
  have qr (r : QuotaRow n m) : ((quotaRhs (lo:ℚ) (hi:ℚ) r:ℚ):ℝ) = quotaRhs (lo:ℝ) (hi:ℝ) r := by
    rcases r with ⟨i,g⟩ | ((g|g)|(i|i)) <;> simp [quotaRhs]
  have rq (r : QuotaRow n m) : rowValue R (flat x) (e (.inl r)) ≤ R.b (e (.inl r)) ↔
      quotaRow r x ≤ quotaRhs (lo:ℝ) (hi:ℝ) r := by simp only [row,right,coeff,rhs,qcoef,qr,quotaCoeff_eval]
  have ru (i : Fin n) : rowValue R (flat x) (e (.inr i)) ≤ R.b (e (.inr i)) ↔
      (rationalCandidateValue v A i:ℝ) ≤ fractionalValue (Interval.toReal v) x i := by
    have cast (j : Fin n × Fin m) : (coeff v (.inr i) j:ℝ) = if j.1=i then -(v i j.2:ℝ) else 0 := by
      by_cases h : j.1=i <;> simp [coeff,h]
    rw [row,right,Fintype.sum_prod_type]
    simp only [cast,rhs,Rat.cast_neg,ite_mul,zero_mul,neg_mul]
    simp [Finset.sum_neg_distrib,fractionalValue,Interval.toReal,mul_comm]
  constructor
  · intro hf
    exact ⟨(quotaRows_feasible _ _ _).2 (fun r => (rq r).mp (hf.2 _)),fun i => (ru i).mp (hf.2 _)⟩
  · rintro ⟨hf,hu⟩
    refine ⟨fun t => hf.1 _ _,?_⟩
    intro k
    obtain ⟨r,rfl⟩ := e.surjective k
    rcases r with r|i
    · exact (rq r).mpr ((quotaRows_feasible _ _ _).1 hf r)
    · exact (ru i).mpr (hu i)

theorem objective {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (x : Fin n → Fin m → ℝ) :
    primalValue (Lax109476.RationalCertificates.toReal (program lo hi v A)) (flat x) =
    ∑ i, fractionalValue (Interval.toReal v) x i := by
  unfold primalValue
  rw [← finProdFinEquiv.sum_comp (fun j : Fin (n*m) => (Lax109476.RationalCertificates.toReal (program lo hi v A)).c j * flat x j)]
  simp only [program,flat,Lax109476.RationalCertificates.toReal,Equiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [fractionalValue,Interval.toReal,mul_comm]

noncomputable def accepts {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) : Bool :=
  let P := program lo hi v A
  match readCertificate (SampleLPReply.qRows n m+n) (n*m) (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with
  | some (.optimal z _) => decide (primalValue P z ≤ ∑ i, rationalCandidateValue v A i)
  | _ => false

theorem correct {n m : ℕ} (lo hi : ℤ) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (hA : IntegralFeasible lo hi A) :
    accepts lo hi v A = true ↔ ParetoOptimal lo hi (Interval.toReal v) (integralFractional A) := by
  let P := program lo hi v A
  let R := Lax109476.RationalCertificates.toReal P
  let target := ∑ i,rationalCandidateValue v A i
  let X (z : Fin (n*m) → ℝ) := fun (i : Fin n) (g : Fin m) => z (finProdFinEquiv (i,g))
  have rep (z) : flat (X z)=z := by
    funext j
    exact congrArg z (finProdFinEquiv.apply_symm_apply j)
  have base (i) : (rationalCandidateValue v A i:ℝ) = fractionalValue (Interval.toReal v) (integralFractional A) i := by
    simp [rationalCandidateValue,additiveValue,Interval.toReal]
  have hbase : FractionalFeasible lo hi (integralFractional A) := (integralFractional_feasible_iff lo hi A).2 hA
  have hfeas : IsFeasible R := ⟨_,(feasible lo hi v A _).2 ⟨hbase,fun i => (base i).le⟩⟩
  have hbound : IsBoundedAbove R := by
    refine ⟨∑ j, |R.c j|,?_⟩
    intro z hz
    have fx := ((feasible lo hi v A (X z)).1 ((rep z).symm ▸ hz)).1
    have hxi (i g) : X z i g ≤ 1 := (Finset.single_le_sum (fun j _ => fx.1 j g) (Finset.mem_univ i)).trans_eq (fx.2.1 g)
    apply Finset.sum_le_sum
    intro j _
    obtain ⟨⟨i,g⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hz.1 _)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hxi i g) (abs_nonneg _))
  obtain ⟨cert,hwords,hvalid⟩ := Lax109476Proofs.RamUniformSolver.correct _ _ P
  have ok := Lax109476Proofs.Certificates.certificate_soundness _ _ P cert hvalid
  cases cert with
  | infeasible d => exact False.elim (ok hfeas)
  | unbounded z d => exact False.elim (ok.2 hbound)
  | optimal z d =>
    have read : accepts lo hi v A = decide (primalValue P z ≤ target) := by
      unfold accepts; change (match readCertificate (SampleLPReply.qRows n m+n) (n*m)
        (Lax109476Proofs.RamUniformSolver.solve (encodeProgram P)) with
        | some (.optimal q _) => decide (primalValue P q ≤ target) | _ => false) = _
      rw [hwords,readCertificate_encode]
    rw [read,decide_eq_true_eq]
    let zR := realVector z
    have castObj : ((primalValue P z:ℚ):ℝ) = primalValue R zR := by simp [R,zR,primalValue,realVector,Lax109476.RationalCertificates.toReal]
    have optval : ((primalValue P z:ℚ):ℝ) = ∑ i,fractionalValue (Interval.toReal v) (X zR) i :=
      by
      have hh := objective lo hi v A (X zR)
      rw [rep] at hh
      exact castObj.trans hh
    have tar : (target:ℝ) = ∑ i,fractionalValue (Interval.toReal v) (integralFractional A) i := by simp only [target,Rat.cast_sum,base]
    constructor
    · intro h y fy dom
      have py : PrimalFeasible R (flat y) := (feasible lo hi v A y).2 ⟨fy,fun i => (base i).le.trans (dom.1 i)⟩
      have gain := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => dom.1 i) (by
        obtain ⟨i,h⟩ := dom.2; exact ⟨i,Finset.mem_univ _,h⟩)
      have upper := ok.2 (flat y) py
      change primalValue R (flat y) ≤ primalValue R zR at upper
      rw [objective,←castObj] at upper
      have hs : (target:ℝ) < ((primalValue P z:ℚ):ℝ) := tar.trans_lt (gain.trans_le upper)
      exact (not_lt_of_ge ((Rat.cast_le (K := ℝ)).2 h)) hs
    · intro h
      have fz := (feasible lo hi v A (X zR)).1 ((rep zR).symm ▸ ok.1)
      have hweak (i) := (base i).symm.le.trans (fz.2 i)
      have heq (i) : fractionalValue (Interval.toReal v) (X zR) i ≤ fractionalValue (Interval.toReal v) (integralFractional A) i := by
        by_contra! hst
        exact h _ fz.1 ⟨hweak,i,hst⟩
      apply (Rat.cast_le (K := ℝ)).mp
      rw [optval,tar]
      exact Finset.sum_le_sum fun i _ => heq i

end FairDivision.FE.MixedManna.Interval.ParetoVerifier
