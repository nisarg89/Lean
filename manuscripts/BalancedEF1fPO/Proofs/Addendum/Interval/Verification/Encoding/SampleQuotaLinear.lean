import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleRowAddress
import ArithmeticPrograms.Rational.RationalWordOpsFP
import Complexitylib.Classes.P.Unary

/-! The original quota rows of the physical fractional allocation LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SampleQuotaLinear
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
abbrev W := List Bool
def coeff (n m r c:ℕ) : W := SampleRowAddress.quota n m r
  (fun k=>if c=k then rat (-1) else rat 0)
  (fun g=>if c%m=g then rat 1 else rat 0) (fun g=>if c%m=g then rat (-1) else rat 0)
  (fun i=>if c/m=i then rat 1 else rat 0) (fun i=>if c/m=i then rat (-1) else rat 0)
noncomputable def rhs (lo hi:W) (n m r:ℕ) := SampleRowAddress.quota n m r
  (fun _=>rat 0) (fun _=>rat 1) (fun _=>rat (-1)) (fun _=>hi) (fun _=>run .sub (rat 0) lo)
theorem physical {lo hi:W→W} {n m r c:W→ℕ} (hl:lo∈FP) (hh:hi∈FP) (hn:UnaryFn n) (hm:UnaryFn m) (hr:UnaryFn r) (hc:UnaryFn c) :
    (fun z=>coeff (n z) (m z) (r z) (c z))∈FP ∧ (fun z=>rhs (lo z) (hi z) (n z) (m z) (r z))∈FP := by
  have x:=hn.mul hm
  have a:=x.add hm
  have b:=a.add hm
  have u:=b.add hn
  have z:=constFn_mem_FP (rat 0)
  have p:=constFn_mem_FP (rat 1)
  have q:=constFn_mem_FP (rat (-1))
  have cs:=(FPPred.eq hc hr).ite_mem_FP q z
  have g0:=(FPPred.eq (hc.mod hm) (hr.sub x)).ite_mem_FP p z
  have g1:=(FPPred.eq (hc.mod hm) (hr.sub a)).ite_mem_FP q z
  have i0:=(FPPred.eq (hc.div hm) (hr.sub b)).ite_mem_FP p z
  have i1:=(FPPred.eq (hc.div hm) (hr.sub u)).ite_mem_FP q z
  have c0:=FPPred.lt hr x
  have c1:=FPPred.lt hr a
  have c2:=FPPred.lt hr b
  have c3:=FPPred.lt hr u
  exact ⟨c0.ite_mem_FP cs (c1.ite_mem_FP g0 (c2.ite_mem_FP g1 (c3.ite_mem_FP i0 i1))),
    c0.ite_mem_FP z (c1.ite_mem_FP p (c2.ite_mem_FP q (c3.ite_mem_FP hh (run_mem_FP .sub z hl))))⟩
theorem correct {n m:ℕ} (lo hi:ℚ) (r:QuotaRow n m) (j:Fin n×Fin m) :
    coeff n m (SampleLPReply.qCode n m r) (finProdFinEquiv j)=rat (quotaCoeff r j) ∧
    rhs (rat lo) (rat hi) n m (SampleLPReply.qCode n m r)=rat (quotaRhs lo hi r) := by
  obtain ⟨i,g⟩:=j
  have hm:0 < m:=Nat.zero_lt_of_lt g.isLt
  have dv:(finProdFinEquiv (i,g)).val/m=i.val:=by
    change (g.val+m*i.val)/m=i.val
    rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt g.isLt,Nat.zero_add]
  have md:(finProdFinEquiv (i,g)).val%m=g.val:=by
    change (g.val+m*i.val)%m=g.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
  simp only [coeff,rhs,SampleRowAddress.quota_eq]
  rcases r with ⟨k,t⟩|((t|t)|(k|k))
  · have eqv:(finProdFinEquiv (i,g)).val=(finProdFinEquiv (k,t)).val ↔ i=k ∧ g=t:=by
      rw [←Fin.ext_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    simp only [eqv,quotaCoeff,quotaRhs]
    split_ifs <;> simp_all
  · simp only [md,quotaCoeff,quotaRhs,Fin.ext_iff];split_ifs <;> simp_all
  · simp only [md,quotaCoeff,quotaRhs,Fin.ext_iff];split_ifs <;> simp_all
  · simp only [dv,quotaCoeff,quotaRhs,Fin.ext_iff];split_ifs <;> simp_all
  · simp only [dv,quotaCoeff,quotaRhs,Fin.ext_iff,run_rat,Op.eval,zero_sub];split_ifs <;> simp_all
end FairDivision.FE.MixedManna.Interval.SampleQuotaLinear
