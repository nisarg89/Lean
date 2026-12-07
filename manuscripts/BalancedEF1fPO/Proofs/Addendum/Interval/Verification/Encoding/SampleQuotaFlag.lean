import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleRecipients
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.SampleRowAddress
import ArithmeticPrograms.Rational.RationalWordOrderFP

/-! The exact polynomial-time complementary-slackness mask at one signed face sample. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SampleQuotaFlag
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP BoundedLaxFieldsFP
abbrev W := List Bool
noncomputable def flag (s:W) (n m r:ℕ) : Prop :=
  SampleRowAddress.quota n m r
    (fun k=> ¬ RationalWordOrderFP.le (SampleRecipients.best (child s (k%m)))
      (SampleRecipients.score (fun _=>s) (fun _=>k/m) (fun _=>k%m) []))
    (fun _=>False) (fun _=>False)
    (fun i=>RationalWordOrderFP.positive (SampleRecipients.xi (fun _=>s) (fun _=>i) []))
    (fun i=> ¬ RationalWordOrderFP.nonneg (SampleRecipients.xi (fun _=>s) (fun _=>i) []))
theorem pred {s:W→W} {n m r:W→ℕ} (hs:s∈FP) (hn:UnaryFn n) (hm:UnaryFn m) (hr:UnaryFn r) :
    FPPred (fun z=>flag (s z) (n z) (m z) (r z)) := by
  have cond {c p t:W→Prop} [DecidablePred c] (hc:FPPred c) (hp:FPPred p) (ht:FPPred t) :
      FPPred (fun z=>if c z then p z else t z):=by
    apply ((hc.and hp).or (hc.not.and ht)).of_iff
    intro z;by_cases e:c z <;> simp [e]
  have x:=hn.mul hm
  have a:=x.add hm
  have b:=a.add hm
  have u:=b.add hn
  have gm:=hr.mod hm
  have jm:=hr.div hm
  have actual:=mem_FP_comp (mem_FP_pair hs gm.mem_FP) SampleRecipients.maxima.2
  have own:=(SampleRecipients.fields hs jm gm).2.2.2
  have no:=FPPred.const False
  have up:=(SampleRecipients.fields hs (hr.sub b) gm).2.1
  have low:=(SampleRecipients.fields hs (hr.sub u) gm).2.1
  refine cond (FPPred.lt hr x) (RationalWordOrderFP.le_pred actual own).not (cond (FPPred.lt hr a) no
    (cond (FPPred.lt hr b) no (cond (FPPred.lt hr u) (RationalWordOrderFP.positive_pred.comp up)
    (RationalWordOrderFP.nonneg_pred.comp low).not)))
theorem correct (a:DivisibleUniformRuntime.Input) (hm:0<a.table.m) (y:Fin (a.n+a.n+1)→ℚ)
    (r:QuotaRow a.n a.table.m) :
    flag (SampleRecipients.state a y) a.n a.table.m (SampleLPReply.qCode a.n a.table.m r) ↔
    r∈sampleMask a.table.values (SampleRecipients.β y) (SampleRecipients.ζ y) := by
  let S:=SampleRecipients.state a y
  let beta:=SampleRecipients.β y
  let price:=SampleRecipients.ζ y
  have pos (i:Fin a.n) : SampleRecipients.xi (fun _=>S) (fun _=>i.val) []=rat (price i):=by
    let g:Fin a.table.m:=⟨0,hm⟩
    exact (SampleRecipients.read (q:=fun _=>S) (i:=fun _=>i.val) (g:=fun _=>g.val) [] a hm y i g rfl rfl rfl).2.1
  simp only [flag,SampleRowAddress.quota_eq,sampleMask,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases r with ⟨i,g⟩|((g|g)|(i|i))
  · have dv:(finProdFinEquiv (i,g)).val/a.table.m=i.val:=by
      change (g.val+a.table.m*i.val)/a.table.m=i.val
      rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt g.isLt,Nat.zero_add]
    have md:(finProdFinEquiv (i,g)).val%a.table.m=g.val:=by
      change (g.val+a.table.m*i.val)%a.table.m=g.val
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g.isLt]
    obtain ⟨j,_,best,high⟩:=SampleRecipients.maximizes a hm y g
    have val:=(SampleRecipients.read (q:=fun _=>S) (i:=fun _=>i.val) (g:=fun _=>g.val) [] a hm y i g rfl rfl rfl).2.2.2
    dsimp only at best ⊢
    rw [dv,md,best,val,RationalWordOrderFP.le_exact,not_le]
    exact ⟨fun h=>⟨j,h⟩,fun ⟨k,h⟩=>h.trans_le (high k)⟩
  · rfl
  · rfl
  · change RationalWordOrderFP.positive (SampleRecipients.xi (fun _=>S) (fun _=>i.val) []) ↔ 0<price i
    rw [pos,RationalWordOrderFP.positive_exact]
  · change (¬ RationalWordOrderFP.nonneg (SampleRecipients.xi (fun _=>S) (fun _=>i.val) [])) ↔ price i<0
    rw [pos,RationalWordOrderFP.nonneg_exact,not_le]
end FairDivision.FE.MixedManna.Interval.SampleQuotaFlag
