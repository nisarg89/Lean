import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.SampleLPReply

/-! Constant-size row dispatch for the ordinary quota, tight quota and envy rows. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SampleRowAddress
def quota {α:Type*} (n m r:ℕ) (x gp gm ip im:ℕ→α) : α :=
  let z:=n*m
  if r<z then x r else if r<z+m then gp (r-z) else if r<z+m+m then gm (r-(z+m))
  else if r<z+m+m+n then ip (r-(z+m+m)) else im (r-(z+m+m+n))
def outer {α:Type*} (n m r:ℕ) (q t e:ℕ→α) : α :=
  let k:=SampleLPReply.qRows n m
  if r<k then q r else if r<k+k then t (r-k) else e (r-(k+k))
theorem quota_eq {α:Type*} {n m : ℕ} (r:QuotaRow n m) (x gp gm ip im:ℕ→α) :
    quota n m (SampleLPReply.qCode n m r) x gp gm ip im =
    match r with
    | .inl p=>x (finProdFinEquiv p)
    | .inr (.inl (.inl g))=>gp g
    | .inr (.inl (.inr g))=>gm g
    | .inr (.inr (.inl i))=>ip i
    | .inr (.inr (.inr i))=>im i := by
  rcases r with p | ((g|g)|(i|i))
  · change quota n m (finProdFinEquiv p).val _ _ _ _ _=_
    exact if_pos (finProdFinEquiv p).isLt
  · change quota n m (n*m+g.val) _ _ _ _ _=_
    have h:=g.isLt
    unfold quota
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  · change quota n m (n*m+(m+g.val)) _ _ _ _ _=_
    have h:=g.isLt
    unfold quota
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    congr 1 <;> omega
  · change quota n m (n*m+((m+m)+i.val)) _ _ _ _ _=_
    have h:=i.isLt
    unfold quota
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    congr 1 <;> omega
  · change quota n m (n*m+((m+m)+(n+i.val))) _ _ _ _ _=_
    have h:=i.isLt
    unfold quota
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    congr 1 <;> omega
theorem outer_eq {α:Type*} {n m:ℕ} (r:EFRow n m) (q t e:ℕ→α) :
    outer n m (SampleLPReply.rowCode n m r) q t e =
    match r with
    | .inl a=>q (SampleLPReply.qCode n m a)
    | .inr (.inl a)=>t (SampleLPReply.qCode n m a)
    | .inr (.inr ij)=>e (finProdFinEquiv ij) := by
  let k:=SampleLPReply.qRows n m
  rcases r with a | (a|ij)
  · change outer n m (SampleLPReply.qCode n m a).val _ _ _=_
    simp [outer,(SampleLPReply.qCode n m a).isLt]
  · change outer n m (k+(SampleLPReply.qCode n m a).val) _ _ _=_
    have h:=(SampleLPReply.qCode n m a).isLt
    simp (disch:=omega) [outer,k]
  · change outer n m (k+(k+(finProdFinEquiv ij).val)) _ _ _=_
    simp (disch:=omega) [outer,k]; congr 1 <;> omega
end FairDivision.FE.MixedManna.Interval.SampleRowAddress
