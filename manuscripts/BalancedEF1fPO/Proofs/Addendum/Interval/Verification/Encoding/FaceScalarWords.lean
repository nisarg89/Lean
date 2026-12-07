import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.FaceRowAddress
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput

/-! Binary coefficient readers on the actual unanchored weight and potential coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.Interval.FaceScalarWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP BoundedLaxFieldsFP FaceRowAddress
abbrev W := List Bool
noncomputable def value (q : W) (i g : ℕ) := ComparisonRawInput.entry (fun _=>q) (fun _=>i) (fun _=>g) []
noncomputable def row (q : W) (k t : ℕ) :=
  let n:=get 0 q
  cell n k t (value q (i n k) (g n k)) (value q (j n k) (g n k)) (rat 1) (rat 0) (run .sub)
noncomputable def total (q : W) (k : ℕ) :=
  let n:=get 0 q
  rowSum n k (value q (i n k) (g n k)) (value q (j n k) (g n k)) (rat 1) (run .sub)
theorem poly {q : W→W} {k t : W→ℕ} (hq : q∈FP) (hk : UnaryFn k) (ht : UnaryFn t) :
    (fun z=>row (q z) (k z) (t z))∈FP ∧ (fun z=>total (q z) (k z))∈FP := by
  have n:=(get_unary 0).comp hq
  have nn:=n.add n
  have n2:=n.mul n
  have rem:=(hk.sub nn).mod n2
  have gi:=(hk.sub nn).div n2
  have ii:=rem.div n
  have jj:=rem.mod n
  have vi:=ComparisonRawInput.entry_fp hq ii gi
  have vj:=ComparisonRawInput.entry_fp hq jj gi
  have coeff {a : W→ℕ} {v : W→W} (ha:UnaryFn a) (hv:v∈FP) := run_mem_FP .sub
    ((FPPred.eq ht ha).ite_mem_FP hv (constFn_mem_FP (rat 0)))
    ((FPPred.eq ht (n.add ha)).ite_mem_FP (constFn_mem_FP (rat 1)) (constFn_mem_FP (rat 0)))
  have on:=FPPred.lt hk nn
  exact ⟨on.ite_mem_FP ((FPPred.eq ht hk).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)) (run_mem_FP .sub (coeff ii vi) (coeff jj vj)),
    on.ite_mem_FP (constFn_mem_FP _) (run_mem_FP .sub vi vj)⟩
theorem exact_fields (a : DivisibleUniformRuntime.Input) (hm : 0<a.table.m) (k : Fin (width a.n a.table.m)) (t : Fin (a.n+a.n)) :
    row (ComparisonRawInput.raw a) k t=rat (FaceRegions.rows a.table.values k t) ∧
    total (ComparisonRawInput.raw a) k=rat (GridRowSums.total a.table.values k) := by
  let q:=ComparisonRawInput.raw a
  let v:=ComparisonRawInput.extend a
  have hn : get 0 q=a.n:=(ComparisonRawInput.dims a hm).1
  have hv (i : Fin a.n) (g : Fin a.table.m) : v i g=a.table.values i g:=by simp [v,ComparisonRawInput.extend,i.isLt,g.isLt]
  have read (i g : ℕ) : value q i g=rat (v i g):=ComparisonRawInput.entry_exact a hm _ _ _ [] rfl
  have rowEq:=FaceRowAddress.row a.table.values v hv k t
  have sumEq:=FaceRowAddress.total a.table.values v hv k
  change row q k t=_ ∧ total q k=_
  rw [←rowEq,←sumEq,row,total,hn,read,read]
  constructor
  · have map_if (P : Prop) [Decidable P] (a b : ℚ) : (if P then rat a else rat b)=rat (if P then a else b) := by split <;> rfl
    unfold cell
    dsimp only
    split <;> simp only [map_if,run_rat,Op.eval]
  · unfold rowSum
    split_ifs <;> simp [run_rat,Op.eval]
end FairDivision.FE.MixedManna.Interval.FaceScalarWords
