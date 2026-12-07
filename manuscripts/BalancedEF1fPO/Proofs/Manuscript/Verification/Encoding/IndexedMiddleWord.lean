import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Rows.ComparisonRawInput
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonCellFormula
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.Comparison.Rows.ComparisonGridDecoder

/-! Complete native arithmetic for an indexed row and column of the fractional face-sampling system. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.IndexedMiddleWord
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime BoundedLaxFieldsFP RationalWordOpsFP
open ComparisonGridDecoder ComparisonGridIndex
abbrev Word := List Bool
variable (src : Word→Word) (k s j : Word→ℕ)
def kind (n r : ℕ) := decode n r (fun k i j g b=>k)
def left (n r : ℕ) := decode n r (fun k i j g b=>i)
def right (n r : ℕ) := decode n r (fun k i j g b=>j)
def item (n r : ℕ) := decode n r (fun k i j g b=>g)
def flag (n r : ℕ) := decode n r (fun k i j g b=>b)
def ck (n j : ℕ) := decodeCol n j (fun t _=>t)
def ci (n j : ℕ) := decodeCol n j (fun _ i=>i)
noncomputable def coeff (z : Word) :=
  let n:=get 0 (src z); let r:=k z
  ComparisonCellFormula.coeff rat (run .sub) (kind n r) (left n r) (right n r) (flag n r) (s z)
    (ck n (j z)) (ci n (j z)) (ComparisonRawInput.entry src (fun w=>left (get 0 (src w)) (k w)) (fun w=>item (get 0 (src w)) (k w)) z)
    (ComparisonRawInput.entry src (fun w=>right (get 0 (src w)) (k w)) (fun w=>item (get 0 (src w)) (k w)) z)
noncomputable def rhs (z : Word) :=
  let n:=get 0 (src z); let r:=k z
  ComparisonCellFormula.bound rat (run .sub) (kind n r) (left n r) (right n r) (flag n r) (s z) (ComparisonRawInput.radiusWord (src z))
noncomputable def low (z : Word) :=
  if ck (get 0 (src z)) (j z)=1 then run .sub (rat 0) (ComparisonRawInput.radiusWord (src z)) else rat 0
noncomputable def width (z : Word) :=
  if ck (get 0 (src z)) (j z)=1 then run .add (ComparisonRawInput.radiusWord (src z)) (ComparisonRawInput.radiusWord (src z)) else rat 1
theorem fp (hq : src∈FP) (hk : UnaryFn k) (hs : UnaryFn s) (hj : UnaryFn j) :
    coeff src k s j∈FP ∧ rhs src k s∈FP ∧ low src j∈FP ∧ width src j∈FP := by
  have hn := (get_unary 0).comp hq
  have hkind : UnaryFn (fun z=>kind (get 0 (src z)) (k z)) := row_unary hn hk (fun k i j g b=>k) (fun t i j g b hi hj hg hb=>UnaryFn.const t)
  have hleft : UnaryFn (fun z=>left (get 0 (src z)) (k z)) := row_unary hn hk (fun k i j g b=>i) (fun t i j g b hi hj hg hb=>hi)
  have hright : UnaryFn (fun z=>right (get 0 (src z)) (k z)) := row_unary hn hk (fun k i j g b=>j) (fun t i j g b hi hj hg hb=>hj)
  have hitem : UnaryFn (fun z=>item (get 0 (src z)) (k z)) := row_unary hn hk (fun k i j g b=>g) (fun t i j g b hi hj hg hb=>hg)
  have hflag : UnaryFn (fun z=>flag (get 0 (src z)) (k z)) := row_unary hn hk (fun k i j g b=>b) (fun t i j g b hi hj hg hb=>hb)
  have hck : UnaryFn (fun z=>ck (get 0 (src z)) (j z)) := col_unary hn hj _ (fun t _ _=>UnaryFn.const t)
  have hci : UnaryFn (fun z=>ci (get 0 (src z)) (j z)) := col_unary hn hj _ (fun _ _ h=>h)
  have rad := mem_FP_comp hq ComparisonRawInput.radius_fp
  have test := FPPred.eq hck (UnaryFn.const 1)
  exact ⟨ComparisonCellFormula.coeff_fp hkind hleft hright hflag hs hck hci
      (ComparisonRawInput.entry_fp hq hleft hitem) (ComparisonRawInput.entry_fp hq hright hitem),
    ComparisonCellFormula.bound_fp hkind hleft hright hflag hs rad,
    test.ite_mem_FP (run_mem_FP .sub (constFn_mem_FP _) rad) (constFn_mem_FP _),
    test.ite_mem_FP (run_mem_FP .add rad rad) (constFn_mem_FP _)⟩
def instanceOf {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) : DivisibleUniformRuntime.Input := ⟨p+1,by omega,a⟩
theorem exact_words {p : ℕ} (a : DivisibleFixedAgentSeedTM2.Input (p+1)) (hm : 0<a.m) (z : Word)
    (q : src z=ComparisonRawInput.raw (instanceOf a)) (r : Fin (rows (p+1) a.m)) (d : Fin 3) (t : Fin (cols p))
    (hk : k z=r.val) (hs : s z=d.val) (hj : j z=t.val) :
    let A:=ComparisonFaceGrid.row a.values 0 (row (p+1) a.m r) (BoxedTernarySamples.sign d)
    let R:=ComparisonRawInput.R (instanceOf a)
    coeff src k s j z=rat (A (column p t)) ∧
    rhs src k s z=rat (ComparisonShiftedRhs.rhs (0:Fin (p+1)) R (BoxedTernarySamples.sign d) (row (p+1) a.m r)) ∧
    low src j z=rat (comparisonMarginLower 0 R (column p t)) ∧
    width src j z=rat (comparisonMarginUpper 0 R (column p t)-comparisonMarginLower 0 R (column p t)) := by
  let I := instanceOf a
  let row' := row (p+1) a.m r
  let col' := column p t
  have hn : get 0 (src z)=p+1 := q ▸ (ComparisonRawInput.dims I hm).1
  have rad : ComparisonRawInput.radiusWord (src z)=rat (ComparisonRawInput.R I) := q ▸ ComparisonRawInput.radius_exact I
  have hv (i : Fin (p+1)) (g : Fin a.m) : ComparisonRawInput.extend I i g=a.values i g := by
    simp [ComparisonRawInput.extend,I,instanceOf,i.isLt,g.isLt]
  have hd (f : Selector) : decode (p+1) r f=typed f row' := row_exact r f
  have hkind : kind (p+1) r = (ComparisonCellFormula.fields row').1 := by
    rw [kind,hd]; rcases row' with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩ <;> rfl
  have hleft : left (p+1) r = (ComparisonCellFormula.fields row').2.1 := by
    rw [left,hd]; rcases row' with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩ <;> rfl
  have hright : right (p+1) r = (ComparisonCellFormula.fields row').2.2.1 := by
    rw [right,hd]; rcases row' with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩ <;> rfl
  have hitem : item (p+1) r = (ComparisonCellFormula.fields row').2.2.2.1 := by
    rw [item,hd]; rcases row' with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩ <;> rfl
  have hflag : flag (p+1) r = (ComparisonCellFormula.fields row').2.2.2.2 := by
    rw [flag,hd]; rcases row' with (i|b) | ⟨⟨g,⟨⟨i,j⟩,h⟩⟩,b⟩ <;> rfl
  have hck : ck (p+1) t=(ComparisonCellFormula.columns col').1 := by
    rw [ck,col_exact]; change typedCol _ col'= _; rcases col' with (i|i) | u <;> rfl
  have hci : ci (p+1) t=(ComparisonCellFormula.columns col').2 := by
    rw [ci,col_exact]; change typedCol _ col'= _; rcases col' with (i|i) | u <;> rfl
  dsimp only
  constructor
  · unfold coeff
    simp only [ComparisonRawInput.entry_exact I hm _ _ _ z q,hn,hk,hs,hj,hkind,hleft,hright,hitem,hflag,hck,hci]
    exact ComparisonCellFormula.coeff_exact a.values (ComparisonRawInput.extend I) hv row' d col'
  constructor
  · unfold rhs
    simp only [hn,hk,hs,hkind,hleft,hright,hflag,rad]
    exact ComparisonCellFormula.bound_exact (ComparisonRawInput.R I) row' d
  · change low src j z=rat (comparisonMarginLower 0 (ComparisonRawInput.R I) col') ∧
      width src j z=rat (comparisonMarginUpper 0 (ComparisonRawInput.R I) col'-comparisonMarginLower 0 (ComparisonRawInput.R I) col')
    simp only [low,width,hn,hj,hck,rad]
    rcases col' with (i|i) | u <;>
      simp [ComparisonCellFormula.columns,comparisonMarginLower,comparisonMarginUpper,run_rat,Op.eval]
end FairDivision.FE.MixedManna.IndexedMiddleWord
