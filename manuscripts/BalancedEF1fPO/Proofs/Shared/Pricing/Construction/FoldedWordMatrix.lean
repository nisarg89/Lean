import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeIndices
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedNativeInput
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceEntries
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! A word-level polynomial-time routine for every actual cell of the folded LP constraint matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace FairDivision.FE.MixedManna.FoldedWordMatrix
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime FoldedPriceProgram FoldedNativeIndices
open RationalWordOpsFP FoldedNativeInput
abbrev W := List Bool
def ctx (z : W) := pairFst (pairFst z)
def row (z : W) := (pairSnd (pairFst z)).length
def col (z : W) := (pairSnd z).length
def fold (f : ℕ → ℕ → ℕ → ℕ) (z : W) :=
  choose (agents (ctx z)) (items (ctx z)) (depth (ctx z)) (row z) f
def kind := fold fun t _ _ => t
def a := fold fun _ i _ => i
def b := fold fun _ _ j => j

def formula {T : Type} (cn : ℚ → T) (mul sub : T → T → T) (M : T) (n m k t i j c : ℕ) : T :=
  let tr (s l : ℕ) := if c=l+(k+1)*s then cn 1 else cn 0
  let ep := if c=(n+m)*(k+1)+i then cn 1 else cn 0
  let twoM := mul (cn 2) M
  if t=0 then sub (mul (mul (cn (-2)) M) (tr i 0)) (mul twoM (tr (n+j) 0))
  else if t=1 then ep
  else if t=2 then sub (mul twoM (tr i 0)) ep
  else if t=3 then tr i j
  else if t=4 then sub (mul (cn 2) (tr i j)) (tr i (j+1))
  else sub (mul (cn (-2)) (tr i j)) (tr i (j+1))

noncomputable def word (z : W) := formula rat (run .mul) (run .sub) (radius (ctx z))
  (agents (ctx z)) (items (ctx z)) (depth (ctx z)) (kind z) (a z) (b z) (col z)

private theorem source_fp : ctx∈FP := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
private theorem rn : UnaryFn row := UnaryFn.index.comp Cobham.fstBlock_mem_FP
private theorem cn : UnaryFn col := UnaryFn.index
private theorem num : UnaryFn kind ∧ UnaryFn a ∧ UnaryFn b := by
  have hn := dimensions.1.comp source_fp
  have hm := dimensions.2.1.comp source_fp
  have hk := dimensions.2.2.comp source_fp
  exact ⟨choose_unary hn hm hk rn (fun c _ _ => c) (fun c _ _ _ _ => UnaryFn.const c),
    choose_unary hn hm hk rn (fun _ i _ => i) (fun _ _ _ ha _ => ha),
    choose_unary hn hm hk rn (fun _ _ j => j) (fun _ _ _ _ hb => hb)⟩

theorem word_fp : word∈FP  := by
  have hn := dimensions.1.comp source_fp
  have hm := dimensions.2.1.comp source_fp
  have hk := (dimensions.2.2.comp source_fp).add (UnaryFn.const 1)
  have hM := mem_FP_comp (g:=radius) source_fp coordinates.1
  let indicator (x : W → ℕ) (z : W) := if col z=x z then rat 1 else rat 0
  have flag {x : W → ℕ} (h : UnaryFn x) : indicator x∈FP :=
    (FPPred.eq cn h).ite_mem_FP (constFn_mem_FP _) (constFn_mem_FP _)
  have tr {s l : W → ℕ} (hs : UnaryFn s) (hl : UnaryFn l) := flag (hl.add (hk.mul hs))
  have ep := flag (((hn.add hm).mul hk).add num.2.1)
  have twoM := run_mem_FP .mul (constFn_mem_FP (rat 2)) hM
  have negM := run_mem_FP .mul (constFn_mem_FP (rat (-2))) hM
  have ai := tr num.2.1 (UnaryFn.const 0)
  have ag := tr (hn.add num.2.2) (UnaryFn.const 0)
  have tij := tr num.2.1 num.2.2
  have nxt := tr num.2.1 (num.2.2.add (UnaryFn.const 1))
  have eq (t : ℕ) := FPPred.eq num.1 (UnaryFn.const t)
  exact (eq 0).ite_mem_FP (run_mem_FP .sub (run_mem_FP .mul negM ai) (run_mem_FP .mul twoM ag))
    ((eq 1).ite_mem_FP ep ((eq 2).ite_mem_FP (run_mem_FP .sub (run_mem_FP .mul twoM ai) ep)
    ((eq 3).ite_mem_FP tij ((eq 4).ite_mem_FP (run_mem_FP .sub (run_mem_FP .mul (constFn_mem_FP (rat 2)) tij) nxt)
    (run_mem_FP .sub (run_mem_FP .mul (constFn_mem_FP (rat (-2))) tij) nxt)))))
theorem word_exact {n m k : ℕ} (M lam : ℚ) (v : Fin n → Fin m → ℚ) (w : Fin n → ℚ)
    (r : Row n m k) (j : Fin (columnCount n m k)) :
    word (UniformLaxProgramFP.child (UniformLaxProgramFP.child (source k M lam w v) (rowIndex n m k r).val) j.val) =
      rat ((program k v w M lam).A (rowIndex n m k r) j)  := by
  have pick (p : Prop) [Decidable p] (u v : ℚ) : (if p then rat u else rat v)=rat (if p then u else v) :=
    (apply_ite rat p u v).symm
  have form (nn mm kk t p q c : ℕ) :
      formula rat (run .mul) (run .sub) (rat M) nn mm kk t p q c =
      rat (formula id (·*·) (·-·) M nn mm kk t p q c) := by
    simp only [formula,id_eq,pick,run_rat,Op.eval]
  simp only [word,ctx,kind,a,b,fold,row,col,radius,agents,items,depth,payload,tail,
    UniformLaxProgramFP.child,FoldedNativeInput.source,pairFst_pair,pairSnd_pair,List.length_replicate,choose_typed,
    form,FoldedPriceEntries.matrix]
  congr 1
  have hit (p : Fin (columnCount n m k)) : FoldedPriceEntries.hit j p =
      (if j.val=p.val then 1 else 0) := by
    by_cases e : p=j
    · subst p; simp [FoldedPriceEntries.hit]
    · have ne : j.val≠p.val := fun eq => e (Fin.ext eq.symm)
      simp [FoldedPriceEntries.hit,e,ne]
  have ht (s : FieldIndex n m) (l : Fin (k+1)) : FoldedPriceEntries.tr j s l =
      (if j.val=l.val+(k+1)*s.val then 1 else 0) := hit _
  have he (i : Fin n) : FoldedPriceEntries.ep j i =
      (if j.val=(n+m)*(k+1)+i.val then 1 else 0) := hit _
  rcases r with ⟨i,g⟩ | (i | (i | (⟨s,l⟩ | (⟨s,l⟩ | ⟨s,l⟩))))
  all_goals simp [typed,formula,FoldedPriceEntries.entry,ht,he]
  all_goals clear pick form hit ht he
  all_goals ring_nf at *
  all_goals split_ifs <;> simp_all <;> try norm_num
end FairDivision.FE.MixedManna.FoldedWordMatrix
