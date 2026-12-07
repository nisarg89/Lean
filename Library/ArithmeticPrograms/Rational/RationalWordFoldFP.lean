import ArithmeticPrograms.Rational.RationalWordOpsFP
import ArithmeticPrograms.WordPrograms.UniformLaxProgramFP

/-! Addition and multiplication over a queried sequence of reduced binary rational words. -/
set_option autoImplicit false
namespace FairDivision.Optimization.RationalWordFoldFP
open Complexity Complexity.Tactic.PolyTime RationalWordOpsFP RationalPostorderExpressions
open UniformLaxProgramFP BoundedLaxFieldsFP BooleanWordCodecsTM2
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding
abbrev W := List Bool
private def seed (mul : Bool) : ℚ := if mul then 1 else 0
private def tag (mul : Bool) : ℕ := if mul then 5 else 3
private def index (y : W) := (pairSnd y).length
private def row (mul : Bool) (entry : W → W) (y : W) :=
  block [0,0,0] ++ entry y ++ block [tag mul] ++ field (2*index y) ++ field (2*index y+1) ++ block [0,0,1]
private def source (mul : Bool) (k : W → ℕ) (entry : W → W) (z : W) :=
  block [0] ++ field (2*k z+1) ++ block [0,0,0] ++ rat (seed mul) ++ emit k (row mul entry) z
private noncomputable def evaluator : FiniteTM2.FiniteComputer
    (fun a : RationalPostorderRAM.TreeInput => encode (RationalPostorderRAM.words a))
    encode (fun a => encodeRational (a.1.eval a.2)) :=
  Classical.choice (PolytimeDomainTransport.finiteChangeOutput RationalPostorderRAM.finitePolytime (fun _ => rfl))
noncomputable def fold (mul : Bool) (k : W → ℕ) (entry : W → W) (z : W) :=
  FiniteNaturalWordFP.symbolRun evaluator (source mul k entry z)
theorem fold_fp (mul : Bool) {k : W→ℕ} {entry : W→W} (hk : UnaryFn k) (he : entry∈FP) : fold mul k entry∈FP := by
  have hi : UnaryFn index := UnaryFn.index
  have hj := (UnaryFn.const 2).mul hi
  have hr : row mul entry ∈ FP := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
      (constFn_mem_FP _) he) (constFn_mem_FP _)) (field_fp hj)) (field_fp (hj.add (UnaryFn.const 1)))) (constFn_mem_FP _)
  have hs : source mul k entry ∈ FP := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP _)
      (field_fp (((UnaryFn.const 2).mul hk).add (UnaryFn.const 1)))) (constFn_mem_FP _)) (constFn_mem_FP _)) (emit_fp hk hr)
  exact mem_FP_comp hs (FiniteNaturalWordFP.symbolRun_mem_FP evaluator)

private def tree (mul : Bool) (a : ℕ → ℚ) : ℕ → Expr
  | 0 => .literal (seed mul)
  | j+1 => if mul then .mul (tree mul a j) (.literal (a j)) else .add (tree mul a j) (.literal (a j))
private theorem size_tree (mul : Bool) (a : ℕ → ℚ) (j : ℕ) : (tree mul a j).size=2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => cases mul <;> simp_all [tree,Expr.size] <;> omega
private theorem eval_tree (mul : Bool) (a : ℕ → ℚ) (j : ℕ) :
    (tree mul a j).eval 0=if mul then ∏ i ∈ Finset.range j, a i else ∑ i ∈ Finset.range j, a i := by
  cases mul <;> induction j <;> simp_all [tree,Expr.eval,seed,Finset.prod_range_succ,Finset.sum_range_succ]
private theorem append (a b : List ℕ) : block a ++ block b=block (a++b) := by
  simp [block,encodeSymbols,encode,List.flatMap_append]
private theorem row_eq (mul : Bool) {entry : W → W} (z : W) (j : ℕ) (a : ℚ) (h : entry (child z j)=rat a) :
    row mul entry (child z j)=block (code [Instruction.literal a,if mul then .mul (2*j) (2*j+1) else .add (2*j) (2*j+1)]) := by
  rw [row,h]
  simp only [index,child,pairSnd_pair,List.length_replicate]
  change block _ ++ block _ ++ block _ ++ block _ ++ block _ ++ block _ = _
  simp only [append]
  cases mul <;> simp [tag,code,Instruction.words,List.append_assoc]
private theorem stream (mul : Bool) {entry : W→W} (z : W) (a : ℕ → ℚ) (k : ℕ)
    (h : ∀ i, i < k → entry (child z i)=rat (a i)) :
    block [0,0,0] ++ rat (seed mul) ++ (List.range k).flatMap (fun i => row mul entry (child z i))=
      block (code ((tree mul a k).instructions 0)) := by
  induction k with
  | zero => change block _ ++ block _ ++ []=block _; rw [List.append_nil,append]; rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc,ih (fun i hi => h i (by omega)),
      row_eq mul z k (a k) (h k (by omega)),append]
    congr 1
    cases mul <;> simp [tree,Expr.instructions,Expr.size,size_tree,code,List.flatMap_append,List.append_assoc]

theorem fold_exact (mul : Bool) {k : W → ℕ} {entry : W → W} (z : W) (a : ℕ → ℚ)
    (h : ∀ i, i < k z → entry (child z i)=rat (a i)) :
    fold mul k entry z=rat (if mul then ∏ i ∈ Finset.range (k z), a i else ∑ i ∈ Finset.range (k z), a i) := by
  let e:=tree mul a (k z)
  have serial : source mul k entry z=block (RationalPostorderRAM.words (e,0)) := by
    rw [source,List.append_assoc,List.append_assoc,←List.append_assoc (block [0,0,0])]
    rw [emit,stream mul z a (k z) h]
    change block _ ++ block _ ++ block _ = _
    simp only [append]
    simp only [RationalPostorderRAM.words,Expr.inputWords,inputWords,Expr.instructions_length,e,size_tree]
    rfl
  have hh := FiniteNaturalWordFP.symbolRun_agreement evaluator (e,0)
  rw [fold,serial]
  change FiniteNaturalWordFP.symbolRun evaluator (block (RationalPostorderRAM.words (e,0)))=_
  rw [show FiniteNaturalWordFP.symbolRun evaluator (block (RationalPostorderRAM.words (e,0)))=rat (e.eval 0) from hh]
  rw [show e.eval 0=_ from eval_tree mul a (k z)]
end FairDivision.Optimization.RationalWordFoldFP
