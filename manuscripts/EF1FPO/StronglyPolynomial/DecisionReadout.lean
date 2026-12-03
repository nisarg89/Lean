import EF1FPO.StronglyPolynomial.DecisionAlgorithm
import EF1FPO.StronglyPolynomial.IndexShift

/-! Native strict verdict reads a runtime-selected product. The square is
compared with the floor factor already present in the original factor tape. -/
set_option autoImplicit false
namespace EF1FPO.DecisionReadout

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def block (products : ℕ) : Block := .seq (.op (.addrCopy 696 products)) <|
  .seq (IndexShift.block 696 [(698,550)]) <|
  .seq (.straight [.load 36 696,.mul 36 36 36,.load 38 610])
    (.branch (.scalarLT 36 38) (.op (.const 483 0)) (.op (.const 483 1)))

def fragment (products : ℕ) : Fragment := .ofBlock (block products)

theorem run (products : ℕ) (m : Mem) (P : ℚ → Prop) (safe : m.AllData P)
    (zero : P 0) (one : P 1)
    {I : Instance} {d : V5DecisionAlgorithm.Input I} {f : V5Localize.Factors I}
    {q : ℚ} {out : V5DecisionAlgorithm.Solution I}
    (matched : d.Matches f) (correct : V5DecisionAlgorithm.Correct d f q out)
    (i : I.Agent) (agent : m.index 550 = i.val)
    (product : m.data (m.index products+i.val) = out.products.get i)
    (factor : m.data (m.index 610) = V5DecisionAlgorithm.factors d .floor)
    (apart : m.index 610 ≠ 36)
    (wide : P ((out.products.get i)^2)) :
    ∃ t, (fragment products).Run P m (4*I.n+8) t ∧
      (t.data 483 = 1 ↔ V5Localize.Decision f i (q : ℝ)) ∧
      (t.data 483 = 0 ∨ t.data 483 = 1) ∧
      (∀ r, r ∉ ([36,38,483] : List ℕ) → t.data r = m.data r) ∧
      ∀ r, r ≠ 696 → r ≠ 698 → t.index r = m.index r := by
  let p := out.products.get i
  let a := m.putIndex 696 (m.index products)
  have copy : Block.Eval (Memory.AllData P) (.op (.addrCopy 696 products)) m 1 a :=
    .op_addrCopy _ _ _ safe safe
  have place : IndexShift.Layout 696 [(698,550)] := by
    refine ⟨by decide,?_⟩
    intro r hr
    have e : r = 550 := by simpa [IndexShift.sizes] using hr
    subst r
    decide
  obtain ⟨b, seek, bd, cursor, frame⟩ := IndexShift.block_run P 696 [(698,550)] a place copy.safe_end
  have dest : b.index 696 = m.index products+i.val := by simp [cursor,a,IndexShift.offset,agent]
  have scalar : b.data (b.index 696) = p := by rw [dest,bd]; exact product
  have ptr : b.index 610 = m.index 610 := by
    rw [frame 610 (by decide)]
    simp [a]
  have tick : IndexShift.cost a [(698,550)] = i.val*4+2 := by simp [IndexShift.cost,a,agent]
  let t₁ := b.putData 36 p
  let t₂ := t₁.putData 36 (p^2)
  let t₃ := t₂.putData 38 (V5DecisionAlgorithm.factors d .floor)
  have vp : P p := by
    change P (out.products.get i)
    rw [← product]
    exact safe _
  have hs₁ : t₁.AllData P := seek.safe_end.putData _ vp
  have hs₂ : t₂.AllData P := hs₁.putData _ wide
  have hs₃ : t₃.AllData P := hs₂.putData _ (factor ▸ safe _)
  have e₁ : Block.Eval (Memory.AllData P) (.op (.load 36 696)) b 1 t₁ := by
    simpa only [scalar,t₁] using Block.Eval.op_load b 36 696 seek.safe_end (seek.safe_end.putData _ (seek.safe_end _))
  have e₂ : Block.Eval (Memory.AllData P) (.op (.mul 36 36 36)) t₁ 1 t₂ := by
    have v : t₁.data 36*t₁.data 36 = p^2 := by simp [t₁,pow_two]
    simpa only [v,t₂] using Block.Eval.op_mul t₁ 36 36 36 hs₁ (v.symm ▸ hs₂)
  have e₃ : Block.Eval (Memory.AllData P) (.op (.load 38 610)) t₂ 1 t₃ := by
    have v : t₂.data (t₂.index 610) = V5DecisionAlgorithm.factors d .floor := by
      simp [t₂,t₁,ptr,apart,bd,a,factor]
    simpa only [v,t₃] using Block.Eval.op_load t₂ 38 610 hs₂ (hs₂.putData _ (hs₂ _))
  have floorEq : V5DecisionAlgorithm.factors d .floor = (V5DecisionAlgorithm.threshold d)^2 := by
    simp [V5DecisionAlgorithm.factors,V5DecisionAlgorithm.threshold,two_mul,pow_add,pow_two,mul_inv]
  have thresholdPos : 0 ≤ V5DecisionAlgorithm.threshold d := by
    apply inv_nonneg.mpr
    exact pow_nonneg ((by norm_num : (0:ℚ) ≤ 2).trans (le_max_left _ _)) _
  have productPos : 0 ≤ p := by
    rw [show p = out.products.get i from rfl, correct.product_eq]
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (V5DecisionAlgorithm.factors_pos d j).le
  have correctSquare : V5DecisionAlgorithm.factors d .floor ≤ p^2 ↔ V5Localize.Decision f i (q : ℝ) := by
    rw [floorEq, sq_le_sq₀ thresholdPos productPos, ← V5DecisionAlgorithm.readout_correct matched correct i]
    simp [V5DecisionAlgorithm.readout,p]
  have outRun : ∃ y k, k ≤ 3 ∧ Block.Eval (Memory.AllData P)
      (.branch (.scalarLT 36 38) (.op (.const 483 0)) (.op (.const 483 1))) t₃ k y ∧
      (y.data 483 = 1 ↔ V5Localize.Decision f i (q : ℝ)) ∧
      (y.data 483 = 0 ∨ y.data 483 = 1) ∧ y.index = t₃.index ∧
      ∀ r, r ≠ 483 → y.data r = t₃.data r := by
    by_cases h : p^2 < V5DecisionAlgorithm.factors d .floor
    · have neg : ¬ V5Localize.Decision f i (q : ℝ) := fun h' => (not_lt_of_ge (correctSquare.mpr h')) h
      have test : (Cond.scalarLT 36 38).test t₃ = true := by simp [Cond.test,t₃,t₂,h]
      exact ⟨_,3,le_rfl,.branchTrue test (.op_const _ _ _ hs₃ (hs₃.putData _ zero)),
        by simp [neg],Or.inl (Memory.putData_same _ _ _),rfl,fun _ hr => Memory.putData_ne _ hr _⟩
    · have yes : V5Localize.Decision f i (q : ℝ) := correctSquare.mp (le_of_not_gt h)
      have test : (Cond.scalarLT 36 38).test t₃ = false := by simp [Cond.test,t₃,t₂,h]
      exact ⟨_,2,by decide,.branchFalse test (.op_const _ _ _ hs₃ (hs₃.putData _ one)),
        by simp [yes],Or.inr (Memory.putData_same _ _ _),rfl,fun _ hr => Memory.putData_ne _ hr _⟩
  obtain ⟨t,k,time,branch,verb,range,ti,td⟩ := outRun
  have read : Block.Eval (Memory.AllData P)
      (.straight [.load 36 696,.mul 36 36 36,.load 38 610]) b 3 t₃ :=
    e₁.seq (e₂.seq (e₃.seq (.skip hs₃)))
  have execute : (fragment products).Run P m (1+(IndexShift.cost a [(698,550)]+(3+k))) t :=
    Fragment.Run.ofBlock (copy.seq (seek.seq (read.seq branch)))
  refine ⟨t, execute.mono (by rw [tick]; have h := i.isLt; omega),verb,range,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [td r hr.2.2]
    simp [t₃,t₂,t₁,hr.1,hr.2.1,bd,a]
  · intro r h₁ h₂
    rw [ti]
    change b.index r = m.index r
    rw [frame r (by simp [IndexShift.counters,h₁,h₂])]
    simp [a,h₁]

end EF1FPO.DecisionReadout
