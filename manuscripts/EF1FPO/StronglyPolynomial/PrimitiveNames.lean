import EF1FPO.StronglyPolynomial.NativeExactReadout
import EF1FPO.StronglyPolynomial.GridGainsRAM
import Mathlib.Logic.Equiv.Fin.Basic

/-! Proof names for the rival-first contiguous primitive arrays used by both
native solvers. The two extra grid slots are unit factors. -/

set_option autoImplicit false

namespace EF1FPO.NativePrimitiveNames

open V5DecisionSystem (Primitive)
open V5NativeExactReadout (Names reindex reindexExpr)

abbrev Rival (I : Instance) := I.Agent × I.Agent × I.Good

def gainCount (I : Instance) : ℕ := I.n*I.n*I.m

def strictCount (I : Instance) : ℕ := 2+gainCount I

def levelCount (I : Instance) : ℕ := I.n*V5GridLevelsRAM.span I.n

def gridCount (I : Instance) : ℕ := 2+(levelCount I+gainCount I)

private def gains (I : Instance) : Rival I ≃ Fin (gainCount I) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

private def strictSlots (I : Instance) : (Fin 2 ⊕ Rival I) ≃ Fin (strictCount I) :=
  (Equiv.sumCongr (Equiv.refl _) (gains I)).trans finSumFinEquiv

def strictIndex {I : Instance} : Primitive I → Fin (strictCount I)
  | .floor => strictSlots I (.inl 0)
  | .ceiling => strictSlots I (.inl 1)
  | .gain i j g => strictSlots I (.inr (i,j,g))

def strictName (I : Instance) (k : Fin (strictCount I)) : Option (Primitive I) :=
  match (strictSlots I).symm k with
  | .inl c => if c = 0 then some .floor else some .ceiling
  | .inr (i,j,g) => some (.gain i j g)

@[simp] theorem strictName_index {I : Instance} (k : Primitive I) : strictName I (strictIndex k) = some k := by
  cases k <;> simp [strictName,strictIndex]

def strictNames (I : Instance) : Names (strictCount I) (Primitive I) :=
  Names.ofPartial strictIndex (strictName I) .floor strictName_index

@[simp] theorem strict_floor (I : Instance) : ((strictIndex (.floor : Primitive I)).val) = 0 := rfl

@[simp] theorem strict_ceiling (I : Instance) : ((strictIndex (.ceiling : Primitive I)).val) = 1 := rfl

theorem strict_gain (I : Instance) (i j : I.Agent) (g : I.Good) :
    (strictIndex (.gain i j g)).val = 2+V5GridGainsRAM.offset I (i,j,g) := by
  change 2 + (g.val + I.m * (j.val + I.n * i.val)) = 2 + ((i.val*I.n+j.val)*I.m+g.val)
  ac_rfl

private def gridSlots (I : Instance) : (Fin 2 ⊕ V5Grid.Solver.Primitive I) ≃ Fin (gridCount I) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv (gains I)).trans finSumFinEquiv)).trans finSumFinEquiv

def gridIndex {I : Instance} (p : V5Grid.Solver.Primitive I) : Fin (gridCount I) :=
  gridSlots I (.inr p)

def gridName (I : Instance) (k : Fin (gridCount I)) : Option (V5Grid.Solver.Primitive I) :=
  ((gridSlots I).symm k).getRight?

@[simp] theorem gridName_index {I : Instance} (k : V5Grid.Solver.Primitive I) :
    gridName I (gridIndex k) = some k := by
  simp [gridName,gridIndex]

def gridDummy (I : Instance) (k : Fin 2) : Fin (gridCount I) := gridSlots I (.inl k)

@[simp] theorem gridDummy_val (I : Instance) (k : Fin 2) : (gridDummy I k).val = k.val := rfl

@[simp] theorem gridName_dummy (I : Instance) (k : Fin 2) : gridName I (gridDummy I k) = none := by
  simp [gridName,gridDummy]

def gridNames (I : Instance) : Names (gridCount I) (V5Grid.Solver.Primitive I) :=
  Names.ofPartial gridIndex (gridName I) (.inl (⟨0,I.hn⟩,0)) gridName_index

theorem grid_level (I : Instance) (i : I.Agent) (j : V5Grid.Index I.n) :
    (gridIndex (.inl (i,j))).val = 2+i.val*V5GridLevelsRAM.span I.n+j.val := by
  change 2+(j.val+V5GridLevelsRAM.span I.n*i.val) = _
  ac_rfl

theorem grid_gain (I : Instance) (i j : I.Agent) (g : I.Good) :
    (gridIndex (.inr (i,j,g))).val = 2+levelCount I+V5GridGainsRAM.offset I (i,j,g) := by
  change 2+(levelCount I+(g.val+I.m*(j.val+I.n*i.val))) =
    2+levelCount I+((i.val*I.n+j.val)*I.m+g.val)
  ac_rfl

def gridFactors (I : Instance) (b : I.Agent → ℚ) (p : ℚ) : Fin (gridCount I) → ℚ :=
  fun k => ((gridName I k).map (V5Grid.Solver.primitiveValue I b p)).getD 1

@[simp] theorem gridFactors_index (I : Instance) (b : I.Agent → ℚ) (p : ℚ)
    (k : V5Grid.Solver.Primitive I) : gridFactors I b p (gridIndex k) = V5Grid.Solver.primitiveValue I b p k := by
  simp [gridFactors]

@[simp] theorem gridFactors_dummy (I : Instance) (b : I.Agent → ℚ) (p : ℚ) (k : Fin 2) :
    gridFactors I b p (gridDummy I k) = 1 := by
  simp [gridFactors]

theorem gridCases (I : Instance) (k : Fin (gridCount I)) :
    (∃ d : Fin 2, k = gridDummy I d) ∨ ∃ p : V5Grid.Solver.Primitive I, k = gridIndex p := by
  have back := ((gridSlots I).apply_symm_apply k).symm
  cases h : (gridSlots I).symm k with
  | inl d => exact .inl ⟨d, by simpa only [h, gridDummy] using back⟩
  | inr p => exact .inr ⟨p, by simpa only [h, gridIndex] using back⟩

theorem strictCases (I : Instance) (k : Fin (strictCount I)) :
    k = strictIndex (.floor : V5DecisionSystem.Primitive I) ∨
    k = strictIndex (.ceiling : V5DecisionSystem.Primitive I) ∨
    ∃ i j g, k = strictIndex (.gain i j g : V5DecisionSystem.Primitive I) := by
  have back := ((strictSlots I).apply_symm_apply k).symm
  cases h : (strictSlots I).symm k with
  | inl d =>
    have value : k = (strictSlots I) (.inl d) := by simpa only [h] using back
    by_cases h0 : d = 0
    · exact .inl (by simpa only [h0,strictIndex] using value)
    · have h1 : d = 1 := by
        apply Fin.ext
        have hi := d.isLt
        have hz : d.val ≠ 0 := fun e => h0 (Fin.ext e)
        change d.val = 1
        omega
      exact .inr (.inl (by simpa only [h1,strictIndex] using value))
  | inr t =>
    rcases t with ⟨i,j,g⟩
    exact .inr (.inr ⟨i,j,g,by simpa only [h, strictIndex] using back⟩)


theorem reindex_eval_at {ι κ A : Type*} [LinearOrder A] [Add A] {D : ℕ} (names : Names D κ)
    (G : V5Trial.System ι κ) (r : Fin D → A) (c : κ → A)
    (hr : ∀ k, r (names.index k) = c k) (x : ι → A) (i : ι) :
    (reindex names G).eval r x i = G.eval c x i := by
  have h (e : V5Trial.Expr ι κ) : (reindexExpr names e).eval r x = e.eval c x := by
    induction e with
    | leaf l => cases l.target <;> simp [reindexExpr,V5Trial.Expr.eval,V5Trial.Leaf.eval,hr, *]
    | min a b h₁ h₂ => simp [reindexExpr,V5Trial.Expr.eval,h₁,h₂]
    | max a b h₁ h₂ => simp [reindexExpr,V5Trial.Expr.eval,h₁,h₂]
  simp [V5Trial.System.eval,V5Trial.System.expr,reindex,V5Trial.Expr.eval,V5Trial.Leaf.eval,hr,h]

theorem reindex_greatest_at {ι κ : Type*} {D : ℕ} (names : Names D κ) (G : V5Trial.System ι κ)
    (r : Fin D → ℝ) (c : κ → ℝ) (hr : ∀ k, r (names.index k) = c k) (x : ι → ℝ) :
    (reindex names G).Greatest r x ↔ G.Greatest c x := by
  simp only [V5Trial.System.Greatest,V5Trial.System.Feasible,Pi.le_def,reindex_eval_at names G r c hr]

theorem grid_solution (I : Instance) (b : I.Agent → ℚ) (p : ℚ) (hb : ∀ i, 0 < b i) (hp : 1 ≤ p)
    (out : V5Exact.Output I.n (gridCount I))
    (correct : V5Exact.Correct (reindex (gridNames I) (V5Grid.Solver.system I b p)) (gridFactors I b p) out) :
    IsGreatest {w | V5Grid.PoweredPostfixed I b p w} (fun i => (out.products i : ℝ)) := by
  let y := V5SolverLimit.pathSums out.paths (V5SignSearch.logs (gridFactors I b p))
  have hr (k : V5Grid.Solver.Primitive I) :
      V5SignSearch.logs (gridFactors I b p) ((gridNames I).index k) = V5Grid.Solver.logCosts I b p k := by
    change Real.log ((gridFactors I b p (gridIndex k) : ℚ) : ℝ) = _
    rw [gridFactors_index]
    rfl
  have hg : (V5Grid.Solver.system I b p).Greatest (V5Grid.Solver.logCosts I b p) y :=
    (reindex_greatest_at (gridNames I) _ _ _ hr _).mp correct.greatest
  have he : (fun i => Real.exp (y i)) = fun i => (out.products i : ℝ) := funext correct.exp_eq
  simpa only [he] using V5Grid.Solver.trialGreatest I b p hb hp y hg

end EF1FPO.NativePrimitiveNames
