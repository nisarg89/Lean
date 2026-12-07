import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductValueBound
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# Counted maximum-magnitude scan of the product-scaled FE table

The common-denominator phase stores canonical integer rationals in
`fe.scaled`. Their numerator array consists of the absolute values of
the integer entries. This fixed IMP+ scan starts at one and obtains the
exact `rationalTableValueBound` used by the FE perturbation radius.
The array is a RAM array of supplied extent; no maximum is an input.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Compare one numerator magnitude with the running maximum. -/
def fixedAgentValueScanStep (a : String) : Com :=
  .seq
    (.ite (.lt (.var "value.max")
        (.get a (.var "value.i")))
      (.assign "value.max" (.get a (.var "value.i")))
      .skip)
    (.assign "value.i"
      (.add (.var "value.i") (.lit 1)))

/-- One fixed command scans exactly the live prefix. -/
def fixedAgentValueScan (a : String) : Com :=
  .seq (.assign "value.i" (.lit 0))
    (.while (.lt (.var "value.i") (.var "value.n"))
      (fixedAgentValueScanStep a))

/-- The current maximum is exactly the maximum over the scanned prefix. -/
def FixedAgentValueScanInvariant
    (a : String) (xs : List ℕ) (N : ℕ) (ρ : Env) : Prop :=
  ρ.arrs a = xs ∧
  ρ.vars "value.i" ≤ N ∧
  ρ.vars "value.n" = N ∧
  ρ.vars "value.max" = (xs.take (ρ.vars "value.i")).foldl max 1

/-- The body costs at most twelve IMP+ instructions, including the
comparison, optional assignment, and index increment. -/
theorem fixedAgentValueScanStep_spec
    (B N : ℕ) (a : String) (xs : List ℕ)
    (hOne : 1 < B) (hNB : N < B)
    (hN : N ≤ xs.length)
    (hWords : ∀ x ∈ xs, x < B) :
    Spec B
      (fun ρ => FixedAgentValueScanInvariant a xs N ρ ∧
        ρ.vars "value.i" < N)
      (fixedAgentValueScanStep a)
      (fun ρ τ =>
        FixedAgentValueScanInvariant a xs N τ ∧
        τ.vars "value.i" = ρ.vars "value.i" + 1)
      12 := by
  intro ρ ⟨⟨hArr, hLe, hCount, hMax⟩, hLt⟩
  let i := ρ.vars "value.i"
  let x := xs[i]
  have hi : i < xs.length := hLt.trans_le hN
  have hiB : i < B := hLt.trans hNB
  have hiNextB : i + 1 < B := by omega
  have hCell : (ρ.arrs a)[i]? = some x := by
    rw [hArr]
    simp [x]
  have hXB : x < B := hWords x (List.getElem_mem hi)
  have hIndex : (Expr.var "value.i").evalB B ρ = some i := by
    simpa only [i] using
      (evalB_var (B := B) (σ := ρ)
        (x := "value.i") hiB)
  have hGet : (Expr.get a (.var "value.i")).evalB B ρ =
      some x := evalB_get hIndex hCell hXB
  have hMaxB : ρ.vars "value.max" < B := by
    rw [hMax]
    have hPrefix : ∀ y ∈ xs.take i, y ≤ B - 1 := by
      intro y hy
      have hy' := hWords y (List.mem_of_mem_take hy)
      omega
    have h := fixedAgentFoldlMax_le (xs.take i) 1 (B - 1)
      (by omega) hPrefix
    change (xs.take i).foldl max 1 < B
    omega
  have hMaxEval : (Expr.var "value.max").evalB B ρ =
      some (ρ.vars "value.max") := evalB_var hMaxB
  have hCond :
      (Cond.lt (.var "value.max")
        (.get a (.var "value.i"))).evalB B ρ =
      some (decide (ρ.vars "value.max" < x)) :=
    evalB_condLt hMaxEval hGet
  have hNewMax :
      (xs.take (i + 1)).foldl max 1 =
        max (ρ.vars "value.max") x := by
    rw [List.take_succ_eq_append_getElem hi,
      List.foldl_append]
    simpa [hMax, i, x]
  by_cases hBetter : ρ.vars "value.max" < x
  · let υ := ρ.setVar "value.max" x
    have hrSet : Run B
        (.assign "value.max" (.get a (.var "value.i")))
        ρ υ 3 := by
      simpa [υ, Expr.size] using Run.assign hGet
    have hrBranch : Run B
        (.ite (.lt (.var "value.max")
            (.get a (.var "value.i")))
          (.assign "value.max" (.get a (.var "value.i")))
          .skip) ρ υ 8 := by
      exact Run.ite_true (d := .skip)
        (by simpa [hBetter] using hCond) hrSet
    have hiυ : υ.vars "value.i" = i := by
      simp [υ, Env.setVar, i]
    have hNextEval :
        (Expr.add (.var "value.i") (.lit 1)).evalB B υ =
          some (i + 1) := by
      have hvar : (Expr.var "value.i").evalB B υ = some i := by
        simpa only [hiυ] using
          (evalB_var (B := B) (σ := υ)
            (x := "value.i") (hiυ ▸ hiB))
      simpa [Bop.apply_add] using
        (evalB_bin (op := .add) hvar (evalB_lit hOne) hiNextB)
    let τ := υ.setVar "value.i" (i + 1)
    have hrInc : Run B
        (.assign "value.i"
          (.add (.var "value.i") (.lit 1))) υ τ 4 := by
      simpa [τ, Expr.size] using Run.assign hNextEval
    have hRun : Run B (fixedAgentValueScanStep a) ρ τ 12 := by
      simpa [fixedAgentValueScanStep] using hrBranch.seq hrInc
    refine ⟨τ, hRun, ?_, by simp [τ, υ, i, Env.setVar]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, υ] using hArr
    · simp [τ, υ, i, Env.setVar]
      omega
    · simpa [τ, υ, Env.setVar] using hCount
    · have hIndexτ : τ.vars "value.i" = i + 1 := by
        simp [τ, Env.setVar]
      rw [hIndexτ, hNewMax, max_eq_right hBetter.le]
      simp [τ, υ, Env.setVar]
  · have hNot : x ≤ ρ.vars "value.max" := by omega
    have hrSkip : Run B Com.skip ρ ρ 1 := Run.skip
    have hrBranch : Run B
        (.ite (.lt (.var "value.max")
            (.get a (.var "value.i")))
          (.assign "value.max" (.get a (.var "value.i")))
          .skip) ρ ρ 6 := by
      exact Run.ite_false
        (c := .assign "value.max" (.get a (.var "value.i")))
        (by simpa [hBetter] using hCond) hrSkip
    have hNextEval :
        (Expr.add (.var "value.i") (.lit 1)).evalB B ρ =
          some (i + 1) := by
      simpa [Bop.apply_add] using
        (evalB_bin (op := .add) hIndex (evalB_lit hOne) hiNextB)
    let τ := ρ.setVar "value.i" (i + 1)
    have hrInc : Run B
        (.assign "value.i"
          (.add (.var "value.i") (.lit 1))) ρ τ 4 := by
      simpa [τ, Expr.size] using Run.assign hNextEval
    have hRun : Run B (fixedAgentValueScanStep a) ρ τ 12 := by
      have h := hrBranch.seq hrInc
      simpa [fixedAgentValueScanStep] using h.mono (by omega)
    refine ⟨τ, hRun, ?_, by simp [τ, i, Env.setVar]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ] using hArr
    · simp [τ, i, Env.setVar]
      omega
    · simpa [τ, Env.setVar] using hCount
    · have hIndexτ : τ.vars "value.i" = i + 1 := by
        simp [τ, Env.setVar]
      rw [hIndexτ, hNewMax, max_eq_left hNot]
      simp [τ, Env.setVar]

/-- The full value scan costs at most `16*N+6` instructions. -/
theorem fixedAgentValueScan_spec
    (B N : ℕ) (a : String) (xs : List ℕ)
    (hOne : 1 < B) (hNB : N < B)
    (hN : N ≤ xs.length)
    (hWords : ∀ x ∈ xs, x < B) :
    Spec B
      (fun σ => σ.arrs a = xs ∧
        σ.vars "value.n" = N ∧
        σ.vars "value.max" = 1)
      (fixedAgentValueScan a)
      (fun σ τ =>
        τ.vars "value.max" = (xs.take N).foldl max 1 ∧
        τ.vars "value.n" = N ∧
        τ.arrs = σ.arrs)
      (16 * N + 6) := by
  let I := FixedAgentValueScanInvariant a xs N
  have hStep := fixedAgentValueScanStep_spec
    B N a xs hOne hNB hN hWords
  have hLoop := Spec.forRangeZero
    "value.i" "value.n" I N 12 hNB
    (fun _ h => h.2.1) (fun _ h => h.2.2.1) hStep
  intro σ ⟨hArr, hCount, hMax⟩
  have hInitial : I (σ.setVar "value.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hArr
    · simp
    · simpa using hCount
    · simpa using hMax
  obtain ⟨τ, hr, hInv, hIndex⟩ := hLoop σ hInitial
  refine ⟨τ, hr, ?_, hInv.2.2.1, ?_⟩
  · simpa [hIndex] using hInv.2.2.2
  · exact hr.frame_arrs_eqOn (by
      simp only [fixedAgentValueScan, fixedAgentValueScanStep,
        Com.warrs, List.append_nil])

end FairDivision.FE
