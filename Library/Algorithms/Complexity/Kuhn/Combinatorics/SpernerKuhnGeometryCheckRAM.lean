import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCoordinateRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationCheckRAM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Raw partial-vertex and barycentric-mass checks

The cell-validity pass evaluates the actual two-lookup simple-root formula
at every vertex/coordinate pair and rejects a truncated subtraction. The
second pass adds the actual natural base fields. Neither execution theorem
assumes that these arrays form a geometric cell.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnGeometryCheckRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open SpernerKuhnCoordinateRAM

/-- The subtraction in the raw coordinate evaluator does not truncate. -/
def Safe (base inverse : List ℕ) (k i : ℕ) : Prop :=
  negativeFlag inverse k i ≤ base[i]! + positiveFlag inverse k i

instance (base inverse : List ℕ) (k i : ℕ) : Decidable (Safe base inverse k i) := by
  unfold Safe
  infer_instance

private theorem all_lt_succ (P : ℕ → Prop) (k : ℕ) :
    (∀ j < k + 1, P j) ↔ (∀ j < k, P j) ∧ P k := by
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h,hk⟩ j hj
    by_cases heq : j = k
    · simpa [heq] using hk
    · exact h j (by omega)

/-- One exact coordinate check, followed by the inner counter increment. -/
def coordinateStep : Com :=
  .seq SpernerKuhnCoordinateRAM.program
    (.seq (.ite (.eq (.var "kuhn.nonnegative") (.lit 0))
      (.assign "kuhn.cellValid" (.lit 0)) .skip)
      (.assign "kuhn.coordinate" (.add (.var "kuhn.coordinate") (.lit 1))))

def coordinates : Com :=
  .seq (.assign "kuhn.coordinate" (.lit 0))
    (.while (.lt (.var "kuhn.coordinate") (.var "kuhn.vertexCount")) coordinateStep)

private def CoordinateInvariant (base inverse : List ℕ) (d k : ℕ)
    (G : Prop) [Decidable G] (σ : Env) : Prop :=
  σ.arrs "kuhn.base" = base ∧ σ.arrs "kuhn.inverse" = inverse ∧
    σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.vertex" = k ∧
    σ.vars "kuhn.vertexCount" = d + 1 ∧ σ.vars "kuhn.coordinate" ≤ d + 1 ∧
    σ.vars "kuhn.cellValid" =
      (if G ∧ ∀ i < σ.vars "kuhn.coordinate", Safe base inverse k i then 1 else 0)

private theorem coordinateStep_spec (base inverse : List ℕ) (d k H B : ℕ)
    (G : Prop) [Decidable G]
    (hb : base.length = d + 1) (hp : inverse.length = d) (hk : k ≤ d)
    (hvalues : ∀ x ∈ base, x ≤ H) (hinv : ∀ x ∈ inverse, x < d)
    (hB : d + H + 8 < B) :
    Spec B (fun σ => CoordinateInvariant base inverse d k G σ ∧
      σ.vars "kuhn.coordinate" < d + 1)
      coordinateStep
      (fun σ τ => CoordinateInvariant base inverse d k G τ ∧
        τ.vars "kuhn.coordinate" = σ.vars "kuhn.coordinate" + 1) 112 := by
  intro σ ⟨hI, hlt⟩
  let i := σ.vars "kuhn.coordinate"
  have hiBound : i < d + 1 := hlt
  obtain ⟨ρ, hr, _, hnonnegative, harr, hin, hout⟩ :=
    SpernerKuhnCoordinateRAM.program_spec base inverse d k i H B hb hp hk
      (by omega) hvalues hinv hB σ ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, rfl⟩
  have hflagρ : ρ.vars "kuhn.cellValid" =
      (if G ∧ ∀ j < i, Safe base inverse k j then 1 else 0) := by
    rw [hr.frame_var _ (by decide)]
    exact hI.2.2.2.2.2.2
  have hiρ : ρ.vars "kuhn.coordinate" = i := hr.frame_var _ (by decide)
  change ρ.vars "kuhn.nonnegative" = (if Safe base inverse k i then 1 else 0)
    at hnonnegative
  have hnonnegativeB : ρ.vars "kuhn.nonnegative" < B := by
    rw [hnonnegative]
    split_ifs <;> omega
  have hTest := evalB_condEq
    (evalB_var (B := B) (σ := ρ) (x := "kuhn.nonnegative") hnonnegativeB)
    (evalB_lit (B := B) (σ := ρ) (by omega : 0 < B))
  have hcheck : ∃ υ, Run B
      (.ite (.eq (.var "kuhn.nonnegative") (.lit 0))
        (.assign "kuhn.cellValid" (.lit 0)) .skip) ρ υ 6 ∧
      υ.vars "kuhn.cellValid" =
        (if G ∧ ∀ j < i + 1, Safe base inverse k j then 1 else 0) := by
    by_cases hSafe : Safe base inverse k i
    · have hgood : ρ.vars "kuhn.nonnegative" = 1 := by
        simpa only [if_pos hSafe] using hnonnegative
      refine ⟨ρ, (Run.ite_false (by simpa only [hgood,show ((1:ℕ)==0)=false by decide] using hTest)
        Run.skip).mono (K' := 6) (by decide), ?_⟩
      simpa only [all_lt_succ, hSafe, and_true] using hflagρ
    · have hbad : ρ.vars "kuhn.nonnegative" = 0 := by
        simpa only [if_neg hSafe] using hnonnegative
      refine ⟨ρ.setVar "kuhn.cellValid" 0,
        Run.ite_true (by simpa only [hbad,show ((0:ℕ)==0)=true by decide] using hTest)
          (Run.assign (x := "kuhn.cellValid")
            (evalB_lit (B := B) (σ := ρ) (by omega : 0 < B))), ?_⟩
      rw [if_neg (fun h => hSafe (h.2 i (by omega)))]
      rfl
  obtain ⟨υ, hcheck, hflagυ⟩ := hcheck
  have hiυ : υ.vars "kuhn.coordinate" = i :=
    (hcheck.frame_var _ (by decide)).trans hiρ
  let τ := υ.setVar "kuhn.coordinate" (i + 1)
  have hiEval : (Expr.var "kuhn.coordinate").evalB B υ = some i := by
    simpa only [hiυ] using
      (evalB_var (B := B) (σ := υ) (x := "kuhn.coordinate") (by rw [hiυ]; omega))
  have hincExpr : (Expr.add (.var "kuhn.coordinate") (.lit 1)).evalB B υ =
      some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEval (evalB_lit (by omega : 1 < B))
        (by omega : i + 1 < B))
  have hinc : Run B (.assign "kuhn.coordinate"
      (.add (.var "kuhn.coordinate") (.lit 1))) υ τ 4 := Run.assign hincExpr
  have hall := hr.seq (hcheck.seq hinc)
  have harrτ : τ.arrs = σ.arrs := by
    calc
      τ.arrs = υ.arrs := rfl
      _ = ρ.arrs := hcheck.frame_arrs_eqOn (by decide)
      _ = σ.arrs := harr
  refine ⟨τ, ?_, ?_, by simp [τ, i]⟩
  · simpa only [coordinateStep] using hall.mono (K' := 112) (by decide)
  · refine ⟨(congrFun harrτ "kuhn.base").trans hI.1,
      (congrFun harrτ "kuhn.inverse").trans hI.2.1,
      (hall.frame_var _ (by decide)).trans hI.2.2.1,
      (hall.frame_var _ (by decide)).trans hI.2.2.2.1,
      (hall.frame_var _ (by decide)).trans hI.2.2.2.2.1,
      by simpa [τ] using (show i + 1 ≤ d + 1 by omega), ?_⟩
    simpa [τ] using hflagυ

/-- Check one raw vertex, keeping an arbitrary incoming success condition. -/
theorem coordinates_spec (base inverse : List ℕ) (d k H B : ℕ)
    (G : Prop) [Decidable G]
    (hb : base.length = d + 1) (hp : inverse.length = d) (hk : k ≤ d)
    (hvalues : ∀ x ∈ base, x ≤ H) (hinv : ∀ x ∈ inverse, x < d)
    (hB : d + H + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.base" = base ∧ σ.arrs "kuhn.inverse" = inverse ∧
      σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.vertex" = k ∧
      σ.vars "kuhn.vertexCount" = d + 1 ∧
      σ.vars "kuhn.cellValid" = (if G then 1 else 0))
      coordinates
      (fun σ τ => τ.vars "kuhn.cellValid" =
          (if G ∧ ∀ i < d + 1, Safe base inverse k i then 1 else 0) ∧
        τ.vars "kuhn.vertex" = k ∧ τ.vars "kuhn.dimension" = d ∧
        τ.vars "kuhn.vertexCount" = d + 1 ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (116 * (d + 1) + 6) := by
  let I := CoordinateInvariant base inverse d k G
  have hloop := Spec.forRangeZero "kuhn.coordinate" "kuhn.vertexCount" I (d + 1) 112
    (by omega) (fun _ h => h.2.2.2.2.2.1) (fun _ h => h.2.2.2.2.1)
    (coordinateStep_spec base inverse d k H B G hb hp hk hvalues hinv hB)
  intro σ hσ
  have hinit : I (σ.setVar "kuhn.coordinate" 0) := by
    simpa [I, CoordinateInvariant, Env.setVar] using hσ
  obtain ⟨τ, hr, hI, hi⟩ := hloop σ hinit
  exact ⟨τ, by simpa [coordinates] using hr,
    by simpa [I, CoordinateInvariant, hi] using hI.2.2.2.2.2.2,
    hI.2.2.2.1, hI.2.2.1, hI.2.2.2.2.1,
    hr.frame_arrs_eqOn (by decide), hr.frame_inp (by decide), hr.out_eq (by decide)⟩

def vertexStep : Com :=
  .seq coordinates (.assign "kuhn.vertex" (.add (.var "kuhn.vertex") (.lit 1)))

def vertices : Com :=
  .seq (.assign "kuhn.vertexCount" (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "kuhn.cellValid" (.lit 1))
      (.seq (.assign "kuhn.vertex" (.lit 0))
        (.while (.lt (.var "kuhn.vertex") (.var "kuhn.vertexCount")) vertexStep)))

private def VertexInvariant (base inverse : List ℕ) (d : ℕ) (σ : Env) : Prop :=
  σ.arrs "kuhn.base" = base ∧ σ.arrs "kuhn.inverse" = inverse ∧
    σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.vertexCount" = d + 1 ∧
    σ.vars "kuhn.vertex" ≤ d + 1 ∧ σ.vars "kuhn.cellValid" =
      (if ∀ k < σ.vars "kuhn.vertex", ∀ i < d + 1, Safe base inverse k i then 1 else 0)

private theorem vertexStep_spec (base inverse : List ℕ) (d H B : ℕ)
    (hb : base.length = d + 1) (hp : inverse.length = d)
    (hvalues : ∀ x ∈ base, x ≤ H) (hinv : ∀ x ∈ inverse, x < d)
    (hB : d + H + 8 < B) :
    Spec B (fun σ => VertexInvariant base inverse d σ ∧ σ.vars "kuhn.vertex" < d + 1)
      vertexStep
      (fun σ τ => VertexInvariant base inverse d τ ∧
        τ.vars "kuhn.vertex" = σ.vars "kuhn.vertex" + 1)
      (116 * (d + 1) + 10) := by
  intro σ ⟨hI, hlt⟩
  let k := σ.vars "kuhn.vertex"
  have hkBound : k < d + 1 := hlt
  let G := ∀ j < k, ∀ i < d + 1, Safe base inverse j i
  obtain ⟨ρ, hr, hflag, hk, hd, hcount, harr, hin, hout⟩ :=
    coordinates_spec base inverse d k H B G hb hp (by omega) hvalues hinv hB σ
      ⟨hI.1, hI.2.1, hI.2.2.1, rfl, hI.2.2.2.1, hI.2.2.2.2.2⟩
  let τ := ρ.setVar "kuhn.vertex" (k + 1)
  have hkEval : (Expr.var "kuhn.vertex").evalB B ρ = some k := by
    simpa only [hk] using
      (evalB_var (B := B) (σ := ρ) (x := "kuhn.vertex") (by omega))
  have hincExpr : (Expr.add (.var "kuhn.vertex") (.lit 1)).evalB B ρ =
      some (k + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hkEval (evalB_lit (by omega : 1 < B))
        (by omega : k + 1 < B))
  have hinc : Run B (.assign "kuhn.vertex" (.add (.var "kuhn.vertex") (.lit 1))) ρ τ 4 :=
    Run.assign hincExpr
  refine ⟨τ, by simpa [vertexStep] using hr.seq hinc, ?_, by simp [τ, k]⟩
  refine ⟨by simpa [τ, harr] using hI.1, by simpa [τ, harr] using hI.2.1,
    by simpa [τ] using hd, by simpa [τ] using hcount, by simp [τ]; omega, ?_⟩
  change ρ.vars "kuhn.cellValid" =
    (if ∀ j < k + 1, ∀ i < d + 1, Safe base inverse j i then 1 else 0)
  have iff := all_lt_succ (fun j => ∀ i < d + 1, Safe base inverse j i) k
  by_cases h : ∀ j < k + 1, ∀ i < d + 1, Safe base inverse j i
  · rw [if_pos h]; exact hflag.trans (if_pos (show G ∧ ∀ i < d + 1, Safe base inverse k i from iff.mp h))
  · rw [if_neg h]; exact hflag.trans (if_neg (show ¬(G ∧ ∀ i < d + 1, Safe base inverse k i) from fun hd=>h (iff.mpr hd)))

/-- All partial vertices are tested, including vertices zero and d. -/
theorem vertices_spec (base inverse : List ℕ) (d H B : ℕ)
    (hb : base.length = d + 1) (hp : inverse.length = d)
    (hvalues : ∀ x ∈ base, x ≤ H) (hinv : ∀ x ∈ inverse, x < d)
    (hB : d + H + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.base" = base ∧ σ.arrs "kuhn.inverse" = inverse ∧
      σ.vars "kuhn.dimension" = d)
      vertices
      (fun σ τ => τ.vars "kuhn.cellValid" =
          (if ∀ k < d + 1, ∀ i < d + 1, Safe base inverse k i then 1 else 0) ∧
        τ.vars "kuhn.dimension" = d ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      ((116 * (d + 1) + 14) * (d + 1) + 12) := by
  let I := VertexInvariant base inverse d
  have hloop := Spec.forRangeZero "kuhn.vertex" "kuhn.vertexCount" I (d + 1)
    (116 * (d + 1) + 10) (by omega)
    (fun _ h => h.2.2.2.2.1) (fun _ h => h.2.2.2.1)
    (vertexStep_spec base inverse d H B hb hp hvalues hinv hB)
  intro σ ⟨ha, hpσ, hd⟩
  let ρ := σ.setVar "kuhn.vertexCount" (d + 1)
  let υ := ρ.setVar "kuhn.cellValid" 1
  have hdEval : (Expr.var "kuhn.dimension").evalB B σ = some d := by
    simpa only [hd] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension") (by omega))
  have hcountExpr : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B σ =
      some (d + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hdEval (evalB_lit (by omega : 1 < B))
        (by omega : d + 1 < B))
  have hcount : Run B (.assign "kuhn.vertexCount"
      (.add (.var "kuhn.dimension") (.lit 1))) σ ρ 4 := Run.assign hcountExpr
  have hflag : Run B (.assign "kuhn.cellValid" (.lit 1)) ρ υ 2 :=
    Run.assign (evalB_lit (B := B) (σ := ρ) (by omega : 1 < B))
  have hinit : I (υ.setVar "kuhn.vertex" 0) := by
    simp [I, VertexInvariant, υ, ρ, Env.setVar, ha, hpσ, hd]
  obtain ⟨τ, hr, hI, hk⟩ := hloop υ hinit
  have hall := hcount.seq (hflag.seq hr)
  refine ⟨τ, ?_, ?_, hI.2.2.1,
    hall.frame_arrs_eqOn (by decide), hall.frame_inp (by decide), hall.out_eq (by decide)⟩
  · simpa only [vertices] using hall.mono
      (K' := (116 * (d + 1) + 14) * (d + 1) + 12)
      (by simp only [Nat.add_assoc]; norm_num1 <;> omega)
  · simpa only [hk] using hI.2.2.2.2.2

/-- A simple scalar accumulator for the raw base fields. -/
def prefixSum (base : List ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, base[i]!

theorem prefixSum_succ (base : List ℕ) (k : ℕ) :
    prefixSum base (k + 1) = prefixSum base k + base[k]! := by
  simp [prefixSum, Finset.sum_range_succ]

theorem prefixSum_bound (base : List ℕ) (H k : ℕ)
    (hk : k ≤ base.length) (hvalues : ∀ x ∈ base, x ≤ H) :
    prefixSum base k ≤ k * H := by
  unfold prefixSum
  calc
    _ ≤ ∑ _i ∈ Finset.range k, H := by
      apply Finset.sum_le_sum
      intro i hi
      have hil : i < base.length := (Finset.mem_range.mp hi).trans_le hk
      exact hvalues _ (by simpa [getElem!_pos, hil] using List.getElem_mem hil)
    _ = _ := by simp

def sumStep : Com :=
  .seq (.assign "kuhn.sum" (.add (.var "kuhn.sum")
      (.get "kuhn.base" (.var "sum.i"))))
    (.assign "sum.i" (.add (.var "sum.i") (.lit 1)))

def sumBase : Com :=
  .seq (.assign "sum.count" (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "kuhn.sum" (.lit 0))
      (.seq (.assign "sum.i" (.lit 0))
        (.while (.lt (.var "sum.i") (.var "sum.count")) sumStep)))

private def SumInvariant (base : List ℕ) (d : ℕ) (σ : Env) : Prop :=
  σ.arrs "kuhn.base" = base ∧ σ.vars "sum.count" = d + 1 ∧
    σ.vars "sum.i" ≤ d + 1 ∧ σ.vars "kuhn.sum" = prefixSum base (σ.vars "sum.i")

private theorem sumStep_spec (base : List ℕ) (d H B : ℕ)
    (hb : base.length = d + 1) (hvalues : ∀ x ∈ base, x ≤ H)
    (hB : (d + 1) * (H + 1) + 8 < B) :
    Spec B (fun σ => SumInvariant base d σ ∧ σ.vars "sum.i" < d + 1)
      sumStep
      (fun σ τ => SumInvariant base d τ ∧ τ.vars "sum.i" = σ.vars "sum.i" + 1) 10 := by
  intro σ ⟨hI, hlt⟩
  have hv : base[σ.vars "sum.i"]! ≤ H := hvalues _ (by
    have hi : σ.vars "sum.i" < base.length := by omega
    simpa [getElem!_pos, hi] using List.getElem_mem hi)
  have hsum := prefixSum_bound base H (σ.vars "sum.i" + 1) (by omega) hvalues
  have hstep := prefixSum_succ base (σ.vars "sum.i")
  unfold sumStep
  run_vcg
  all_goals simp_all [SumInvariant, Env.setVar]
  all_goals nlinarith

theorem sumBase_spec (base : List ℕ) (d H B : ℕ)
    (hb : base.length = d + 1) (hvalues : ∀ x ∈ base, x ≤ H)
    (hB : (d + 1) * (H + 1) + 8 < B) :
    Spec B (fun σ => σ.arrs "kuhn.base" = base ∧ σ.vars "kuhn.dimension" = d)
      sumBase
      (fun σ τ => τ.vars "kuhn.sum" = prefixSum base (d + 1) ∧
        τ.vars "kuhn.dimension" = d ∧ τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) (14 * (d + 1) + 12) := by
  let I := SumInvariant base d
  have hcountB : d + 1 < B := by nlinarith
  have hloop := Spec.forRangeZero "sum.i" "sum.count" I (d + 1) 10
    hcountB (fun _ h => h.2.2.1) (fun _ h => h.2.1)
    (sumStep_spec base d H B hb hvalues hB)
  intro σ ⟨ha, hd⟩
  let ρ := σ.setVar "sum.count" (d + 1)
  let υ := ρ.setVar "kuhn.sum" 0
  have hdEval : (Expr.var "kuhn.dimension").evalB B σ = some d := by
    simpa only [hd] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension") (by omega))
  have hcountExpr : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B σ =
      some (d + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hdEval (evalB_lit (by omega : 1 < B)) hcountB)
  have hcount : Run B (.assign "sum.count"
      (.add (.var "kuhn.dimension") (.lit 1))) σ ρ 4 := Run.assign hcountExpr
  have hzero : Run B (.assign "kuhn.sum" (.lit 0)) ρ υ 2 :=
    Run.assign (evalB_lit (B := B) (σ := ρ) (by omega : 0 < B))
  have hinit : I (υ.setVar "sum.i" 0) := by
    simp [I, SumInvariant, υ, ρ, Env.setVar, prefixSum, ha]
  obtain ⟨τ, hr, hI, hi⟩ := hloop υ hinit
  have hall := hcount.seq (hzero.seq hr)
  refine ⟨τ, ?_, ?_, (hall.frame_var _ (by decide)).trans hd,
    hall.frame_arrs_eqOn (by decide), hall.frame_inp (by decide), hall.out_eq (by decide)⟩
  · simpa only [sumBase] using hall.mono (K' := 14 * (d + 1) + 12) (by omega)
  · simpa only [hi] using hI.2.2.2

/-- Exact bridge from array sums to the field decoder's barycentric sum. -/
theorem field_sum {d q : ℕ} (f : KuhnCellFields d q) :
    prefixSum (SpernerKuhnCellFieldReadRAM.baseValues f) (d + 1) =
      ∑ i : Fin (d + 1), (f.base i).toNat := by
  unfold prefixSum
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < (SpernerKuhnCellFieldReadRAM.baseValues f).length := by
    simpa only [SpernerKuhnCellFieldReadRAM.baseValues, List.length_ofFn] using i.isLt
  rw [getElem!_pos (SpernerKuhnCellFieldReadRAM.baseValues f) i.val hi]
  simp only [SpernerKuhnCellFieldReadRAM.baseValues, List.getElem_ofFn]

/-- The machine's nontruncation test is precisely the signed validity test
of the existing Kuhn decoder, for every raw base and checked permutation. -/
theorem safe_iff_signed {d : ℕ} (base : Fin (d + 1) → ℕ)
    (p : Equiv.Perm (Fin d)) :
    (∀ k < d + 1, ∀ i < d + 1,
      Safe (List.ofFn base) (List.ofFn (fun j => (p.symm j).val)) k i) ↔
      ∀ k i : Fin (d + 1), 0 ≤ (base i : ℤ) + voff p k i := by
  have heq (k i : Fin (d + 1)) :
      Safe (List.ofFn base) (List.ofFn (fun j => (p.symm j).val)) k.val i.val ↔
        0 ≤ (base i : ℤ) + voff p k i := by
    rw [SpernerKuhnCoordinateFormula.voff_eq_flags]
    unfold Safe
    have hp : positiveFlag (List.ofFn (fun j => (p.symm j).val)) k.val i.val =
        SpernerKuhnCoordinateFormula.positiveFlag p k i :=
      SpernerKuhnCoordinateRAM.prefixFlag_inverse p k i.val
    have hn : negativeFlag (List.ofFn (fun j => (p.symm j).val)) k.val i.val =
        SpernerKuhnCoordinateFormula.negativeFlag p k i := by
      unfold negativeFlag SpernerKuhnCoordinateFormula.negativeFlag
      split_ifs
      · exact SpernerKuhnCoordinateRAM.prefixFlag_inverse p k _
      · rfl
    have hi : i.val < (List.ofFn base).length := by
      simpa only [List.length_ofFn] using i.isLt
    have hbaseRead : (List.ofFn base)[i.val]! = base i := by
      rw [getElem!_pos (List.ofFn base) i.val hi]
      simp only [List.getElem_ofFn]
    rw [hp, hn, hbaseRead]
    omega
  constructor
  · intro h k i; exact (heq k i).mp (h k.val k.isLt i.val i.isLt)
  · intro h k hk i hi; exact (heq ⟨k,hk⟩ ⟨i,hi⟩).mpr (h ⟨k,hk⟩ ⟨i,hi⟩)

end FairDivision.FE.SpernerKuhnGeometryCheckRAM
