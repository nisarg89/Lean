import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerGridCRNTBridge
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCandidateInstallRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationRotationRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidityRAM
import Mathlib.Tactic

/-!
# Concrete zero-facet candidate: first vertex and left root rotation

The next candidate base is computed from the original base by the first
simple root, entry by entry. The separate candidate permutation is the
actual left rotation. Shared raw-cell validation then rejects exactly a
move leaving the simplex, matching the manuscript's zero-facet neighbor.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnZeroFacetRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnCellFieldReadRAM SpernerKuhnPermutationRotationRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame

private theorem point_coordinate_le {d q : ℕ} (p : Pt d q) (i : Fin (d + 1)) : p.1 i ≤ q := by
  exact crntPt_coord_le p i

/-- The candidate tuple is defined before checking its final reflected
vertex. Its base is already a genuine grid point. -/
def fields {d q : ℕ} (c : Cell (d + 1) q) : KuhnCellFields (d + 1) q where
  base i := BitVec.ofNatLT ((c.vertex 1).1 i)
    ((point_coordinate_le (c.vertex 1) i).trans_lt (Nat.lt_size_self q))
  perm j := BitVec.ofNatLT ((shiftPerm c.perm) j).val
    (((shiftPerm c.perm) j).isLt.trans_le (Nat.lt_size_self (d + 1)).le)

theorem fields_decode {d q : ℕ} (c : Cell (d + 1) q) :
    kuhnCellFromFields? (fields c) = kuhnZeroFacetNeighbor? c := by
  by_cases hv : ShiftValid c
  · have hf : fields c = kuhnCellFields (shiftCell c hv) := by
      rfl
    rw [hf,kuhnCellFromFields?_fields]
    simp [kuhnZeroFacetNeighbor?,hv]
  · cases hd : kuhnCellFromFields? (fields c) with
    | none => simp [kuhnZeroFacetNeighbor?,hv]
    | some c' =>
        have hfields := kuhnCellFields_of_accepted (fields c) c' hd
        have hb (i : Fin (d + 2)) : c'.base i = (c.vertex 1).1 i := by
          have h := congrArg (fun f : KuhnCellFields (d + 1) q => (f.base i).toNat) hfields
          simpa [fields,kuhnCellFields] using h
        have hp : c'.perm = shiftPerm c.perm := by
          apply Equiv.ext
          intro i
          apply Fin.ext
          have h := congrArg (fun f : KuhnCellFields (d + 1) q => (f.perm i).toNat) hfields
          simpa [fields,kuhnCellFields] using h
        exfalso
        apply hv
        intro i
        have h := c'.valid (Fin.last (d + 1)) i
        simpa [hb,hp,voff_last_eq_sum_root,sum_root] using h

/-- First-vertex coordinates are a literal addition and subtraction. -/
theorem first_vertex_coordinate {d q : ℕ} (c : Cell (d + 1) q) (i : Fin (d + 2)) :
    (c.vertex 1).1 i = c.base i +
      (if i.val = (c.perm 0).val then 1 else 0) -
      (if i.val = (c.perm 0).val + 1 then 1 else 0) := by
  have h := c.vertex_val 1 i
  rw [voff_one] at h
  simp only [root,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at h
  split_ifs at * <;> omega

def baseStep : Com :=
  .seq (.assign "neighbor.value" (.get "kuhn.base" (.var "neighbor.i")))
    (.seq (.ite (.eq (.var "neighbor.i") (.var "neighbor.root"))
      (.assign "neighbor.value" (.add (.var "neighbor.value") (.lit 1))) .skip)
      (.seq (.ite (.eq (.var "neighbor.i") (.add (.var "neighbor.root") (.lit 1)))
        (.assign "neighbor.value" (.sub (.var "neighbor.value") (.lit 1))) .skip)
        (.seq (.store "neighbor.base" (.var "neighbor.i") (.var "neighbor.value"))
          (.assign "neighbor.i" (.add (.var "neighbor.i") (.lit 1))))))

def makeBase : Com :=
  .seq (.assign "neighbor.root" (.get "kuhn.perm" (.lit 0)))
    (.seq (.assign "neighbor.count" (.add (.var "kuhn.dimension") (.lit 1)))
      (.seq (.assign "neighbor.i" (.lit 0))
        (.while (.lt (.var "neighbor.i") (.var "neighbor.count")) baseStep)))

private def Invariant {d q : ℕ} (c : Cell (d + 1) q) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "neighbor.count" = d + 2 ∧
    σ.vars "neighbor.root" = (c.perm 0).val ∧ σ.vars "neighbor.i" ≤ d + 2 ∧
    σ.arrs "kuhn.base" = List.ofFn c.base ∧
    σ.arrs "neighbor.base" = writtenPrefix (c.vertex 1).1 (σ.vars "neighbor.i")

private theorem baseStep_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 16 < B) :
    Spec B (fun σ => Invariant c σ ∧ σ.vars "neighbor.i" < d + 2)
      baseStep
      (fun σ τ => Invariant c τ ∧ τ.vars "neighbor.i" = σ.vars "neighbor.i" + 1) 40 := by
  intro σ ⟨hI, hi⟩
  let i : Fin (d + 2) := ⟨σ.vars "neighbor.i", hi⟩
  have hb := kuhnCell_base_le c i
  have hp := (c.perm 0).isLt
  have hcoord := first_vertex_coordinate c i
  have hVar (ξ : Env) (name : String) (v : ℕ)
      (h : ξ.vars name = v) (hv : v < B) :
      (Expr.var name).evalB B ξ = some v := by
    simpa only [h] using
      (evalB_var (B := B) (σ := ξ) (x := name) (by rw [h]; exact hv))
  have hiB : i.val < B := by have hh := i.isLt; omega
  have hrootB : (c.perm 0).val < B := by omega
  have hbaseIndex : i.val < (List.ofFn c.base).length := by
    simpa only [List.length_ofFn] using i.isLt
  have hbaseRead : (σ.arrs "kuhn.base")[i.val]? = some (c.base i) := by
    rw [hI.2.2.2.2.1, List.getElem?_eq_getElem hbaseIndex]
    simp only [List.getElem_ofFn]
  let ρ := σ.setVar "neighbor.value" (c.base i)
  have hload : Run B (.assign "neighbor.value"
      (.get "kuhn.base" (.var "neighbor.i"))) σ ρ 3 :=
    Run.assign (evalB_get (hVar σ "neighbor.i" i.val rfl hiB) hbaseRead (by omega))
  have hiρ : ρ.vars "neighbor.i" = i.val :=
    (hload.frame_var "neighbor.i" (by decide)).trans rfl
  have hrootρ : ρ.vars "neighbor.root" = (c.perm 0).val :=
    (hload.frame_var "neighbor.root" (by decide)).trans hI.2.2.1
  let v₁ := c.base i + (if i.val = (c.perm 0).val then 1 else 0)
  let θ := if i.val = (c.perm 0).val then
    ρ.setVar "neighbor.value" (c.base i + 1) else ρ
  have hAddTest := evalB_condEq
    (hVar ρ "neighbor.i" i.val hiρ hiB)
    (hVar ρ "neighbor.root" (c.perm 0).val hrootρ hrootB)
  have hAdd : Run B
      (.ite (.eq (.var "neighbor.i") (.var "neighbor.root"))
        (.assign "neighbor.value" (.add (.var "neighbor.value") (.lit 1))) .skip)
      ρ θ 8 := by
    by_cases heq : i.val = (c.perm 0).val
    · have hBranch : (Cond.eq (.var "neighbor.i") (.var "neighbor.root")).evalB B ρ =
          some true := by simpa [heq] using hAddTest
      have he : (Expr.add (.var "neighbor.value") (.lit 1)).evalB B ρ =
          some (c.base i + 1) := by
        simpa only [Bop.apply_add] using
          (evalB_bin (op := .add)
            (hVar ρ "neighbor.value" (c.base i) (by simp [ρ]) (by omega))
            (evalB_lit (by omega : 1 < B)) (by omega : c.base i + 1 < B))
      simpa [θ, heq, Cond.size, Expr.size] using
        (Run.ite_true (d := .skip) hBranch
          (Run.assign (x := "neighbor.value") he))
    · have hBranch : (Cond.eq (.var "neighbor.i") (.var "neighbor.root")).evalB B ρ =
          some false := by simpa [heq] using hAddTest
      have hr : Run B
          (.ite (.eq (.var "neighbor.i") (.var "neighbor.root"))
            (.assign "neighbor.value" (.add (.var "neighbor.value") (.lit 1))) .skip)
          ρ ρ 5 := by
        simpa [Cond.size, Expr.size] using
          (Run.ite_false
            (c := .assign "neighbor.value" (.add (.var "neighbor.value") (.lit 1)))
            hBranch (Run.skip (B := B) (σ := ρ)))
      simpa only [θ, if_neg heq] using hr.mono (K' := 8) (by decide)
  have hvalueθ : θ.vars "neighbor.value" = v₁ := by
    by_cases heq : i.val = (c.perm 0).val <;> simp [θ, v₁, heq, ρ]
  have hv₁B : v₁ < B := by
    dsimp only [v₁]
    split_ifs <;> omega
  have hiθ : θ.vars "neighbor.i" = i.val :=
    (hAdd.frame_var "neighbor.i" (by decide)).trans hiρ
  have hrootθ : θ.vars "neighbor.root" = (c.perm 0).val :=
    (hAdd.frame_var "neighbor.root" (by decide)).trans hrootρ
  have hrootExpr : (Expr.add (.var "neighbor.root") (.lit 1)).evalB B θ =
      some ((c.perm 0).val + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) (hVar θ "neighbor.root" (c.perm 0).val hrootθ hrootB)
        (evalB_lit (by omega : 1 < B)) (by omega : (c.perm 0).val + 1 < B))
  let v₂ := v₁ - (if i.val = (c.perm 0).val + 1 then 1 else 0)
  let η := if i.val = (c.perm 0).val + 1 then
    θ.setVar "neighbor.value" (v₁ - 1) else θ
  have hSubTest := evalB_condEq (hVar θ "neighbor.i" i.val hiθ hiB) hrootExpr
  have hSub : Run B
      (.ite (.eq (.var "neighbor.i") (.add (.var "neighbor.root") (.lit 1)))
        (.assign "neighbor.value" (.sub (.var "neighbor.value") (.lit 1))) .skip)
      θ η 10 := by
    by_cases heq : i.val = (c.perm 0).val + 1
    · have hBranch : (Cond.eq (.var "neighbor.i")
          (.add (.var "neighbor.root") (.lit 1))).evalB B θ = some true := by
        simpa [heq] using hSubTest
      have he : (Expr.sub (.var "neighbor.value") (.lit 1)).evalB B θ =
          some (v₁ - 1) := by
        simpa only [Bop.apply_sub] using
          (evalB_bin (op := .sub) (hVar θ "neighbor.value" v₁ hvalueθ hv₁B)
            (evalB_lit (by omega : 1 < B)) ((Nat.sub_le v₁ 1).trans_lt hv₁B))
      simpa [η, heq, Cond.size, Expr.size] using
        (Run.ite_true (d := .skip) hBranch
          (Run.assign (x := "neighbor.value") he))
    · have hBranch : (Cond.eq (.var "neighbor.i")
          (.add (.var "neighbor.root") (.lit 1))).evalB B θ = some false := by
        simpa [heq] using hSubTest
      have hr : Run B
          (.ite (.eq (.var "neighbor.i") (.add (.var "neighbor.root") (.lit 1)))
            (.assign "neighbor.value" (.sub (.var "neighbor.value") (.lit 1))) .skip)
          θ θ 7 := by
        simpa [Cond.size, Expr.size] using
          (Run.ite_false
            (c := .assign "neighbor.value" (.sub (.var "neighbor.value") (.lit 1)))
            hBranch (Run.skip (B := B) (σ := θ)))
      simpa only [η, if_neg heq] using hr.mono (K' := 10) (by decide)
  have hvalueη : η.vars "neighbor.value" = v₂ := by
    by_cases heq : i.val = (c.perm 0).val + 1 <;> simp [η, v₂, heq, hvalueθ]
  have hvalue : v₂ = (c.vertex 1).1 i := by
    simpa only [v₂, v₁] using hcoord.symm
  have hvertexB : (c.vertex 1).1 i < B := by
    have hbound := point_coordinate_le (c.vertex 1) i
    omega
  have hprefix := hload.seq (hAdd.seq hSub)
  have hiη : η.vars "neighbor.i" = i.val :=
    (hprefix.frame_var "neighbor.i" (by decide)).trans rfl
  have harrη : η.arrs = σ.arrs := hprefix.frame_arrs_eqOn (by decide)
  have hbaseη : η.arrs "neighbor.base" = writtenPrefix (c.vertex 1).1 i.val :=
    (congrFun harrη "neighbor.base").trans hI.2.2.2.2.2
  have htargetIndex : i.val < (η.arrs "neighbor.base").length := by
    rw [hbaseη]
    simpa only [writtenPrefix, List.length_ofFn] using i.isLt
  let κ := η.setArr "neighbor.base" i.val ((c.vertex 1).1 i)
  have hstore : Run B (.store "neighbor.base" (.var "neighbor.i")
      (.var "neighbor.value")) η κ 3 :=
    Run.store (hVar η "neighbor.i" i.val hiη hiB)
      (hVar η "neighbor.value" ((c.vertex 1).1 i) (hvalueη.trans hvalue) hvertexB)
      htargetIndex
  have hbaseκ : κ.arrs "neighbor.base" = writtenPrefix (c.vertex 1).1 (i.val + 1) := by
    simp only [κ, arrs_setArr, if_pos rfl]
    rw [hbaseη]
    exact writtenPrefix_step (c.vertex 1).1 i.val i.isLt
  have hiκ : κ.vars "neighbor.i" = i.val :=
    (hstore.frame_var "neighbor.i" (by decide)).trans hiη
  let τ := κ.setVar "neighbor.i" (i.val + 1)
  have hincExpr : (Expr.add (.var "neighbor.i") (.lit 1)).evalB B κ =
      some (i.val + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) (hVar κ "neighbor.i" i.val hiκ hiB)
        (evalB_lit (by omega : 1 < B)) (by have hh := i.isLt; omega : i.val + 1 < B))
  have hinc : Run B (.assign "neighbor.i" (.add (.var "neighbor.i") (.lit 1))) κ τ 4 :=
    Run.assign hincExpr
  have hall := hload.seq (hAdd.seq (hSub.seq (hstore.seq hinc)))
  refine ⟨τ, ?_, ?_, by simp [τ, i]⟩
  · simpa only [baseStep] using hall.mono (K' := 40) (by decide)
  · refine ⟨(hall.frame_var _ (by decide)).trans hI.1,
      (hall.frame_var _ (by decide)).trans hI.2.1,
      (hall.frame_var _ (by decide)).trans hI.2.2.1,
      by simpa [τ] using (show i.val + 1 ≤ d + 2 from i.isLt),
      (hall.frame_arr _ (by decide)).trans hI.2.2.2.2.1, ?_⟩
    simpa [τ] using hbaseκ

/-- The original fields are retained while every candidate base coordinate
is actually written. -/
theorem makeBase_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 16 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0)
      makeBase
      (fun σ τ => τ.arrs "neighbor.base" = List.ofFn (c.vertex 1).1 ∧
        τ.vars "kuhn.dimension" = d + 1 ∧
        (∀ a ≠ "neighbor.base", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (44 * (d + 2) + 13) := by
  let I := Invariant c
  have hloop := Spec.forRangeZero "neighbor.i" "neighbor.count" I (d + 2) 40
    (by omega) (fun _ h => h.2.2.2.1) (fun _ h => h.2.1) (baseStep_spec c B hB)
  intro σ ⟨hd, hab, hap, hzero⟩
  have hp := (c.perm 0).isLt
  have hzeroIndex : 0 < (List.ofFn (fun j => (c.perm j).val)).length := by
    simp only [List.length_ofFn]
    omega
  have hrootRead : (σ.arrs "kuhn.perm")[0]? = some (c.perm 0).val := by
    rw [hap, List.getElem?_eq_getElem hzeroIndex]
    simp only [List.getElem_ofFn]
    rfl
  let ρ := σ.setVar "neighbor.root" (c.perm 0).val
  have hroot : Run B (.assign "neighbor.root" (.get "kuhn.perm" (.lit 0))) σ ρ 3 :=
    Run.assign (evalB_get (evalB_lit (by omega : 0 < B)) hrootRead (by omega))
  have hdρ : ρ.vars "kuhn.dimension" = d + 1 := by simpa [ρ] using hd
  have hdEval : (Expr.var "kuhn.dimension").evalB B ρ = some (d + 1) := by
    simpa only [hdρ] using
      (evalB_var (B := B) (σ := ρ) (x := "kuhn.dimension") (by omega))
  have hcountExpr : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B ρ =
      some (d + 2) := by
    simpa only [Bop.apply_add, Nat.add_assoc] using
      (evalB_bin (op := .add) hdEval (evalB_lit (by omega : 1 < B))
        (by omega : (d + 1) + 1 < B))
  let υ := ρ.setVar "neighbor.count" (d + 2)
  have hcount : Run B (.assign "neighbor.count"
      (.add (.var "kuhn.dimension") (.lit 1))) ρ υ 4 := Run.assign hcountExpr
  have hinit : I (υ.setVar "neighbor.i" 0) := by
    refine ⟨by simpa [υ, ρ] using hd, by simp [υ], by simp [υ, ρ],
      by simp, by simpa [υ, ρ] using hab, ?_⟩
    simpa [υ, ρ, writtenPrefix, List.ofFn_const, List.replicate_succ] using hzero
  obtain ⟨τ, hr, hI, hi⟩ := hloop υ hinit
  have hall := hroot.seq (hcount.seq hr)
  refine ⟨τ, ?_, ?_, hI.1, ?_, hall.frame_inp (by decide), hall.out_eq (by decide)⟩
  · simpa only [makeBase] using hall.mono (K' := 44 * (d + 2) + 13) (by omega)
  · simpa [writtenPrefix, hi] using hI.2.2.2.2.2
  · intro a ha
    exact hall.frame_arr a (by simp [baseStep, Com.warrs, ha])

/-- One fixed source generates, installs, and checks the extreme candidate. -/
def program : Com :=
  .seq makeBase
    (.seq (SpernerKuhnPermutationRotationRAM.program false)
      (.seq SpernerKuhnCandidateInstallRAM.program SpernerKuhnCellValidityRAM.program))

/-- Zero-facet rejection is the exact reference neighbor rejection, rather
than an assumed successful movement inside the simplex. -/
theorem program_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : (d + 1) + (d + 2) * (2 ^ q.size + 1) + 2 ^ (d + 1).size + q + 128 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "kuhn.q" = q ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      (σ.arrs "kuhn.inverse").length = d + 1 ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" = (if (kuhnZeroFacetNeighbor? c).isSome then 1 else 0) ∧
        τ.arrs "kuhn.base" = baseValues (fields c) ∧
        τ.arrs "kuhn.perm" = permValues (fields c) ∧
        τ.vars "kuhn.dimension" = d + 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (500 * (d + 2) ^ 2 + 150 * (d + 2) + 200) := by
  have hpowq := Nat.two_pow_pos q.size
  have hpowd := Nat.two_pow_pos (d + 1).size
  have hproductDimension : d + 2 ≤ (d + 2) * (2 ^ q.size + 1) := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (d + 2) (show 1 ≤ 2 ^ q.size + 1 by omega)
  have hproductWords : 2 ^ q.size + 1 ≤ (d + 2) * (2 ^ q.size + 1) := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (2 ^ q.size + 1) (show 1 ≤ d + 2 by omega)
  have hbaseB : d + q + 16 < B := by omega
  have hrotationB : 2 * (d + 1) + 8 < B := by omega
  have hinstallB : (d + 1) + 2 ^ q.size + 2 ^ (d + 1).size + 8 < B := by omega
  have hvalidB : (d + 1) + (d + 1 + 1) * (2 ^ q.size + 1) +
      2 ^ (d + 1).size + q + 64 < B := by
    simpa only [Nat.add_assoc] using
      (show (d + 1) + (d + 2) * (2 ^ q.size + 1) +
        2 ^ (d + 1).size + q + 64 < B by omega)
  have hbaseFields : baseValues (fields c) = List.ofFn (c.vertex 1).1 := rfl
  have hpermFields : permValues (fields c) = List.ofFn (values c.perm false) := by
    rw [values_left]
    rfl
  intro σ ⟨hd, hq, hab, hap, hinv, hnb, hnp⟩
  obtain ⟨ρ, hbase, hnbρ, hdρ, hframeρ, hinρ, houtρ⟩ :=
    makeBase_spec c B hbaseB σ ⟨hd, hab, hap, hnb⟩
  have hapρ : ρ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) :=
    (hframeρ "kuhn.perm" (by decide)).trans hap
  have hnpρ : ρ.arrs "neighbor.perm" = List.replicate (d + 1) 0 :=
    (hframeρ "neighbor.perm" (by decide)).trans hnp
  obtain ⟨υ, hrotation, hnpυ, hapυ, hdυ, hinυ, houtυ, hframeυ⟩ :=
    SpernerKuhnPermutationRotationRAM.program_spec c.perm false B hrotationB ρ
      ⟨hdρ, hapρ, hnpρ⟩
  have hnbυ : υ.arrs "neighbor.base" = List.ofFn (c.vertex 1).1 :=
    (hframeυ "neighbor.base" (by decide)).trans hnbρ
  have habυ : υ.arrs "kuhn.base" = List.ofFn c.base :=
    (hframeυ "kuhn.base" (by decide)).trans
      ((hframeρ "kuhn.base" (by decide)).trans hab)
  obtain ⟨κ, hinstall, habκ, hapκ, hdκ, hinκ, houtκ, hframeκ⟩ :=
    SpernerKuhnCandidateInstallRAM.program_spec (fields c) B hinstallB υ
      ⟨hdυ, by simpa only [hbaseFields] using hnbυ,
        by simpa only [hpermFields] using hnpυ,
        by rw [habυ]; simp only [List.length_ofFn],
        by rw [hapυ, hapρ]; simp only [List.length_ofFn]⟩
  have hprefix := hbase.seq (hrotation.seq hinstall)
  have hqκ : κ.vars "kuhn.q" = q :=
    (hprefix.frame_var "kuhn.q" (by decide)).trans hq
  have hinverseκ : (κ.arrs "kuhn.inverse").length = d + 1 := by
    have heq : κ.arrs "kuhn.inverse" = σ.arrs "kuhn.inverse" :=
      (hframeκ "kuhn.inverse" (by decide) (by decide)).trans
        ((hframeυ "kuhn.inverse" (by decide)).trans
          (hframeρ "kuhn.inverse" (by decide)))
    rw [heq]
    exact hinv
  obtain ⟨τ, hvalid, hflagτ, hdτ, hqτ, habτ, hapτ, hinτ, houtτ, hframeτ⟩ :=
    SpernerKuhnCellValidityRAM.program_spec (fields c) B hvalidB κ
      ⟨hdκ, hqκ, habκ, hapκ, hinverseκ⟩
  have hall := hbase.seq (hrotation.seq (hinstall.seq hvalid))
  refine ⟨τ, ?_, ?_, habτ, hapτ, hdτ,
    hinτ.trans (hinκ.trans (hinυ.trans hinρ)),
    houtτ.trans (houtκ.trans (houtυ.trans houtρ))⟩
  · simpa only [program] using hall.mono
      (K' := 500 * (d + 2) ^ 2 + 150 * (d + 2) + 200)
      (by simp only [Nat.add_assoc, Nat.reduceAdd]; omega)
  · simpa only [fields_decode] using hflagτ

end FairDivision.FE.SpernerKuhnZeroFacetRAM
