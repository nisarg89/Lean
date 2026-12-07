import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnCandidateInstallRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationRotationRAM
import Algorithms.Complexity.Kuhn.CircuitWitnesses.SpernerKuhnExtremeNeighbor
import Mathlib.Tactic

/-!
# Concrete last-facet candidate with the actual down-validity guard

The program reads the final root and the base coordinate which it would
decrement. It rejects exactly when that coordinate is zero. On success it
writes the predecessor base, right-rotates the forward roots, and installs
the exact predecessor fields. The imported predecessor geometry supplies
validity; the input does not supply a successful-move witness.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnLastFacetRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnCellFieldReadRAM SpernerKuhnPermutationRotationRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame

def baseStep : Com :=
  .seq (.assign "neighbor.value" (.get "kuhn.base" (.var "neighbor.i")))
    (.seq (.ite (.eq (.var "neighbor.i") (.add (.var "neighbor.root") (.lit 1)))
      (.assign "neighbor.value" (.add (.var "neighbor.value") (.lit 1))) .skip)
      (.seq (.ite (.eq (.var "neighbor.i") (.var "neighbor.root"))
        (.assign "neighbor.value" (.sub (.var "neighbor.value") (.lit 1))) .skip)
        (.seq (.store "neighbor.base" (.var "neighbor.i") (.var "neighbor.value"))
          (.assign "neighbor.i" (.add (.var "neighbor.i") (.lit 1))))))

def makeBase : Com :=
  .seq (.assign "neighbor.count" (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "neighbor.i" (.lit 0))
      (.while (.lt (.var "neighbor.i") (.var "neighbor.count")) baseStep))

private def Invariant {d q : ℕ} (c : Cell (d + 1) q) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "neighbor.count" = d + 2 ∧
    σ.vars "neighbor.root" = (c.perm (Fin.last d)).val ∧ σ.vars "neighbor.i" ≤ d + 2 ∧
    σ.arrs "kuhn.base" = List.ofFn c.base ∧
    σ.arrs "neighbor.base" = writtenPrefix (predBase c) (σ.vars "neighbor.i")

private theorem baseStep_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 16 < B) :
    Spec B (fun σ => Invariant c σ ∧ σ.vars "neighbor.i" < d + 2)
      baseStep
      (fun σ τ => Invariant c τ ∧ τ.vars "neighbor.i" = σ.vars "neighbor.i" + 1) 40 := by
  intro σ ⟨⟨hDim, hCount, hRoot, hCursor, hBase, hOut⟩, hi⟩
  let i : Fin (d + 2) := ⟨σ.vars "neighbor.i", hi⟩
  have hb := kuhnCell_base_le c i
  have hp := (c.perm (Fin.last d)).isLt
  have hSourceLength : (σ.arrs "kuhn.base").length = d + 2 := by
    rw [hBase]
    exact List.length_ofFn
  have hOutLength : (σ.arrs "neighbor.base").length = d + 2 := by
    rw [hOut]
    exact List.length_ofFn
  have hcoord : predBase c i = c.base i +
      (if i.val = (c.perm (Fin.last d)).val + 1 then 1 else 0) -
      (if i.val = (c.perm (Fin.last d)).val then 1 else 0) := by
    simp only [predBase, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  have hset := writtenPrefix_step (predBase c) i.val i.isLt
  unfold baseStep
  run_vcg
  all_goals simp_all [-List.ofFn_succ, Invariant, i, getElem!_pos,
    Env.setVar, Env.setArr]
  all_goals omega

theorem makeBase_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 16 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.vars "neighbor.root" = (c.perm (Fin.last d)).val ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0)
      makeBase
      (fun σ τ => τ.arrs "neighbor.base" = List.ofFn (predBase c) ∧
        τ.vars "kuhn.dimension" = d + 1 ∧
        (∀ a ≠ "neighbor.base", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (44 * (d + 2) + 10) := by
  let I := Invariant c
  have hloop := Spec.forRangeZero "neighbor.i" "neighbor.count" I (d + 2) 40
    (by omega) (fun _ h => h.2.2.2.1) (fun _ h => h.2.1) (baseStep_spec c B hB)
  intro σ ⟨hd, hroot, hbase, hzero⟩
  let ρ := σ.setVar "neighbor.count" (d + 2)
  have hDimRead : (Expr.var "kuhn.dimension").evalB B σ = some (d + 1) := by
    simpa only [hd] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension") (by rw [hd]; omega))
  have hCount : (Expr.add (.var "kuhn.dimension") (.lit 1)).evalB B σ =
      some (d + 2) := by
    simpa only [Bop.apply_add, Nat.add_assoc] using
      (evalB_bin (op := .add) hDimRead (evalB_lit (by omega : 1 < B))
        (by change (d + 1) + 1 < B; omega))
  have hAssign : Run B
      (.assign "neighbor.count" (.add (.var "kuhn.dimension") (.lit 1))) σ ρ 4 := by
    simpa only [Expr.size] using Run.assign hCount
  have hinit : I (ρ.setVar "neighbor.i" 0) := by
    simp [I, Invariant, ρ, Env.setVar, hd, hroot, hbase, hzero,
      writtenPrefix, List.ofFn_const, List.replicate_succ]
  obtain ⟨τ, hRun, hI, hi⟩ := hloop ρ hinit
  have hr : Run B makeBase σ τ (44 * (d + 2) + 10) := by
    simpa only [makeBase] using
      (hAssign.seq hRun).mono (K' := 44 * (d + 2) + 10) (by omega)
  refine ⟨τ, hr, ?_, hI.1, ?_,
    hr.frame_inp (by simp [makeBase, baseStep, Com.reads]),
    hr.out_eq (by simp [makeBase, baseStep, Com.NoWrite])⟩
  · simpa [I, Invariant, writtenPrefix, hi] using hI.2.2.2.2.2
  · intro a ha
    exact hr.frame_arr a (by simp [makeBase, baseStep, Com.warrs, ha])

def accepted : Com :=
  .seq makeBase (.seq (SpernerKuhnPermutationRotationRAM.program true)
    (.seq SpernerKuhnCandidateInstallRAM.program (.assign "kuhn.cellValid" (.lit 1))))

/-- Only the proof of this branch uses hdown; the enclosing program obtains
that fact from its actual scalar/array comparison. -/
theorem accepted_spec {d q : ℕ} (c : Cell (d + 1) q) (hdown : DownValid c) (B : ℕ)
    (hB : 2 * (d + 1) + q + 2 ^ q.size + 2 ^ (d + 1).size + 128 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.vars "neighbor.root" = (c.perm (Fin.last d)).val ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      accepted
      (fun σ τ => τ.vars "kuhn.cellValid" = 1 ∧
        τ.arrs "kuhn.base" = List.ofFn (predCell c hdown).base ∧
        τ.arrs "kuhn.perm" = List.ofFn (fun i => ((predCell c hdown).perm i).val) ∧
        τ.vars "kuhn.dimension" = d + 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out)
      (120 * (d + 2) + 100) := by
  have hDrop : 2 * (d + 1) + q ≤
      2 * (d + 1) + q + 2 ^ q.size + 2 ^ (d + 1).size :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hCore : 2 * (d + 1) + q + 128 < B :=
    (Nat.add_le_add_right hDrop 128).trans_lt hB
  have hMakeB : d + q + 16 < B := by omega
  have hRotationB : 2 * (d + 1) + 8 < B := by omega
  have hOneB : 1 < B := by omega
  have hDimensionLe : d + 1 ≤ 2 * (d + 1) + q := by omega
  have hInstallB : (d + 1) + 2 ^ q.size + 2 ^ (d + 1).size + 8 < B := calc
    (d + 1) + 2 ^ q.size + 2 ^ (d + 1).size + 8 ≤
        (2 * (d + 1) + q) + 2 ^ q.size + 2 ^ (d + 1).size + 8 :=
      Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hDimensionLe _) _) _
    _ ≤ (2 * (d + 1) + q) + 2 ^ q.size + 2 ^ (d + 1).size + 128 :=
      Nat.add_le_add_left (by decide : 8 ≤ 128) _
    _ < B := hB
  have hFieldsBase : baseValues (kuhnCellFields (predCell c hdown)) =
      List.ofFn (predBase c) := by
    simp only [baseValues, kuhnCellFields, BitVec.toNat_ofNatLT, predCell_base]
  have hFieldsPerm : permValues (kuhnCellFields (predCell c hdown)) =
      List.ofFn (values c.perm true) := by
    simp only [permValues, kuhnCellFields, BitVec.toNat_ofNatLT,
      predCell_perm, values_right]
  intro σ ⟨hd, hroot, hbase, hperm, hnb, hnp⟩
  obtain ⟨ρ, hMake, hBaseρ, hdρ, hMakeFrame, hinρ, houtρ⟩ :=
    makeBase_spec c B hMakeB σ ⟨hd, hroot, hbase, hnb⟩
  have hPermρ : ρ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) :=
    (hMakeFrame "kuhn.perm" (by decide)).trans hperm
  have hNeighborPermρ : ρ.arrs "neighbor.perm" = List.replicate (d + 1) 0 :=
    (hMakeFrame "neighbor.perm" (by decide)).trans hnp
  obtain ⟨ν, hRotate, hPermν, hOriginalPermν, hdν, hinν, houtν, hRotateFrame⟩ :=
    SpernerKuhnPermutationRotationRAM.program_spec c.perm true B hRotationB ρ
      ⟨hdρ, hPermρ, hNeighborPermρ⟩
  have hBaseν : ν.arrs "neighbor.base" = List.ofFn (predBase c) :=
    (hRotateFrame "neighbor.base" (by decide)).trans hBaseρ
  have hOriginalBaseν : ν.arrs "kuhn.base" = List.ofFn c.base :=
    (hRotateFrame "kuhn.base" (by decide)).trans
      ((hMakeFrame "kuhn.base" (by decide)).trans hbase)
  have hOriginalPerm : ν.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) :=
    hOriginalPermν.trans hPermρ
  obtain ⟨η, hInstall, hInstalledBase, hInstalledPerm, hdη, hinη, houtη, _⟩ :=
    SpernerKuhnCandidateInstallRAM.program_spec (kuhnCellFields (predCell c hdown))
      B hInstallB ν ⟨hdν, hBaseν.trans hFieldsBase.symm,
        hPermν.trans hFieldsPerm.symm,
        by rw [hOriginalBaseν, List.length_ofFn],
        by rw [hOriginalPerm, List.length_ofFn]⟩
  let τ := η.setVar "kuhn.cellValid" 1
  have hFlag : Run B (.assign "kuhn.cellValid" (.lit 1)) η τ 2 :=
    Run.assign (evalB_lit hOneB)
  have hall : Run B accepted σ τ
      ((44 * (d + 2) + 10) + ((34 * (d + 1) + 6) +
        ((12 * ((d + 1) + 1) + 12 * (d + 1) + 18) + 2))) :=
    hMake.seq (hRotate.seq (hInstall.seq hFlag))
  refine ⟨τ, hall.mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ, Env.setVar]
  · simpa only [τ, Env.setVar, predCell_base] using
      hInstalledBase.trans hFieldsBase
  · simpa only [τ, Env.setVar, predCell_perm, values_right] using
      hInstalledPerm.trans hFieldsPerm
  · exact (hFlag.frame_var "kuhn.dimension" (by decide)).trans hdη
  · exact (hFlag.frame_inp (by decide)).trans (hinη.trans (hinν.trans hinρ))
  · exact (hFlag.out_eq (by decide)).trans (houtη.trans (houtν.trans houtρ))

/-- The fixed front end computes the down-validity guard from the actual
last root, before modifying either original field array. -/
def prepare : Com :=
  .seq (.assign "neighbor.last" (.sub (.var "kuhn.dimension") (.lit 1)))
    (.assign "neighbor.root" (.get "kuhn.perm" (.var "neighbor.last")))

def branch : Com :=
  .ite (.lt (.lit 0) (.get "kuhn.base" (.var "neighbor.root")))
    accepted (.assign "kuhn.cellValid" (.lit 0))

def program : Com := .seq prepare branch

/-- The success bit is unconditional; the output fields on a successful
branch are exactly the manuscript predecessor's fields. -/
theorem program_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : 2 * (d + 1) + q + 2 ^ q.size + 2 ^ (d + 1).size + 128 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" = (if (kuhnLastFacetNeighbor? c).isSome then 1 else 0) ∧
        τ.vars "kuhn.dimension" = d + 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out ∧
        ∀ hdown : DownValid c,
          τ.arrs "kuhn.base" = List.ofFn (predCell c hdown).base ∧
          τ.arrs "kuhn.perm" = List.ofFn (fun i => ((predCell c hdown).perm i).val))
      (120 * (d + 2) + 120) := by
  have hDrop : 2 * (d + 1) + q ≤
      2 * (d + 1) + q + 2 ^ q.size + 2 ^ (d + 1).size :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hCore : 2 * (d + 1) + q + 128 < B :=
    (Nat.add_le_add_right hDrop 128).trans_lt hB
  have hdB : d < B := by omega
  have hDimensionB : d + 1 < B := by omega
  have hOneB : 1 < B := by omega
  have hZeroB : 0 < B := by omega
  have hqB : q < B := by omega
  let r := (c.perm (Fin.last d)).val
  let v := c.base (c.perm (Fin.last d)).castSucc
  have hRootB : r < B := (c.perm (Fin.last d)).isLt.trans hDimensionB
  have hValueB : v < B :=
    (kuhnCell_base_le c (c.perm (Fin.last d)).castSucc).trans_lt hqB
  intro σ ⟨hd, hbase, hperm, hnb, hnp⟩
  have hDimension : (Expr.var "kuhn.dimension").evalB B σ = some (d + 1) :=
    evalB_var_iff.mpr ⟨hd.symm, by rw [hd]; exact hDimensionB⟩
  have hLastEval : (Expr.sub (.var "kuhn.dimension") (.lit 1)).evalB B σ =
      some d := by
    simpa only [Bop.apply_sub, Nat.add_sub_cancel] using
      (evalB_bin (op := .sub) hDimension (evalB_lit hOneB)
        (by simpa only [Bop.apply_sub, Nat.add_sub_cancel] using hdB))
  let σ₁ := σ.setVar "neighbor.last" d
  have hLast : Run B (.assign "neighbor.last"
      (.sub (.var "kuhn.dimension") (.lit 1))) σ σ₁ 4 := Run.assign hLastEval
  have hLastRead : (Expr.var "neighbor.last").evalB B σ₁ = some d := by
    exact evalB_var_iff.mpr
      ⟨by simp [σ₁, Env.setVar], by simpa [σ₁, Env.setVar] using hdB⟩
  have hPermAt : (σ₁.arrs "kuhn.perm")[d]? = some r := by
    change (σ.arrs "kuhn.perm")[d]? = some r
    rw [hperm, List.getElem?_eq_getElem
      (by simpa only [List.length_ofFn] using Nat.lt_succ_self d)]
    simp only [List.getElem_ofFn, r, Fin.last]
  have hRootEval : (Expr.get "kuhn.perm" (.var "neighbor.last")).evalB B σ₁ =
      some r := evalB_get hLastRead hPermAt hRootB
  let ρ := σ₁.setVar "neighbor.root" r
  have hRoot : Run B (.assign "neighbor.root"
      (.get "kuhn.perm" (.var "neighbor.last"))) σ₁ ρ 3 := Run.assign hRootEval
  have hprepare : Run B prepare σ ρ 7 := hLast.seq hRoot
  have hrootρ : ρ.vars "neighbor.root" = r := by simp [ρ, Env.setVar]
  have hdρ : ρ.vars "kuhn.dimension" = d + 1 :=
    (hprepare.frame_var "kuhn.dimension" (by decide)).trans hd
  have harrρ : ρ.arrs = σ.arrs := rfl
  have hinρ : ρ.inp = σ.inp := hprepare.frame_inp (by decide)
  have houtρ : ρ.out = σ.out := hprepare.out_eq (by decide)
  have hRootRead : (Expr.var "neighbor.root").evalB B ρ = some r :=
    evalB_var_iff.mpr ⟨hrootρ.symm, by rw [hrootρ]; exact hRootB⟩
  have hBaseAt : (ρ.arrs "kuhn.base")[r]? = some v := by
    rw [harrρ, hbase, List.getElem?_eq_getElem
      (by simp only [List.length_ofFn, r]; exact Nat.lt_succ_of_lt (c.perm (Fin.last d)).isLt)]
    rw [List.getElem_ofFn]
    rfl
  have hValueEval : (Expr.get "kuhn.base" (.var "neighbor.root")).evalB B ρ =
      some v := evalB_get hRootRead hBaseAt hValueB
  have hGuardEval : (Cond.lt (.lit 0)
      (.get "kuhn.base" (.var "neighbor.root"))).evalB B ρ =
      some (decide (0 < v)) := evalB_condLt (evalB_lit hZeroB) hValueEval
  by_cases hdown : DownValid c
  · have hv : 0 < v := hdown
    have hguard : (Cond.lt (.lit 0)
        (.get "kuhn.base" (.var "neighbor.root"))).evalB B ρ = some true := by
      simpa only [hv, decide_true] using hGuardEval
    obtain ⟨τ, ha, hvalid, hab, hap, hdτ, hinτ, houtτ⟩ :=
      accepted_spec c hdown B hB ρ
        ⟨hdρ, hrootρ, by simpa only [harrρ] using hbase,
          by simpa only [harrρ] using hperm,
          by simpa only [harrρ] using hnb, by simpa only [harrρ] using hnp⟩
    have hb : Run B branch ρ τ (5 + (120 * (d + 2) + 100)) :=
      Run.ite_true hguard ha
    refine ⟨τ, (hprepare.seq hb).mono (by omega), ?_, hdτ,
      hinτ.trans hinρ, houtτ.trans houtρ, ?_⟩
    · simpa [kuhnLastFacetNeighbor?, hdown] using hvalid
    · intro hdown'; exact ⟨hab, hap⟩
  · have hzero : v = 0 := by
      change ¬ 1 ≤ v at hdown
      omega
    have hguard : (Cond.lt (.lit 0)
        (.get "kuhn.base" (.var "neighbor.root"))).evalB B ρ = some false := by
      simpa only [hzero, Nat.lt_irrefl, decide_false] using hGuardEval
    let τ := ρ.setVar "kuhn.cellValid" 0
    have hFlag : Run B (.assign "kuhn.cellValid" (.lit 0)) ρ τ 2 :=
      Run.assign (evalB_lit hZeroB)
    have hb : Run B branch ρ τ 7 := Run.ite_false hguard hFlag
    have hvalid : τ.vars "kuhn.cellValid" = 0 := by simp [τ, Env.setVar]
    have hdτ : τ.vars "kuhn.dimension" = d + 1 :=
      (hFlag.frame_var "kuhn.dimension" (by decide)).trans hdρ
    refine ⟨τ, (hprepare.seq hb).mono (by omega), ?_, hdτ,
      (hFlag.frame_inp (by decide)).trans hinρ,
      (hFlag.out_eq (by decide)).trans houtρ, ?_⟩
    · simpa [kuhnLastFacetNeighbor?, hdown] using hvalid
    · intro hdown'; exact (hdown hdown').elim

end FairDivision.FE.SpernerKuhnLastFacetRAM
