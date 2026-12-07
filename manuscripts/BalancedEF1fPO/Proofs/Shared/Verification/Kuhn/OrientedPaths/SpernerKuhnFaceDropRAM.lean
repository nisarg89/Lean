import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceDropGuard
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationRotationRAM
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnArrayBankRenameRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRegisterBitLength
import Mathlib.Tactic

/-!
# Concrete lower-face candidate in the separate candidate bank

The machine compares the actual final base coordinate with one and the
actual first root with the final root. On success, it copies the retained
base coordinates, restores the final retained unit, and copies the forward
root tail. The source cell arrays remain available to every other local
candidate. The two field guards were proved equivalent to the existing
finite zero-facet test in `SpernerKuhnFaceDropGuard`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
attribute [-simp] List.ofFn_succ

namespace FairDivision.FE.SpernerKuhnFaceDropRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnFaceDropGuard SpernerKuhnPermutationRotationRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame

def baseStep : Com :=
  .seq (.assign "drop.value" (.get "kuhn.base" (.var "drop.i")))
    (.seq (.ite (.eq (.var "drop.i") (.sub (.var "kuhn.dimension") (.lit 1)))
      (.assign "drop.value" (.add (.var "drop.value") (.lit 1))) .skip)
      (.seq (.store "neighbor.base" (.var "drop.i") (.var "drop.value"))
        (.assign "drop.i" (.add (.var "drop.i") (.lit 1)))))

def makeBase : Com :=
  .seq (.assign "drop.count" (.var "kuhn.dimension"))
    (.seq (.assign "drop.i" (.lit 0))
      (.while (.lt (.var "drop.i") (.var "drop.count")) baseStep))

def permStep : Com :=
  .seq (.store "neighbor.perm" (.var "drop.i")
      (.get "kuhn.perm" (.add (.var "drop.i") (.lit 1))))
    (.assign "drop.i" (.add (.var "drop.i") (.lit 1)))

def makePerm : Com :=
  .seq (.assign "drop.count" (.sub (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "drop.i" (.lit 0))
      (.while (.lt (.var "drop.i") (.var "drop.count")) permStep))

private def BaseInvariant {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 2 ∧ σ.vars "drop.count" = d + 2 ∧
    σ.vars "drop.i" ≤ d + 2 ∧ σ.arrs "kuhn.base" = List.ofFn c.base ∧
    σ.arrs "neighbor.base" = writtenPrefix (lower c h).base (σ.vars "drop.i")

private def PermInvariant {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 2 ∧ σ.vars "drop.count" = d + 1 ∧
    σ.vars "drop.i" ≤ d + 1 ∧ σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
    σ.arrs "neighbor.perm" = writtenPrefix (fun i => ((lower c h).perm i).val) (σ.vars "drop.i")

private theorem prefix_length {t : ℕ} (v : Fin t→ℕ) (k : ℕ) : (writtenPrefix v k).length=t := by simp [writtenPrefix]

private theorem baseStep_spec {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => BaseInvariant c h σ ∧ σ.vars "drop.i" < d + 2)
      baseStep
      (fun σ τ => BaseInvariant c h τ ∧ τ.vars "drop.i" = σ.vars "drop.i" + 1) 28 := by
  intro σ ⟨hI,hi⟩
  let i : Fin (d + 2) := ⟨σ.vars "drop.i",hi⟩
  have hv := lower_base c h i
  have hb := kuhnCell_base_le c i.castSucc
  have hset := writtenPrefix_step (lower c h).base i.val i.isLt
  unfold baseStep
  run_vcg
  all_goals simp_all [BaseInvariant,i,Env.setVar,Env.setArr,prefix_length]
  all_goals try omega

private theorem permStep_spec {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => PermInvariant c h σ ∧ σ.vars "drop.i" < d + 1)
      permStep
      (fun σ τ => PermInvariant c h τ ∧ τ.vars "drop.i" = σ.vars "drop.i" + 1) 12 := by
  intro σ ⟨hI,hi⟩
  let i : Fin (d + 1) := ⟨σ.vars "drop.i",hi⟩
  have hv := lower_perm c h i
  have hp := (c.perm i.succ).isLt
  have hset := writtenPrefix_step (fun j => ((lower c h).perm j).val) i.val i.isLt
  unfold permStep
  run_vcg
  all_goals simp_all [PermInvariant,i,Env.setVar,Env.setArr,prefix_length]
  all_goals try omega

theorem makeBase_spec {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 2 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0)
      makeBase
      (fun σ τ => τ.arrs "neighbor.base" = List.ofFn (lower c h).base ∧
        τ.vars "kuhn.dimension" = d + 2 ∧
        (∀ a ≠ "neighbor.base", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * (d + 2) + 8) := by
  let I := BaseInvariant c h
  have hloop := Spec.forRangeZero "drop.i" "drop.count" I (d + 2) 28 (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (baseStep_spec c h B hB)
  intro σ hσ
  suffices core : ∃ τ,Run B makeBase σ τ (32 * (d + 2) + 8) ∧ τ.arrs "neighbor.base" = List.ofFn (lower c h).base ∧ τ.vars "kuhn.dimension" = d + 2 by
    obtain ⟨τ,hr,ha,hd⟩:=core
    refine ⟨τ,hr,ha,hd,?_,hr.frame_inp (by decide),hr.out_eq (by decide)⟩
    intro a h
    exact hr.frame_arr a (by simp [makeBase,baseStep,Com.warrs,h])
  unfold makeBase
  run_vcg [hloop]
  all_goals simp_all [I,BaseInvariant,writtenPrefix,Env.setVar,List.ofFn_const,List.replicate_succ]
  all_goals try omega
  all_goals try (funext i; simp only [ite_eq_left_iff]; intro h;have := i.isLt; omega)


theorem makePerm_spec {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 2 ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      makePerm
      (fun σ τ => τ.arrs "neighbor.perm" = List.ofFn (fun i => ((lower c h).perm i).val) ∧
        τ.vars "kuhn.dimension" = d + 2 ∧
        (∀ a ≠ "neighbor.perm", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (16 * (d + 1) + 10) := by
  let I := PermInvariant c h
  have hloop := Spec.forRangeZero "drop.i" "drop.count" I (d + 1) 12 (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (permStep_spec c h B hB)
  intro σ hσ
  suffices core : ∃ τ,Run B makePerm σ τ (16 * (d + 1) + 10) ∧ τ.arrs "neighbor.perm" = List.ofFn (fun i => ((lower c h).perm i).val) ∧ τ.vars "kuhn.dimension" = d + 2 by
    obtain ⟨τ,hr,ha,hd⟩:=core
    refine ⟨τ,hr,ha,hd,?_,hr.frame_inp (by decide),hr.out_eq (by decide)⟩
    intro a h
    exact hr.frame_arr a (by simp [makePerm,permStep,Com.warrs,h])
  unfold makePerm
  run_vcg [hloop]
  all_goals simp_all [I,PermInvariant,writtenPrefix,Env.setVar,List.ofFn_const,List.replicate_succ]
  all_goals try omega
  all_goals try (funext i; simp only [ite_eq_left_iff]; intro h;have := i.isLt; omega)


def finish : Com :=
  .seq (.assign "state.face" (.sub (.var "state.face") (.lit 1)))
    (.seq (.assign "kuhn.dimension" (.sub (.var "kuhn.dimension") (.lit 1)))
      (.seq (SpernerRecordedSlotMeshRAM.measure "kuhn.dimension" "kuhn.dbits")
        (.assign "kuhn.cellValid" (.lit 1))))

def accepted : Com := .seq makeBase (.seq makePerm finish)

/-- Exact accepted lower-cell fields and their updated metadata. -/
theorem accepted_spec {d q : ℕ} (c : Cell (d + 2) q) (h : Guard c) (B : ℕ)
    (hB : d + q + 64 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 2 ∧ σ.vars "state.face" = d + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      accepted
      (fun σ τ => τ.vars "kuhn.cellValid" = 1 ∧ τ.vars "kuhn.dimension" = d + 1 ∧
        τ.vars "kuhn.dbits" = (d + 1).size ∧ τ.vars "state.face" = d ∧
        τ.arrs "neighbor.base" = List.ofFn (lower c h).base ∧
        τ.arrs "neighbor.perm" = List.ofFn (fun i => ((lower c h).perm i).val) ∧
        τ.arrs "kuhn.base" = σ.arrs "kuhn.base" ∧ τ.arrs "kuhn.perm" = σ.arrs "kuhn.perm" ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (32 * (d + 2) + 16 * (d + 1) + 12 * (d + 1).size + 40) := by
  have hb := spec_with_write_frame ["state.face"] (makeBase_spec c h B (by omega))
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hp := spec_with_write_frame ["state.face"] (makePerm_spec c h B (by omega))
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hm := spec_with_fields ["state.face","kuhn.dimension"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.dimension" "kuhn.dbits" B (d + 1)
      (by omega) (by omega))
    (by intro x hx; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide) (by decide)
  intro σ hσ
  unfold accepted finish
  run_vcg [hb,hp,hm]
  all_goals simp_all [FieldsAgree]
  all_goals try omega

/-- Two actual field reads precede the actual pair of boundary comparisons. -/
def program : Com :=
  .seq (.assign "drop.lastBase" (.get "kuhn.base" (.var "kuhn.dimension")))
    (.seq (.assign "drop.firstRoot" (.get "kuhn.perm" (.lit 0)))
      (.ite (.eq (.var "drop.lastBase") (.lit 1))
        (.ite (.eq (.var "drop.firstRoot") (.sub (.var "kuhn.dimension") (.lit 1)))
          accepted (.assign "kuhn.cellValid" (.lit 0)))
        (.assign "kuhn.cellValid" (.lit 0))))

/-- No successful-drop assumption enters the outer machine theorem. -/
theorem program_spec {d q : ℕ} (c : Cell (d + 2) q) (B : ℕ)
    (hB : d + q + 64 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 2 ∧ σ.vars "state.face" = d + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 2) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" = (if (kuhnFaceDrop? c).isSome then 1 else 0) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out ∧
        ∀ h : Guard c, τ.vars "state.face" = d ∧ τ.vars "kuhn.dimension" = d + 1 ∧
          τ.vars "kuhn.dbits" = (d + 1).size ∧
          τ.arrs "neighbor.base" = List.ofFn (lower c h).base ∧
          τ.arrs "neighbor.perm" = List.ofFn (fun i => ((lower c h).perm i).val))
      (32 * (d + 2) + 16 * (d + 1) + 12 * (d + 1).size + 80) := by
  have hbase := kuhnCell_base_le c ⟨d + 2, by omega⟩
  have hroot := (c.perm 0).isLt
  have guard_fields : Guard c ↔ c.base ⟨d + 2, by omega⟩ = 1 ∧ (c.perm 0).val = d + 1 := by
    change c.base ⟨d + 2, by omega⟩ = 1 ∧ c.perm 0 = Fin.last (d + 1) ↔ _
    simp only [Fin.ext_iff, Fin.val_last]
  intro σ hσ
  by_cases hg : Guard c
  · have ha := accepted_spec c hg B hB
    obtain ⟨hLast, hFirst⟩ := guard_fields.mp hg
    have hSome := (option_success_iff c).mpr hg
    unfold program
    run_vcg [ha]
    all_goals simp_all [hSome, Env.setVar]
    all_goals try omega
  · have hnone : (kuhnFaceDrop? c).isSome = false := by
      exact Bool.eq_false_iff.mpr (fun h => hg ((option_success_iff c).mp h))
    have not_fields : ¬ (c.base ⟨d + 2, by omega⟩ = 1 ∧ (c.perm 0).val = d + 1) :=
      fun fields => hg (guard_fields.mpr fields)
    have ha : Spec B (fun ρ => False) accepted (fun _ _ => False) 0 := by intro ρ h;exact h.elim
    unfold program
    run_vcg [ha]
    all_goals simp_all [hnone, Env.setVar]
    all_goals try omega

end FairDivision.FE.SpernerKuhnFaceDropRAM
