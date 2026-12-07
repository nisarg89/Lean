import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationRotationRAM
import Algorithms.Complexity.Kuhn.WordPrograms.SpernerKuhnArrayBankRenameRAM
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftFields
import Algorithms.Complexity.Kuhn.OrientedPaths.SpernerKuhnFaceLiftCell
import BalancedEF1fPO.Proofs.Shared.Pricing.Labels.Words.SpernerRegisterBitLength
import Mathlib.Tactic

/-!
# Concrete higher-face candidate in a separate, larger array bank

The lift moves one unit from the old final coordinate to the new final
coordinate and prepends the new final root. All remaining values are copied
literally. The input cell arrays are preserved, and no attempt is made to
change their extents. The proved bank-renaming adapter lets later label and
word-writer commands use these actual larger candidate arrays.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2048
attribute [-simp] List.ofFn_succ

namespace FairDivision.FE.SpernerKuhnFaceLiftRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnPermutationRotationRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame

theorem base_value {d q : ℕ} (c : Cell (d + 1) q) (i : Fin (d + 3)) :
    (kuhnFaceLiftCell c).base i =
      if i.val < d + 2 then
        (List.ofFn c.base)[i.val]! - (if i.val = d + 1 then 1 else 0)
      else 1 := by
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
  · simp [kuhnFaceLiftCell,kuhnFaceLiftBase,Fin.ext_iff,
      getElem!_pos, j.isLt] <;> split_ifs <;> simp_all
  · simp [kuhnFaceLiftCell,kuhnFaceLiftBase]

theorem perm_value {d q : ℕ} (c : Cell (d + 1) q) (i : Fin (d + 2)) :
    ((kuhnFaceLiftCell c).perm i).val =
      if i.val = 0 then d + 1 else
        (List.ofFn (fun j => (c.perm j).val))[i.val - 1]! := by
  cases i using Fin.cases with
  | zero => simp [kuhnFaceLiftCell]
  | succ i =>
      have h := kuhnFaceLiftPermFields_eq c.perm i.succ
      simp only [kuhnFaceLiftPermFields_succ] at h
      simpa [kuhnFaceLiftCell,getElem!_pos, i.isLt] using
        (congrArg Fin.val h).symm

def baseStep : Com :=
  .seq (.ite (.lt (.var "lift.i") (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "lift.value" (.get "kuhn.base" (.var "lift.i")))
      (.ite (.eq (.var "lift.i") (.var "kuhn.dimension"))
        (.assign "lift.value" (.sub (.var "lift.value") (.lit 1))) .skip))
    (.assign "lift.value" (.lit 1)))
    (.seq (.store "neighbor.base" (.var "lift.i") (.var "lift.value"))
      (.assign "lift.i" (.add (.var "lift.i") (.lit 1))))

def makeBase : Com :=
  .seq (.assign "lift.count" (.add (.var "kuhn.dimension") (.lit 2)))
    (.seq (.assign "lift.i" (.lit 0))
      (.while (.lt (.var "lift.i") (.var "lift.count")) baseStep))

def permStep : Com :=
  .seq (.ite (.eq (.var "lift.i") (.lit 0))
    (.assign "lift.value" (.var "kuhn.dimension"))
    (.assign "lift.value" (.get "kuhn.perm" (.sub (.var "lift.i") (.lit 1)))))
    (.seq (.store "neighbor.perm" (.var "lift.i") (.var "lift.value"))
      (.assign "lift.i" (.add (.var "lift.i") (.lit 1))))

def makePerm : Com :=
  .seq (.assign "lift.count" (.add (.var "kuhn.dimension") (.lit 1)))
    (.seq (.assign "lift.i" (.lit 0))
      (.while (.lt (.var "lift.i") (.var "lift.count")) permStep))

private def BaseInvariant {d q : ℕ} (c : Cell (d + 1) q) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "lift.count" = d + 3 ∧
    σ.vars "lift.i" ≤ d + 3 ∧ σ.arrs "kuhn.base" = List.ofFn c.base ∧
    σ.arrs "neighbor.base" = writtenPrefix (kuhnFaceLiftCell c).base (σ.vars "lift.i")

private def PermInvariant {d q : ℕ} (c : Cell (d + 1) q) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "lift.count" = d + 2 ∧
    σ.vars "lift.i" ≤ d + 2 ∧
    σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
    σ.arrs "neighbor.perm" = writtenPrefix (fun i => ((kuhnFaceLiftCell c).perm i).val)
      (σ.vars "lift.i")

private theorem prefix_length {t : ℕ} (v : Fin t→ℕ) (k : ℕ) : (writtenPrefix v k).length=t := by simp [writtenPrefix]

private theorem baseStep_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => BaseInvariant c σ ∧ σ.vars "lift.i" < d + 3)
      baseStep
      (fun σ τ => BaseInvariant c τ ∧ τ.vars "lift.i" = σ.vars "lift.i" + 1) 40 := by
  intro σ ⟨hI,hi⟩
  let i : Fin (d + 3) := ⟨σ.vars "lift.i",hi⟩
  have hv := base_value c i
  have hset := writtenPrefix_step (kuhnFaceLiftCell c).base i.val i.isLt
  have hsource (k : ℕ) (hk : k < d + 2) : (List.ofFn c.base)[k]! ≤ q := by
    simpa [getElem!_pos, hk] using kuhnCell_base_le c ⟨k,hk⟩
  have bound (k : Fin (d+2)) := kuhnCell_base_le c k
  unfold baseStep
  run_vcg
  all_goals simp_all [BaseInvariant,i,Env.setVar,Env.setArr,prefix_length]
  all_goals try omega
  all_goals try (apply Nat.lt_of_le_of_lt (kuhnCell_base_le c _) (by omega))
  all_goals try (apply Nat.lt_of_le_of_lt (Nat.sub_le _ _); exact Nat.lt_of_le_of_lt (kuhnCell_base_le c _) (by omega))
  all_goals
    refine ⟨by omega, ?_⟩
    first
    | have inside : σ.vars "lift.i" < d + 2 := by omega
      simpa only [if_pos inside] using hset
    | have outside : ¬ σ.vars "lift.i" < d + 2 := by omega
      simpa only [if_neg outside] using hset

private theorem permStep_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => PermInvariant c σ ∧ σ.vars "lift.i" < d + 2)
      permStep
      (fun σ τ => PermInvariant c τ ∧ τ.vars "lift.i" = σ.vars "lift.i" + 1) 24 := by
  intro σ ⟨hI,hi⟩
  let i : Fin (d + 2) := ⟨σ.vars "lift.i",hi⟩
  have hv := perm_value c i
  have hset := writtenPrefix_step (fun j => ((kuhnFaceLiftCell c).perm j).val) i.val i.isLt
  have hsource (k : ℕ) (hk : k < d + 1) :
      (List.ofFn (fun j => (c.perm j).val))[k]! < d + 1 := by
    simpa [getElem!_pos, hk] using (c.perm ⟨k,hk⟩).isLt
  unfold permStep
  run_vcg
  all_goals simp_all [PermInvariant,i,Env.setVar,Env.setArr,prefix_length]
  all_goals try omega

theorem makeBase_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "neighbor.base" = List.replicate (d + 3) 0)
      makeBase
      (fun σ τ => τ.arrs "neighbor.base" = List.ofFn (kuhnFaceLiftCell c).base ∧
        τ.vars "kuhn.dimension" = d + 1 ∧
        (∀ a ≠ "neighbor.base", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (44 * (d + 3) + 10) := by
  let I := BaseInvariant c
  have hloop := Spec.forRangeZero "lift.i" "lift.count" I (d + 3) 40 (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (baseStep_spec c B hB)
  intro σ hσ
  suffices core : ∃ τ,Run B makeBase σ τ (44 * (d + 3) + 10) ∧ τ.arrs "neighbor.base" = List.ofFn (kuhnFaceLiftCell c).base ∧ τ.vars "kuhn.dimension" = d + 1 by
    obtain ⟨τ,hr,ha,hd⟩:=core
    refine ⟨τ,hr,ha,hd,?_,hr.frame_inp (by decide),hr.out_eq (by decide)⟩
    intro a h
    exact hr.frame_arr a (by simp [makeBase,baseStep,Com.warrs,h])
  unfold makeBase
  run_vcg [hloop]
  all_goals simp_all [I,BaseInvariant,writtenPrefix,Env.setVar,List.ofFn_const,List.replicate_succ]
  all_goals try omega
  all_goals try (funext i; simp only [ite_eq_left_iff]; intro h;have := i.isLt; omega)


theorem makePerm_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ)
    (hB : d + q + 32 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 2) 0)
      makePerm
      (fun σ τ => τ.arrs "neighbor.perm" = List.ofFn (fun i => ((kuhnFaceLiftCell c).perm i).val) ∧
        τ.vars "kuhn.dimension" = d + 1 ∧
        (∀ a ≠ "neighbor.perm", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (28 * (d + 2) + 10) := by
  let I := PermInvariant c
  have hloop := Spec.forRangeZero "lift.i" "lift.count" I (d + 2) 24 (by omega)
    (fun _ h => h.2.2.1) (fun _ h => h.2.1) (permStep_spec c B hB)
  intro σ hσ
  suffices core : ∃ τ,Run B makePerm σ τ (28 * (d + 2) + 10) ∧ τ.arrs "neighbor.perm" = List.ofFn (fun i => ((kuhnFaceLiftCell c).perm i).val) ∧ τ.vars "kuhn.dimension" = d + 1 by
    obtain ⟨τ,hr,ha,hd⟩:=core
    refine ⟨τ,hr,ha,hd,?_,hr.frame_inp (by decide),hr.out_eq (by decide)⟩
    intro a h
    exact hr.frame_arr a (by simp [makePerm,permStep,Com.warrs,h])
  unfold makePerm
  run_vcg [hloop]
  all_goals simp_all [I,PermInvariant,writtenPrefix,Env.setVar,List.ofFn_const,List.replicate_succ]
  all_goals try omega
  all_goals try (funext i; simp only [ite_eq_left_iff]; intro h;have := i.isLt; omega)


/-- Only candidate metadata changes after both larger arrays are written. -/
def finish : Com :=
  .seq (.assign "state.face" (.add (.var "state.face") (.lit 1)))
    (.seq (.assign "kuhn.dimension" (.add (.var "kuhn.dimension") (.lit 1)))
      (.seq (SpernerRecordedSlotMeshRAM.measure "kuhn.dimension" "kuhn.dbits")
        (.assign "kuhn.cellValid" (.lit 1))))

def program : Com := .seq makeBase (.seq makePerm finish)

/-- Accepted upward branch, ready for the renamed candidate-bank writer or
coordinate evaluator. The exact original arrays remain available. -/
theorem program_spec {d q : ℕ} (c : Cell (d + 1) q) (B : ℕ) (face : ℕ)
    (hB : d + q + face + 64 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "state.face" = face ∧
      σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      σ.arrs "neighbor.base" = List.replicate (d + 3) 0 ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 2) 0)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" = 1 ∧ τ.vars "kuhn.dimension" = d + 2 ∧
        τ.vars "kuhn.dbits" = (d + 2).size ∧ τ.vars "state.face" = face + 1 ∧
        τ.arrs "neighbor.base" = List.ofFn (kuhnFaceLiftCell c).base ∧
        τ.arrs "neighbor.perm" = List.ofFn (fun i => ((kuhnFaceLiftCell c).perm i).val) ∧
        τ.arrs "kuhn.base" = σ.arrs "kuhn.base" ∧ τ.arrs "kuhn.perm" = σ.arrs "kuhn.perm" ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (44 * (d + 3) + 28 * (d + 2) + 12 * (d + 2).size + 42) := by
  have hb := spec_with_write_frame ["state.face"] (makeBase_spec c B (by omega))
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hp := spec_with_write_frame ["state.face"] (makePerm_spec c B (by omega))
    (by intro x hx; simp only [List.mem_singleton] at hx; subst x; decide)
  have hm := spec_with_fields ["state.face","kuhn.dimension"]
    (SpernerRecordedSlotMeshRAM.measure_spec "kuhn.dimension" "kuhn.dbits" B (d + 2)
      (by omega) (by omega))
    (by intro x hx; simp only [List.mem_cons,List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> decide) (by decide)
  intro σ hσ
  unfold program finish
  run_vcg [hb,hp,hm]
  all_goals simp_all [FieldsAgree]
  all_goals try omega

end FairDivision.FE.SpernerKuhnFaceLiftRAM
