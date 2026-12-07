import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnPermutationInverseRAM
import Algorithms.Complexity.Kuhn.CircuitWitnesses.SpernerKuhnExtremeNeighbor
import Mathlib.Tactic

/-!
# Concrete left/right forward-permutation rotations

Both extreme-facet moves write into a separate candidate array, preserving
the original forward fields for subsequent candidates. The loop count is
read from the dimension register. The only index arithmetic is bounded
natural addition/subtraction and remainder; no permutation table is a
machine literal.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnPermutationRotationRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Zero-based source position of one rotated forward field. -/
def index (right : Bool) (d i : ℕ) : ℕ :=
  if right then (i + d - 1) % d else (i + 1) % d

/-- IMP has no primitive remainder instruction: this is the literal
supported subtraction/multiplication/division expansion. -/
def remainderExpr (e d : Expr) : Expr := .sub e (.mul d (.div e d))

def indexExpr (right : Bool) : Expr :=
  if right then
    remainderExpr (.sub (.add (.var "rotation.i") (.var "kuhn.dimension")) (.lit 1))
      (.var "kuhn.dimension")
  else remainderExpr (.add (.var "rotation.i") (.lit 1)) (.var "kuhn.dimension")

def values {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) (right : Bool) : Fin (d + 1) → ℕ :=
  fun i => (p ⟨index right (d + 1) i.val, by
    unfold index
    split <;> exact Nat.mod_lt _ (Nat.succ_pos d)⟩).val

/-- Reusable written-prefix model for the local field producers. -/
def writtenPrefix {d : ℕ} (f : Fin d → ℕ) (k : ℕ) : List ℕ :=
  List.ofFn (fun j => if j.val < k then f j else 0)

theorem writtenPrefix_step {d : ℕ} (f : Fin d → ℕ) (i : ℕ) (hi : i < d) :
    (writtenPrefix f i).set i (f ⟨i,hi⟩) = writtenPrefix f (i + 1) := by
  apply List.ext_getElem
  · simp [writtenPrefix]
  · intro j hj hk
    have hjd : j < d := by simpa [writtenPrefix] using hk
    by_cases hji : j = i
    · subst j; simp [writtenPrefix,List.getElem_set]
    · have hij : i ≠ j := Ne.symm hji
      have hiff : j < i + 1 ↔ j < i := by omega
      simp only [writtenPrefix, List.getElem_set, List.getElem_ofFn,
        hij, ↓reduceIte]
      simp only [hiff]

def step (right : Bool) : Com :=
  .seq (.store "neighbor.perm" (.var "rotation.i")
      (.get "kuhn.perm" (indexExpr right)))
    (.assign "rotation.i" (.add (.var "rotation.i") (.lit 1)))

def program (right : Bool) : Com :=
  .seq (.assign "rotation.i" (.lit 0))
    (.while (.lt (.var "rotation.i") (.var "kuhn.dimension")) (step right))

private def Invariant {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) (right : Bool) (σ : Env) : Prop :=
  σ.vars "kuhn.dimension" = d + 1 ∧ σ.vars "rotation.i" ≤ d + 1 ∧
    σ.arrs "kuhn.perm" = List.ofFn (fun j => (p j).val) ∧
    σ.arrs "neighbor.perm" = writtenPrefix (values p right) (σ.vars "rotation.i")

private theorem step_spec {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) (right : Bool)
    (B : ℕ) (hB : 2 * (d + 1) + 8 < B) :
    Spec B (fun σ => Invariant p right σ ∧ σ.vars "rotation.i" < d + 1)
      (step right)
      (fun σ τ => Invariant p right τ ∧ τ.vars "rotation.i" = σ.vars "rotation.i" + 1)
      30 := by
  intro σ ⟨⟨hDim, hCount, hPerm, hOut⟩, hi⟩
  let i := σ.vars "rotation.i"
  have hdB : d + 1 < B := by omega
  have hiB : i < B := by dsimp only [i]; omega
  have heI : (Expr.var "rotation.i").evalB B σ = some i :=
    evalB_var hiB
  have heD : (Expr.var "kuhn.dimension").evalB B σ = some (d + 1) := by
    simpa only [hDim] using
      (evalB_var (B := B) (σ := σ) (x := "kuhn.dimension")
        (by rw [hDim]; exact hdB))
  have heOne : (Expr.lit 1).evalB B σ = some 1 := evalB_lit (by omega)
  have hrem (e : Expr) (v : ℕ) (he : e.evalB B σ = some v) (hvB : v < B) :
      (remainderExpr e (.var "kuhn.dimension")).evalB B σ =
        some (v % (d + 1)) := by
    have hdivB : v / (d + 1) < B := (Nat.div_le_self _ _).trans_lt hvB
    have hmulB : (d + 1) * (v / (d + 1)) < B :=
      (Nat.mul_div_le _ _).trans_lt hvB
    have hsubB : v - (d + 1) * (v / (d + 1)) < B :=
      (Nat.sub_le _ _).trans_lt hvB
    have hdiv := evalB_bin (op := .div) he heD
      (by simpa only [Bop.apply_div] using hdivB)
    have hmul := evalB_bin (op := .mul) heD hdiv
      (by simpa only [Bop.apply_mul, Bop.apply_div] using hmulB)
    have hsub := evalB_bin (op := .sub) he hmul
      (by simpa only [Bop.apply_sub, Bop.apply_mul, Bop.apply_div] using hsubB)
    simpa only [remainderExpr, Bop.apply_sub, Bop.apply_mul, Bop.apply_div,
      Nat.mod_eq_sub_mul_div] using hsub
  have heIndex : (indexExpr right).evalB B σ = some (index right (d + 1) i) := by
    cases right
    · change (remainderExpr (.add (.var "rotation.i") (.lit 1))
        (.var "kuhn.dimension")).evalB B σ = some ((i + 1) % (d + 1))
      have hsum : (Expr.add (.var "rotation.i") (.lit 1)).evalB B σ =
          some (i + 1) := evalB_bin heI heOne (by change i + 1 < B; omega)
      exact hrem _ _ hsum (by dsimp only [i]; omega)
    · change (remainderExpr
        (.sub (.add (.var "rotation.i") (.var "kuhn.dimension")) (.lit 1))
        (.var "kuhn.dimension")).evalB B σ = some ((i + (d + 1) - 1) % (d + 1))
      have hsum : (Expr.add (.var "rotation.i") (.var "kuhn.dimension")).evalB B σ =
          some (i + (d + 1)) :=
        evalB_bin heI heD (by change i + (d + 1) < B; dsimp only [i]; omega)
      have hsub : (Expr.sub
          (.add (.var "rotation.i") (.var "kuhn.dimension")) (.lit 1)).evalB B σ =
          some (i + (d + 1) - 1) :=
        evalB_bin hsum heOne (by change i + (d + 1) - 1 < B; dsimp only [i]; omega)
      exact hrem _ _ hsub (by dsimp only [i]; omega)
  have hidx : index right (d + 1) i < d + 1 := by
    unfold index
    split <;> exact Nat.mod_lt _ (Nat.succ_pos d)
  have hread : (σ.arrs "kuhn.perm")[index right (d + 1) i]? =
      some (values p right ⟨i, hi⟩) := by
    rw [hPerm, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hidx)]
    simp only [List.getElem_ofFn, values]
  have hvB : values p right ⟨i, hi⟩ < B :=
    (p ⟨index right (d + 1) i, hidx⟩).isLt.trans hdB
  have heValue : (Expr.get "kuhn.perm" (indexExpr right)).evalB B σ =
      some (values p right ⟨i, hi⟩) := evalB_get heIndex hread hvB
  have hcap : i < (σ.arrs "neighbor.perm").length := by
    rw [hOut]
    simpa only [writtenPrefix, List.length_ofFn] using hi
  let θ := σ.setArr "neighbor.perm" i (values p right ⟨i, hi⟩)
  have hrStore : Run B
      (.store "neighbor.perm" (.var "rotation.i") (.get "kuhn.perm" (indexExpr right)))
      σ θ (1 + (Expr.var "rotation.i").size + (Expr.get "kuhn.perm" (indexExpr right)).size) :=
    Run.store heI heValue hcap
  have heInc : (Expr.add (.var "rotation.i") (.lit 1)).evalB B θ = some (i + 1) :=
    evalB_bin (evalB_var (by change i < B; exact hiB))
      (evalB_lit (by omega : 1 < B)) (by change i + 1 < B; dsimp only [i]; omega)
  let τ := θ.setVar "rotation.i" (i + 1)
  have hrInc : Run B (.assign "rotation.i" (.add (.var "rotation.i") (.lit 1))) θ τ 4 := by
    simpa only [Expr.size] using Run.assign heInc
  have hset := writtenPrefix_step (values p right) i hi
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa only [step] using (hrStore.seq hrInc).mono (K' := 30)
      (by cases right <;> decide)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ, θ, Env.setVar, Env.setArr] using hDim
    · simpa [τ, Env.setVar] using Nat.succ_le_of_lt hi
    · simpa [τ, θ, Env.setVar, Env.setArr] using hPerm
    · simpa [τ, θ, Env.setVar, Env.setArr, hOut, i] using hset
  · simp [τ, Env.setVar, i]

/-- The original array is retained, and all candidate forward fields are
physically written in linear time. -/
theorem program_spec {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) (right : Bool)
    (B : ℕ) (hB : 2 * (d + 1) + 8 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d + 1 ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun j => (p j).val) ∧
      σ.arrs "neighbor.perm" = List.replicate (d + 1) 0)
      (program right)
      (fun σ τ => τ.arrs "neighbor.perm" = List.ofFn (values p right) ∧
        τ.arrs "kuhn.perm" = σ.arrs "kuhn.perm" ∧
        τ.vars "kuhn.dimension" = d + 1 ∧ τ.inp = σ.inp ∧ τ.out = σ.out ∧
        (∀ a ≠ "neighbor.perm", τ.arrs a = σ.arrs a))
      (34 * (d + 1) + 6) := by
  let I := Invariant p right
  have hloop := Spec.forRangeZero "rotation.i" "kuhn.dimension" I (d + 1) 30
    (by omega) (fun _ h => h.2.1) (fun _ h => h.1) (step_spec p right B hB)
  intro σ ⟨hd,hperm,hzero⟩
  have hinit : I (σ.setVar "rotation.i" 0) := by
    simp [I,Invariant,writtenPrefix,hd,hperm,hzero,List.ofFn_const,
      List.replicate_succ]
  obtain ⟨τ,hr,hI,hi⟩ := hloop σ hinit
  refine ⟨τ,by simpa [program] using hr,?_,?_,hI.1,
    hr.frame_inp (by simp [step, Com.reads]),
    hr.out_eq (by simp [step, Com.NoWrite]), ?_⟩
  · simpa [I,Invariant,writtenPrefix,hi] using hI.2.2.2
  · exact hr.frame_arr _ (by simp [step, Com.warrs])
  · intro a ha
    exact hr.frame_arr a (by simp [program,step,Com.warrs,ha])

/-- Natural remainder indices agree with the imported left-rotation. -/
theorem values_left {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) :
    values p false = fun j => ((shiftPerm p) j).val := by
  funext j
  rw [shiftPerm_apply]
  dsimp only [values]
  apply congrArg (fun k => (p k).val)
  apply Fin.ext
  simp [index, Fin.val_add, Fin.val_one']

/-- Natural predecessor indices agree with the imported right-rotation. -/
theorem values_right {d : ℕ} (p : Equiv.Perm (Fin (d + 1))) :
    values p true = fun j => ((predPerm p) j).val := by
  funext j
  rw [predPerm_apply]
  dsimp only [values]
  apply congrArg (fun k => (p k).val)
  apply Fin.ext
  by_cases hj : j = 0
  · subst j
    simp [values,index,zero_sub_one_eq_last,Nat.mod_eq_of_lt]
  · have hjpos : 0 < j.val :=
      Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hj)
    have heq : j.val + (d + 1) - 1 = (j.val - 1) + (d + 1) := by omega
    have hjlt : j.val - 1 < d + 1 := by have := j.isLt; omega
    simp [values,index,Fin.coe_sub_one,hj,heq,Nat.add_mod,Nat.mod_eq_of_lt hjlt]

end FairDivision.FE.SpernerKuhnPermutationRotationRAM
