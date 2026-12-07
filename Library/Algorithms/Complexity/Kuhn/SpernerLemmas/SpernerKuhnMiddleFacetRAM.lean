import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellValidityRAM
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnInteriorNeighbor
import Mathlib.Tactic

/-!
# Actual middle-facet candidate by two array stores

The manuscript's adjacent-root transposition is performed on the physical
forward-permutation array. The same complete raw-cell validator determines
whether its moved vertex stays in the simplex. Thus a failed facet move is
an actual computed rejection, with no assumed geometric success witness.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnMiddleFacetRAM

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnCellFieldReadRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Bounded binary fields of the flipped candidate, before checking its
single potentially invalid vertex. -/
def fields {d q : ℕ} (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) : KuhnCellFields d q where
  base := (kuhnCellFields c).base
  perm j := BitVec.ofNatLT ((flipPerm c.perm m hm0 hmn) j).val
    (((flipPerm c.perm m hm0 hmn) j).isLt.trans_le (Nat.lt_size_self d).le)

private theorem fieldPerm {d q : ℕ} (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) :
    kuhnFieldPermFun (fields c m hm0 hmn) = flipPerm c.perm m hm0 hmn := by
  funext j
  apply Fin.ext
  simp [fields,kuhnFieldPermFun,((flipPerm c.perm m hm0 hmn) j).isLt]

/-- Raw candidate validation is exactly the reference middle-facet move. -/
theorem fields_decode {d q : ℕ} (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) :
    kuhnCellFromFields? (fields c m hm0 hmn) = kuhnMiddleFacetNeighbor? c m := by
  let p := flipPerm c.perm m hm0 hmn
  have hrange : ∀ j : Fin d, ((fields c m hm0 hmn).perm j).toNat < d := by
    intro j; simpa [fields,p] using (p j).isLt
  have hinj : Function.Injective (kuhnFieldPermFun (fields c m hm0 hmn)) := by
    rw [fieldPerm]
    exact p.injective
  have hp : kuhnFieldPerm (fields c m hm0 hmn) hinj = p := by
    apply Equiv.ext
    intro j
    exact congrFun (fieldPerm c m hm0 hmn) j
  by_cases hv : ∀ i, 0 ≤ (c.base i : ℤ) + voff p m i
  · have hf : fields c m hm0 hmn = kuhnCellFields (flipCell c m hm0 hmn hv) := by
      cases c
      rfl
    rw [hf,kuhnCellFromFields?_fields]
    simp [kuhnMiddleFacetNeighbor?,hm0,hmn,hv,p]
  · have hbad : ¬ ∀ k i : Fin (d + 1),
        0 ≤ (((fields c m hm0 hmn).base i).toNat : ℤ) +
          voff (kuhnFieldPerm (fields c m hm0 hmn) hinj) k i := by
      intro h
      apply hv
      intro i
      have hAt := h m i
      rw [hp] at hAt
      simpa only [fields, kuhnCellFields, BitVec.toNat_ofNatLT] using hAt
    simp [kuhnCellFromFields?,hrange,hinj,hbad,
      kuhnMiddleFacetNeighbor?,hm0,hmn,hv,p]

/-- Swapping the two adjacent positions realizes the exact forward fields. -/
theorem swap_list {d : ℕ} (p : Equiv.Perm (Fin d)) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) :
    ((List.ofFn (fun i => (p i).val)).set (m.val - 1) (p ⟨m.val,hmn⟩).val).set
        m.val (p ⟨m.val - 1,by omega⟩).val =
      List.ofFn (fun i => ((flipPerm p m hm0 hmn) i).val) := by
  apply List.ext_getElem
  · simp only [List.length_set, List.length_ofFn]
  · intro i hi hj
    have hid : i < d := by simpa only [List.length_ofFn] using hj
    by_cases hRight : m.val = i
    · have hFin : (⟨i, hid⟩ : Fin d) = ⟨m.val, hmn⟩ := Fin.ext hRight.symm
      simp only [List.getElem_set, if_pos hRight, List.getElem_ofFn,
        flipPerm, Equiv.Perm.mul_apply, hFin, Equiv.swap_apply_right]
    · by_cases hLeft : m.val - 1 = i
      · have hFin : (⟨i, hid⟩ : Fin d) = ⟨m.val - 1, by omega⟩ :=
          Fin.ext hLeft.symm
        simp only [List.getElem_set, if_neg hRight, if_pos hLeft,
          List.getElem_ofFn, flipPerm, Equiv.Perm.mul_apply, hFin,
          Equiv.swap_apply_left]
      · have hFinLeft : (⟨i, hid⟩ : Fin d) ≠ ⟨m.val - 1, by omega⟩ := by
          intro h
          exact hLeft (congrArg Fin.val h).symm
        have hFinRight : (⟨i, hid⟩ : Fin d) ≠ ⟨m.val, hmn⟩ := by
          intro h
          exact hRight (congrArg Fin.val h).symm
        simp only [List.getElem_set, if_neg hRight, if_neg hLeft,
          List.getElem_ofFn, flipPerm, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne hFinLeft hFinRight]

/-- The source makes the literal two stores before running the shared
complete candidate-validity command. -/
def swap : Com :=
  .seq (.assign "facet.left" (.sub (.var "facet.index") (.lit 1)))
    (.seq (.assign "facet.leftRoot" (.get "kuhn.perm" (.var "facet.left")))
      (.seq (.assign "facet.rightRoot" (.get "kuhn.perm" (.var "facet.index")))
        (.seq (.store "kuhn.perm" (.var "facet.left") (.var "facet.rightRoot"))
          (.store "kuhn.perm" (.var "facet.index") (.var "facet.leftRoot")))))

def program : Com := .seq swap SpernerKuhnCellValidityRAM.program

theorem swap_spec {d q : ℕ} (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) (B : ℕ) (hB : d + 8 < B) :
    Spec B (fun σ => σ.vars "facet.index" = m.val ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val))
      swap
      (fun σ τ => τ.arrs "kuhn.perm" = permValues (fields c m hm0 hmn) ∧
        τ.vars "facet.index" = m.val ∧
        (∀ a ≠ "kuhn.perm", τ.arrs a = σ.arrs a) ∧
        τ.inp = σ.inp ∧ τ.out = σ.out) 20 := by
  have hleft : m.val - 1 < d := by omega
  have hOneB : 1 < B := by omega
  have hIndexB : m.val < B := by omega
  have hLeftB : m.val - 1 < B := by omega
  let leftRoot := (c.perm ⟨m.val - 1,hleft⟩).val
  let rightRoot := (c.perm ⟨m.val,hmn⟩).val
  have hLeftRootB : leftRoot < B := by
    have h := (c.perm ⟨m.val - 1,hleft⟩).isLt
    dsimp only [leftRoot]
    omega
  have hRightRootB : rightRoot < B := by
    have h := (c.perm ⟨m.val,hmn⟩).isLt
    dsimp only [rightRoot]
    omega
  intro σ ⟨hm,hperm⟩
  let σ₁ := σ.setVar "facet.left" (m.val - 1)
  let σ₂ := σ₁.setVar "facet.leftRoot" leftRoot
  let σ₃ := σ₂.setVar "facet.rightRoot" rightRoot
  let σ₄ := σ₃.setArr "kuhn.perm" (m.val - 1) rightRoot
  let τ := σ₄.setArr "kuhn.perm" m.val leftRoot
  have hIndexEval : (Expr.var "facet.index").evalB B σ = some m.val :=
    evalB_var_iff.mpr ⟨hm.symm, by rw [hm]; exact hIndexB⟩
  have hSub : (Expr.sub (.var "facet.index") (.lit 1)).evalB B σ =
      some (m.val - 1) := by
    simpa only [Expr.sub_def, Bop.apply_sub] using
      (evalB_bin (op := .sub) hIndexEval (evalB_lit hOneB)
        (by simpa only [Bop.apply_sub] using hLeftB))
  have h₁ : Run B (.assign "facet.left"
      (.sub (.var "facet.index") (.lit 1))) σ σ₁ 4 := by
    simpa only [σ₁, Expr.sub_def, Expr.size] using Run.assign hSub
  have hLeftEval₁ : (Expr.var "facet.left").evalB B σ₁ = some (m.val - 1) :=
    evalB_var_iff.mpr ⟨by simp [σ₁, Env.setVar], by
      simpa [σ₁, Env.setVar] using hLeftB⟩
  have hGetLeft : (σ₁.arrs "kuhn.perm")[m.val - 1]? = some leftRoot := by
    change (σ.arrs "kuhn.perm")[m.val - 1]? = some leftRoot
    rw [hperm]
    simp only [List.getElem?_ofFn, dif_pos hleft]
    rfl
  have hReadLeft : (Expr.get "kuhn.perm" (.var "facet.left")).evalB B σ₁ =
      some leftRoot := evalB_get hLeftEval₁ hGetLeft hLeftRootB
  have h₂ : Run B (.assign "facet.leftRoot"
      (.get "kuhn.perm" (.var "facet.left"))) σ₁ σ₂ 3 := by
    simpa only [σ₂, Expr.size] using Run.assign hReadLeft
  have hIndexEval₂ : (Expr.var "facet.index").evalB B σ₂ = some m.val :=
    evalB_var_iff.mpr ⟨by simp [σ₂, σ₁, Env.setVar, hm], by
      simpa [σ₂, σ₁, Env.setVar, hm] using hIndexB⟩
  have hGetRight : (σ₂.arrs "kuhn.perm")[m.val]? = some rightRoot := by
    change (σ.arrs "kuhn.perm")[m.val]? = some rightRoot
    rw [hperm]
    simp only [List.getElem?_ofFn, dif_pos hmn]
    rfl
  have hReadRight : (Expr.get "kuhn.perm" (.var "facet.index")).evalB B σ₂ =
      some rightRoot := evalB_get hIndexEval₂ hGetRight hRightRootB
  have h₃ : Run B (.assign "facet.rightRoot"
      (.get "kuhn.perm" (.var "facet.index"))) σ₂ σ₃ 3 := by
    simpa only [σ₃, Expr.size] using Run.assign hReadRight
  have hLeftEval₃ : (Expr.var "facet.left").evalB B σ₃ = some (m.val - 1) :=
    evalB_var_iff.mpr ⟨by simp [σ₃, σ₂, σ₁, Env.setVar], by
      simpa [σ₃, σ₂, σ₁, Env.setVar] using hLeftB⟩
  have hRightRootEval₃ : (Expr.var "facet.rightRoot").evalB B σ₃ = some rightRoot :=
    evalB_var_iff.mpr ⟨by simp [σ₃, Env.setVar], by
      simpa [σ₃, Env.setVar] using hRightRootB⟩
  have hLeftLength : m.val - 1 < (σ₃.arrs "kuhn.perm").length := by
    change m.val - 1 < (σ.arrs "kuhn.perm").length
    rw [hperm, List.length_ofFn]
    exact hleft
  have h₄ : Run B (.store "kuhn.perm" (.var "facet.left")
      (.var "facet.rightRoot")) σ₃ σ₄ 3 := by
    simpa only [σ₄, Expr.size] using
      Run.store hLeftEval₃ hRightRootEval₃ hLeftLength
  have hIndexEval₄ : (Expr.var "facet.index").evalB B σ₄ = some m.val :=
    evalB_var_iff.mpr ⟨by simp [σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr, hm], by
      simpa [σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr, hm] using hIndexB⟩
  have hLeftRootEval₄ : (Expr.var "facet.leftRoot").evalB B σ₄ = some leftRoot :=
    evalB_var_iff.mpr ⟨by simp [σ₄, σ₃, σ₂, Env.setVar, Env.setArr], by
      simpa [σ₄, σ₃, σ₂, Env.setVar, Env.setArr] using hLeftRootB⟩
  have hRightLength : m.val < (σ₄.arrs "kuhn.perm").length := by
    simpa [σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr, hperm] using hmn
  have h₅ : Run B (.store "kuhn.perm" (.var "facet.index")
      (.var "facet.leftRoot")) σ₄ τ 3 := by
    simpa only [τ, Expr.size] using
      Run.store hIndexEval₄ hLeftRootEval₄ hRightLength
  have hNative : Run B swap σ τ 16 := by
    simpa only [swap] using h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))
  refine ⟨τ, hNative.mono (by decide : 16 ≤ 20), ?_, ?_, ?_, rfl, rfl⟩
  · simpa [τ, σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr, hperm,
      permValues, fields, leftRoot, rightRoot] using swap_list c.perm m hm0 hmn
  · simpa [τ, σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr] using hm
  · intro a ha
    simp [τ, σ₄, σ₃, σ₂, σ₁, Env.setVar, Env.setArr, ha]

/-- The middle-facet success bit is exactly the optional mathematical
neighbor's success bit; the actual candidate fields are retained. -/
theorem program_spec {d q : ℕ} (c : Cell d q) (m : Fin (d + 1))
    (hm0 : 0 < m.val) (hmn : m.val < d) (B : ℕ)
    (hB : d + (d + 1) * (2 ^ q.size + 1) + 2 ^ d.size + q + 64 < B) :
    Spec B (fun σ => σ.vars "kuhn.dimension" = d ∧ σ.vars "kuhn.q" = q ∧
      σ.vars "facet.index" = m.val ∧ σ.arrs "kuhn.base" = List.ofFn c.base ∧
      σ.arrs "kuhn.perm" = List.ofFn (fun i => (c.perm i).val) ∧
      (σ.arrs "kuhn.inverse").length = d)
      program
      (fun σ τ => τ.vars "kuhn.cellValid" =
          (if (kuhnMiddleFacetNeighbor? c m).isSome then 1 else 0) ∧
        τ.arrs "kuhn.base" = List.ofFn c.base ∧
        τ.arrs "kuhn.perm" = permValues (fields c m hm0 hmn) ∧
        τ.vars "kuhn.dimension" = d ∧ τ.vars "facet.index" = m.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (500 * (d + 1) ^ 2 + 120) := by
  have hDimensionLe : d ≤
      d + (d + 1) * (2 ^ q.size + 1) + 2 ^ d.size + q :=
    ((Nat.le_add_right d ((d + 1) * (2 ^ q.size + 1))).trans
      (Nat.le_add_right (d + (d + 1) * (2 ^ q.size + 1)) (2 ^ d.size))).trans
      (Nat.le_add_right (d + (d + 1) * (2 ^ q.size + 1) + 2 ^ d.size) q)
  have hSwapB : d + 8 < B :=
    (Nat.add_le_add hDimensionLe (by decide : 8 ≤ 64)).trans_lt hB
  have hBaseFields : baseValues (fields c m hm0 hmn) = List.ofFn c.base := by
    simp only [baseValues, fields, kuhnCellFields, BitVec.toNat_ofNatLT]
  intro σ ⟨hd, hq, hm, hbase, hperm, hinverse⟩
  obtain ⟨ρ, hSwap, hPermρ, hIndexρ, hArraysρ, hInρ, hOutρ⟩ :=
    swap_spec c m hm0 hmn B hSwapB σ ⟨hm, hperm⟩
  have hdρ : ρ.vars "kuhn.dimension" = d :=
    (hSwap.frame_var "kuhn.dimension" (by decide)).trans hd
  have hqρ : ρ.vars "kuhn.q" = q :=
    (hSwap.frame_var "kuhn.q" (by decide)).trans hq
  have hBaseρ : ρ.arrs "kuhn.base" = baseValues (fields c m hm0 hmn) :=
    ((hArraysρ "kuhn.base" (by decide)).trans hbase).trans hBaseFields.symm
  have hInverseρ : (ρ.arrs "kuhn.inverse").length = d := by
    rw [hArraysρ "kuhn.inverse" (by decide)]
    exact hinverse
  obtain ⟨τ, hValid, hFlagτ, hdτ, _, hBaseτ, hPermτ, hInτ, hOutτ, _⟩ :=
    SpernerKuhnCellValidityRAM.program_spec (fields c m hm0 hmn) B hB
      ρ ⟨hdρ, hqρ, hBaseρ, hPermρ, hInverseρ⟩
  have hRun : Run B program σ τ (500 * (d + 1) ^ 2 + 120) := by
    exact (hSwap.seq hValid).mono (by omega)
  refine ⟨τ, hRun, ?_, hBaseτ.trans hBaseFields, hPermτ, hdτ, ?_,
    hInτ.trans hInρ, hOutτ.trans hOutρ⟩
  · rw [fields_decode c m hm0 hmn] at hFlagτ
    exact hFlagτ
  · exact (hValid.frame_var "facet.index" (by decide)).trans hIndexρ

end FairDivision.FE.SpernerKuhnMiddleFacetRAM
