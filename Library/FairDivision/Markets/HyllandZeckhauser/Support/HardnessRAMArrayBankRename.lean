import Lax808846Proofs.Spec
import Mathlib.Tactic

/-!
# Cost-preserving names for physical RAM array banks

The IMP+ language has fixed-length stores and no array allocation
instruction. Different stages of the FE source writer therefore need
distinct array names when their live arrays have different lengths.
Renaming a bank throughout a command preserves its bounded execution,
input and output tapes, and exact cost. This is a proof;

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RAMArrayBankRename

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Rename every array read in an expression. Scalar variables are
unchanged. -/
def renameExpr (e : String ≃ String) : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .get a i => .get (e a) (renameExpr e i)
  | .bin op i j => .bin op (renameExpr e i) (renameExpr e j)

/-- Rename every array read in a branch condition. -/
def renameCond (e : String ≃ String) : Cond → Cond
  | .eq i j => .eq (renameExpr e i) (renameExpr e j)
  | .lt i j => .lt (renameExpr e i) (renameExpr e j)

/-- Rename reads and stores, retaining all scalar and tape commands. -/
def renameCom (e : String ≃ String) : Com → Com
  | .skip => .skip
  | .assign x v => .assign x (renameExpr e v)
  | .store a i v =>
      .store (e a) (renameExpr e i) (renameExpr e v)
  | .seq c d => .seq (renameCom e c) (renameCom e d)
  | .ite b c d =>
      .ite (renameCond e b) (renameCom e c) (renameCom e d)
  | .while b c =>
      .while (renameCond e b) (renameCom e c)
  | .read x => .read x
  | .write v => .write (renameExpr e v)

/-- In the renamed environment, the new name of an old array carries
exactly its old data. -/
def renameEnv (e : String ≃ String) (σ : Env) : Env :=
  { σ with arrs := fun a => σ.arrs (e.symm a) }

@[simp] theorem renamed_array
    (e : String ≃ String) (σ : Env) (a : String) :
    (renameEnv e σ).arrs (e a) = σ.arrs a := by
  simp [renameEnv]

@[simp] theorem renameEnv_symm
    (e : String ≃ String) (σ : Env) :
    renameEnv e.symm (renameEnv e σ) = σ := by
  cases σ with
  | mk vars arrs inp out =>
      simp [renameEnv, Function.comp_def]

@[simp] theorem renameExpr_size
    (e : String ≃ String) (v : Expr) :
    (renameExpr e v).size = v.size := by
  induction v with
  | lit n => rfl
  | var x => rfl
  | get a i ih => simp [renameExpr, Expr.size, ih]
  | bin op i j ihi ihj =>
      simp [renameExpr, Expr.size, ihi, ihj]

@[simp] theorem renameCond_size
    (e : String ≃ String) (b : Cond) :
    (renameCond e b).size = b.size := by
  cases b <;> simp [renameCond, Cond.size,
    renameExpr_size]

@[simp] theorem renameExpr_evalB
    (e : String ≃ String) (B : ℕ)
    (v : Expr) (σ : Env) :
    (renameExpr e v).evalB B (renameEnv e σ) =
      v.evalB B σ := by
  induction v with
  | lit n => rfl
  | var x => rfl
  | get a i ih =>
      simp only [renameExpr, Expr.evalB, ih, renamed_array]
  | bin op i j ihi ihj =>
      simp [renameExpr, Expr.evalB, ihi, ihj]

@[simp] theorem renameCond_evalB
    (e : String ≃ String) (B : ℕ)
    (b : Cond) (σ : Env) :
    (renameCond e b).evalB B (renameEnv e σ) =
      b.evalB B σ := by
  cases b <;> simp [renameCond, Cond.evalB,
    renameExpr_evalB]

@[simp] theorem renameEnv_setVar
    (e : String ≃ String) (σ : Env)
    (x : String) (v : ℕ) :
    renameEnv e (σ.setVar x v) =
      (renameEnv e σ).setVar x v := by
  cases σ
  rfl

@[simp] theorem renameEnv_setArr
    (e : String ≃ String) (σ : Env)
    (a : String) (i v : ℕ) :
    renameEnv e (σ.setArr a i v) =
      (renameEnv e σ).setArr (e a) i v := by
  apply Env.ext
  · rfl
  · funext b
    by_cases hb : b = e a
    · subst b
      simp [renameEnv, Env.setArr]
    · have hne : e.symm b ≠ a := by
        intro heq
        apply hb
        calc
          b = e (e.symm b) := (e.apply_symm_apply b).symm
          _ = e a := congrArg e heq
      simp [renameEnv, Env.setArr, hb, hne]
  · rfl
  · rfl

@[simp] theorem renameEnv_read
    (e : String ≃ String) (σ : Env)
    (x : String) (v : ℕ) (rest : List ℕ) :
    renameEnv e { σ.setVar x v with inp := rest } =
      { (renameEnv e σ).setVar x v with inp := rest } := by
  cases σ
  rfl

@[simp] theorem renameEnv_write
    (e : String ≃ String) (σ : Env)
    (v : ℕ) :
    renameEnv e { σ with out := σ.out ++ [v] } =
      { renameEnv e σ with out := σ.out ++ [v] } := by
  cases σ
  rfl

/-- Operational array-name equivariance, including exact execution
cost. This is useful for all physical producer stages, not just FE. -/
theorem rename_bigStepB
    {B : ℕ} {c : Com} {σ τ : Env} {k : ℕ}
    (e : String ≃ String)
    (h : BigStepB B c σ τ k) :
    BigStepB B (renameCom e c)
      (renameEnv e σ) (renameEnv e τ) k := by
  induction h with
  | skip =>
      exact BigStepB.skip
  | assign hEval =>
      have hEval' :=
        (renameExpr_evalB e B _ _).trans hEval
      simpa [renameCom, renameExpr_size,
        renameEnv_setVar] using
        (BigStepB.assign hEval')
  | @store σ a i value k v hIndex hValue hBound =>
      have hIndex' :=
        (renameExpr_evalB e B _ _).trans hIndex
      have hValue' :=
        (renameExpr_evalB e B _ _).trans hValue
      have hBound' :
          k < ((renameEnv e σ).arrs (e a)).length := by
        simpa using hBound
      simpa [renameCom, renameExpr_size,
        renameEnv_setArr] using
          (BigStepB.store hIndex' hValue' hBound')
  | seq _ _ ihc ihd =>
      simpa [renameCom] using ihc.seq ihd
  | ite_true hCond _ ih =>
      have hCond' :=
        (renameCond_evalB e B _ _).trans hCond
      simpa [renameCom, renameCond_size] using
        (BigStepB.ite_true hCond' ih)
  | ite_false hCond _ ih =>
      have hCond' :=
        (renameCond_evalB e B _ _).trans hCond
      simpa [renameCom, renameCond_size] using
        (BigStepB.ite_false hCond' ih)
  | while_true hCond _ _ ihBody ihLoop =>
      have hCond' :=
        (renameCond_evalB e B _ _).trans hCond
      simpa [renameCom, renameCond_size] using
        (BigStepB.while_true hCond'
          ihBody ihLoop)
  | while_false hCond =>
      have hCond' :=
        (renameCond_evalB e B _ _).trans hCond
      simpa [renameCom, renameCond_size] using
        (BigStepB.while_false hCond')
  | @read σ x v rest hInput =>
      have hInput' : (renameEnv e σ).inp = v :: rest := hInput
      simpa only [renameCom, renameEnv_read] using
        (BigStepB.read (B := B) (x := x) hInput')
  | write hEval =>
      have hEval' :=
        (renameExpr_evalB e B _ _).trans hEval
      simpa only [renameCom, renameExpr_size,
        renameEnv_write, renameEnv] using
          (BigStepB.write hEval')

/-- The bounded Run judgment is unchanged by an array-bank rename. -/
theorem rename_run
    {B : ℕ} {c : Com} {σ τ : Env} {K : ℕ}
    (e : String ≃ String)
    (h : Run B c σ τ K) :
    Run B (renameCom e c)
      (renameEnv e σ) (renameEnv e τ) K := by
  obtain ⟨k, hk, hr⟩ := h
  exact ⟨k, hk, rename_bigStepB e hr⟩

/-- Transport a full costed specification to distinct physical array
names. The precondition and postcondition are pulled back through the
inverse renaming, so no semantic premise is added. -/
theorem rename_spec
    {B K : ℕ} {P : Env → Prop}
    {Q : Env → Env → Prop} {c : Com}
    (e : String ≃ String)
    (h : Spec B P c Q K) :
    Spec B
      (fun σ => P (renameEnv e.symm σ))
      (renameCom e c)
      (fun σ τ =>
        Q (renameEnv e.symm σ)
          (renameEnv e.symm τ)) K := by
  intro σ hP
  let σ0 := renameEnv e.symm σ
  obtain ⟨τ0, hRun, hQ⟩ := h σ0 hP
  let τ := renameEnv e τ0
  refine ⟨τ, ?_, ?_⟩
  · have hr := rename_run e hRun
    have hInverse : renameEnv e (renameEnv e.symm σ) = σ := by
      simpa only [Equiv.symm_symm] using renameEnv_symm e.symm σ
    simpa only [σ0, τ, hInverse] using hr
  · simpa [σ0, τ, renameEnv_symm] using hQ

end RAMArrayBankRename
end FairDivision.FE.Hardness
