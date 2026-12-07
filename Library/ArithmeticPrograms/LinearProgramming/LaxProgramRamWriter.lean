import ArithmeticPrograms.LinearProgramming.LaxProgramOutputShape
import ArithmeticPrograms.LinearProgramming.LaxRunSeqAssoc
import Lax109476Proofs.RamWriteVector
import Lax109476Proofs.RamRationalArrays
import Mathlib.Tactic

/-!
# Exact costed LP tape writer

A rational LP is stored as one flat rational array: row-major matrix,
right-hand side, objective.  The fixed-dimension writer is useful for
individual mathematical certificates.  The register-dimension sibling is
one fixed IMP+ command for the function-level polynomial-time theorem.


-/

set_option autoImplicit false

namespace FairDivision.Optimization

open Lax109476.LinearProgram Lax109476.RationalEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

/-- Row-major matrix, right-hand side, then objective. -/
def flatProgramData {r s : ℕ} (P : Program ℚ r s) : List ℚ :=
  List.ofFn (fun k : Fin (r * s) => P.A k.divNat k.modNat) ++
    List.ofFn P.b ++ List.ofFn P.c

theorem flatProgramData_length {r s : ℕ} (P : Program ℚ r s) :
    (flatProgramData P).length = r * s + r + s := by
  simp [flatProgramData, Nat.add_assoc]

theorem encodeProgram_flat {r s : ℕ} (P : Program ℚ r s) :
    encodeProgram P = [r, s] ++ (flatProgramData P).flatMap encodeRational := by
  rw [encodeProgram_three_vectors]
  simp only [flatProgramData, List.flatMap_append, encodeVector,
    List.append_assoc]

/-- Specialization with literal dimensions. -/
def writeProgramFromFlatArray (source : String) (r s : ℕ) : Com :=
  .seq (.write (.lit r))
    (.seq (.write (.lit s))
      (.seq (.assign "output.count" (.lit (r * s + r + s)))
        (Lax109476Proofs.RamWriteVector.writePrefix source)))

/-- One fixed program: dimensions and datum count come from the RAM state. -/
def writeProgramFromFlatArrayDynamic (source : String) : Com :=
  .seq (.write (.var "fe.rows"))
    (.seq (.write (.var "fe.split"))
      (.seq (.assign "output.count" (.var "build.count"))
        (Lax109476Proofs.RamWriteVector.writePrefix source)))

private theorem fixedHeader_run (B r s : ℕ) (source : String)
    (hrB : r < B) (hsB : s < B)
    (hLB : r * s + r + s < B) (σ : Env) :
    ∃ τ,
      Run B
        (.seq (.write (.lit r))
          (.seq (.write (.lit s))
            (.assign "output.count" (.lit (r * s + r + s)))))
        σ τ 6 ∧
      τ.out = σ.out ++ [r, s] ∧
      τ.vars "output.count" = r * s + r + s ∧
      τ.arrs = σ.arrs := by
  let υ : Env := {σ with out := σ.out ++ [r]}
  have hr : Run B (.write (.lit r)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := σ) hrB))
  let ω : Env := {υ with out := υ.out ++ [s]}
  have hs : Run B (.write (.lit s)) υ ω 2 := by
    simpa [ω, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := υ) hsB))
  let τ := ω.setVar "output.count" (r * s + r + s)
  have hc : Run B (.assign "output.count" (.lit (r * s + r + s)))
      ω τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (evalB_lit (B := B) (σ := ω) hLB))
  refine ⟨τ, by simpa using hr.seq (hs.seq hc), ?_, ?_, ?_⟩
  · simp [τ, ω, υ, List.append_assoc]
  · simp [τ]
  · rfl

private theorem dynamicHeader_run (B r s : ℕ) (source : String)
    (hrB : r < B) (hsB : s < B)
    (hLB : r * s + r + s < B) (σ : Env)
    (hr : σ.vars "fe.rows" = r) (hs : σ.vars "fe.split" = s)
    (hc : σ.vars "build.count" = r * s + r + s) :
    ∃ τ,
      Run B
        (.seq (.write (.var "fe.rows"))
          (.seq (.write (.var "fe.split"))
            (.assign "output.count" (.var "build.count"))))
        σ τ 6 ∧
      τ.out = σ.out ++ [r, s] ∧
      τ.vars "output.count" = r * s + r + s ∧
      τ.arrs = σ.arrs := by
  let υ : Env := {σ with out := σ.out ++ [r]}
  have er : (Expr.var "fe.rows").evalB B σ = some r := by
    simpa only [hr] using (evalB_var (B := B) (σ := σ)
      (x := "fe.rows") (hr ▸ hrB))
  have hrunR : Run B (.write (.var "fe.rows")) σ υ 2 := by
    simpa [υ, Expr.size] using Run.write er
  let ω : Env := {υ with out := υ.out ++ [s]}
  have es : (Expr.var "fe.split").evalB B υ = some s := by
    simpa [υ, hs] using (evalB_var (B := B) (σ := υ)
      (x := "fe.split") (by simpa [υ, hs] using hsB))
  have hrunS : Run B (.write (.var "fe.split")) υ ω 2 := by
    simpa [ω, Expr.size] using Run.write es
  let τ := ω.setVar "output.count" (r * s + r + s)
  have ec : (Expr.var "build.count").evalB B ω =
      some (r * s + r + s) := by
    simpa [ω, υ, hc] using (evalB_var (B := B) (σ := ω)
      (x := "build.count") (by simpa [ω, υ, hc] using hLB))
  have hrunC : Run B (.assign "output.count" (.var "build.count"))
      ω τ 2 := by
    simpa [τ, Expr.size] using Run.assign ec
  refine ⟨τ, by simpa using hrunR.seq (hrunS.seq hrunC), ?_, ?_, ?_⟩
  · simp [τ, ω, υ, List.append_assoc]
  · simp [τ]
  · rfl

theorem writeProgramFromFlatArray_spec {r s : ℕ}
    (P : Program ℚ r s) (B M : ℕ) (source : String)
    (hB : 1 < B) (hMB : M < B)
    (hLB : r * s + r + s < B)
    (hheight : ∀ q ∈ flatProgramData P, Height q M) :
    Spec B (Represents source (flatProgramData P))
      (writeProgramFromFlatArray source r s)
      (fun σ τ => τ.out = σ.out ++ encodeProgram P)
      (35 * (r * s + r + s) + 12) := by
  intro σ hrep
  have hrB : r < B := by omega
  have hsB : s < B := by omega
  obtain ⟨υ, hhead, hout, hcount, harr⟩ :=
    fixedHeader_run B r s source hrB hsB hLB σ
  have hrepυ : Represents source (flatProgramData P) υ := by
    simpa only [Represents, harr] using hrep
  obtain ⟨τ, hvec, houtVec⟩ :=
    (Lax109476Proofs.RamWriteVector.writePrefix_spec
      B M (r * s + r + s) source (flatProgramData P)
      hB hMB hLB (by rw [flatProgramData_length]) hheight)
      υ ⟨hrepυ, hcount⟩
  refine ⟨τ, ?_, ?_⟩
  · have hAssociated := LaxRunSeqAssoc.left_to_right
      (LaxRunSeqAssoc.left_to_right ((LaxRunSeqAssoc.right_to_left hhead).seq hvec))
    exact hAssociated.mono (by omega)
  · change τ.out = σ.out ++ encodeProgram P
    rw [houtVec, hout, ← flatProgramData_length P, List.take_length, encodeProgram_flat]
    simp only [List.append_assoc]

theorem writeProgramFromFlatArrayDynamic_spec {r s : ℕ}
    (P : Program ℚ r s) (B M : ℕ) (source : String)
    (hB : 1 < B) (hMB : M < B)
    (hLB : r * s + r + s < B)
    (hheight : ∀ q ∈ flatProgramData P, Height q M) :
    Spec B
      (fun σ => Represents source (flatProgramData P) σ ∧
        σ.vars "fe.rows" = r ∧ σ.vars "fe.split" = s ∧
        σ.vars "build.count" = r * s + r + s)
      (writeProgramFromFlatArrayDynamic source)
      (fun σ τ => τ.out = σ.out ++ encodeProgram P)
      (35 * (r * s + r + s) + 12) := by
  intro σ ⟨hrep, hr, hs, hc⟩
  have hrB : r < B := by omega
  have hsB : s < B := by omega
  obtain ⟨υ, hhead, hout, hcount, harr⟩ :=
    dynamicHeader_run B r s source hrB hsB hLB σ hr hs hc
  have hrepυ : Represents source (flatProgramData P) υ := by
    simpa only [Represents, harr] using hrep
  obtain ⟨τ, hvec, houtVec⟩ :=
    (Lax109476Proofs.RamWriteVector.writePrefix_spec
      B M (r * s + r + s) source (flatProgramData P)
      hB hMB hLB (by rw [flatProgramData_length]) hheight)
      υ ⟨hrepυ, hcount⟩
  refine ⟨τ, ?_, ?_⟩
  · have hAssociated := LaxRunSeqAssoc.left_to_right
      (LaxRunSeqAssoc.left_to_right ((LaxRunSeqAssoc.right_to_left hhead).seq hvec))
    exact hAssociated.mono (by omega)
  · change τ.out = σ.out ++ encodeProgram P
    rw [houtVec, hout, ← flatProgramData_length P, List.take_length, encodeProgram_flat]
    simp only [List.append_assoc]

end FairDivision.Optimization
