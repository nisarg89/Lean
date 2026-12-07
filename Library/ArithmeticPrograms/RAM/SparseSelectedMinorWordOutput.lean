import Lax109476Proofs.RamWriteVector
import Mathlib.Tactic

/-!
# Costed packed-key array output

A fixed IMP+ loop writes a prefix of a represented natural-word array
to the output tape. This complements the published Lax rational-vector
writer, which already emits canonical sign/numerator/denominator
triples. Claimed cost: `11*N+6` instructions for N keys.

-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Write one packed key and advance the output cursor. -/
def sparseWriteWordStep (a : String) : Com :=
  .seq (.write (.get a (.var "output.i")))
    (.assign "output.i"
      (.add (.var "output.i") (.lit 1)))

/-- Write the first `output.count` packed-key words. -/
def sparseWriteWordPrefix (a : String) : Com :=
  .seq (.assign "output.i" (.lit 0))
    (.while (.lt (.var "output.i")
        (.var "output.count"))
      (sparseWriteWordStep a))

/-- The output tape is the already-written array prefix. -/
def SparseWordOutputInvariant
    (a : String) (xs O : List ℕ) (N : ℕ)
    (ρ : Env) : Prop :=
  ρ.arrs a = xs ∧
  ρ.vars "output.i" ≤ N ∧
  ρ.vars "output.count" = N ∧
  ρ.out = O ++ xs.take (ρ.vars "output.i")

theorem sparseWriteWordStep_spec
    (B N : ℕ) (a : String) (xs O : List ℕ)
    (hNB : N < B) (hN : N ≤ xs.length)
    (hwords : ∀ v ∈ xs, v < B) :
    Spec B
      (fun ρ => SparseWordOutputInvariant a xs O N ρ ∧
        ρ.vars "output.i" < N)
      (sparseWriteWordStep a)
      (fun ρ τ =>
        SparseWordOutputInvariant a xs O N τ ∧
        τ.vars "output.i" = ρ.vars "output.i" + 1)
      7 := by
  intro ρ ⟨⟨harr, hle, hcount, hout⟩, hlt⟩
  let i := ρ.vars "output.i"
  have hi : i < xs.length := hlt.trans_le hN
  have hiB : i < B := hlt.trans hNB
  have hi1B : i + 1 < B := by omega
  have hidxEval :
      (Expr.var "output.i").evalB B ρ = some i := by
    simpa only [i] using
      (evalB_var (B := B) (σ := ρ) (x := "output.i") hiB)
  have hcell : (ρ.arrs a)[i]? = some xs[i] := by
    rw [harr]
    simp
  have hwordB : xs[i] < B :=
    hwords xs[i] (List.getElem_mem hi)
  have hgetEval :
      (Expr.get a (.var "output.i")).evalB B ρ =
        some xs[i] :=
    evalB_get hidxEval hcell hwordB
  let υ : Env := {ρ with out := ρ.out ++ [xs[i]]}
  have hrWrite : Run B
      (.write (.get a (.var "output.i"))) ρ υ 3 := by
    simpa [υ, Expr.size] using (Run.write hgetEval)
  have hidxυ : υ.vars "output.i" = i := rfl
  have hiEvalυ :
      (Expr.var "output.i").evalB B υ = some i := by
    simpa only [hidxυ] using
      (evalB_var (B := B) (σ := υ) (x := "output.i")
        (by rw [hidxυ]; exact hiB))
  have honeEval : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit (by omega)
  have hnextEval :
      (Expr.add (.var "output.i") (.lit 1)).evalB B υ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) hiEvalυ honeEval
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := υ.setVar "output.i" (i + 1)
  have hrInc : Run B
      (.assign "output.i"
        (.add (.var "output.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign (x := "output.i") hnextEval)
  have houtτ : τ.out = O ++ xs.take (i + 1) := by
    change ρ.out ++ [xs[i]] = _
    rw [hout, List.take_succ_eq_append_getElem hi]
    simp only [i, List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [sparseWriteWordStep] using
      (Run.seq hrWrite hrInc)
  · exact ⟨by simpa [τ, υ] using harr,
      by simpa [τ] using (show i + 1 ≤ N by omega),
      by simpa [τ, υ] using hcount,
      houtτ⟩
  · simp [τ, i]

/-- Complete output prefix, retaining the final cursor supplied by the
same counted loop. This also handles callers whose source count register
aliases that cursor. -/
theorem sparseWriteWordPrefix_spec_with_index
    (B N : ℕ) (a : String) (xs : List ℕ)
    (hNB : N < B) (hN : N ≤ xs.length)
    (hwords : ∀ v ∈ xs, v < B) :
    Spec B
      (fun σ => σ.arrs a = xs ∧
        σ.vars "output.count" = N)
      (sparseWriteWordPrefix a)
      (fun σ τ =>
        τ.out = σ.out ++ xs.take N ∧
        τ.arrs = σ.arrs ∧
        τ.vars "output.count" = N ∧
        τ.vars "output.i" = N)
      (11 * N + 6) := by
  intro σ ⟨harr, hcount⟩
  let I := SparseWordOutputInvariant a xs σ.out N
  have hstep := sparseWriteWordStep_spec B N a xs σ.out
    hNB hN hwords
  have hle : ∀ ρ, I ρ → ρ.vars "output.i" ≤ N :=
    fun _ h => h.2.1
  have hlimit : ∀ ρ, I ρ → ρ.vars "output.count" = N :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero "output.i" "output.count"
    I N 7 hNB hle hlimit hstep
  have hpre : I (σ.setVar "output.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using harr
    · simp
    · simpa using hcount
    · simp
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have houtτ : τ.out = σ.out ++ xs.take N := by
    have h := hIτ.2.2.2
    simpa only [hidxτ] using h
  refine ⟨τ, hr, houtτ, ?_, hIτ.2.2.1, hidxτ⟩
  exact hr.frame_arrs_eqOn (by
    simp [sparseWriteWordStep, Com.warrs])

/-- Complete output prefix with all cells bounded and represented. -/
theorem sparseWriteWordPrefix_spec
    (B N : ℕ) (a : String) (xs : List ℕ)
    (hNB : N < B) (hN : N ≤ xs.length)
    (hwords : ∀ v ∈ xs, v < B) :
    Spec B
      (fun σ => σ.arrs a = xs ∧
        σ.vars "output.count" = N)
      (sparseWriteWordPrefix a)
      (fun σ τ =>
        τ.out = σ.out ++ xs.take N ∧
        τ.arrs = σ.arrs ∧
        τ.vars "output.count" = N)
      (11 * N + 6) := by
  intro σ hσ
  obtain ⟨τ, hRun, hOut, hArr, hCount, _⟩ :=
    sparseWriteWordPrefix_spec_with_index B N a xs hNB hN hwords σ hσ
  exact ⟨τ, hRun, hOut, hArr, hCount⟩

end FairDivision.FE
