import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBinaryLoopRAM
import ArithmeticPrograms.LinearProgramming.LaxRunSeqAssoc

/-!
# Costed unary length prefix for the FE dimension header

The public dimension code begins with one `true` for every binary digit,
then a single `false`. This fixed IMP+ loop writes those words from a count
register.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace NatHeaderUnaryRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Write one unary `true` bit and advance the cursor. -/
def emitUnaryStep : Com :=
  .seq (.write (.lit 1))
    (.assign "hdr.i" (.add (.var "hdr.i") (.lit 1)))

/-- Writer state after emitting the first `hdr.i` unary bits. -/
def UnaryInvariant (O : List ℕ) (K : ℕ) (σ : Env) : Prop :=
  σ.vars "hdr.i" ≤ K ∧
  σ.vars "hdr.k" = K ∧
  σ.out = O ++ List.replicate (σ.vars "hdr.i") 1

/-- One bounded unary output step preserves the exact prefix invariant. -/
theorem emitUnaryStep_spec (B K : ℕ) (O : List ℕ)
    (hB : 1 < B) (hKB : K < B) :
    Spec B
      (fun σ => UnaryInvariant O K σ ∧ σ.vars "hdr.i" < K)
      emitUnaryStep
      (fun σ τ => UnaryInvariant O K τ ∧
        τ.vars "hdr.i" = σ.vars "hdr.i" + 1)
      6 := by
  intro σ ⟨⟨hle, hcount, hout⟩, hlt⟩
  let i := σ.vars "hdr.i"
  have hiB : i < B := hlt.trans hKB
  have hi1B : i + 1 < B := by omega
  let υ : Env := {σ with out := σ.out ++ [1]}
  have hrWrite : Run B (.write (.lit 1)) σ υ 2 := by
    simpa [υ, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := σ) hB))
  have hidxυ : (Expr.var "hdr.i").evalB B υ = some i := by
    have hυB : υ.vars "hdr.i" < B := by simpa [υ, i] using hiB
    simpa only [υ, i] using
      (evalB_var (B := B) (σ := υ) (x := "hdr.i") hυB)
  have honeυ : (Expr.lit 1).evalB B υ = some 1 :=
    evalB_lit hB
  have hnext : (Expr.add (.var "hdr.i") (.lit 1)).evalB B υ =
      some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op:=.add) hidxυ honeυ
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := υ.setVar "hdr.i" (i + 1)
  have hrInc : Run B
      (.assign "hdr.i" (.add (.var "hdr.i") (.lit 1)))
      υ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  have houtτ : τ.out = O ++ List.replicate (i + 1) 1 := by
    change σ.out ++ [1] = _
    rw [hout, List.replicate_add]
    simp [i,List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [emitUnaryStep] using hrWrite.seq hrInc
  · refine ⟨?_, ?_, ?_⟩
    · simp [τ]
      omega
    · simpa [τ] using hcount
    · exact houtτ
  · simp [τ, i]

/-- Emit `K` unary one-bits followed by the zero end marker. -/
def emitUnaryPrefix : Com :=
  .seq (.assign "hdr.i" (.lit 0))
    (.seq (.while (.lt (.var "hdr.i") (.var "hdr.k"))
      emitUnaryStep)
      (.write (.lit 0)))

/-- The unary prefix is exactly the public header's first field. -/
theorem emitUnaryPrefix_spec (B K : ℕ)
    (hB : 1 < B) (hKB : K < B) :
    Spec B
      (fun σ => σ.vars "hdr.k" = K)
      emitUnaryPrefix
      (fun σ τ =>
        τ.out = σ.out ++
          List.replicate K 1 ++ [0] ∧
        τ.vars "hdr.k" = K)
      (10 * K + 8) := by
  intro σ hcount
  let I := UnaryInvariant σ.out K
  have hstep := emitUnaryStep_spec B K σ.out hB hKB
  have hle : ∀ ρ, I ρ → ρ.vars "hdr.i" ≤ K :=
    fun _ h => h.1
  have hlimit : ∀ ρ, I ρ → ρ.vars "hdr.k" = K :=
    fun _ h => h.2.1
  have hloop := Spec.forRangeZero "hdr.i" "hdr.k"
    I K 6 hKB hle hlimit hstep
  have hpre : I (σ.setVar "hdr.i" 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simpa using hcount
    · simp
  obtain ⟨υ, hrLoop, hIυ, hidxυ⟩ := hloop σ hpre
  have houtυ : υ.out = σ.out ++ List.replicate K 1 := by
    simpa only [hidxυ] using hIυ.2.2
  let τ : Env := {υ with out := υ.out ++ [0]}
  have hrZero : Run B (.write (.lit 0)) υ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.write (evalB_lit (B := B) (σ := υ) (by omega)))
  refine ⟨τ, ?_, ?_, ?_⟩
  · have hr:=FairDivision.Optimization.LaxRunSeqAssoc.left_to_right
      (hrLoop.seq hrZero)
    exact hr.mono (by omega)
  · simpa [τ, houtυ, List.append_assoc]
  · simpa [τ] using hIυ.2.1

end NatHeaderUnaryRAM
end FairDivision.FE.Hardness
