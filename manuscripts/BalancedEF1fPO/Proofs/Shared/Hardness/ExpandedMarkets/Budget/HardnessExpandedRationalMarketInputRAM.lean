import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamReadMatrix
import Lax109476Proofs.RamFrame
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Read the actual rational market and incumbent allocation

A canonical input consists of its length header, the buyer count, the
row-major value table, and the row-major incumbent allocation. The
imported exact matrix reader fills the two physical source banks. The
remaining workspaces need only their allocated capacities.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalMarketInputRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamMatrixStorage
open Lax109476Proofs.RamFrame
open FairDivision.FE.RAMArrayLengthPreservation

/-- Literal input values; proof properties are not part of this record. -/
structure Input where
  agents : ℕ
  values : Fin agents → Fin agents → ℚ
  allocation : Fin agents → Fin agents → ℚ

def words (a : Input) : List ℕ :=
  a.agents :: (encodeRows a.values ++ encodeRows a.allocation)

/-- Dynamic counts are read from the tape and calculated once. -/
def header : Com :=
  .seq (.read "input.remaining")
    (.seq (.read "fe.a")
      (.seq (.assign "input.remaining" (.sub (.var "input.remaining") (.lit 1)))
        (.seq (.assign "input.valid" (.lit 1))
          (.seq (.assign "fe.a2" (.mul (.var "fe.a") (.var "fe.a")))
            (.assign "vec.n" (.var "fe.a2"))))))

def program : Com :=
  .seq header
    (.seq (Lax109476Proofs.RamReadArray.readArray "fe.recovery.w")
      (Lax109476Proofs.RamReadArray.readArray "fe.recovery.x"))

def programCost (A M : ℕ) : ℕ :=
  14 + ((36 * M.size + 115) * (A * A) + 24) +
    ((36 * M.size + 115) * (A * A) + 24)

/-- The fixed input header consumes exactly the dimension word and
initializes all imported parser fields. -/
theorem header_prefix_spec (a : Input) (tail : List ℕ) (B : ℕ)
    (hB : 2 < B) (hDim : a.agents * a.agents + a.agents + 1 < B)
    (hLength : (words a ++ tail).length < B) :
    Spec B
      (fun σ => σ.inp = (words a ++ tail).length :: (words a ++ tail) ∧ σ.InpBounded B)
      header
      (fun σ τ => τ.inp = encodeRows a.values ++ encodeRows a.allocation ++ tail ∧
        τ.vars "input.remaining" = (encodeRows a.values ++ encodeRows a.allocation ++ tail).length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.a" = a.agents ∧ τ.vars "fe.a2" = a.agents * a.agents ∧
        τ.vars "vec.n" = a.agents * a.agents ∧ τ.arrs = σ.arrs)
      14 := by
  have hWrapped : (encodeRows a.values ++ (encodeRows a.allocation ++ tail)).length + 1 < B := by
    simpa only [words, List.cons_append, List.append_assoc, List.length_cons] using hLength
  have hBody := Nat.lt_of_succ_lt hWrapped
  intro σ hσ
  run_vcg
  all_goals simp_all [words, List.append_assoc, Env.InpBounded]
  all_goals first | (simpa only [List.length_append] using hBody) | omega

/-- Both source matrices are physically read from the literal input
word. No source coordinates are supplied by the initial environment. -/
theorem program_prefix_spec (a : Input) (tail : List ℕ) (B M : ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : a.agents * a.agents + a.agents + 1 < B)
    (hLength : (words a ++ tail).length < B)
    (hWords : ∀ u ∈ words a ++ tail, u ≤ M) :
    Spec B
      (fun σ => σ.inp = (words a ++ tail).length :: (words a ++ tail) ∧ σ.InpBounded B ∧
        (∀ name ∈ ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
          "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"],
          (σ.arrs name).length = a.agents * a.agents))
      program
      (fun σ τ => Represents "fe.recovery.w" (RationalMatrixRows.flat a.values) τ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat a.allocation) τ ∧
        τ.vars "fe.a" = a.agents ∧ τ.vars "fe.a2" = a.agents * a.agents ∧
        τ.inp = tail ∧ τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧ τ.out = σ.out)
      (programCost a.agents M) := by
  have hRestLength : (encodeRows a.values ++ encodeRows a.allocation ++ tail).length < B := by
    exact Nat.lt_of_succ_lt (by
      simpa only [words, List.cons_append, List.length_cons] using hLength)
  have hXLength : (encodeRows a.allocation ++ tail).length < B := by
    simp only [List.length_append] at hRestLength ⊢
    omega
  have hRestWords : ∀ u ∈ encodeRows a.values ++ encodeRows a.allocation ++ tail, u ≤ M := by
    intro u hu
    exact hWords u (by simpa only [words, List.cons_append, List.mem_cons, List.append_assoc] using Or.inr hu)
  have hXWords : ∀ u ∈ encodeRows a.allocation ++ tail, u ≤ M := by
    intro u hu
    exact hRestWords u (by simpa only [List.append_assoc] using List.mem_append_right (encodeRows a.values) hu)
  intro σ ⟨hInput, hBounded, hCapacities⟩
  obtain ⟨υ, hHeader, hInputυ, hRemainingυ, hValidυ, hBoundedυ,
    hAυ, hA2υ, hCountυ, hArraysυ⟩ :=
    (header_prefix_spec a tail B hB hDim hLength) σ ⟨hInput, hBounded⟩
  have hWRead := spec_with_write_frame ["fe.a", "fe.a2"]
    (Lax109476Proofs.RamReadMatrix.readRows_valid_spec
      B M a.agents a.agents "fe.recovery.w" a.values (encodeRows a.allocation ++ tail)
      hB hMB hM (by omega) (by simpa only [List.append_assoc] using hRestLength)
      (by simpa only [List.append_assoc] using hRestWords))
    (by intro name hname; simp at hname; rcases hname with rfl | rfl <;> decide)
  obtain ⟨θ, hReadW, ⟨hW, hInputθ, hRemainingθ, hValidθ, hBoundedθ,
    hCountθ⟩, hFieldsθ, _⟩ :=
    hWRead υ ⟨by rw [hArraysυ]; exact hCapacities _ (by simp),
      by rw [hArraysυ]; exact hCapacities _ (by simp),
      by rw [hArraysυ]; exact hCapacities _ (by simp),
      (by simpa only [List.append_assoc] using hInputυ),
      (by simpa only [List.append_assoc] using hRemainingυ), hValidυ, hBoundedυ, hCountυ⟩
  have hAθ : θ.vars "fe.a" = a.agents := (hFieldsθ _ (by simp)).trans hAυ
  have hA2θ : θ.vars "fe.a2" = a.agents * a.agents := (hFieldsθ _ (by simp)).trans hA2υ
  obtain ⟨τ, hReadX, hX, hTail, hRemainingτ, hValidτ, hBoundedτ, _⟩ :=
    (Lax109476Proofs.RamReadMatrix.readRows_valid_spec
      B M a.agents a.agents "fe.recovery.x" a.allocation tail
      hB hMB hM (by omega) (by simpa using hXLength)
      (by simpa using hXWords))
      θ ⟨by rw [run_array_length (hHeader.seq hReadW) _]; exact hCapacities _ (by simp),
        by rw [run_array_length (hHeader.seq hReadW) _]; exact hCapacities _ (by simp),
        by rw [run_array_length (hHeader.seq hReadW) _]; exact hCapacities _ (by simp),
        by simpa using hInputθ, by simpa using hRemainingθ,
        hValidθ, hBoundedθ, hCountθ⟩
  have hWτ : Represents "fe.recovery.w" (RationalMatrixRows.flat a.values) τ := by
    simpa only [Represents, RationalMatrixRows.flat_eq_flatten,
      hReadX.frame_arr ("fe.recovery.w" ++ ".s") (by decide),
      hReadX.frame_arr ("fe.recovery.w" ++ ".n") (by decide),
      hReadX.frame_arr ("fe.recovery.w" ++ ".d") (by decide)] using hW
  have hRun : Run B program σ τ (programCost a.agents M) := by
    simpa [program, programCost, Nat.add_assoc] using hHeader.seq (hReadW.seq hReadX)
  exact ⟨τ, hRun, hWτ,
    by simpa [RationalMatrixRows.flat_eq_flatten] using hX,
    (hReadX.frame_var _ (by decide)).trans hAθ,
    (hReadX.frame_var _ (by decide)).trans hA2θ,
    by simpa using hTail, hRemainingτ, hValidτ, hBoundedτ, hRun.out_eq (by decide)⟩

/-- Compatibility API for the standalone market input, with no suffix. -/
theorem header_spec (a : Input) (B : ℕ)
    (hB : 2 < B) (hDim : a.agents * a.agents + a.agents + 1 < B)
    (hLength : (words a).length < B) :
    Spec B
      (fun σ => σ.inp = (words a).length :: words a ∧ σ.InpBounded B)
      header
      (fun σ τ => τ.inp = encodeRows a.values ++ encodeRows a.allocation ∧
        τ.vars "input.remaining" = (encodeRows a.values ++ encodeRows a.allocation).length ∧
        τ.vars "input.valid" = 1 ∧ τ.InpBounded B ∧
        τ.vars "fe.a" = a.agents ∧ τ.vars "fe.a2" = a.agents * a.agents ∧
        τ.vars "vec.n" = a.agents * a.agents ∧ τ.arrs = σ.arrs)
      14 := by
  simpa only [List.append_nil] using header_prefix_spec a [] B hB hDim
    (by simpa using hLength)

/-- The standalone reader specializes the same prefix proof. -/
theorem program_spec (a : Input) (B M : ℕ)
    (hB : 2 < B) (hMB : M < B) (hM : 1 ≤ M)
    (hDim : a.agents * a.agents + a.agents + 1 < B)
    (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u ≤ M) :
    Spec B
      (fun σ => σ.inp = (words a).length :: words a ∧ σ.InpBounded B ∧
        (∀ name ∈ ["fe.recovery.w.s", "fe.recovery.w.n", "fe.recovery.w.d",
          "fe.recovery.x.s", "fe.recovery.x.n", "fe.recovery.x.d"],
          (σ.arrs name).length = a.agents * a.agents))
      program
      (fun σ τ => Represents "fe.recovery.w" (RationalMatrixRows.flat a.values) τ ∧
        Represents "fe.recovery.x" (RationalMatrixRows.flat a.allocation) τ ∧
        τ.vars "fe.a" = a.agents ∧ τ.vars "fe.a2" = a.agents * a.agents ∧
        τ.inp = [] ∧ τ.out = σ.out)
      (programCost a.agents M) := by
  intro σ hσ
  obtain ⟨τ, hRun, hW, hX, hA, hA2, hEmpty, _, _, _, hOut⟩ :=
    (program_prefix_spec a [] B M hB hMB hM hDim
      (by simpa using hLength) (by simpa using hWords)) σ
      (by simpa only [List.append_nil] using hσ)
  exact ⟨τ, hRun, hW, hX, hA, hA2, hEmpty, hOut⟩

end RationalMarketInputRAM
end FairDivision.FE.Hardness
