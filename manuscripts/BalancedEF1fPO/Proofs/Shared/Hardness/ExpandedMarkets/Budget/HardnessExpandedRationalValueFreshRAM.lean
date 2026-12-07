import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalValueWriterRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagArrayLoopRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Construction.HardnessExpandedSourceTagListBridge
import ArithmeticPrograms.RAM.RAMArrayLengthPreservation
import Lax109476Proofs.RamReadMatrix
import Lax109476Proofs.RamFrame
import Mathlib.Tactic

/-!
# Fresh source record to the unshifted rational expanded value table

The four literal dimensions and the promised zero/half/one source table
are read once. The existing source classifier and shared physical tag/row
producer are reused at Q=1. The final writer emits the exact rational
expanded market. Runtime is specialized to the manuscript's fixed scales
in the accompanying finite-machine module.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedRationalValueFreshRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFrame
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE.RAMArrayLengthPreservation
open ExpandedPhysicalArrayContract

structure Input where
  n : ℕ
  k : ℕ
  T : ℕ
  d : ℕ
  sourcePositive : 0 < n
  copiesPositive : 0 < k
  interpolationPositive : 0 < T
  u : Fin n → Fin n → ℚ
  sourcePromise : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1

def agents (a : Input) := expandedAgentCount a.n a.k a.T

def words (a : Input) := [a.n, a.k, a.T, a.d] ++ encodeRows a.u

def values (a : Input) := expandedSquareValueRatExplicit (k := a.k) (T := a.T) (d := a.d) a.u

def answer (a : Input) := agents a :: encodeRows (values a)

def extent (a : Input) (name : String) :=
  if name ∈ ["fe.v.s", "fe.v.n", "fe.v.d", "source.tags"] then a.n * a.n
  else if name ∈ ["copy.tags", "copy.rows"] then agents a * agents a else 0

def header : Com :=
  .seq (.read "input.remaining")
  (.seq (.read "copy.n") (.seq (.read "copy.k") (.seq (.read "copy.T") (.seq (.read "copy.d")
  (.seq (.assign "input.remaining" (.sub (.var "input.remaining") (.lit 4)))
  (.seq (.assign "input.valid" (.lit 1))
  (.seq (.assign "raw.entryCount" (.mul (.var "copy.n") (.var "copy.n")))
  (.seq (.assign "vec.n" (.var "raw.entryCount"))
    (.assign "copy.Q" (.lit 1))))))))))

def sourceTags : Com :=
  .seq header (.seq (Lax109476Proofs.RamReadArray.readArray "fe.v")
  (.seq (.assign "vec.n" (.var "raw.entryCount"))
  (.seq (Lax109476Proofs.RamZeroArray.fillConstant "source.tags" 0)
    ExpandedSourceTagArrayLoopRAM.buildSourceTagArray)))

def program : Com :=
  .seq sourceTags (.seq ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays
    ExpandedRationalValueWriterRAM.program)

def sourceTagsCost (n : ℕ) :=
  24 + ((36 * (2 : ℕ).size + 115) * (n * n) + 24) + 2 +
    (11 * (n * n) + 6) + (38 * (n * n) + 6)

def programCost (a : Input) :=
  sourceTagsCost a.n + (172 * (agents a * agents a) + 62) +
    (2 + (ExpandedRationalValueWriterRAM.bodyCost a.T + 4) * (agents a * agents a) + 6)

/-- The promised source table has no numerator or denominator above two. -/
theorem source_words (a : Input) : ∀ w ∈ encodeRows a.u, w ≤ 2 := by
  intro w hw
  unfold encodeRows at hw
  obtain ⟨row, hRow, hw⟩ := List.mem_flatten.mp hw
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hRow
  unfold encodeVector at hw
  obtain ⟨q, hQ, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hQ
  rcases a.sourcePromise i g with h | h | h
  all_goals rw [h] at hw
  all_goals norm_num [encodeRational, rationalSign] at hw ⊢
  all_goals omega

/-- One common dimension margin covers the shared physical count setup. -/
def WordBounds (a : Input) (B : ℕ) : Prop :=
  agents a * agents a + agents a + a.n * a.n + a.n * a.k +
    2 * (a.n * a.k) + a.n * (2 * a.T - 1) +
    2 * (a.n * a.k) + 8 * a.T + a.n + a.k + a.d + 20 < B

private theorem spec_noOutput {B K : ℕ} {command : Com} {pre : Env → Prop}
    {post : Env → Env → Prop} (h : Spec B pre command post K) (hQuiet : command.NoWrite) :
    Spec B pre command (fun σ τ => post σ τ ∧ τ.out = σ.out ∧
      (τ.arrs "source.tags").length = (σ.arrs "source.tags").length) K := by
  intro σ hσ
  obtain ⟨τ, hRun, hτ⟩ := h σ hσ
  exact ⟨τ, hRun, hτ, hRun.out_eq hQuiet, run_array_length hRun _⟩

theorem sourceTags_spec (a : Input) (B : ℕ) (hB : 4 < B)
    (hDim : WordBounds a B) (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u < B) :
    Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) sourceTags
      (fun _ τ => τ.arrs "source.tags" = rationalSourceTagArray a.u ∧
        τ.vars "copy.n" = a.n ∧ τ.vars "copy.k" = a.k ∧ τ.vars "copy.T" = a.T ∧
        τ.vars "copy.d" = a.d ∧ τ.vars "copy.Q" = 1 ∧ τ.out = []) (sourceTagsCost a.n) := by
  have hn2B : a.n * a.n < B := by dsimp [WordBounds] at hDim; omega
  let fields := ["copy.n", "copy.k", "copy.T", "copy.d", "copy.Q", "raw.entryCount"]
  have hHeader : Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) header
      (fun σ τ => τ.inp = encodeRows a.u ∧
        τ.vars "input.remaining" = (encodeRows a.u).length ∧ τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧ τ.vars "copy.n" = a.n ∧ τ.vars "copy.k" = a.k ∧
        τ.vars "copy.T" = a.T ∧ τ.vars "copy.d" = a.d ∧ τ.vars "copy.Q" = 1 ∧
        τ.vars "raw.entryCount" = a.n * a.n ∧ τ.vars "vec.n" = a.n * a.n ∧
        τ.arrs = σ.arrs ∧ τ.out = []) 24 := by
    intro σ hInit
    have hnB := hWords a.n (by simp [words])
    have hkB := hWords a.k (by simp [words])
    have hTB := hWords a.T (by simp [words])
    have hdB := hWords a.d (by simp [words])
    run_vcg
    all_goals simp_all [header, words, initEnv, WordBounds, Bop.apply_sub,
      Bop.apply_mul, Env.InpBounded]
    all_goals first | omega | aesop
  have hReadBase := spec_with_write_frame fields
    (Lax109476Proofs.RamReadMatrix.readRows_valid_spec B 2 a.n a.n "fe.v" a.u []
      (by omega) (by omega) (by omega) (by dsimp [WordBounds] at hDim; omega)
      (by simp [words, Lax109476Proofs.WordDecoding.encodeRows_length] at hLength ⊢; omega)
      (by simpa using source_words a))
    (by intro f hf; simp [fields] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hRead := spec_noOutput hReadBase (by decide)
  have hZeroBase := spec_with_write_frame fields
    (Lax109476Proofs.RamZeroArray.fillConstant_spec B (a.n * a.n) 0 "source.tags"
      (by dsimp [WordBounds] at hDim; omega) (by omega))
    (by intro f hf; simp [fields] at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hZero := spec_noOutput hZeroBase (by decide)
  have hBuild := spec_with_write_frame ["copy.n", "copy.k", "copy.T", "copy.d", "copy.Q"]
    (ExpandedSourceTagArrayLoopRAM.buildSourceTagArray_spec B (RationalMatrixRows.flat a.u)
      (by simp [RationalMatrixRows.flat_length]; dsimp [WordBounds] at hDim; omega)
      (by omega)
      (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
          rcases a.sourcePromise (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 with h | h | h
          all_goals rw [h]; norm_num; omega)
      (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq
          rcases a.sourcePromise (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 with h | h | h
          all_goals rw [h]; norm_num; omega)
      (by intro q hq; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hq; exact a.sourcePromise _ _))
    (by intro f hf; simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide)
  intro σ hInit
  simp only [sourceTagsCost]
  simp only [RationalMatrixRows.flat_length] at hBuild
  run_vcg [hHeader, hRead, hZero, hBuild]
  all_goals clear hHeader hRead hZero hBuild hReadBase hZeroBase
  all_goals simp_all [sourceTags, sourceTagsCost, extent, initEnv, FieldsAgree, fields,
    Lax109476Proofs.RamReadMatrix.encodeRows_flat,
    RationalMatrixRows.flat_eq_flatten,
    Lax109476Proofs.RamMatrixStorage.flatten,
    RationalMatrixRows.flat_length, rationalSourceTagArray, sourceTagArrayWords,
    List.map_ofFn, Represents, run_array_length]
  all_goals first | rfl | omega

/-- Literal source and count parameters to the exact expanded rational table. -/
theorem from_initEnv (a : Input) (B : ℕ) (hB : 4 < B)
    (hDim : WordBounds a B) (hLength : (words a).length < B)
    (hWords : ∀ u ∈ words a, u < B) :
    Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) program
      (fun _ τ => τ.out = answer a) (programCost a) := by
  have hU : universalGoodCount a.n a.k a.d ≤ a.n * a.k := by
    simpa [universalGoodCount, Nat.mul_comm] using Nat.div_le_self (a.n * a.k) a.d
  have hMargin := hDim
  dsimp [WordBounds, agents] at hMargin
  have hAB : expandedAgentCount a.n a.k a.T < B := by omega
  have hCount : expandedAgentCount a.n a.k a.T * expandedAgentCount a.n a.k a.T < B := by omega
  have hPrepare := ExpandedPhysicalArrayWorkspaceRAM.preparePhysicalArrays_spec
    (d := a.d) (Q := 1) a.interpolationPositive a.copiesPositive (by decide) a.u B
    (by omega) hAB (by simpa using hAB) (by simpa using hCount)
    (by omega) (by dsimp [WordBounds] at hDim; omega)
    (by dsimp [WordBounds] at hDim; omega) (by dsimp [WordBounds] at hDim; omega)
    (by dsimp [WordBounds] at hDim; omega) (by dsimp [WordBounds] at hDim; omega)
    (by dsimp [WordBounds] at hDim; omega) (by dsimp [WordBounds] at hDim; omega)
    (by dsimp [WordBounds] at hDim; omega) (by dsimp [WordBounds] at hDim; omega)
    (by dsimp [WordBounds] at hDim; omega) (by dsimp [WordBounds] at hDim; omega)
    (by omega)
  have hWrite := ExpandedRationalValueWriterRAM.program_spec (d := a.d) a.interpolationPositive a.copiesPositive
    a.u a.sourcePromise B (by omega) hAB hCount
  have hLoad : Spec B (fun σ => σ = initEnv (extent a) ((words a).length :: words a)) sourceTags
      (fun _ τ => τ.arrs "source.tags" = rationalSourceTagArray a.u ∧
        τ.vars "copy.n" = a.n ∧ τ.vars "copy.k" = a.k ∧ τ.vars "copy.T" = a.T ∧
        τ.vars "copy.d" = a.d ∧ τ.vars "copy.Q" = 1 ∧ τ.out = [] ∧
        (τ.arrs "copy.tags").length = agents a * agents a ∧
        (τ.arrs "copy.rows").length = agents a * agents a) (sourceTagsCost a.n) := by
    intro σ hσ
    obtain ⟨τ, hRun, hTags, hn, hk, hT, hd, hQ, hOut⟩ := sourceTags_spec a B hB hDim hLength hWords σ hσ
    refine ⟨τ, hRun, hTags, hn, hk, hT, hd, hQ, hOut, ?_, ?_⟩
    · rw [run_array_length hRun "copy.tags", hσ]
      simp [initEnv, extent]
    · rw [run_array_length hRun "copy.rows", hσ]
      simp [initEnv, extent]
  intro σ hInit
  obtain ⟨υ, hrLoad, hTags, hn, hk, hT, hd, hQ, houtυ, hTagsLen, hRowsLen⟩ := hLoad σ hInit
  obtain ⟨θ, hrPrepare, hTagsθ, hRowsθ, hTθ, hCountθ, hTableθ, _, houtθ⟩ :=
    hPrepare υ ⟨hTags, by simpa [agents] using hTagsLen, by simpa [agents] using hRowsLen,
      hn, hk, hT, hd, hQ⟩
  obtain ⟨τ, hrWrite, houtτ⟩ := hWrite θ ⟨hTagsθ, hRowsθ, hTθ, by simpa using hCountθ, hTableθ⟩
  refine ⟨τ, ?_, ?_⟩
  · unfold program programCost agents
    convert hrLoad.seq (hrPrepare.seq hrWrite) using 1 <;> simp [Nat.add_assoc]
  · change τ.out = answer a
    rw [houtτ, houtθ, houtυ]
    rfl

end FairDivision.FE.Hardness.ExpandedRationalValueFreshRAM
