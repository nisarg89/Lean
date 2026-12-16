import Algorithms.SC.LPWriter
import BalancedEF1fPO.Proofs.Shared.Verification.Flow.BoundedFlowWordCalls

/-! Rational-only optimality and integral optimal flows via the published
Balanced EF1 and fPO solver wrappers. -/
noncomputable section
namespace SantaClaus
open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open UniformLaxProgramFP RationalWordOpsFP
open FairDivision.FE FairDivision.FE.SpernerRecordedSlotLPEdgeZeroing
open Lax109476.RationalCertificates Lax109476.RationalEncoding
open Lax109476.LinearProgram

variable (W : LPWriter) {m n : ℕ} {z : Word} {P : Lax109476.LinearProgram.Program ℚ m n}

theorem LPWriter.primal_optimal_rat (h : W.Represents z P)
    (hf : ∃ x, PrimalFeasible P x)
    (hb : ∃ B : ℚ, ∀ v, PrimalFeasible P v → primalValue P v ≤ B) :
    ∃ x, W.primal z = chunk (encodeVector x) ∧ IsPrimalOptimal P x ∧
      ∀ f : Word → ℕ, ∀ j : Fin n, f z = j.val → W.coord f z = rat (x j) := by
  obtain ⟨x,d,hread,hvalid⟩ := solveCertificate_optimal_of_rational_feasible_bounded
    Lax109476Proofs.RamUniformSolver.solve Lax109476Proofs.RamUniformSolver.correct P hf hb
  obtain ⟨cert, hw, _⟩ := Lax109476Proofs.RamUniformSolver.correct m n P
  unfold solveCertificate at hread
  rw [hw, LaxCertificateDecoder.readCertificate_encode] at hread
  have hh : cert = .optimal x d := Option.some.inj hread
  rw [hh] at hw
  obtain ⟨he,hc⟩ := W.primal_exact h hw
  exact ⟨x, he, optimalCertificate_maxBound P x d hvalid, hc⟩

structure FlowWriter where
  edges : Word → ℕ
  edges_fp : UnaryFn edges
  first : LPWriter
  second : LPWriter

variable (F : FlowWriter) {k : ℕ}

def FlowWriter.Represents (w : Word) (D : BoundedFlowProgram.Data n k) : Prop :=
  F.edges w = k ∧
  F.first.Represents w (BoundedFlowProgram.program D none) ∧
  ∀ v : ℚ, F.second.Represents (pair w (rat v)) (BoundedFlowProgram.program D (some v))

def FlowWriter.reply := BoundedFlowWordCalls.runBoth F.edges
  (table F.first.rows F.first.cols F.first.A F.first.b F.first.c)
  (table F.second.rows F.second.cols F.second.A F.second.b F.second.c)

def FlowWriter.answer : Word → Word :=
  emit F.edges (OptimalPrimalWordFP.read (fun u => (pairSnd u).length) (F.reply ∘ pairFst))

theorem FlowWriter.answer_fp : F.answer ∈ FP := by
  have hr : F.reply ∈ FP := BoundedFlowWordCalls.runBoth_fp
    F.edges_fp F.first.table_fp F.second.table_fp
  exact emit_fp F.edges_fp
    (OptimalPrimalWordFP.read_fp UnaryFn.index (mem_FP_comp Cobham.fstBlock_mem_FP hr))

theorem FlowWriter.answer_runs :
    ∃ (M : Machine) (C d : ℕ), ∀ w : Word,
      Runs M w (F.answer w) ((C : ℝ) * (w.length + 1 : ℝ) ^ d) := by
  exact runs_of_fp F.answer_fp

theorem FlowWriter.optimal {D : BoundedFlowProgram.Data n k} {radix : ℕ}
    (h : F.Represents z D) (hb : 1 < radix) (hc : ∀ e, D.cap e < radix)
    (hd : D.secondary = BoundedFlowRadix.tie radix)
    (hh : ∃ y, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y) :
    ∃ y, F.answer z = chunk (encodeVector y) ∧
      BoundedRationalFlowFeasible D.tail D.head D.supply D.cap y ∧
      BoundedFlowUniqueOptimum.IntegralFlow y ∧
      ∀ a, BoundedRationalFlowFeasible D.tail D.head D.supply D.cap a →
        boundedFlowObjective D.primary a ≤ boundedFlowObjective D.primary y := by
  obtain ⟨x,d,hr,hgood⟩ := BoundedFlowWordCalls.runBoth_exact D radix hb hc hd hh F.edges
    (table F.first.rows F.first.cols F.first.A F.first.b F.first.c)
    (table F.second.rows F.second.cols F.second.A F.second.b F.second.c)
    z h.1 (F.first.table_exact h.2.1) (fun t => F.second.table_exact (h.2.2 t))
  change F.reply z = chunk (encodeCertificate (.optimal x d)) at hr
  let y := BoundedFlowProgram.flow (BoundedFlowQueries.named (k := k) x)
  refine ⟨y, ?_, hgood⟩
  apply OptimalPrimalWordFP.emit_vector _ _ _ y h.1
  intro i
  exact OptimalPrimalWordFP.read_correct x d (finSumFinEquiv (.inl i)) _ _ _
    (by simp [child]) (by simpa [child] using hr)

end SantaClaus
