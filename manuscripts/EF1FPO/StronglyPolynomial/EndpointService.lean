import EF1FPO.StronglyPolynomial.EndpointRAM
import EF1FPO.StronglyPolynomial.StrictRecorder

/-! Build the proof-level endpoint service from chronological ordinary runs. -/

set_option autoImplicit false

namespace EF1FPO.V5EndpointRAM

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5Parametric (Tree)
open V5ParametricBracketRAM (Scratch OracleRun)
open V5StrictRecorder (Chronology ordinary)

theorem service_of_chronology (L : Layout) (S : Scratch) (n W H D C : ℕ) (oracle : Fragment)
    (m : Mem) (T : Fin n → ℝ) (history : Fin n → ℚ → List (ℚ × Bool)) (answers : Fin n → ℚ → Bool)
    (trace : ∀ i, Chronology (history i) (answers i) D H)
    (positive : ∀ i, 0 < T i)
    (closed : ∀ i q, 0 < q → (answers i q = true ↔ (q : ℝ) ≤ T i))
    (run : ∀ (i : Fin n) (s : Mem), Frame L S n m s → s.index L.agent = i.val →
      OracleRun L.bracket S W H (ordinary (history i) (answers i)) oracle C s) :
    ∃ tree : Fin n → Tree,
      Service L S n W H D C oracle m T (fun i => ordinary (history i) (answers i)) tree := by
  classical
  choose tree spec using fun i => V5StrictRecorder.reachable_tree (history i) (answers i) D H (trace i)
  exact ⟨tree, fun i => (spec i).2.2, fun i => (spec i).1, fun i => (spec i).2.1,
    positive, closed, run⟩


end EF1FPO.V5EndpointRAM
