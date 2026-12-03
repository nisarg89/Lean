import EF1FPO.StronglyPolynomial.Certificate

/-! Theorem 2 as a corollary of the strongly polynomial fPO certificate. -/

set_option autoImplicit false

namespace EF1FPO

namespace Instance

/-- Complete competitors with an integral share for every agent and good. -/
def IsIntegral (I : Instance) (x : I.Shares) : Prop :=
  I.IsFractional x ∧ ∀ i g, x i g = 0 ∨ x i g = 1

/-- PO excludes Pareto domination by complete integral allocations. -/
def IsPO (I : Instance) (A : I.Allocation) : Prop :=
  ∀ x : I.Shares, I.IsIntegral x →
    ¬ ((∀ i, I.utility i (FairDivision.bundle A i) ≤ I.fractionalUtility x i) ∧
      ∃ i, I.utility i (FairDivision.bundle A i) < I.fractionalUtility x i)

theorem IsFPO.isPO {I : Instance} {A : I.Allocation} (h : I.IsFPO A) : I.IsPO A := by
  intro x hx
  exact h x hx.1

end Instance

open OAI.Optimization.LinearProgramming

theorem ef1_po_strongly_polynomial :
    ∃ (program : RAM.Program) (P Q : Polynomial ℕ),
      ∀ (n m : ℕ) (hn : 0 < n) (a b : Fin n → Fin m → ℕ)
        (hb : ∀ i g, 0 < b i g),
        let input : List ℚ := (List.ofFn fun i : Fin n =>
          (List.ofFn fun g : Fin m => [(a i g : ℚ), (b i g : ℚ)]).flatten).flatten
        let I : Instance := ⟨n, m, hn, (fun i g => (a i g : ℚ) / (b i g : ℚ)),
          fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
        ∃ (k : ℕ) (states : Fin (k + 1) → RAM.State ℚ) (A : I.Allocation),
          RAM.Trace program (RAM.start [n, m] input) k states ∧
          k ≤ P.eval (n + m) ∧
          (∀ t, RAM.scalarBound (Q.eval (n + m + RAM.totalBits input + 1)) (states t)) ∧
          (states (Fin.last k)).output.isSome = true ∧
          (∀ g : Fin m, (states (Fin.last k)).data g.val = ((A g).val : ℚ)) ∧
          I.IsEF1 A ∧ I.IsPO A := by
  obtain ⟨program, P, Q, h⟩ := ef1_fpo_strongly_polynomial
  refine ⟨program, P, Q, ?_⟩
  intro n m hn a b hb
  obtain ⟨k, states, A, hTrace, hTime, hBits, hDone, hOutput, hEF1, hFPO⟩ :=
    h n m hn a b hb
  exact ⟨k, states, A, hTrace, hTime, hBits, hDone, hOutput, hEF1, hFPO.isPO⟩

end EF1FPO
