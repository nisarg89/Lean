import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryThresholdNumericFields
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed five-case unary threshold-cell kind selector

The condition tree follows the concrete threshold-table gate
construction: zero row, zero threshold, above-diagonal zero cell,
interior AND, and interior OR. It writes the public numeric Boolean
kind code.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryThresholdKindRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryThresholdNumericFields

private def putKind (v : ℕ) : Com :=
  .assign "source.kind" (.lit v)

/-- One fixed decision tree, independent of table dimensions. -/
def chooseThresholdCellKind : Com :=
  .ite (.lt (.var "unary.row") (.lit 1))
    (.ite (.lt (.var "unary.threshold") (.lit 1))
      (putKind 2) (putKind 1))
    (.ite (.lt (.var "unary.threshold") (.lit 1))
      (putKind 2)
      (.ite (.lt (.var "unary.row")
        (.var "unary.threshold"))
        (putKind 1)
        (.ite (.lt (.var "unary.slot") (.lit 1))
          (putKind 4) (putKind 5))))

private theorem putKind_run
    (B v : ℕ) (hv : v < B) (σ : Env) :
    Run B (putKind v) σ
      (σ.setVar "source.kind" v) 2 := by
  simpa [putKind, Expr.size] using
    Run.assign (evalB_lit hv)

private theorem rowCond_eval
    (B k : ℕ) (σ : Env)
    (hk : k < B)
    (hσ : σ.vars "unary.row" = k)
    (hB : 1 < B) :
    (Cond.lt (.var "unary.row") (.lit 1)).evalB B σ =
      some (decide (k < 1)) := by
  have ek : (Expr.var "unary.row").evalB B σ =
      some k := by
    simpa [hσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.row")
        (by simpa [hσ] using hk))
  exact evalB_condLt ek (evalB_lit hB)

private theorem thresholdCond_eval
    (B r : ℕ) (σ : Env)
    (hr : r < B)
    (hσ : σ.vars "unary.threshold" = r)
    (hB : 1 < B) :
    (Cond.lt (.var "unary.threshold") (.lit 1)).evalB B σ = some (decide (r < 1)) := by
  have er : (Expr.var "unary.threshold").evalB B σ =
      some r := by
    simpa [hσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.threshold")
        (by simpa [hσ] using hr))
  exact evalB_condLt er (evalB_lit hB)

private theorem diagonalCond_eval
    (B k r : ℕ) (σ : Env)
    (hk : k < B) (hr : r < B)
    (hσk : σ.vars "unary.row" = k)
    (hσr : σ.vars "unary.threshold" = r) :
    (Cond.lt (.var "unary.row")
      (.var "unary.threshold")).evalB B σ =
        some (decide (k < r)) := by
  have ek : (Expr.var "unary.row").evalB B σ =
      some k := by
    simpa [hσk] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.row")
        (by simpa [hσk] using hk))
  have er : (Expr.var "unary.threshold").evalB B σ =
      some r := by
    simpa [hσr] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.threshold")
        (by simpa [hσr] using hr))
  exact evalB_condLt ek er

private theorem slotCond_eval
    (B slot : ℕ) (σ : Env)
    (hs : slot < B)
    (hσ : σ.vars "unary.slot" = slot)
    (hB : 1 < B) :
    (Cond.lt (.var "unary.slot") (.lit 1)).evalB B σ =
      some (decide (slot < 1)) := by
  have es : (Expr.var "unary.slot").evalB B σ =
      some slot := by
    simpa [hσ] using
      (evalB_var (B := B) (σ := σ)
        (x := "unary.slot")
        (by simpa [hσ] using hs))
  exact evalB_condLt es (evalB_lit hB)

/-- The fixed branch program writes exactly the kind component of
`thresholdCellTriple`. All branches preserve arrays and both tapes. -/
theorem chooseThresholdCellKind_spec
    (B M k r slot : ℕ)
    (hB : 5 < B)
    (hk : k < B) (hr : r < B)
    (hs : slot < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.row" = k ∧
        σ.vars "unary.threshold" = r ∧
        σ.vars "unary.slot" = slot)
      chooseThresholdCellKind
      (fun σ τ =>
        τ.vars "source.kind" =
          (thresholdCellTriple M k r slot).1 ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      40 := by
  intro σ ⟨hkσ, hrσ, hsσ⟩
  have ek := rowCond_eval B k σ hk hkσ (by omega)
  have er := thresholdCond_eval B r σ hr hrσ (by omega)
  have ed := diagonalCond_eval B k r σ
    hk hr hkσ hrσ
  have es := slotCond_eval B slot σ hs hsσ (by omega)
  by_cases hk0 : k = 0
  · by_cases hr0 : r = 0
    · let τ := σ.setVar "source.kind" 2
      have hinner : Run B
          (.ite (.lt (.var "unary.threshold") (.lit 1))
            (putKind 2) (putKind 1)) σ τ 12 := by
        exact (Run.ite_true
          (by simpa [hr0] using er)
          (putKind_run B 2 (by omega) σ)).mono
            (by simp [Cond.size, putKind, Expr.size])
      have hrun : Run B chooseThresholdCellKind
          σ τ 40 := by
        exact (Run.ite_true
          (by simpa [hk0] using ek)
          hinner).mono
            (by simp [chooseThresholdCellKind,
              Cond.size, putKind, Expr.size])
      exact ⟨τ, hrun,
        by simp [τ, thresholdCellTriple,
          hk0, hr0],
        by simp [τ], by simp [τ],
        by simp [τ]⟩
    · let τ := σ.setVar "source.kind" 1
      have hinner : Run B
          (.ite (.lt (.var "unary.threshold") (.lit 1))
            (putKind 2) (putKind 1)) σ τ 12 := by
        exact (Run.ite_false
          (by simpa [hr0] using er)
          (putKind_run B 1 (by omega) σ)).mono
            (by simp [Cond.size, putKind, Expr.size])
      have hrun : Run B chooseThresholdCellKind
          σ τ 40 := by
        exact (Run.ite_true
          (by simpa [hk0] using ek)
          hinner).mono
            (by simp [chooseThresholdCellKind,
              Cond.size, putKind, Expr.size])
      exact ⟨τ, hrun,
        by simp [τ, thresholdCellTriple,
          hk0, hr0],
        by simp [τ], by simp [τ],
        by simp [τ]⟩
  · by_cases hr0 : r = 0
    · let τ := σ.setVar "source.kind" 2
      have hinner : Run B
          (.ite (.lt (.var "unary.threshold") (.lit 1))
            (putKind 2)
            (.ite (.lt (.var "unary.row")
              (.var "unary.threshold"))
              (putKind 1)
              (.ite (.lt (.var "unary.slot") (.lit 1))
                (putKind 4) (putKind 5))))
          σ τ 30 := by
        exact (Run.ite_true
          (by simpa [hr0] using er)
          (putKind_run B 2 (by omega) σ)).mono
            (by simp [Cond.size, putKind, Expr.size])
      have hrun : Run B chooseThresholdCellKind
          σ τ 40 := by
        exact (Run.ite_false
          (by simpa [hk0] using ek)
          hinner).mono
            (by simp [chooseThresholdCellKind,
              Cond.size, putKind, Expr.size])
      exact ⟨τ, hrun,
        by simp [τ, thresholdCellTriple,
          hk0, hr0],
        by simp [τ], by simp [τ],
        by simp [τ]⟩
    · by_cases hlarge : k < r
      · let τ := σ.setVar "source.kind" 1
        have hdiag : Run B
            (.ite (.lt (.var "unary.row")
              (.var "unary.threshold"))
              (putKind 1)
              (.ite (.lt (.var "unary.slot") (.lit 1))
                (putKind 4) (putKind 5)))
            σ τ 20 := by
          exact (Run.ite_true
            (by simpa [hlarge] using ed)
            (putKind_run B 1 (by omega) σ)).mono
              (by simp [Cond.size, putKind, Expr.size])
        have hinner : Run B
            (.ite (.lt (.var "unary.threshold") (.lit 1))
              (putKind 2)
              (.ite (.lt (.var "unary.row")
                (.var "unary.threshold"))
                (putKind 1)
                (.ite (.lt (.var "unary.slot") (.lit 1))
                  (putKind 4) (putKind 5))))
            σ τ 30 := by
          exact (Run.ite_false
            (by simpa [hr0] using er) hdiag).mono
              (by simp [Cond.size, putKind, Expr.size])
        have hrun : Run B chooseThresholdCellKind
            σ τ 40 := by
          exact (Run.ite_false
            (by simpa [hk0] using ek) hinner).mono
              (by simp [chooseThresholdCellKind,
                Cond.size, putKind, Expr.size])
        exact ⟨τ, hrun,
          by simp [τ, thresholdCellTriple,
            hk0, hr0, hlarge],
          by simp [τ], by simp [τ],
          by simp [τ]⟩
      · by_cases hs0 : slot = 0
        · let τ := σ.setVar "source.kind" 4
          have hslot : Run B
              (.ite (.lt (.var "unary.slot") (.lit 1))
                (putKind 4) (putKind 5))
              σ τ 10 := by
            exact (Run.ite_true
              (by simpa [hs0] using es)
              (putKind_run B 4 (by omega) σ)).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hdiag : Run B
              (.ite (.lt (.var "unary.row")
                (.var "unary.threshold"))
                (putKind 1)
                (.ite (.lt (.var "unary.slot") (.lit 1))
                  (putKind 4) (putKind 5)))
              σ τ 20 := by
            exact (Run.ite_false
              (by simpa [hlarge] using ed) hslot).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hinner : Run B
              (.ite (.lt (.var "unary.threshold") (.lit 1))
                (putKind 2)
                (.ite (.lt (.var "unary.row")
                  (.var "unary.threshold"))
                  (putKind 1)
                  (.ite (.lt (.var "unary.slot") (.lit 1))
                    (putKind 4) (putKind 5))))
              σ τ 30 := by
            exact (Run.ite_false
              (by simpa [hr0] using er) hdiag).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hrun : Run B chooseThresholdCellKind
              σ τ 40 := by
            exact (Run.ite_false
              (by simpa [hk0] using ek) hinner).mono
                (by simp [chooseThresholdCellKind,
                  Cond.size, putKind, Expr.size])
          exact ⟨τ, hrun,
            by simp [τ, thresholdCellTriple,
              hk0, hr0, hlarge, hs0],
            by simp [τ], by simp [τ],
            by simp [τ]⟩
        · let τ := σ.setVar "source.kind" 5
          have hslot : Run B
              (.ite (.lt (.var "unary.slot") (.lit 1))
                (putKind 4) (putKind 5))
              σ τ 10 := by
            exact (Run.ite_false
              (by simpa [hs0] using es)
              (putKind_run B 5 (by omega) σ)).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hdiag : Run B
              (.ite (.lt (.var "unary.row")
                (.var "unary.threshold"))
                (putKind 1)
                (.ite (.lt (.var "unary.slot") (.lit 1))
                  (putKind 4) (putKind 5)))
              σ τ 20 := by
            exact (Run.ite_false
              (by simpa [hlarge] using ed) hslot).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hinner : Run B
              (.ite (.lt (.var "unary.threshold") (.lit 1))
                (putKind 2)
                (.ite (.lt (.var "unary.row")
                  (.var "unary.threshold"))
                  (putKind 1)
                  (.ite (.lt (.var "unary.slot") (.lit 1))
                    (putKind 4) (putKind 5))))
              σ τ 30 := by
            exact (Run.ite_false
              (by simpa [hr0] using er) hdiag).mono
                (by simp [Cond.size,
                  putKind, Expr.size])
          have hrun : Run B chooseThresholdCellKind
              σ τ 40 := by
            exact (Run.ite_false
              (by simpa [hk0] using ek) hinner).mono
                (by simp [chooseThresholdCellKind,
                  Cond.size, putKind, Expr.size])
          exact ⟨τ, hrun,
            by simp [τ, thresholdCellTriple,
              hk0, hr0, hlarge, hs0],
            by simp [τ], by simp [τ],
            by simp [τ]⟩

end StrongSpernerUnaryThresholdKindRAM
end FairDivision.FE.Hardness
