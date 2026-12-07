import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTRowEndpointsRAM
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed-cost six-family padded KKT row decoder

The matrix/RHS selector reads a numeric padded row. The six branches are
primal, multiplier nonnegativity, lower stationarity, upper stationarity,
active tightness, and inactive zero multiplier. The command returns the
family number and its base-row or coordinate local index.


-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FairDivision.FE.SpernerQPPaddedKKTRowKindRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open FairDivision.FE
open SpernerQPBaseRowEndpointsRAM
open SpernerQPPaddedKKTRowEndpointsRAM

def paddedKind (n m r : ℕ) : ℕ :=
  let R := baseRows n m
  let V := baseVars n m
  if r < R then 0
  else if r < 2 * R then 1
  else if r < 2 * R + V then 2
  else if r < 2 * R + 2 * V then 3
  else if r < 3 * R + 2 * V then 4
  else 5

def paddedLocal (n m r : ℕ) : ℕ :=
  let R := baseRows n m
  let V := baseVars n m
  if r < R then r
  else if r < 2 * R then r - R
  else if r < 2 * R + V then r - 2 * R
  else if r < 2 * R + 2 * V then r - (2 * R + V)
  else if r < 3 * R + 2 * V then r - (2 * R + 2 * V)
  else r - (3 * R + 2 * V)

def classifyPaddedRow : Com :=
  .ite (.lt (.var "select.row") (.var "base.e7"))
    (.seq (.assign "padded.kind" (.lit 0))
      (.assign "padded.local" (.var "select.row")))
  (.ite (.lt (.var "select.row") (.var "padded.e1"))
    (.seq (.assign "padded.kind" (.lit 1))
      (.assign "padded.local"
        (.sub (.var "select.row") (.var "base.e7"))))
  (.ite (.lt (.var "select.row") (.var "padded.e2"))
    (.seq (.assign "padded.kind" (.lit 2))
      (.assign "padded.local"
        (.sub (.var "select.row") (.var "padded.e1"))))
  (.ite (.lt (.var "select.row") (.var "padded.e3"))
    (.seq (.assign "padded.kind" (.lit 3))
      (.assign "padded.local"
        (.sub (.var "select.row") (.var "padded.e2"))))
  (.ite (.lt (.var "select.row") (.var "padded.e4"))
    (.seq (.assign "padded.kind" (.lit 4))
      (.assign "padded.local"
        (.sub (.var "select.row") (.var "padded.e3"))))
    (.seq (.assign "padded.kind" (.lit 5))
      (.assign "padded.local"
        (.sub (.var "select.row") (.var "padded.e4"))))))))

theorem paddedKind_le_five (n m r : ℕ) :
    paddedKind n m r ≤ 5 := by
  dsimp only [paddedKind]
  split_ifs <;> omega

theorem paddedLocal_le (n m r : ℕ) :
    paddedLocal n m r ≤ r := by
  dsimp only [paddedLocal]
  split_ifs <;> omega

theorem classifyPaddedRow_spec (B n m : ℕ)
    (r : Fin (spernerQPPaddedKKTRowCount n m))
    (hB : spernerQPPaddedKKTRowCount n m < B)
    (h5B : 5 < B) :
    Spec B
      (fun σ => Endpoints n m σ ∧ PaddedEndpoints n m σ ∧
        σ.vars "select.row" = r.val)
      classifyPaddedRow
      (fun _ τ => Endpoints n m τ ∧ PaddedEndpoints n m τ ∧
        τ.vars "select.row" = r.val ∧
        τ.vars "padded.kind" = paddedKind n m r.val ∧
        τ.vars "padded.local" = paddedLocal n m r.val)
      80 := by
  have hrB : r.val < B := r.isLt.trans hB
  have hRB : baseRows n m < B := by
    dsimp [baseRows, spernerQPPaddedKKTRowCount] at *
    omega
  have h1B : 2 * baseRows n m < B := by
    dsimp [baseRows, spernerQPPaddedKKTRowCount] at *
    omega
  have h2B : 2 * baseRows n m + baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  have h3B : 2 * baseRows n m + 2 * baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  have h4B : 3 * baseRows n m + 2 * baseVars n m < B := by
    dsimp [baseRows, baseVars,
      spernerQPPaddedKKTRowCount] at *
    omega
  have hkindB : paddedKind n m r.val < B :=
    (paddedKind_le_five n m r.val).trans_lt h5B
  have hlocalB : paddedLocal n m r.val < B :=
    (paddedLocal_le n m r.val).trans_lt hrB
  rintro σ ⟨hend, hpad, hrow⟩
  rcases hend with ⟨he0, he1, he2, he3, he4, he5, he6, he7⟩
  rcases hpad with ⟨hpV, hp1, hp2, hp3, hp4⟩
  run_vcg
  all_goals simp [Endpoints, PaddedEndpoints, Env.setVar, Bop.apply_sub,
    he0, he1, he2, he3, he4, he5, he6, he7,
    hpV, hp1, hp2, hp3, hp4, hrow] at *
  all_goals simp_all [paddedKind, paddedLocal, baseRows, baseVars,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  all_goals first | omega | (split_ifs at * <;> omega)

end FairDivision.FE.SpernerQPPaddedKKTRowKindRAM
