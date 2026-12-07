import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientFlagAccumulatorRAM
import Mathlib.Tactic

/-!
# Counted n-challenger recipient loop interface

The loop's invariant says that its one-bit register is one exactly when
all challengers before the current index have no larger adjusted score.
Lax's `Spec.forRangeZero` gives the exact `(K+4)n+6` instruction count
from a body Spec of cost `K`. This file makes that body Spec an explicit
premise: the indexed score loaders and their composition with the
44-instruction comparison leaf are not silently assumed.


-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientChallengerLoop

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Numeric flag for the first `k` challengers. -/
def prefixFlag {n m : ℕ}
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (i : Fin n) (k : ℕ) : ℕ :=
  if ∀ j : Fin n, j.val < k →
      comparisonFaceAdjustedScore w β ζ g j ≤
        comparisonFaceAdjustedScore w β ζ g i
  then 1 else 0

/-- At the final index this is the exact maximizing-recipient bit. -/
theorem prefixFlag_full
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (i : Fin n) :
    prefixFlag w β ζ g i n =
      comparisonFaceRecipientFlag w β ζ g i := by
  simp [prefixFlag, comparisonFaceRecipientFlag,
    Fin.isLt]

/-- A full challenger scan starts with flag one and visits `n`
challengers through one fixed body command. -/
def scan (body : Com) : Com :=
  .seq (.assign "recipient.j" (.lit 0))
    (.while (.lt (.var "recipient.j")
        (.var "recipient.n")) body)

/-- The exact prefix invariant; `Data` covers the unchanged arrays and
agent/item indices required by a future concrete body implementation. -/
def Invariant {n m : ℕ}
    (Data : Env → Prop)
    (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (i : Fin n) (σ : Env) : Prop :=
  Data σ ∧ σ.vars "recipient.n" = n ∧
    σ.vars "recipient.j" ≤ n ∧
      σ.vars "recipient.flag" =
        prefixFlag w β ζ g i (σ.vars "recipient.j")

/-- A proved per-challenger body Spec can be lifted to a complete
physical scan without changing the program syntax with `n` or `m`.
The exact missing body proof is visible in the hypothesis. -/
theorem scan_spec_of_body
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m)
    (i : Fin n) (Data : Env → Prop)
    (B K : ℕ) (body : Com)
    (hnB : n < B)
    (hbody : Spec B
      (fun σ => Invariant Data w β ζ g i σ ∧
        σ.vars "recipient.j" < n)
      body
      (fun σ τ => Invariant Data w β ζ g i τ ∧
        τ.vars "recipient.j" =
          σ.vars "recipient.j" + 1) K) :
    Spec B
      (fun σ => Invariant Data w β ζ g i
        (σ.setVar "recipient.j" 0))
      (scan body)
      (fun _ τ => Data τ ∧
        τ.vars "recipient.flag" =
          comparisonFaceRecipientFlag w β ζ g i ∧
        τ.vars "recipient.j" = n)
      ((K + 4) * n + 6) := by
  have hLoop := Spec.forRangeZero
    "recipient.j" "recipient.n"
    (Invariant Data w β ζ g i) n K hnB
    (fun _ h => h.2.2.1)
    (fun _ h => h.2.1)
    hbody
  exact hLoop.post (by
    intro σ τ _ hτ
    obtain ⟨hInv, hCursor⟩ := hτ
    obtain ⟨hData, _, _, hFlag⟩ := hInv
    refine ⟨hData, ?_, hCursor⟩
    rw [hCursor, prefixFlag_full] at hFlag
    exact hFlag)

end FairDivision.FE.ComparisonRecipientChallengerLoop
