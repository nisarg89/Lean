import Mathlib.Tactic

/-!
# Pure data and exact algebra for the common uniform runtime ruler

These definitions and proofs are moved unchanged from
FixedAgentUniformWorkBounds. Generic machine composition needs only this
ruler, not the particular LP, minor-scan or divisible algorithm call bounds.
The original module imports and reexports every declaration here.
-/

set_option autoImplicit false

namespace FairDivision.FE.FixedAgentUniformWorkBounds

def base (n m : ℕ) := (n + 1) * (m + 1) + 1

def envelope (C a d n m L : ℕ) :=
  C * (base n m) ^ (a * (n + 1)) * (n + m + L + 1) ^ d

/-- The quantifiers for the manuscript's uniform `(nm)^{O(n)} poly(n,m,L)`
bound, written with harmless positive bases to include empty instances. -/
def HasLinearAgentBound (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ C a d, ∀ n m L, 0 < n → f n m L ≤ envelope C a d n m L

theorem base_two_le (n m : ℕ) : 2 ≤ base n m := by unfold base; nlinarith

theorem base_agent_le (n m : ℕ) : n + 1 ≤ base n m := by unfold base; nlinarith

theorem base_item_le (n m : ℕ) : m + 1 ≤ base n m := by unfold base; nlinarith

/-- Fixed products and fixed powers preserve the common linear agent
exponent. These are the appropriate closures for a fixed-depth compiler. -/
theorem envelope_mul (C a d D b e n m L : ℕ) :
    envelope C a d n m L * envelope D b e n m L =
      envelope (C * D) (a + b) (d + e) n m L := by
  simp only [envelope, Nat.add_mul, pow_add]
  ring

theorem envelope_pow (C a d r n m L : ℕ) :
    (envelope C a d n m L) ^ r = envelope (C ^ r) (a * r) (d * r) n m L := by
  simp only [envelope, mul_pow, ← pow_mul]
  congr 2 <;> ring

/-- This explicitly does not permit arbitrary composition in the expanded
bank length: such a closure would lose the manuscript's linear exponent. -/
theorem hasLinearAgentBound_mul {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : HasLinearAgentBound f) (hg : HasLinearAgentBound g) :
    HasLinearAgentBound (fun n m L => f n m L * g n m L) := by
  obtain ⟨C, a, d, hf⟩ := hf
  obtain ⟨D, b, e, hg⟩ := hg
  refine ⟨C * D, a + b, d + e, ?_⟩
  intro n m L hn
  rw [← envelope_mul]
  exact Nat.mul_le_mul (hf n m L hn) (hg n m L hn)

end FairDivision.FE.FixedAgentUniformWorkBounds
