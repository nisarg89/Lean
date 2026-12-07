import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentInstanceEnvelopeBounds

/-!
# Absolute polynomial dependence on the original binary input length

The internal compositional envelope keeps n,m and L separate. Absorb its
fixed-degree polynomial dimension factor into the same linear-in-n exponent.
The resulting public clock has the manuscript form dimension^O(n) poly(L),
including empty tables through the existing positive dimension base.
This sharpens only the accounting of the same machine.
-/

set_option autoImplicit false

namespace FairDivision.FE.FixedAgentUniformWorkBounds

/-- Harmless positive dimension bases cover empty-item instances. -/
def bitEnvelope (C a d n m L : ℕ) : ℕ :=
  C * (base n m)^(a*(n+1)) * (L+1)^d

/-- A fixed polynomial in n,m,L can be moved into the dimension factor
without allowing its binary-input exponent to depend on n. -/
theorem envelope_le_bitEnvelope (C a d n m L : ℕ) :
    envelope C a d n m L ≤ bitEnvelope C (a+d) d n m L := by
  have hBase : 1 ≤ base n m := by have := base_two_le n m; omega
  have hLength : n+m+L+1 ≤ base n m*(L+1) := by
    have hDimensions : n + m + 1 ≤ base n m := by
      unfold base
      nlinarith
    have hLinear : L ≤ base n m * L := by
      simpa only [one_mul] using Nat.mul_le_mul_right L hBase
    calc
      n + m + L + 1 = (n + m + 1) + L := by omega
      _ ≤ base n m + base n m * L := Nat.add_le_add hDimensions hLinear
      _ = base n m * (L + 1) := by ring
  have hExponent : a*(n+1)+d ≤ (a+d)*(n+1) := by nlinarith
  calc
    envelope C a d n m L ≤
        C*(base n m)^(a*(n+1))*(base n m*(L+1))^d := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLength d)
    _ = C*(base n m)^(a*(n+1)+d)*(L+1)^d := by
      rw [mul_pow,pow_add]
      ring
    _ ≤ bitEnvelope C (a+d) d n m L := by
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hBase hExponent))

namespace HasInstanceBound

variable {α : Type} {n m L f : α → ℕ}

/-- Constants still precede every runtime dimension and original input. -/
theorem to_bitLength_bound (h : HasInstanceBound n m L f) :
    ∃ C a d, ∀ x, f x ≤ bitEnvelope C a d (n x) (m x) (L x) := by
  obtain ⟨C,a,d,h⟩ := h
  exact ⟨C,a+d,d,fun x => (h x).trans (envelope_le_bitEnvelope C a d (n x) (m x) (L x))⟩

end HasInstanceBound
end FairDivision.FE.FixedAgentUniformWorkBounds
