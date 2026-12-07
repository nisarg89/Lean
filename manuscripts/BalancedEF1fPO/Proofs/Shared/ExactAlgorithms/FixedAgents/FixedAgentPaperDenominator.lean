import ArithmeticPrograms.WordPrograms.BinarySizeBounds

/-! The exact denominator displayed in the manuscript's computational
Pareto-gap lemma, kept separate from the older Gram estimate. -/

set_option autoImplicit false

namespace FairDivision.FE

def fixedAgentPaperD (n m V : ℕ) : ℕ :=
  (n+1).factorial*(2*m*V+1)^(n+1)

theorem fixedAgentPaperD_pos (n m V : ℕ) : 0 < fixedAgentPaperD n m V := by
  unfold fixedAgentPaperD
  positivity

theorem natSize_fixedAgentPaperD_le (n m V : ℕ) :
    (fixedAgentPaperD n m V).size ≤
      2+(n+1)*((n+1)+(3+m.size+V.size)) := by
  have hEntry : (2*m*V+1).size ≤ 3+m.size+V.size := by
    have h₁ := natSize_succ_le (2*m*V)
    have h₂ := natSize_mul_le (2*m) V
    have h₃ := natSize_mul_le 2 m
    have hThree := h₂.trans (Nat.add_le_add_right h₃ V.size)
    have hTwo : (2 : ℕ).size = 2 := by decide
    rw [hTwo] at hThree
    omega
  apply (natSize_factorial_mul_pow_le_polynomial (n+1) (2*m*V+1)).trans
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left (n+1) (Nat.add_le_add_left hEntry (n+1))) 2

end FairDivision.FE
