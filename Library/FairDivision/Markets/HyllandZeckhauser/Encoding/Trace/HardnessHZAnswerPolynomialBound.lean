import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZAnswerTotalRAM
import ArithmeticPrograms.Rational.RationalGridOutputBits

/-!
# Polynomial machine resources for the complete FE HZ-answer decoder

The concrete RAM theorem has several finite-word side conditions. This
module chooses one word bound that satisfies all of them on every Boolean
answer word. It also bounds the binary length of that word bound and the
instruction allowance. The large finite bound is an implementation device:
its binary representation is linear in the answer length and in the bit
lengths of the market size, vertex count, and fixed decoder constants.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalSizeBounds

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- A single finite RAM word bound covering input length, tagged-binary
parsing, the three rational arithmetic stages, memory indices, and fixed
rational constants. -/
def hzAnswerWordBound (bits : List Bool) : ℕ :=
  let M := s.hzAnswerMachineHeight bits
  2 ^ (bits.length + 1) +
    (2 * M ^ 2 + 3) +
    (2 * (2 * M * M) ^ 2 + 3) +
    (2 * (2 * M * M * M) ^ 2 + 3) +
    s.marketSize G + n +
    s.lowerEndpoint.num.natAbs + s.lowerEndpoint.den +
    (2 * (s.k : ℚ)).num.natAbs +
    (2 * (s.k : ℚ)).den + 64

/-- The chosen word bound discharges every machine side condition of the
all-word FE answer reduction theorem. -/
theorem hzAnswerWordBound_conditions (bits : List Bool) :
    let B := s.hzAnswerWordBound G bits
    1 < B ∧
    n + 1 < B ∧
    s.marketSize G < B ∧
    2 ^ (bits.length + 1) < B ∧
    2 * (s.hzAnswerMachineHeight bits) ^ 2 + 3 < B ∧
    2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
    2 * (2 * (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits) *
      (s.hzAnswerMachineHeight bits)) ^ 2 + 3 < B ∧
    s.lowerEndpoint.num.natAbs < B ∧
    s.lowerEndpoint.den < B ∧
    (2 * (s.k : ℚ)).num.natAbs < B ∧
    (2 * (s.k : ℚ)).den < B := by
  let M := s.hzAnswerMachineHeight bits
  let terms := [2 ^ (bits.length + 1), 2 * M ^ 2 + 3,
    2 * (2 * M * M) ^ 2 + 3, 2 * (2 * M * M * M) ^ 2 + 3,
    s.marketSize G, n, s.lowerEndpoint.num.natAbs, s.lowerEndpoint.den,
    (2 * (s.k : ℚ)).num.natAbs, (2 * (s.k : ℚ)).den]
  have hBound : s.hzAnswerWordBound G bits = terms.sum + 64 := by
    simp [hzAnswerWordBound, terms, M, Nat.add_assoc]
  have hPart (a : ℕ) (ha : a ∈ terms) : a + 1 < s.hzAnswerWordBound G bits := by
    rw [hBound]
    exact (Nat.add_le_add_right (List.le_sum_of_mem ha) 1).trans_lt
      (Nat.add_lt_add_left (by decide : 1 < 64) terms.sum)
  have hStrict (a : ℕ) (ha : a ∈ terms) : a < s.hzAnswerWordBound G bits :=
    (Nat.lt_succ_self a).trans (hPart a ha)
  dsimp only
  refine ⟨?_, hPart n (by simp [terms]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBound]
    exact (by decide : 1 < 64).trans_le (Nat.le_add_left 64 terms.sum)
  all_goals
    apply hStrict
    simp [terms, M]

private theorem size_max_le_add (a b : ℕ) :
    Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- The common rational height itself has binary length linear in the
answer length and the two static decoder heights. -/
theorem hzAnswerMachineHeight_size_le (bits : List Bool) :
    Nat.size (s.hzAnswerMachineHeight bits) ≤
      bits.length + 2 +
      Nat.size s.decoderEndpointHeight +
      Nat.size (2 * s.k) := by
  have houter := size_max_le_add
    (2 ^ (bits.length + 1))
    (max s.decoderEndpointHeight (2 * s.k))
  have hinner := size_max_le_add
    s.decoderEndpointHeight (2 * s.k)
  have hpow : Nat.size (2 ^ (bits.length + 1)) =
      bits.length + 2 := by
    rw [Nat.size_pow]
  dsimp [hzAnswerMachineHeight]
  omega

/-- The selected finite bound needs only linearly many machine bits in
terms of the answer length, common height, market size, graph size, and
binary lengths of the four fixed scalar components. -/
theorem hzAnswerWordBound_size_le (bits : List Bool) :
    Nat.size (s.hzAnswerWordBound G bits) ≤
      bits.length + 64 +
      16 * Nat.size (s.hzAnswerMachineHeight bits) +
      Nat.size (s.marketSize G) + Nat.size n +
      Nat.size s.lowerEndpoint.num.natAbs +
      Nat.size s.lowerEndpoint.den +
      Nat.size (2 * (s.k : ℚ)).num.natAbs +
      Nat.size (2 * (s.k : ℚ)).den := by
  let M := s.hzAnswerMachineHeight bits
  let A := s.marketSize G
  let u := s.lowerEndpoint.num.natAbs
  let v := s.lowerEndpoint.den
  let x := (2 * (s.k : ℚ)).num.natAbs
  let y := (2 * (s.k : ℚ)).den
  let P := 2 ^ (bits.length + 1)
  let Q := 2 * M ^ 2 + 3
  let R := 2 * (2 * M * M) ^ 2 + 3
  let S := 2 * (2 * M * M * M) ^ 2 + 3
  let F := A + n + u + v + x + y + 64
  have hP : P.size = bits.length + 2 := by
    dsimp [P]
    rw [Nat.size_pow]
  have hQ : Q.size ≤ 5 + 2 * M.size := by
    have hp : (M ^ 2).size ≤ M.size + M.size := by
      rw [pow_two]
      exact size_mul_le M M
    have hm := size_mul_le 2 (M ^ 2)
    have ha := size_add_le (2 * M ^ 2) 3
    have htwo : Nat.size 2 = 2 := by decide
    have hthree : Nat.size 3 = 2 := by decide
    dsimp [Q]
    omega
  have hX : (2 * M * M).size ≤ 2 + 2 * M.size := by
    have h₁ := size_mul_le 2 M
    have h₂ := size_mul_le (2 * M) M
    have htwo : Nat.size 2 = 2 := by decide
    omega
  have hR : R.size ≤ 9 + 4 * M.size := by
    let X := 2 * M * M
    have hp : (X ^ 2).size ≤ X.size + X.size := by
      rw [pow_two]
      exact size_mul_le X X
    have hm := size_mul_le 2 (X ^ 2)
    have ha := size_add_le (2 * X ^ 2) 3
    have htwo : Nat.size 2 = 2 := by decide
    have hthree : Nat.size 3 = 2 := by decide
    dsimp [R, X] at *
    omega
  have hY : (2 * M * M * M).size ≤
      2 + 3 * M.size := by
    have hm := size_mul_le (2 * M * M) M
    omega
  have hS : S.size ≤ 11 + 6 * M.size := by
    let Y := 2 * M * M * M
    have hp := size_pow_le Y 2
    have hm := size_mul_le 2 (Y ^ 2)
    have ha := size_add_le (2 * Y ^ 2) 3
    have htwo : Nat.size 2 = 2 := by decide
    have hthree : Nat.size 3 = 2 := by decide
    dsimp [S, Y] at *
    omega
  have hF : F.size ≤ A.size + n.size + u.size +
      v.size + x.size + y.size + 13 := by
    have h₁ := size_add_le A n
    have h₂ := size_add_le (A + n) u
    have h₃ := size_add_le (A + n + u) v
    have h₄ := size_add_le (A + n + u + v) x
    have h₅ := size_add_le (A + n + u + v + x) y
    have h₆ := size_add_le (A + n + u + v + x + y) 64
    have h64 : Nat.size 64 = 7 := by decide
    dsimp [F]
    omega
  have h₁ := size_add_le P Q
  have h₂ := size_add_le (P + Q) R
  have h₃ := size_add_le (P + Q + R) S
  have h₄ := size_add_le (P + Q + R + S) F
  have htotal : Nat.size (P + Q + R + S + F) ≤
      bits.length + 64 + 16 * M.size +
      A.size + n.size + u.size + v.size +
      x.size + y.size := by
    omega
  simpa [hzAnswerWordBound, P, Q, R, S, F,
    M, A, u, v, x, y, Nat.add_assoc] using htotal

/-- Explicit polynomial instruction allowance for the complete physical
HZ-answer reduction. -/
def hzAnswerInstructionAllowance (bits : List Bool) : ℕ :=
  (((11 * s.marketSize G + 11) +
    (19 * n + 8) + 24 + 2) +
    (300 * bits.length +
      300 * (s.marketSize G * s.marketSize G +
        s.marketSize G) + 20 +
      ((s.vertexInstructionBudget
        (s.hzAnswerMachineHeight bits) + 4) * n + 6) +
      20))

/-- Rational arithmetic, comparison, and bit emission have a fixed
per-vertex instruction bound linear in the binary length of the common
rational height. -/
theorem vertexInstructionBudget_size_bound (M : ℕ) :
    s.vertexInstructionBudget M ≤
      4000 + 400 * M.size := by
  have hX : (2 * M * M).size ≤ 2 + 2 * M.size := by
    have h₁ := size_mul_le 2 M
    have h₂ := size_mul_le (2 * M) M
    have htwo : Nat.size 2 = 2 := by decide
    omega
  have hY : (2 * M * M * M).size ≤
      2 + 3 * M.size := by
    have hm := size_mul_le (2 * M * M) M
    omega
  unfold vertexInstructionBudget highGoods
  omega

/-- The complete parser and answer writer use a polynomial number of
instructions in the answer length, market size, source vertices, and
binary common height. -/
theorem hzAnswerInstructionAllowance_polynomial
    (bits : List Bool) :
    s.hzAnswerInstructionAllowance G bits ≤
      500 * (bits.length + 1) +
      500 * (s.marketSize G * s.marketSize G +
        s.marketSize G + 1) +
      5000 * (n + 1) *
        (Nat.size (s.hzAnswerMachineHeight bits) + 1) := by
  have hvertex := s.vertexInstructionBudget_size_bound
    (s.hzAnswerMachineHeight bits)
  have hvertexMul := Nat.mul_le_mul_right n hvertex
  dsimp [hzAnswerInstructionAllowance]
  nlinarith

/-- Final all-word physical-tape machine certificate with its chosen
finite-word bound and exact polynomial instruction allowance. -/
theorem totalHZAnswerReductionRAM_polynomial_spec
    (bits : List Bool) :
    let B := s.hzAnswerWordBound G bits
    Spec B
      (fun σ =>
        σ.arrs "hz.price.s" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.n" =
          List.replicate (s.marketSize G) 0 ∧
        σ.arrs "hz.price.d" =
          List.replicate (s.marketSize G) 0 ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        σ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        σ.inp = bits.length ::
          LiteralBitEmitterRAM.bitWords bits ∧
        σ.InpBounded B)
      (s.totalHZAnswerReductionRAM G hG)
      (fun σ τ =>
        τ.out = σ.out ++
          LiteralBitEmitterRAM.bitWords
            (offsetHZToThresholdAnswerWord s
              (thresholdGraphBits G, bits)))
      (s.hzAnswerInstructionAllowance G bits) := by
  rcases s.hzAnswerWordBound_conditions G bits with
    ⟨hB, hnB, hmarketB, hparserB,
      hB₀, hB₁, hB₂, hlowerN, hlowerD,
      hscaleN, hscaleD⟩
  simpa [hzAnswerInstructionAllowance] using
    s.totalHZAnswerReductionRAM_spec G hG
      (s.hzAnswerWordBound G bits) bits
      hB hnB hmarketB hparserB hB₀ hB₁ hB₂
      hlowerN hlowerD hscaleN hscaleD

end ThresholdMarketScale
end FairDivision.FE.Hardness
