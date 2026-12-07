import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDirectStreamWordBound
import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnRationalLabelBridge
import ArithmeticPrograms.Rational.RationalEntryArithmeticBits
import Lax109476Proofs.RationalArithmeticBounds
import Mathlib.Tactic

/-!
# Rational valuation and grid-weight height from the public Boolean word

The physical query includes the complete self-delimiting valuation
table and a fixed-width Kuhn point. The table's entrywise arithmetic
size bounds every valuation numerator and denominator; the point's
scale field bounds every barycentric coordinate. This supplies the
data-dependent part of the common FE QP input height.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridPublicHeight

open FairDivision.FE
open FairDivision.FE.SpernerRawGridDirectStreamWordBound
open Lax109476Proofs.RationalArithmeticBounds
open CRNT.Analysis.SpernerN

def publicHeight {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d s) : ℕ :=
  let L := (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
  2 ^ (2 * (L + 1))

theorem valuation_height_of_public_word
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d s) :
    ∀ i g, Height (v i g) (publicHeight v p) := by
  let L := (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
  have hL : rationalTableInputBits v ≤ L :=
    (rationalTableInputBits_le_instanceBits_length v).trans
      (directStream_components_le_length v p).1
  intro i g
  have hsingle :
      Nat.size (v i g).num.natAbs +
        Nat.size (v i g).den ≤ rationalTableInputBits v := by
    unfold rationalTableInputBits
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset
        (Fin (d + 1) × Fin m)))
      (f := fun z : Fin (d + 1) × Fin m =>
        Nat.size (v z.1 z.2).num.natAbs +
          Nat.size (v z.1 z.2).den)
      (fun z _ => Nat.zero_le _)
      (Finset.mem_univ (i, g))
    simpa using h
  have hnSize : Nat.size (v i g).num.natAbs ≤ L := by
    omega
  have hdSize : Nat.size (v i g).den ≤ L := by
    omega
  have hraw : Height (v i g) (2 ^ L) := by
    constructor
    · exact (Nat.lt_size_self (v i g).num.natAbs).le.trans
        (Nat.pow_le_pow_right (by decide) hnSize)
    · exact (Nat.lt_size_self (v i g).den).le.trans
        (Nat.pow_le_pow_right (by decide) hdSize)
  exact height_mono _ hraw
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem grid_height_of_public_word
    {d s m : ℕ}
    (v : Fin (d + 1) → Fin m → ℚ)
    (p : Pt d s) (hs : 0 < s) :
    ∀ i, Height (kuhnRationalGridPoint p i)
      (publicHeight v p) := by
  let L := (kuhnLabelQueryInputWord
    (rationalInstanceBits v) (kuhnTopPointQueryList p)).length
  have hpoint : kuhnCellWordBits d s ≤ L :=
    kuhnCellWordBits_le_canonicalRawGridQuery_length v p
  have hsize : Nat.size s ≤ L := by
    have hsmall : Nat.size s ≤ kuhnCellWordBits d s := by
      dsimp [kuhnCellWordBits]
      nlinarith [Nat.zero_le (d * Nat.size s)]
    exact hsmall.trans hpoint
  have hsPow : s ≤ 2 ^ L :=
    (Nat.lt_size_self s).le.trans
      (Nat.pow_le_pow_right (by decide) hsize)
  have hsSquare : s * s ≤ publicHeight v p := by
    have hsq : s ^ 2 ≤ (2 ^ L)^2 :=
      Nat.pow_le_pow_left hsPow 2
    have hpow : (2 ^ L)^2 ≤ 2 ^ (2 * (L + 1)) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simpa [publicHeight, L, pow_two] using hsq.trans hpow
  intro i
  have hi : p.1 i ≤ s := by
    have hsingle : p.1 i ≤ ∑ j : Fin (d + 1), p.1 j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simpa only [p.2] using hsingle
  have hnum : Height (p.1 i : ℚ) s :=
    height_nat _ s hi hs
  have hden : Height (s : ℚ) s :=
    height_nat s s le_rfl hs
  have hq : Height ((p.1 i : ℚ) / s) (s * s) :=
    height_div _ _ s s hnum hden
  exact height_mono _ (by simpa [kuhnRationalGridPoint] using hq)
    hsSquare

end FairDivision.FE.SpernerRawGridPublicHeight
