import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawHeaderRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTDimensionGuardTotalRAM

/-!
# Total guarded FE header on arbitrary raw input

The physical remainder length bounds `n`, `m`, and their product before the
machine enters any dependent rational-array loop.  A short header and an
oversized dimension both leave `input.valid = 0`.  The quadratic physical
word guard is explicit for the final multiplication.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawGuardedHeaderRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def n (xs : List ℕ) : ℕ := xs.headD 0
private def m (xs : List ℕ) : ℕ := xs.tail.headD 0
private def r (xs : List ℕ) : ℕ := (xs.drop 4).length

def accepted (xs : List ℕ) : Prop :=
  4 ≤ xs.length ∧ n xs ≤ r xs ∧ m xs ≤ r xs ∧ n xs * m xs ≤ r xs

instance (xs : List ℕ) : Decidable (accepted xs) := by
  unfold accepted
  infer_instance

theorem accepted_four (n m D C : ℕ) (xs : List ℕ) :
    accepted ([n, m, D, C] ++ xs) ↔
      n ≤ xs.length ∧ m ≤ xs.length ∧ n * m ≤ xs.length := by
  simp [accepted, FairDivision.FE.SpernerQPPaddedKKTRawGuardedHeaderRAM.n,
    FairDivision.FE.SpernerQPPaddedKKTRawGuardedHeaderRAM.m, r]


def readGuardedHeader : Com :=
  .seq SpernerQPPaddedKKTReadHeaderRAM.readHeader
    SpernerQPPaddedKKTDimensionGuardRAM.checkDimensions

theorem readGuardedHeader_spec (B : ℕ) (xs : List ℕ)
    (hB : 1 < B) (hLengthB : xs.length < B)
    (hnB : n xs < B) (hmB : m xs < B)
    (hSquareB : r xs * r xs < B) :
    Spec B
      (fun σ => σ.inp = xs.length :: xs ∧ σ.InpBounded B)
      readGuardedHeader
      (fun _ τ =>
        τ.vars "fe.n" = n xs ∧ τ.vars "fe.m" = m xs ∧
        τ.vars "fe.D" = xs.tail.tail.headD 0 ∧
        τ.vars "fe.C" = xs.tail.tail.tail.headD 0 ∧
        τ.inp = xs.drop 4 ∧
        τ.vars "input.remaining" = r xs ∧
        τ.vars "input.valid" = (if accepted xs then 1 else 0) ∧
        τ.InpBounded B)
      139 := by
  intro σ hσ
  obtain ⟨τ₁, hr₁, hn₁, hm₁, hD₁, hC₁,
      hin₁, hrem₁, hvalid₁, hbounded₁⟩ :=
    (SpernerQPPaddedKKTRawHeaderRAM.readHeader_raw_spec
      B xs hB) σ hσ
  have hrB : r xs < B := by
    simp only [r, List.length_drop]
    omega
  obtain ⟨τ₂, hr₂, hguard⟩ :=
    (SpernerQPPaddedKKTDimensionGuardRAM.checkDimensions_total_spec
      B (n xs) (m xs) (r xs) hrB hnB hmB hSquareB)
      τ₁ ⟨hrem₁, hn₁, hm₁⟩
  refine ⟨τ₂, by simpa only [readGuardedHeader] using
      (hr₁.seq hr₂).mono (K' := 139) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar, n] using hn₁
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar, m] using hm₁
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar] using hD₁
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar] using hC₁
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar] using hin₁
  · rw [hguard]
    split_ifs <;> simpa [Env.setVar, r] using hrem₁
  · rw [hguard]
    by_cases ha : accepted xs
    · have hdim : n xs ≤ r xs ∧ m xs ≤ r xs ∧ n xs * m xs ≤ r xs :=
        ⟨ha.2.1, ha.2.2.1, ha.2.2.2⟩
      have hlong : 4 ≤ xs.length := ha.1
      have hnotShort : ¬xs.length < 4 := by omega
      simp [ha, hdim, hvalid₁,
        SpernerQPPaddedKKTRawHeaderRAM.headerValid, hnotShort]
    · by_cases hdim : n xs ≤ r xs ∧ m xs ≤ r xs ∧ n xs * m xs ≤ r xs
      · have hshort : xs.length < 4 := by
          by_contra hh
          exact ha ⟨by omega, hdim⟩
        simp [hdim, ha, hvalid₁,
          SpernerQPPaddedKKTRawHeaderRAM.headerValid, hshort]
      · simp [hdim, ha, Env.setVar]
  · exact hr₂.inpBounded hbounded₁

end FairDivision.FE.SpernerQPPaddedKKTRawGuardedHeaderRAM
