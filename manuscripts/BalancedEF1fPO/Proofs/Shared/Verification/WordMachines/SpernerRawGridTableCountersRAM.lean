import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDimensionHeaderCoreRAM
import ArithmeticPrograms.Rational.RationalTableBitstream
import Lax109476Proofs.RamBitLength
import Mathlib.Tactic

/-!
# Dynamic table length and entry count from parsed FE dimensions

The outer length is the whole instance body, including two dimension
headers. The fixed program computes their binary widths, subtracts
their exact physical lengths, and multiplies the parsed dimensions for
the rational-entry count. It leaves the rational table as the next
unread segment of the input tape.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawGridTableCountersRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Compute the exact row-major count and remaining table-bit length. -/
def computeTableCounters : Com :=
  .seq (.assign "bits.v" (.var "fe.n"))
    (.seq Lax109476Proofs.RamBitLength.bitLength
      (.seq (.assign "raw.nWidth" (.var "bits.k"))
        (.seq (.assign "bits.v" (.var "fe.m"))
          (.seq Lax109476Proofs.RamBitLength.bitLength
            (.seq (.assign "raw.mWidth" (.var "bits.k"))
              (.seq (.assign "raw.tableLength"
                (.sub (.var "raw.bodyLength")
                  (.add
                    (.add
                      (.mul (.lit 2) (.var "raw.nWidth"))
                      (.lit 1))
                    (.add
                      (.mul (.lit 2) (.var "raw.mWidth"))
                      (.lit 1)))))
                (.seq (.assign "raw.entryCount"
                  (.mul (.var "fe.n") (.var "fe.m")))
                  (.assign "vec.n"
                    (.var "raw.entryCount")))))))))

/-- Concrete arithmetic identity behind the truncated subtraction. -/
theorem tableLength_from_body
    {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    (rationalInstanceBits v).length -
        ((2 * n.size + 1) + (2 * m.size + 1)) =
      (rationalTableBits v).length := by
  rw [rationalInstanceBits_length, rationalTableBits_length]
  omega

/-- Word guards are displayed explicitly because this is also the
interface for the eventual global word-size theorem. -/
theorem computeTableCounters_sharp_spec
    (B : ℕ) {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (hB : 2 < B)
    (hnB : n < B) (hmB : m < B)
    (hbodyB : (rationalInstanceBits v).length < B)
    (hnWidthB : n.size < B)
    (hmWidthB : m.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hmHeaderB : 2 * m.size + 1 < B)
    (hheadersB : (2 * n.size + 1) +
      (2 * m.size + 1) < B)
    (hcountB : n * m < B) :
    Spec B
      (fun σ =>
        σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "raw.bodyLength" =
          (rationalInstanceBits v).length)
      computeTableCounters
      (fun _ τ =>
        τ.vars "raw.tableLength" =
          (rationalTableBits v).length ∧
        τ.vars "raw.entryCount" = n * m ∧
        τ.vars "vec.n" = n * m ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = m)
      (12 * n.size + 12 * m.size + 40) := by
  have hTableB : (rationalTableBits v).length < B := by
    rw [← tableLength_from_body v]
    exact (Nat.sub_le _ _).trans_lt hbodyB
  have hbitN := (Lax109476Proofs.RamBitLength.bitLength_spec
    B n hB hnB).frame.post
      (Q' := fun σ τ => τ.vars "bits.v" = 0 ∧ τ.vars "bits.k" = n.size ∧
        τ.vars "fe.n" = σ.vars "fe.n" ∧
        τ.vars "fe.m" = σ.vars "fe.m" ∧
        τ.vars "raw.bodyLength" = σ.vars "raw.bodyLength" ∧
        τ.vars "raw.nWidth" = σ.vars "raw.nWidth") (by
        intro σ τ _ hPost
        rcases hPost with ⟨hValue, hVars, _, _, _⟩
        exact ⟨hValue.1, hValue.2, hVars _ (by decide), hVars _ (by decide),
          hVars _ (by decide), hVars _ (by decide)⟩)
  have hbitM := (Lax109476Proofs.RamBitLength.bitLength_spec
    B m hB hmB).frame.post
      (Q' := fun σ τ => τ.vars "bits.v" = 0 ∧ τ.vars "bits.k" = m.size ∧
        τ.vars "fe.n" = σ.vars "fe.n" ∧
        τ.vars "fe.m" = σ.vars "fe.m" ∧
        τ.vars "raw.bodyLength" = σ.vars "raw.bodyLength" ∧
        τ.vars "raw.nWidth" = σ.vars "raw.nWidth") (by
        intro σ τ _ hPost
        rcases hPost with ⟨hValue, hVars, _, _, _⟩
        exact ⟨hValue.1, hValue.2, hVars _ (by decide), hVars _ (by decide),
          hVars _ (by decide), hVars _ (by decide)⟩)
  intro σ ⟨hn, hm, hbody⟩
  run_vcg [hbitN, hbitM]
  all_goals clear hbitN hbitM
  all_goals simp_all [computeTableCounters,
    tableLength_from_body v, Env.setVar,
    Bop.apply_add, Bop.apply_mul, Bop.apply_sub]
  all_goals omega

/-- Preserve the original public clock as a slack-taking corollary of the
same literal constructor-by-constructor counter proof. -/
theorem computeTableCounters_spec
    (B : ℕ) {n m : ℕ}
    (v : Fin n → Fin m → ℚ)
    (hB : 2 < B)
    (hnB : n < B) (hmB : m < B)
    (hbodyB : (rationalInstanceBits v).length < B)
    (hnWidthB : n.size < B)
    (hmWidthB : m.size < B)
    (hnHeaderB : 2 * n.size + 1 < B)
    (hmHeaderB : 2 * m.size + 1 < B)
    (hheadersB : (2 * n.size + 1) +
      (2 * m.size + 1) < B)
    (hcountB : n * m < B) :
    Spec B
      (fun σ =>
        σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "raw.bodyLength" =
          (rationalInstanceBits v).length)
      computeTableCounters
      (fun _ τ =>
        τ.vars "raw.tableLength" =
          (rationalTableBits v).length ∧
        τ.vars "raw.entryCount" = n * m ∧
        τ.vars "vec.n" = n * m ∧
        τ.vars "fe.n" = n ∧
        τ.vars "fe.m" = m)
      (12 * n.size + 12 * m.size + 100) := by
  exact (computeTableCounters_sharp_spec B v hB hnB hmB hbodyB hnWidthB hmWidthB
    hnHeaderB hmHeaderB hheadersB hcountB).mono (by omega)

end FairDivision.FE.SpernerRawGridTableCountersRAM
