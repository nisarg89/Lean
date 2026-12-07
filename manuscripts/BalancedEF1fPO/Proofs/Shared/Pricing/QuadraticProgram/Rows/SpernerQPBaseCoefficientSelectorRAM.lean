import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPBaseCoefficientByKind
import Lax109476Proofs.RamPadSelector
import Lax109476Proofs.RamRecoverySelector
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Fixed eight-family IMP+ selector for FE primal-row coefficients

Every coefficient is `0`, `1`, or `-1`. The first branch compares the
column to the quotient/remainder of the dual row; the seven remaining
branches compare it to the classified local coordinate. The last family
has two distinct nonzero coordinates, `uᵢ` and `ξᵢ`.


-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FairDivision.FE.SpernerQPBaseCoefficientSelectorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRational
open FairDivision.FE

private def zero : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 0
private def one : Com :=
  Lax109476Proofs.RamPadSelector.constantFraction 1
private def negativeOne : Com :=
  Lax109476Proofs.RamRecoverySelector.negativeOne

/-- A direct fixed-branch selector; no dimension-indexed loop occurs. -/
def selectBaseCoefficient : Com :=
  .ite (.eq (.var "base.kind") (.lit 0))
    (.ite (.lt (.var "base.col") (.var "fe.n"))
      (.ite (.eq (.var "base.col")
          (.div (.var "base.local") (.var "fe.m"))) one zero)
      (.ite (.lt (.var "base.col")
          (.add (.var "fe.n") (.var "fe.m")))
        (.ite (.eq (.sub (.var "base.col") (.var "fe.n"))
            (.sub (.var "base.local")
              (.mul (.div (.var "base.local") (.var "fe.m"))
                (.var "fe.m")))) one zero)
        zero))
  (.ite (.eq (.var "base.kind") (.lit 1))
    (.ite (.eq (.var "base.col") (.var "base.local")) one zero)
  (.ite (.eq (.var "base.kind") (.lit 2))
    (.ite (.eq (.var "base.col") (.var "base.local")) negativeOne zero)
  (.ite (.eq (.var "base.kind") (.lit 3))
    (.ite (.eq (.var "base.col")
        (.add (.var "fe.n") (.var "base.local"))) one zero)
  (.ite (.eq (.var "base.kind") (.lit 4))
    (.ite (.eq (.var "base.col")
        (.add (.var "fe.n") (.var "base.local"))) negativeOne zero)
  (.ite (.eq (.var "base.kind") (.lit 5))
    (.ite (.eq (.var "base.col")
        (.add (.add (.var "fe.n") (.var "fe.m"))
          (.var "base.local"))) one zero)
  (.ite (.eq (.var "base.kind") (.lit 6))
    (.ite (.eq (.var "base.col")
        (.add (.add (.var "fe.n") (.var "fe.m"))
          (.var "base.local"))) negativeOne zero)
    (.ite (.eq (.var "base.col")
        (.add (.add (.var "fe.n") (.var "fe.m"))
          (.var "base.local"))) one
      (.ite (.eq (.var "base.col") (.var "base.local"))
        negativeOne zero))))))))

/-- The direct selector agrees with the pure eight-family coefficient
contract. A valid final-family row implies `n+m>0`, so its two nonzero
coordinates cannot collide. -/
theorem selectBaseCoefficient_spec (B n m k «local» c : ℕ)
    (hB : 7 < B) (hk : k ≤ 7)
    (hnB : n < B) (hmB : m < B)
    (hlocalB : «local» < B) (hcB : c < B)
    (haddB : n + m + «local» < B)
    (hfinal : k = 7 → 0 < n + m) :
    Spec B
      (fun σ => σ.vars "fe.n" = n ∧
        σ.vars "fe.m" = m ∧
        σ.vars "base.kind" = k ∧
        σ.vars "base.local" = «local» ∧
        σ.vars "base.col" = c)
      selectBaseCoefficient
      (fun _ τ => FractionOutput
        (spernerQPBaseCoefficientByKind n m k «local» c) τ)
      300 := by
  have h1 : 1 < B := by omega
  have hkB : k < B := hk.trans_lt hB
  have hnaddB : n + m < B := by omega
  have hnlocalB : n + «local» < B := by omega
  have hdivB : «local» / m < B :=
    (Nat.div_le_self _ _).trans_lt hlocalB
  have hmulB : («local» / m) * m < B :=
    (Nat.div_mul_le_self _ _).trans_lt hlocalB
  have hremB : «local» - («local» / m) * m < B :=
    (Nat.sub_le _ _).trans_lt hlocalB
  have hmod : «local» - («local» / m) * m = «local» % m := by
    simpa [Nat.mul_comm] using
      (Nat.mod_eq_sub_mul_div (x := «local») (k := m)).symm
  rintro σ ⟨hn, hm, hkind, hlocal, hcol⟩
  run_vcg
  all_goals simp [Env.setVar, hn, hm, hkind, hlocal, hcol] at *
  all_goals simp_all [selectBaseCoefficient, zero, one,
    negativeOne, spernerQPBaseCoefficientByKind,
    baseDelta, FractionOutput, fractionValue,
    Lax109476Proofs.RamPadSelector.constantFraction,
    Lax109476Proofs.RamRecoverySelector.negativeOne,
    Env.setVar, Bop.apply_div, Bop.apply_mul,
    Bop.apply_sub, Bop.apply_add, hmod]
  all_goals (try split_ifs at *) <;> (try simp_all) <;> omega

end FairDivision.FE.SpernerQPBaseCoefficientSelectorRAM
