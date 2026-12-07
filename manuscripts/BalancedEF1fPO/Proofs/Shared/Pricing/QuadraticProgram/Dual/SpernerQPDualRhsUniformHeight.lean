import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Dual.SpernerQPDualRhsRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Construction.SpernerQPKKTConcreteQueryHeight
import Mathlib.Tactic

/-!
# One polynomial rational-height cap for the costed FE dual RHS

A common input height `H` bounds the common slope, its product with an
agent weight, and the final shifted weight by `4H^5`. Consequently the
exact costed dual RHS command has one uniform arithmetic word guard and
one cost bound independent of the selected agent/good row.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax808846Proofs.Reasoning
open Lax109476Proofs.RationalArithmeticBounds
open SpernerQPDualRhsRAM

/-- A common cap for every rational intermediate of the shifted weight. -/
theorem spernerQPDualRhs_intermediate_height
    {n m : ℕ}
    (v : Fin n → Fin m → ℚ) (rho : ℚ)
    (w : Fin n → ℚ) (i : Fin n) (g : Fin m)
    (H : ℕ) (hH : 1 ≤ H) (hn : n ≤ H)
    (hρ : Height rho H)
    (hw : Height (w i) H) (hv : Height (v i g) H) :
    let M := 4 * H ^ 5
    Height rho M ∧ Height (n : ℚ) M ∧
      Height (rho * (n : ℚ)) M ∧
      Height (1 - (n : ℚ) * rho) M ∧
      Height (w i) M ∧
      Height ((1 - (n : ℚ) * rho) * w i) M ∧
      Height (rho + (1 - (n : ℚ) * rho) * w i) M ∧
      Height (v i g) M := by
  let M := 4 * H ^ 5
  have hpow1 : H ≤ H ^ 5 := by
    calc
      H = H * 1 := by omega
      _ ≤ H * H ^ 4 := Nat.mul_le_mul_left H
        (Nat.one_le_pow 4 H (by omega))
      _ = H ^ 5 := by ring
  have hpow2 : H ^ 2 ≤ H ^ 5 :=
    Nat.pow_le_pow_right hH (by omega)
  have hpow3 : H ^ 3 ≤ H ^ 5 :=
    Nat.pow_le_pow_right hH (by omega)
  have hpow4 : H ^ 4 ≤ H ^ 5 :=
    Nat.pow_le_pow_right hH (by omega)
  have hHM : H ≤ M := by dsimp [M]; omega
  have h2M : H * H ≤ M := by
    dsimp [M]
    nlinarith [hpow2]
  have h3M : 2 * H * (H * H) ≤ M := by
    dsimp [M]
    nlinarith [hpow3]
  have h4M : (2 * H * (H * H)) * H ≤ M := by
    dsimp [M]
    nlinarith [hpow4]
  have hnat : Height (n : ℚ) H := height_nat n H hn hH
  have hone : Height (1 : ℚ) H := height_nat 1 H hH hH
  have hρn : Height (rho * (n : ℚ)) (H * H) :=
    height_mul rho (n : ℚ) H H hρ hnat
  have hnρ : Height ((n : ℚ) * rho) (H * H) := by
    simpa only [mul_comm] using hρn
  have hdiff : Height (1 - (n : ℚ) * rho)
      (2 * H * (H * H)) :=
    height_sub 1 ((n : ℚ) * rho) H (H * H) hone hnρ
  have hterm : Height ((1 - (n : ℚ) * rho) * w i)
      ((2 * H * (H * H)) * H) :=
    height_mul _ _ _ _ hdiff hw
  have hweight : Height
      (rho + (1 - (n : ℚ) * rho) * w i) M := by
    simpa only [spernerRationalWeight] using
      (spernerRationalWeight_height rho w i H hH hn hρ hw)
  exact ⟨height_mono _ hρ hHM,
    height_mono _ hnat hHM,
    height_mono _ hρn h2M,
    height_mono _ hdiff h3M,
    height_mono _ hw hHM,
    height_mono _ hterm h4M,
    hweight, height_mono _ hv hHM⟩

/-- Specialize the dual-row machine Spec to one common query height. -/
theorem spernerQPDualRhs_spec_of_query_height
    (B H : ℕ) (q : SpernerQPPaddedKKTQuery)
    (i : Fin q.n) (g : Fin q.m)
    (hH : 1 ≤ H) (hn : q.n ≤ H)
    (hρ : Height q.rho H)
    (hw : Height (q.w i) H)
    (hv : Height (q.v i g) H)
    (hB : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hrankB : g.val + q.m * i.val < B) :
    Spec B
      (fun σ => q.Represented σ ∧
        σ.vars "base.agent" = i.val ∧
        σ.vars "base.row" = g.val + q.m * i.val)
      SpernerQPDualRhsRAM.dualRhs
      (fun _ τ => q.Represented τ ∧
        Lax109476Proofs.RamRational.FractionOutput
          (-(spernerRationalWeight q.n q.rho q.w i * q.v i g)) τ)
      (360 * (4 * H ^ 5).size + 478) := by
  obtain ⟨hρM, hnM, hρnM, hslopeM, hwM,
    hslopewM, hweightM, hvM⟩ :=
    spernerQPDualRhs_intermediate_height
      q.v q.rho q.w i g H hH hn hρ hw hv
  exact SpernerQPDualRhsRAM.dualRhs_spec
    B (4 * H ^ 5) q i g
    (by have := Nat.one_le_pow 5 H (by omega); omega)
    hB hρM hnM hρnM hslopeM hwM
    hslopewM (by simpa [SpernerQPDualRhsRAM.weight,
      SpernerQPDualRhsRAM.slope, add_comm] using hweightM)
    hvM hrankB

end FairDivision.FE
