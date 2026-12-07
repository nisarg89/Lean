import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapSetupRAM
import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerPurifyInputMapTableRAM
import Mathlib.Tactic

/-!
# Physical copied unary input-map pipeline

The parsed source dimensions and positive PURIFY length prepare all
scalar registers; a fixed two-loop writer then fills the exact
`block.inputWire` bank.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerPurifyInputMapPipelineRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerPurifyInputMapSetupRAM
open StrongSpernerPurifyInputMapTableRAM
open StrongSpernerPurifyInputCellRAM

def setupAndProducePurifyInputMap : Com :=
  .seq setupPurifyInputMap
    producePurifyInputMapTable

theorem setupAndProducePurifyInputMap_spec
    {N M q B : ℕ}
    (hq : 0 < q)
    (hB : 12 < B)
    (hN : N < B) (hM : M < B)
    (hqB : q < B)
    (hNM : N * M < B)
    (hDoubleNM : 2 * (N * M) < B)
    (hRoot : 12 + 2 * (N * M) < B)
    (hDoubleQ : 2 * q < B)
    (hLast : 2 * (q - 1) + 1 < B)
    (hQ1 : q + 1 < B)
    (hwholeB : (q + 1) * (N * M) < B)
    (hbounds : ∀ copy : Fin (q + 1),
      ∀ unary : Fin (N * M),
      (N * M) * copy.val < B ∧
      unary.val + (N * M) * copy.val < B ∧
      (q * 2) * unary.val < B ∧
      (12 + 2 * (N * M)) +
        (q * 2) * unary.val < B ∧
      2 * copy.val < B ∧
      2 * (q - 1) + 1 < B ∧
      (if copy.val < q then 2 * copy.val
       else 2 * (q - 1) + 1) < B ∧
      (12 + (N * M) * 2) +
        (q * 2) * unary.val +
        (if copy.val < q then 2 * copy.val
         else 2 * (q - 1) + 1) < B) :
    Spec B
      (fun σ =>
        σ.vars "source.N" = N ∧
        σ.vars "source.M" = M ∧
        σ.vars "purify.q" = q ∧
        (σ.arrs "block.inputWire").length =
          (q + 1) * (N * M))
      setupAndProducePurifyInputMap
      (fun σ τ =>
        τ.arrs "block.inputWire" =
          purifyInputWireWords N M q ∧
        τ.vars "copy.index" = q + 1 ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      (26 +
        (((35 * (N * M) + 6 + 4) + 4)
          * (q + 1) + 6)) := by
  intro σ ⟨hNσ, hMσ, hqσ,
    hlenσ⟩
  obtain ⟨υ, hrSetup, hcountυ,
    hqυ, hrootυ, hwidthυ,
    hlastυ, hcopiesυ, harrυ,
    hinυ, houtυ⟩ :=
    (setupPurifyInputMap_spec B N M q hq
      hB hN hM hqB hNM hDoubleNM
      hRoot hDoubleQ hLast hQ1) σ
      ⟨hNσ, hMσ, hqσ⟩
  have hlenυ :
      (υ.arrs "block.inputWire").length =
        (q + 1) * (N * M) := by
    rw [harrυ]
    exact hlenσ
  obtain ⟨τ, hrMap, hmapτ,
    hcursorτ, hinτ, houtτ⟩ :=
    (producePurifyInputMapTable_spec hq
      (by omega) hNM hqB hQ1
      (by simpa [Nat.mul_comm] using hDoubleQ)
      (by simpa [Nat.mul_comm] using hRoot)
      hwholeB hbounds) υ
      ⟨hcopiesυ, hcountυ,
        by simpa [Nat.mul_comm] using hrootυ,
        by simpa [Nat.mul_comm] using hwidthυ,
        hqυ, hlastυ, hlenυ⟩
  exact ⟨τ,
    by simpa [setupAndProducePurifyInputMap]
      using hrSetup.seq hrMap,
    hmapτ, hcursorτ,
    hinτ.trans hinυ,
    houtτ.trans houtυ⟩

end StrongSpernerPurifyInputMapPipelineRAM
end FairDivision.FE.Hardness
