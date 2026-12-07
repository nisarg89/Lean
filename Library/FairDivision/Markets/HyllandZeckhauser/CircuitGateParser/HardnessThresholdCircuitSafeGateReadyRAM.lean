import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitGateRecordReadyRAM
import Mathlib.Tactic

/-!
# Shared normalization after guarded source records

The safe and canonical record readers use the same fixed
normalization. A NEG record has no third field; storing zero there
establishes the bounded writer invariant because every genuine NEG
record has at least one source wire. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeGateReadyRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitGateRecordReadyRAM
open CircuitGateScheduleRAM

/-- Normalize an already decoded genuine gate record for the fixed
schedule writer, independently of which physical parser decoded it. -/
theorem normalizeUnusedWire_ready
    {n m B : ℕ} (g : Fin m)
    (gate : PureGate n) (σ : Env)
    (hB : 3 < B)
    (hregs : GateRegisters g gate σ) :
    ∃ τ, Run B normalizeUnusedWire σ τ 6 ∧
      GateWriterReady g gate τ ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  cases gate with
  | neg u v =>
      rcases hregs with
        ⟨hn, hsize, hg, hkind, hu, hv⟩
      have hcond :
          (Cond.eq (.var "gate.kind")
            (.lit 0)).evalB B σ =
              some true := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "gate.kind")
              (by simpa only [hkind]
                using (show 0 < B by omega)))
            (evalB_lit
              (by omega : 0 < B)))
      let τ := σ.setVar "gate.w" 0
      have hrAssign : Run B
          (.assign "gate.w" (.lit 0))
          σ τ 2 := by
        simpa [τ, Expr.size] using
          (Run.assign
            (evalB_lit
              (by omega : 0 < B)))
      have hrNormalize : Run B
          normalizeUnusedWire σ τ 6 := by
        simpa [normalizeUnusedWire] using
          (Run.ite_true
            (d := (.skip : Com))
            hcond hrAssign).mono
              (by norm_num [Cond.size, Expr.size])
      have hpositive : 0 < n := by
        have := u.isLt
        omega
      have hregsτ :
          GateRegisters g (.neg u v) τ := by
        simpa [GateRegisters, τ,
          Env.setVar] using
          (show GateRegisters g
            (.neg u v) σ from
              ⟨hn, hsize, hg,
               hkind, hu, hv⟩)
      have hboundedτ :
          BoundedGateRegisters n m g τ := by
        exact ⟨by simpa [τ, Env.setVar]
                  using hn,
               by simpa [τ, Env.setVar]
                  using hsize,
               by simpa [τ, Env.setVar]
                  using hg,
               by simpa [τ, Env.setVar, hu]
                  using u.isLt,
               by simpa [τ, Env.setVar, hv]
                  using v.isLt,
               by simpa [τ, Env.setVar]
                  using hpositive⟩
      exact ⟨τ, hrNormalize,
        ⟨hregsτ, hboundedτ⟩,
        by simp [τ, Env.setVar],
        by simp [τ, Env.setVar]⟩
  | nor u v w =>
      rcases hregs with
        ⟨hn, hsize, hg, hkind,
          hu, hv, hw⟩
      have hcond :
          (Cond.eq (.var "gate.kind")
            (.lit 0)).evalB B σ =
              some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "gate.kind")
              (by simpa only [hkind]
                using (show 1 < B by omega)))
            (evalB_lit
              (by omega : 0 < B)))
      have hrNormalize : Run B
          normalizeUnusedWire σ σ 6 := by
        simpa [normalizeUnusedWire] using
          (Run.ite_false
            (c := (.assign "gate.w" (.lit 0)))
            hcond
            (Run.skip (B := B) (σ := σ))).mono
              (by norm_num [Cond.size, Expr.size])
      have hbounded :
          BoundedGateRegisters n m g σ :=
        ⟨hn, hsize, hg,
         by simpa only [hu] using u.isLt,
         by simpa only [hv] using v.isLt,
         by simpa only [hw] using w.isLt⟩
      exact ⟨σ, hrNormalize,
        ⟨⟨hn, hsize, hg, hkind,
           hu, hv, hw⟩, hbounded⟩,
        rfl, rfl⟩
  | purify u v w =>
      rcases hregs with
        ⟨hn, hsize, hg, hkind,
          hu, hv, hw⟩
      have hcond :
          (Cond.eq (.var "gate.kind")
            (.lit 0)).evalB B σ =
              some false := by
        simpa [hkind] using
          (evalB_condEq
            (evalB_var (B := B) (σ := σ)
              (x := "gate.kind")
              (by simpa only [hkind]
                using (show 2 < B by omega)))
            (evalB_lit
              (by omega : 0 < B)))
      have hrNormalize : Run B
          normalizeUnusedWire σ σ 6 := by
        simpa [normalizeUnusedWire] using
          (Run.ite_false
            (c := (.assign "gate.w" (.lit 0)))
            hcond
            (Run.skip (B := B) (σ := σ))).mono
              (by norm_num [Cond.size, Expr.size])
      have hbounded :
          BoundedGateRegisters n m g σ :=
        ⟨hn, hsize, hg,
         by simpa only [hu] using u.isLt,
         by simpa only [hv] using v.isLt,
         by simpa only [hw] using w.isLt⟩
      exact ⟨σ, hrNormalize,
        ⟨⟨hn, hsize, hg, hkind,
           hu, hv, hw⟩, hbounded⟩,
        rfl, rfl⟩

end CircuitSafeGateReadyRAM
end FairDivision.FE.Hardness
