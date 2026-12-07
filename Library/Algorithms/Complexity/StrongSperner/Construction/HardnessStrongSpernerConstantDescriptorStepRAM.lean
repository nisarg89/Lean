import Algorithms.Complexity.StrongSperner.Fanout.HardnessStrongSpernerFreePurifyConstantRecords
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# One literal constant-gadget descriptor store

The eleven records are compile-time literals. This fixed command puts
one record's six fields into scalar registers, then uses the shared
six-array descriptor store. The parameter is a finite constant-gadget
index, so specializing it does not make the machine depend on an input
circuit.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerConstantDescriptorStepRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerFreePurifyConstantRecords
open StrongSpernerDescriptorCellStoreRAM

/-- Literal field selected from the fixed eleven-record table. -/
def constantFieldValue
    (f : DescriptorField) (g : Fin 11) : ℕ :=
  match f, constantRecord g with
  | .tag0, (a, _, _, _, _, _) => a
  | .tag1, (_, b, _, _, _, _) => b
  | .arity, (_, _, c, _, _, _) => c
  | .first, (_, _, _, d, _, _) => d
  | .second, (_, _, _, _, e, _) => e
  | .third, (_, _, _, _, _, f) => f

theorem constantFieldValue_lt
    (B : ℕ) (hB : 12 < B)
    (f : DescriptorField) (g : Fin 11) :
    constantFieldValue f g < B := by
  fin_cases g <;> cases f <;>
    simp [constantFieldValue,
      constantRecord] <;> omega

theorem constantFieldValue_eq_gate
    (N M q : ℕ)
    (f : DescriptorField) (g : Fin 11) :
    constantFieldValue f g =
      f.value ((freePurifyCircuit N M q).gate
        (purifyChainGateCode
          (11 + (N * M) * 2) N M q
          (.inl (freeRootGateCode N M (.inl g))))) := by
  have h := freePurify_constant_record N M q g
  dsimp at h
  cases f with
  | tag0 =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.1) h
  | tag1 =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.2.1) h
  | arity =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.2.2.1) h
  | first =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.2.2.2.1) h
  | second =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.2.2.2.2.1) h
  | third =>
      simpa [constantFieldValue,
        DescriptorField.value] using
        congrArg (fun x => x.2.2.2.2.2) h

/-- Six fixed literal register writes. -/
def prepareConstantRecord (g : Fin 11) : Com :=
  .seq (.assign "gate.bit0"
    (.lit (constantFieldValue .tag0 g)))
    (.seq (.assign "gate.bit1"
      (.lit (constantFieldValue .tag1 g)))
      (.seq (.assign "gate.arity"
        (.lit (constantFieldValue .arity g)))
        (.seq (.assign "gate.u"
          (.lit (constantFieldValue .first g)))
          (.seq (.assign "gate.v"
            (.lit (constantFieldValue .second g)))
            (.assign "gate.w"
              (.lit (constantFieldValue .third g)))))))

theorem prepareConstantRecord_run
    (B : ℕ) (hB : 12 < B)
    (g : Fin 11) (σ : Env) :
    ∃ τ, Run B (prepareConstantRecord g)
        σ τ 12 ∧
      (∀ f : DescriptorField,
        τ.vars f.registerName =
          constantFieldValue f g) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ0 := σ.setVar "gate.bit0"
    (constantFieldValue .tag0 g)
  let σ1 := σ0.setVar "gate.bit1"
    (constantFieldValue .tag1 g)
  let σ2 := σ1.setVar "gate.arity"
    (constantFieldValue .arity g)
  let σ3 := σ2.setVar "gate.u"
    (constantFieldValue .first g)
  let σ4 := σ3.setVar "gate.v"
    (constantFieldValue .second g)
  let τ := σ4.setVar "gate.w"
    (constantFieldValue .third g)
  have r0 : Run B
      (.assign "gate.bit0"
        (.lit (constantFieldValue .tag0 g)))
      σ σ0 2 := by
    simpa [σ0, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .tag0 g))
  have r1 : Run B
      (.assign "gate.bit1"
        (.lit (constantFieldValue .tag1 g)))
      σ0 σ1 2 := by
    simpa [σ1, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .tag1 g))
  have r2 : Run B
      (.assign "gate.arity"
        (.lit (constantFieldValue .arity g)))
      σ1 σ2 2 := by
    simpa [σ2, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .arity g))
  have r3 : Run B
      (.assign "gate.u"
        (.lit (constantFieldValue .first g)))
      σ2 σ3 2 := by
    simpa [σ3, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .first g))
  have r4 : Run B
      (.assign "gate.v"
        (.lit (constantFieldValue .second g)))
      σ3 σ4 2 := by
    simpa [σ4, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .second g))
  have r5 : Run B
      (.assign "gate.w"
        (.lit (constantFieldValue .third g)))
      σ4 τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign
        (evalB_lit (constantFieldValue_lt B hB .third g))
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepareConstantRecord] using
      r0.seq (r1.seq (r2.seq
        (r3.seq (r4.seq r5))))
  · intro f
    cases f <;>
      simp [DescriptorField.registerName,
        τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]
  · simp [τ, σ4, σ3, σ2, σ1, σ0]

/-- A compile-time literal record becomes the exact next six-column
prefix of the enlarged paper base circuit. -/
def emitConstantDescriptor (g : Fin 11) : Com :=
  .seq (prepareConstantRecord g)
    storePreparedDescriptor

theorem emitConstantDescriptor_spec
    (N M q B : ℕ) (g : Fin 11)
    (hB : 12 < B)
    (hwires : ((12 + (N * M) * 2) +
      (N * M) * (q * 2)) < B)
    (hgates : ((11 + (N * M) * 2) +
      (N * M) * q) < B) :
    let G := freePurifyCircuit N M q
    Spec B
      (fun σ =>
        σ.vars "source.gate.i" = g.val ∧
        DescriptorPrefixes G g.val σ)
      (emitConstantDescriptor g)
      (fun σ τ =>
        DescriptorPrefixes G (g.val + 1) τ ∧
        τ.vars "source.gate.i" = g.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  dsimp
  intro σ ⟨htarget, hprefix⟩
  let G := freePurifyCircuit N M q
  let j := purifyChainGateCode
    (11 + (N * M) * 2) N M q
    (.inl (freeRootGateCode N M (.inl g)))
  obtain ⟨υ, hrPrep, hfields,
    harr, hin, hout⟩ :=
    prepareConstantRecord_run B hB g σ
  have htargetυ : υ.vars "source.gate.i" = j.val := by
    rw [hrPrep.frame_var "source.gate.i"
      (by simp [prepareConstantRecord,Com.wvars])]
    simpa [j,freePurify_constant_gate_index] using htarget
  have hprefixυ : DescriptorPrefixes G j.val υ := by
    rw [freePurify_constant_gate_index]
    simpa [DescriptorPrefixes, harr] using hprefix
  have hready : DescriptorRegisters (G.gate j) υ := by
    intro f
    rw [hfields f]
    exact constantFieldValue_eq_gate N M q f g
  obtain ⟨τ, hrStore, hprefixτ,
    htargetτ, hinτ, houtτ⟩ :=
    (storePreparedDescriptor_spec G j
      (by omega) hwires hgates)
      υ ⟨htargetυ, hready, hprefixυ⟩
  exact ⟨τ,
    by simpa [emitConstantDescriptor] using
      hrPrep.seq hrStore,
    by simpa [G,j,freePurify_constant_gate_index]
      using hprefixτ,
    by simpa [G,j,freePurify_constant_gate_index]
      using htargetτ,
    by rw [hinτ, hin],
    by rw [houtτ, hout]⟩

end StrongSpernerConstantDescriptorStepRAM
end FairDivision.FE.Hardness
