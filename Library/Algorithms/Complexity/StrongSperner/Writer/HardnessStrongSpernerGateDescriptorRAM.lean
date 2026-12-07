import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorData
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateWordWriterRAM
import Mathlib.Tactic

/-!
# Physical descriptor arrays for the restricted circuit writer

A gate is represented by six natural fields: two output tag bits, arity,
and up to three wire addresses. The fixed loader reads six arrays at the
current gate index. The final writer consumes these registers without
having the circuit as a parameter of its command.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerGateDescriptorRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateWordWriterRAM

/-- One fixed array read, independent of the source circuit. -/
def loadCell (a x : String) : Com :=
  .assign x (.get a (.var "source.gate.i"))

/-- The six fixed reads produce the register contract of the gate emitter. -/
def loadGateDescriptor : Com :=
  .seq (loadCell "source.tag0" "gate.bit0")
    (.seq (loadCell "source.tag1" "gate.bit1")
      (.seq (loadCell "source.arity" "gate.arity")
        (.seq (loadCell "source.first" "gate.u")
          (.seq (loadCell "source.second" "gate.v")
            (loadCell "source.third" "gate.w")))))

/-- The descriptor fields really are the exact register values consumed
by the gate-record writer. -/
theorem preparedGate_of_fields {n : ℕ} (g : PureGate n)
    (σ : Env)
    (h0 : σ.vars "gate.bit0" = tag0 g)
    (h1 : σ.vars "gate.bit1" = tag1 g)
    (ha : σ.vars "gate.arity" = arity g)
    (hu : σ.vars "gate.u" = firstAddress g)
    (hv : σ.vars "gate.v" = secondAddress g)
    (hw : σ.vars "gate.w" = thirdAddress g) :
    PreparedGate g σ := by
  cases g with
  | neg u v =>
      exact ⟨h0, h1, ha, hu, hv⟩
  | nor u v w =>
      exact ⟨h0, h1, ha, hu, hv, hw⟩
  | purify u v w =>
      exact ⟨h0, h1, ha, hu, hv, hw⟩

/-- A generic physical array read. The result persists in its target
register and leaves the source array and gate cursor unchanged. -/
theorem loadCell_spec
    (B i v : ℕ) (a x : String) (W : List ℕ)
    (hi : i < W.length) (hiB : i < B) (hvB : v < B)
    (hx : x ≠ "source.gate.i") (hv : W[i] = v) :
    Spec B
      (fun σ =>
        σ.arrs a = W ∧ σ.vars "source.gate.i" = i)
      (loadCell a x)
      (fun σ τ =>
        τ.vars x = v ∧
        τ.arrs = σ.arrs ∧
        τ.arrs a = W ∧
        τ.vars "source.gate.i" = i ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      3 := by
  intro σ ⟨harr, hidx⟩
  have eidx : (Expr.var "source.gate.i").evalB B σ = some i := by
    simpa [hidx] using
      (evalB_var (B := B) (σ := σ) (x := "source.gate.i")
        (by simpa [hidx] using hiB))
  have ecell : (σ.arrs a)[i]? = some v := by
    rw [harr, List.getElem?_eq_getElem hi, hv]
  have eget : (Expr.get a (.var "source.gate.i")).evalB B σ =
      some v := evalB_get eidx ecell hvB
  let τ := σ.setVar x v
  have hr : Run B (loadCell a x) σ τ 3 := by
    simpa [loadCell, τ, Expr.size] using Run.assign eget
  refine ⟨τ, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [τ]
  · rfl
  · simp [τ, harr]
  · simp [τ, Ne.symm hx, hidx]
  · simp [τ]
  · simp [τ]


private theorem evalIndexedField
    {G B : ℕ} (f : Fin G → ℕ)
    (i : Fin G) (a : String) (σ : Env)
    (hGB : G < B)
    (harr : σ.arrs a = List.ofFn f)
    (hcursor : σ.vars "source.gate.i" = i.val)
    (hvalue : f i < B) :
    (Expr.get a (.var "source.gate.i")).evalB B σ =
      some (f i) := by
  have hidx : (Expr.var "source.gate.i").evalB B σ =
      some i.val := by
    simpa [hcursor] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.gate.i") (by
          simpa [hcursor] using i.isLt.trans hGB))
  have hcell : (σ.arrs a)[i.val]? = some (f i) := by
    rw [harr]
    simp [List.getElem?_ofFn, i.isLt]
  exact evalB_get hidx hcell hvalue

/-- The six physical reads load precisely one typed gate record.  The
command has no circuit-dependent branch or circuit-dependent code. -/
theorem loadGateDescriptor_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (i : Fin G) (hB : 3 < B)
    (hnB : n < B) (hGB : G < B) :
    Spec B
      (fun σ => GateDescriptorArrays C σ ∧
        σ.vars "source.gate.i" = i.val)
      loadGateDescriptor
      (fun σ τ =>
        PreparedGate (C.gate i) τ ∧
        GateDescriptorArrays C τ ∧
        τ.vars "source.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  intro σ ⟨⟨h0, h1, ha, hu, hv, hw⟩, hcursor⟩
  let gate := C.gate i
  rcases descriptorField_bound gate B hB hnB with
    ⟨hb0, hb1, hba, hbu, hbv, hbw⟩
  have e0 : (Expr.get "source.tag0" (.var "source.gate.i")).evalB B σ =
      some (tag0 gate) := by
    exact evalIndexedField (fun j => tag0 (C.gate j)) i _ σ
      hGB h0 hcursor hb0
  let σ0 := σ.setVar "gate.bit0" (tag0 gate)
  have r0 : Run B (loadCell "source.tag0" "gate.bit0") σ σ0 3 := by
    simpa [loadCell, σ0, Expr.size] using Run.assign e0
  have e1 : (Expr.get "source.tag1" (.var "source.gate.i")).evalB B σ0 =
      some (tag1 gate) := by
    apply evalIndexedField (fun j => tag1 (C.gate j)) i _ σ0 hGB
    · simpa [σ0, tag1Table] using h1
    · simpa [σ0] using hcursor
    · exact hb1
  let σ1 := σ0.setVar "gate.bit1" (tag1 gate)
  have r1 : Run B (loadCell "source.tag1" "gate.bit1") σ0 σ1 3 := by
    simpa [loadCell, σ1, Expr.size] using Run.assign e1
  have ea : (Expr.get "source.arity" (.var "source.gate.i")).evalB B σ1 =
      some (arity gate) := by
    apply evalIndexedField (fun j => arity (C.gate j)) i _ σ1 hGB
    · simpa [σ1, σ0, arityTable] using ha
    · simpa [σ1, σ0] using hcursor
    · exact hba
  let σa := σ1.setVar "gate.arity" (arity gate)
  have ra : Run B (loadCell "source.arity" "gate.arity") σ1 σa 3 := by
    simpa [loadCell, σa, Expr.size] using Run.assign ea
  have eu : (Expr.get "source.first" (.var "source.gate.i")).evalB B σa =
      some (firstAddress gate) := by
    apply evalIndexedField (fun j => firstAddress (C.gate j)) i _ σa hGB
    · simpa [σa, σ1, σ0, firstAddressTable] using hu
    · simpa [σa, σ1, σ0] using hcursor
    · exact hbu
  let σu := σa.setVar "gate.u" (firstAddress gate)
  have ru : Run B (loadCell "source.first" "gate.u") σa σu 3 := by
    simpa [loadCell, σu, Expr.size] using Run.assign eu
  have ev : (Expr.get "source.second" (.var "source.gate.i")).evalB B σu =
      some (secondAddress gate) := by
    apply evalIndexedField (fun j => secondAddress (C.gate j)) i _ σu hGB
    · simpa [σu, σa, σ1, σ0, secondAddressTable] using hv
    · simpa [σu, σa, σ1, σ0] using hcursor
    · exact hbv
  let σv := σu.setVar "gate.v" (secondAddress gate)
  have rv : Run B (loadCell "source.second" "gate.v") σu σv 3 := by
    simpa [loadCell, σv, Expr.size] using Run.assign ev
  have ew : (Expr.get "source.third" (.var "source.gate.i")).evalB B σv =
      some (thirdAddress gate) := by
    apply evalIndexedField (fun j => thirdAddress (C.gate j)) i _ σv hGB
    · simpa [σv, σu, σa, σ1, σ0, thirdAddressTable] using hw
    · simpa [σv, σu, σa, σ1, σ0] using hcursor
    · exact hbw
  let σw := σv.setVar "gate.w" (thirdAddress gate)
  have rw : Run B (loadCell "source.third" "gate.w") σv σw 3 := by
    simpa [loadCell, σw, Expr.size] using Run.assign ew
  refine ⟨σw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [loadGateDescriptor, Nat.add_assoc] using
      r0.seq (r1.seq (ra.seq (ru.seq (rv.seq rw))))
  · apply preparedGate_of_fields gate σw
    all_goals simp [σw, σv, σu, σa, σ1, σ0]
  · simpa [GateDescriptorArrays, σw, σv, σu, σa, σ1, σ0]
      using (show GateDescriptorArrays C σ from
        ⟨h0, h1, ha, hu, hv, hw⟩)
  · simp [σw, σv, σu, σa, σ1, σ0, hcursor]
  · simp [σw, σv, σu, σa, σ1, σ0]
  · simp [σw, σv, σu, σa, σ1, σ0]

end StrongSpernerGateDescriptorRAM
end FairDivision.FE.Hardness
