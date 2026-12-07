import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorRepresentationCore
import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorRAM
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerRawGateArraysRAM
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefix
import Mathlib.Tactic

/-!
# Physical six-column Pure-Circuit descriptor store

The paper gadget builder computes one PureGate's six scalar descriptor
fields in registers. This fixed command stores those fields in the six
arrays consumed by the restricted-circuit word writer. It is the
common physical store for the base, Boolean-block, sorter, feedback,
and fanout passes.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDescriptorCellStoreRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerGateDescriptorRAM
open StrongSpernerRawGateArraysRAM
open MarketTagArrayPrefix

/-- One fixed column write, with all identifiers determined by the
finite field tag at compile time. -/
def storeDescriptorField (f : DescriptorField) : Com :=
  .store f.arrayName (.var "source.gate.i")
    (.var f.registerName)

/-- Every final column has exactly G cells, so cursor zero requires
only the six physical array-length equalities. -/
theorem descriptorPrefixes_zero
    {n G : ℕ} (C : PureCircuit n G)
    (σ : Env)
    (h : ∀ f : DescriptorField,
      (σ.arrs f.arrayName).length = G) :
    DescriptorPrefixes C 0 σ := by
  intro f
  exact PrefixFilled.zero _ _
    (by rw [h f, f.table_length])

/-- Finished six-column prefixes are the exact arrays consumed by the
public Pure-Circuit word writer. -/
theorem descriptorPrefixes_finish
    {n G : ℕ} (C : PureCircuit n G)
    (σ : Env)
    (h : DescriptorPrefixes C G σ) :
    GateDescriptorArrays C σ := by
  have hf (f : DescriptorField) :
      σ.arrs f.arrayName = f.table C := by
    exact PrefixFilled.finish _ _
      (by simpa [f.table_length] using h f)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, tag0Table]
      using hf .tag0
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, tag1Table]
      using hf .tag1
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, arityTable]
      using hf .arity
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, firstAddressTable]
      using hf .first
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, secondAddressTable]
      using hf .second
  · simpa [DescriptorField.table, DescriptorField.arrayName,
      DescriptorField.value, thirdAddressTable]
      using hf .third

/-- Six fixed bounded stores. Their values are already computed in
the six scalar registers by the current paper-gadget stage. -/
def storePreparedDescriptor : Com :=
  .seq (storeDescriptorField .tag0)
    (.seq (storeDescriptorField .tag1)
      (.seq (storeDescriptorField .arity)
        (.seq (storeDescriptorField .first)
          (.seq (storeDescriptorField .second)
            (storeDescriptorField .third)))))

private theorem storeFieldConcrete
    {n G B : ℕ} (C : PureCircuit n G)
    (i : Fin G) (f : DescriptorField)
    (σ : Env) (hB : 3 < B)
    (hnB : n < B) (hGB : G < B)
    (hidx : σ.vars "source.gate.i" = i.val)
    (hvalue : σ.vars f.registerName =
      f.value (C.gate i))
    (hlen : (σ.arrs f.arrayName).length = G) :
    Run B (storeDescriptorField f) σ
      (σ.setArr f.arrayName i.val
        (f.value (C.gate i))) 3 := by
  have hiB : i.val < B := i.isLt.trans hGB
  have hvalueB := f.value_bound
    (C.gate i) B hB hnB
  have eidx : (Expr.var "source.gate.i").evalB B σ =
      some i.val := by
    simpa [hidx] using
      (evalB_var (B := B) (σ := σ)
        (x := "source.gate.i")
        (by simpa [hidx] using hiB))
  have eval : (Expr.var f.registerName).evalB B σ =
      some (f.value (C.gate i)) := by
    simpa [hvalue] using
      (evalB_var (B := B) (σ := σ)
        (x := f.registerName)
        (by simpa [hvalue] using hvalueB))
  have hcapacity : i.val <
      (σ.arrs f.arrayName).length := by
    rw [hlen]
    exact i.isLt
  simpa [storeDescriptorField, Expr.size] using
    (Run.store eidx eval hcapacity)

theorem storePreparedDescriptor_spec
    {n G B : ℕ} (C : PureCircuit n G)
    (i : Fin G) (hB : 3 < B)
    (hnB : n < B) (hGB : G < B) :
    Spec B
      (fun σ =>
        σ.vars "source.gate.i" = i.val ∧
        DescriptorRegisters (C.gate i) σ ∧
        DescriptorPrefixes C i.val σ)
      storePreparedDescriptor
      (fun σ τ =>
        DescriptorPrefixes C (i.val + 1) τ ∧
        τ.vars "source.gate.i" = i.val ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      18 := by
  intro σ ⟨hidx, hregs, hprefix⟩
  let g := C.gate i
  let σ0 := σ.setArr "source.tag0" i.val (tag0 g)
  let σ1 := σ0.setArr "source.tag1" i.val (tag1 g)
  let σ2 := σ1.setArr "source.arity" i.val (arity g)
  let σ3 := σ2.setArr "source.first" i.val
    (firstAddress g)
  let σ4 := σ3.setArr "source.second" i.val
    (secondAddress g)
  let τ := σ4.setArr "source.third" i.val
    (thirdAddress g)
  have r0 : Run B (storeDescriptorField .tag0)
      σ σ0 3 := by
    apply storeFieldConcrete C i .tag0 σ hB hnB hGB
    · exact hidx
    · exact hregs .tag0
    · exact (hprefix .tag0).1.trans
        (DescriptorField.table_length .tag0 C)
  have r1 : Run B (storeDescriptorField .tag1)
      σ0 σ1 3 := by
    apply storeFieldConcrete C i .tag1 σ0 hB hnB hGB
    · simpa [σ0] using hidx
    · simpa [σ0] using hregs .tag1
    · simpa [σ0, Env.setArr, DescriptorField.arrayName] using
        (hprefix .tag1).1.trans
          (DescriptorField.table_length .tag1 C)
  have r2 : Run B (storeDescriptorField .arity)
      σ1 σ2 3 := by
    apply storeFieldConcrete C i .arity σ1 hB hnB hGB
    · simpa [σ1, σ0] using hidx
    · simpa [σ1, σ0] using hregs .arity
    · simpa [σ1, σ0, Env.setArr, DescriptorField.arrayName] using
        (hprefix .arity).1.trans
          (DescriptorField.table_length .arity C)
  have r3 : Run B (storeDescriptorField .first)
      σ2 σ3 3 := by
    apply storeFieldConcrete C i .first σ2 hB hnB hGB
    · simpa [σ2, σ1, σ0] using hidx
    · simpa [σ2, σ1, σ0] using hregs .first
    · simpa [σ2, σ1, σ0, Env.setArr, DescriptorField.arrayName] using
        (hprefix .first).1.trans
          (DescriptorField.table_length .first C)
  have r4 : Run B (storeDescriptorField .second)
      σ3 σ4 3 := by
    apply storeFieldConcrete C i .second σ3 hB hnB hGB
    · simpa [σ3, σ2, σ1, σ0] using hidx
    · simpa [σ3, σ2, σ1, σ0] using hregs .second
    · simpa [σ3, σ2, σ1, σ0, Env.setArr, DescriptorField.arrayName] using
        (hprefix .second).1.trans
          (DescriptorField.table_length .second C)
  have r5 : Run B (storeDescriptorField .third)
      σ4 τ 3 := by
    apply storeFieldConcrete C i .third σ4 hB hnB hGB
    · simpa [σ4, σ3, σ2, σ1, σ0] using hidx
    · simpa [σ4, σ3, σ2, σ1, σ0] using hregs .third
    · simpa [σ4, σ3, σ2, σ1, σ0, Env.setArr, DescriptorField.arrayName] using
        (hprefix .third).1.trans
          (DescriptorField.table_length .third C)
  have hstep (f : DescriptorField) :
      PrefixFilled (f.table C)
        ((σ.arrs f.arrayName).set i.val
          (f.value g)) (i.val + 1) := by
    rw [← f.table_at C i]
    exact PrefixFilled.step _ _ i.val
      (hprefix f)
      (by simpa [f.table_length] using i.isLt)
  have hprefixτ : DescriptorPrefixes C (i.val + 1) τ := by
    intro f
    have hf := hstep f
    cases f <;>
      simpa [τ, σ4, σ3, σ2, σ1, σ0,
        Env.setArr, g, DescriptorField.arrayName,
        DescriptorField.value] using hf
  refine ⟨τ, ?_, hprefixτ, ?_, ?_, ?_⟩
  · simpa [storePreparedDescriptor] using
      r0.seq (r1.seq (r2.seq
        (r3.seq (r4.seq r5))))
  · simpa [τ, σ4, σ3, σ2, σ1, σ0] using hidx
  · rfl
  · rfl

end StrongSpernerDescriptorCellStoreRAM
end FairDivision.FE.Hardness
