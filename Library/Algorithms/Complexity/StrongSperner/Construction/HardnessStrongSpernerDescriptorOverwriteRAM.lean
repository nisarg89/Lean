import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerDescriptorCellStoreRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Exact six-column overwrite at one existing gate address

Feedback changes an old NOT gate after the preliminary sorter
columns have been filled.  The common six-store command works for
this case too: here its contract is a point update of each complete
array, instead of an extension of a fresh prefix.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerDescriptorOverwriteRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerDescriptorCellStoreRAM
open StrongSpernerGateDescriptorRAM

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String)
    (v : ℕ) (hv : v < B)
    (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

private theorem storeOne
    {n B : ℕ}
    (g : PureGate n)
    (f : DescriptorField)
    (i : ℕ) (σ : Env)
    (hiB : i < B)
    (hvalueB : f.value g < B)
    (hcapacity : i <
      (σ.arrs f.arrayName).length)
    (hcursor : σ.vars "source.gate.i" = i)
    (hregister : σ.vars f.registerName =
      f.value g) :
    Run B (storeDescriptorField f)
      σ (σ.setArr f.arrayName i
        (f.value g)) 3 := by
  simpa [storeDescriptorField,
    Expr.size] using
    (Run.store
      (evalVar σ "source.gate.i"
        i hiB hcursor)
      (evalVar σ f.registerName
        (f.value g) hvalueB
        hregister)
      hcapacity)

/-- All six complete descriptor columns receive the replacement gate
at the same old address; the other arrays and tapes are untouched. -/
theorem storePreparedDescriptor_overwrite
    {n B : ℕ}
    (g : PureGate n)
    (i : ℕ) (σ : Env)
    (hB : 3 < B)
    (hnB : n < B)
    (hiB : i < B)
    (hcursor : σ.vars "source.gate.i" = i)
    (hregisters : DescriptorRegisters g σ)
    (hcapacity : ∀ f : DescriptorField,
      i < (σ.arrs f.arrayName).length) :
    ∃ τ, Run B storePreparedDescriptor
      σ τ 18 ∧
      (∀ f : DescriptorField,
        τ.arrs f.arrayName =
          (σ.arrs f.arrayName).set i
            (f.value g)) ∧
      τ.vars "source.gate.i" = i ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  let σ0 := σ.setArr "source.tag0" i
    (tag0 g)
  let σ1 := σ0.setArr "source.tag1" i
    (tag1 g)
  let σ2 := σ1.setArr "source.arity" i
    (arity g)
  let σ3 := σ2.setArr "source.first" i
    (firstAddress g)
  let σ4 := σ3.setArr "source.second" i
    (secondAddress g)
  let τ := σ4.setArr "source.third" i
    (thirdAddress g)
  have hfieldB (f : DescriptorField) :
      f.value g < B :=
    f.value_bound g B hB hnB
  have r0 : Run B (storeDescriptorField .tag0)
      σ σ0 3 :=
    storeOne g .tag0 i σ hiB
      (hfieldB .tag0)
      (hcapacity .tag0) hcursor
      (hregisters .tag0)
  have r1 : Run B (storeDescriptorField .tag1)
      σ0 σ1 3 := by
    apply storeOne g .tag1 i σ0 hiB
      (hfieldB .tag1)
    · simpa [σ0, Env.setArr, DescriptorField.arrayName]
        using hcapacity .tag1
    · simpa [σ0] using hcursor
    · simpa [σ0] using hregisters .tag1
  have r2 : Run B (storeDescriptorField .arity)
      σ1 σ2 3 := by
    apply storeOne g .arity i σ1 hiB
      (hfieldB .arity)
    · simpa [σ1, σ0, Env.setArr, DescriptorField.arrayName]
        using hcapacity .arity
    · simpa [σ1, σ0] using hcursor
    · simpa [σ1, σ0]
        using hregisters .arity
  have r3 : Run B (storeDescriptorField .first)
      σ2 σ3 3 := by
    apply storeOne g .first i σ2 hiB
      (hfieldB .first)
    · simpa [σ2, σ1, σ0, Env.setArr, DescriptorField.arrayName]
        using hcapacity .first
    · simpa [σ2, σ1, σ0] using hcursor
    · simpa [σ2, σ1, σ0]
        using hregisters .first
  have r4 : Run B (storeDescriptorField .second)
      σ3 σ4 3 := by
    apply storeOne g .second i σ3 hiB
      (hfieldB .second)
    · simpa [σ3, σ2, σ1, σ0,
        Env.setArr, DescriptorField.arrayName] using hcapacity .second
    · simpa [σ3, σ2, σ1,
        σ0] using hcursor
    · simpa [σ3, σ2, σ1,
        σ0] using hregisters .second
  have r5 : Run B (storeDescriptorField .third)
      σ4 τ 3 := by
    apply storeOne g .third i σ4 hiB
      (hfieldB .third)
    · simpa [σ4, σ3, σ2,
        σ1, σ0, Env.setArr, DescriptorField.arrayName]
        using hcapacity .third
    · simpa [σ4, σ3, σ2,
        σ1, σ0] using hcursor
    · simpa [σ4, σ3, σ2,
        σ1, σ0] using hregisters .third
  have rAll := r0.seq (r1.seq
    (r2.seq (r3.seq (r4.seq r5))))
  have harr : ∀ f : DescriptorField,
      τ.arrs f.arrayName =
        (σ.arrs f.arrayName).set i
          (f.value g) := by
    intro f
    cases f <;>
      simp [τ, σ4, σ3, σ2,
        σ1, σ0, Env.setArr,
        DescriptorField.arrayName,
        DescriptorField.value]
  exact ⟨τ,
    by simpa [storePreparedDescriptor]
      using rAll,
    harr,
    by simpa [τ, σ4, σ3,
      σ2, σ1, σ0] using hcursor,
    rAll.frame_inp (by decide),
    rAll.out_eq (by decide)⟩

end StrongSpernerDescriptorOverwriteRAM
end FairDivision.FE.Hardness
