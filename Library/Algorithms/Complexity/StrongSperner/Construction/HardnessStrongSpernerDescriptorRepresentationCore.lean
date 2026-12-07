import Algorithms.Complexity.StrongSperner.Writer.HardnessStrongSpernerGateDescriptorData
import FairDivision.Markets.HyllandZeckhauser.Market.Construction.HardnessMarketTagArrayPrefixCore

/-! Pure six-column representation and typed field lookup. Declarations and
proofs are moved once from DescriptorCellStoreRAM; that facade retains the
actual stores and execution proof. -/
set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace StrongSpernerDescriptorCellStoreRAM
open Lax808846Proofs.Imp StrongSpernerGateDescriptorRAM MarketTagArrayPrefix

inductive DescriptorField where
  | tag0 | tag1 | arity | first | second | third
  deriving DecidableEq

def DescriptorField.arrayName : DescriptorField → String
  | .tag0 => "source.tag0"
  | .tag1 => "source.tag1"
  | .arity => "source.arity"
  | .first => "source.first"
  | .second => "source.second"
  | .third => "source.third"

def DescriptorField.registerName : DescriptorField → String
  | .tag0 => "gate.bit0"
  | .tag1 => "gate.bit1"
  | .arity => "gate.arity"
  | .first => "gate.u"
  | .second => "gate.v"
  | .third => "gate.w"

def DescriptorField.value {n : ℕ}
    (f : DescriptorField) (g : PureGate n) : ℕ :=
  match f with
  | .tag0 => StrongSpernerGateDescriptorRAM.tag0 g
  | .tag1 => StrongSpernerGateDescriptorRAM.tag1 g
  | .arity => StrongSpernerGateDescriptorRAM.arity g
  | .first => StrongSpernerGateDescriptorRAM.firstAddress g
  | .second => StrongSpernerGateDescriptorRAM.secondAddress g
  | .third => StrongSpernerGateDescriptorRAM.thirdAddress g

def DescriptorField.table {n G : ℕ}
    (f : DescriptorField) (C : PureCircuit n G) :
    List ℕ :=
  List.ofFn fun i : Fin G => f.value (C.gate i)

theorem DescriptorField.table_length
    {n G : ℕ} (f : DescriptorField)
    (C : PureCircuit n G) :
    (f.table C).length = G := by
  simp [DescriptorField.table]

theorem DescriptorField.table_at
    {n G : ℕ} (f : DescriptorField)
    (C : PureCircuit n G) (i : Fin G) :
    (f.table C)[i.val]' (by simpa only [DescriptorField.table, List.length_ofFn] using i.isLt) =
      f.value (C.gate i) := by
  simp [DescriptorField.table]

theorem DescriptorField.value_bound
    {n : ℕ} (f : DescriptorField)
    (g : PureGate n) (B : ℕ)
    (hB : 3 < B) (hnB : n < B) :
    f.value g < B := by
  rcases descriptorField_bound g B hB hnB with
    ⟨h0, h1, ha, hu, hv, hw⟩
  cases f <;> assumption

/-- The prefix status of every final descriptor column. -/
def DescriptorPrefixes {n G : ℕ}
    (C : PureCircuit n G) (i : ℕ)
    (σ : Env) : Prop :=
  ∀ f : DescriptorField,
    PrefixFilled (f.table C) (σ.arrs f.arrayName) i

/-- The six scalar registers represent the given typed PureGate. -/
def DescriptorRegisters {n : ℕ}
    (g : PureGate n) (σ : Env) : Prop :=
  ∀ f : DescriptorField,
    σ.vars f.registerName = f.value g

end StrongSpernerDescriptorCellStoreRAM
end FairDivision.FE.Hardness
