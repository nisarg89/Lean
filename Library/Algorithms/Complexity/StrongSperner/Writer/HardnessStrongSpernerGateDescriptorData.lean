import Algorithms.Complexity.PureCircuit.Operations.HardnessPureCircuitSource
import Lax808846Proofs.Imp
import Mathlib.Tactic

/-! Pure descriptor fields and their bounds, moved once from the physical
loader. The loader retains its actual command and execution proofs. -/
set_option autoImplicit false
namespace FairDivision.FE.Hardness
namespace StrongSpernerGateDescriptorRAM
open Lax808846Proofs.Imp

def tag0 {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 0
  | .nor _ _ _ => 0
  | .purify _ _ _ => 1

def tag1 {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 0
  | .nor _ _ _ => 1
  | .purify _ _ _ => 0

def arity {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 2
  | .nor _ _ _ => 3
  | .purify _ _ _ => 3

def firstAddress {n : ℕ} : PureGate n → ℕ
  | .neg u _ => u.val
  | .nor u _ _ => u.val
  | .purify u _ _ => u.val

def secondAddress {n : ℕ} : PureGate n → ℕ
  | .neg _ v => v.val
  | .nor _ v _ => v.val
  | .purify _ v _ => v.val

def thirdAddress {n : ℕ} : PureGate n → ℕ
  | .neg _ _ => 0
  | .nor _ _ w => w.val
  | .purify _ _ w => w.val

/-- The value lists can be assembled by the producer in any order; the
writer sees only these six arrays. -/
def tag0Table {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => tag0 (C.gate i))
def tag1Table {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => tag1 (C.gate i))
def arityTable {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => arity (C.gate i))
def firstAddressTable {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => firstAddress (C.gate i))
def secondAddressTable {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => secondAddress (C.gate i))
def thirdAddressTable {n G : ℕ} (C : PureCircuit n G) : List ℕ :=
  List.ofFn (fun i : Fin G => thirdAddress (C.gate i))

/-- The six physical arrays contain the exact typed gate descriptors. -/
def GateDescriptorArrays {n G : ℕ}
    (C : PureCircuit n G) (σ : Env) : Prop :=
  σ.arrs "source.tag0" = tag0Table C ∧
  σ.arrs "source.tag1" = tag1Table C ∧
  σ.arrs "source.arity" = arityTable C ∧
  σ.arrs "source.first" = firstAddressTable C ∧
  σ.arrs "source.second" = secondAddressTable C ∧
  σ.arrs "source.third" = thirdAddressTable C

/-- Each descriptor component is a bounded word: the five control tags
are at most three, and all genuine wire addresses are below n. -/
theorem descriptorField_bound {n : ℕ} (g : PureGate n)
    (B : ℕ) (hB : 3 < B) (hnB : n < B) :
    tag0 g < B ∧ tag1 g < B ∧ arity g < B ∧
      firstAddress g < B ∧ secondAddress g < B ∧
      thirdAddress g < B := by
  cases g with
  | neg u v =>
      have hu := u.isLt
      have hv := v.isLt
      simp [tag0, tag1, arity, firstAddress,
        secondAddress, thirdAddress]
      omega
  | nor u v w =>
      have hu := u.isLt
      have hv := v.isLt
      have hw := w.isLt
      simp [tag0, tag1, arity, firstAddress,
        secondAddress, thirdAddress]
      omega
  | purify u v w =>
      have hu := u.isLt
      have hv := v.isLt
      have hw := w.isLt
      simp [tag0, tag1, arity, firstAddress,
        secondAddress, thirdAddress]
      omega

end StrongSpernerGateDescriptorRAM
end FairDivision.FE.Hardness
