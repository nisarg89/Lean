import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Accounts.HardnessThresholdSource

/-!
# Pure-Circuit source interface for FE Section 4 hardness

This is the three-valued source used by Deligkas--Fearnley--Hollender--
Melissourgos before their reduction to threshold games. It is deliberately
separate from FE's acyclic Boolean circuits: Pure-Circuit is a finite system
of simultaneous constraints. The code below only defines its mathematical
answer relation and the bounded-incidence source promise. Its PPAD-hardness,
word codec, and reduction to `ThresholdGraph` remain separate obligations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- The three values of a Pure-Circuit wire. -/
inductive PureValue where
  | zero
  | one
  | garbage
  deriving DecidableEq, Repr

/-- A Pure-Circuit value is pure exactly when it is a Boolean value. -/
def PureValue.IsPure (x : PureValue) : Prop :=
  x = .zero ∨ x = .one

/-- The gate types used by the restricted Pure-Circuit hardness source. -/
inductive PureGate (n : ℕ) where
  | neg (input output : Fin n)
  | nor (left right output : Fin n)
  | purify (input output₁ output₂ : Fin n)
  deriving DecidableEq, Repr

namespace PureGate

variable {n : ℕ}

/-- The nodes read by a gate. -/
def inputs : PureGate n → Finset (Fin n)
  | .neg u _ => {u}
  | .nor u v _ => {u, v}
  | .purify u _ _ => {u}

/-- The nodes written by a gate. -/
def outputs : PureGate n → Finset (Fin n)
  | .neg _ v => {v}
  | .nor _ _ w => {w}
  | .purify _ v w => {v, w}

/-- Each gate uses distinct named nodes, as in the source problem. -/
def WellFormed : PureGate n → Prop
  | .neg u v => u ≠ v
  | .nor u v w => u ≠ v ∧ u ≠ w ∧ v ≠ w
  | .purify u v w => u ≠ v ∧ u ≠ w ∧ v ≠ w

/-- The robust three-valued gate semantics. In particular, NOR remains
forced when one input is `one` even if the other is `garbage`. -/
def IsSatisfied (x : Fin n → PureValue) : PureGate n → Prop
  | .neg u v =>
      (x u = .zero → x v = .one) ∧
      (x u = .one → x v = .zero)
  | .nor u v w =>
      (x u = .zero → x v = .zero → x w = .one) ∧
      (x u = .one ∨ x v = .one → x w = .zero)
  | .purify u v w =>
      ((x v).IsPure ∨ (x w).IsPure) ∧
      (x u = .zero → x v = .zero ∧ x w = .zero) ∧
      (x u = .one → x v = .one ∧ x w = .one)

end PureGate

/-- A finite system of simultaneous Pure-Circuit gates. -/
structure PureCircuit (n gates : ℕ) where
  gate : Fin gates → PureGate n

namespace PureCircuit

variable {n gates : ℕ} (C : PureCircuit n gates)

/-- The restricted source class: each node is written by exactly one gate and
read by exactly one gate. The latter is DFHM24 Corollary 2.3's degree control. -/
def WellFormed : Prop :=
  (∀ g, (C.gate g).WellFormed) ∧
  (∀ v : Fin n, ∃! g : Fin gates, v ∈ (C.gate g).outputs) ∧
  (∀ v : Fin n, ∃! g : Fin gates, v ∈ (C.gate g).inputs)

/-- A solution satisfies every gate constraint. -/
def IsSolution (x : Fin n → PureValue) : Prop :=
  ∀ g, (C.gate g).IsSatisfied x

end PureCircuit

end FairDivision.FE.Hardness
