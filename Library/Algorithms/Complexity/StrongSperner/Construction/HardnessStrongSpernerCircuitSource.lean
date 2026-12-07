import Algorithms.Complexity.StrongSperner.Geometry.HardnessStrongSpernerBoundaryCorrected
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitCore
import Algorithms.Complexity.BooleanCircuits.BooleanCircuitBits
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.BitVec

/-!
# Succinct Boolean-circuit source for StrongSperner

A grid point in `[M]^N` is passed to a Boolean label circuit as `N`
least-significant-bit-first fields of width `Nat.size M`. The circuit has
`N` output bits, one sign per coordinate. The promised StrongSperner
labeling applies the explicit boundary correction after circuit
evaluation. This gives the finite circuit object and exact mathematical
label used by the Pure-Circuit source reduction.

Constructing the boundary-corrected circuit gate list and proving the
PPAD-hardness input transformation remain separate.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness

/-- Fixed-width flattened Boolean input to a labeling circuit. -/
def strongSpernerCircuitPointInput
    {N M : ℕ} (x : Fin N → Fin M) :
    Fin (N * Nat.size M) → Bool :=
  fun bit =>
    let ij : Fin N × Fin (Nat.size M) := finProdFinEquiv.symm bit
    (BitVec.ofNatLT (x ij.1).val
      (Nat.lt_trans (x ij.1).isLt (Nat.lt_size_self M))).getLsb ij.2

/-- Distinct bounded grid points have distinct fixed-width input words.
The source circuit therefore receives an unambiguous point encoding. -/
theorem strongSpernerCircuitPointInput_injective
    {N M : ℕ} :
    Function.Injective
      (strongSpernerCircuitPointInput
        (N := N) (M := M)) := by
  intro x y heq
  funext i
  apply Fin.ext
  have hbits :
      BitVec.ofNatLT (x i).val
        (Nat.lt_trans (x i).isLt (Nat.lt_size_self M)) =
      BitVec.ofNatLT (y i).val
        (Nat.lt_trans (y i).isLt (Nat.lt_size_self M)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let bit : Fin (Nat.size M) := ⟨j, hj⟩
    let address : Fin (N * Nat.size M) :=
      finProdFinEquiv (i, bit)
    have hsame := congrArg
      (fun w : Fin (N * Nat.size M) → Bool => w address) heq
    simpa only [strongSpernerCircuitPointInput, address,
      Equiv.symm_apply_apply, Prod.fst, Prod.snd,
      BitVec.getLsbD, BitVec.getLsb] using hsame
  have hnat := congrArg BitVec.toNat hbits
  simpa using hnat

/-- A scoped straight-line circuit with one label bit per coordinate. -/
structure StrongSpernerCircuit (N M gates : ℕ) where
  circuit : FairDivision.FE.BoolCircuit
    (N * Nat.size M) N gates
  circuitScoped : circuit.WellScoped

/-- The raw, possibly boundary-violating labels produced by the circuit. -/
def StrongSpernerCircuit.rawLabel
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (x : Fin N → Fin M) (i : Fin N) : Bool :=
  C.circuit.eval (strongSpernerCircuitPointInput x) i

/-- The source promise is enforced by the explicit mathematical boundary
correction, without changing any interior circuit label. -/
def StrongSpernerCircuit.promisedLabel
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) : StrongSpernerLabel N M :=
  strongSpernerOfRaw hM C.rawLabel

/-- On an interior coordinate, the promised label is exactly the circuit's
corresponding output bit. -/
theorem StrongSpernerCircuit.promisedLabel_interior
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates)
    (hM : 2 ≤ M) (x : Fin N → Fin M) (i : Fin N)
    (hlow : 0 < (x i).val)
    (hupp : (x i).val < M - 1) :
    (C.promisedLabel hM).label x i =
      C.circuit.eval (strongSpernerCircuitPointInput x) i := by
  exact strongSpernerOfRaw_interior hM C.rawLabel
    x i hlow hupp

/-- The already proved circuit bit-cost bound applies to every succinct
StrongSperner source circuit. -/
theorem StrongSpernerCircuit.bitCost_le_budget
    {N M gates : ℕ} (C : StrongSpernerCircuit N M gates) :
    C.circuit.bitCost ≤
      gates * FairDivision.FE.BoolCircuit.gateBitBudget
        (N * Nat.size M) gates +
      N * Nat.size gates := by
  exact C.circuit.bitCost_le_budget

end FairDivision.FE.Hardness
