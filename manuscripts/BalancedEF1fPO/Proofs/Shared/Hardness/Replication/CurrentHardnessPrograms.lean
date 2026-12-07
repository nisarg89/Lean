import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessCeiling
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessFairness
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.FixedAgents.FixedAgentValuationWordData
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.RationalParetoOwnerWords
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import Algorithms.Complexity.BooleanCircuits.HardnessPublicAnswerPairCoreFP
import Complexitylib.Classes.P.Unary

/-!
# Conditional assembly of the literal replication programs

The public input/output codecs are unchanged. Internal grouped rational words,
owner lists and tape-symbol encoding are the existing shared formats. The
remaining children are precisely the ordinary reader/writer, normalized-source
validator, copy/shift loop, ordinary unary-owner parser and count/Q loop.
There is no assumed FP field for the final instance map or final decoder.
Their FP proofs and every-canonical-input equations are composed below.

The older copied-assignment binary owner codec is NOT substituted for the
public unary allocationBits. The parser child receives that actual public
owner word paired with the original ordinary source table.
-/

set_option autoImplicit false

noncomputable section

namespace FEBlueprint.CurrentExactHardness

open FairDivision FairDivision.FE
open FairDivision.Optimization.BooleanWordCodecsTM2
open Complexity

/-- An alias for the exact grouped packet already used by the public rational
reader and ComputationalPaddingInstanceCodec, not a new public representation. -/
abbrev tablePacket (I : SpernerPublicAllocationRelation.Instance) : List Bool :=
  encodeSymbols (Lax759944.BinaryWordEncoding.encode
    (I.n :: fixedAgentValuationWordTape I.values))

def squareInstance {n : ℕ} (hn : 0 < n) (u : Fin n → Fin n → ℚ) :
    SpernerPublicAllocationRelation.Instance := ⟨n, n, hn, u⟩

def aggregateInstance {n Q : ℕ} (hn : 0 < n) (A : Allocation n (n * Q)) :
    SpernerPublicAllocationRelation.Instance := ⟨n, n, hn, aggregate A⟩

/-- The literal dimensions and actual physical owner list supplied to the
histogram loop. Its order is the existing Fin(n*Q) product-item order. -/
abbrev countPacket {n Q : ℕ} (A : Allocation n (n * Q)) : List Bool :=
  encodeSymbols (Lax759944.BinaryWordEncoding.encode
    ([n, Q] ++ rationalParetoOwnerWords A))

/-- Existing ordinary-table reader and writer interfaces. Both are total FP
functions; agreement uses the shared public Instance and grouped word format. -/
structure TableCodecServices where
  read : List Bool → List Bool
  read_FP : read ∈ FP
  read_source : ∀ I, read (SpernerPublicAllocationRelation.source I) = tablePacket I
  write : List Bool → List Bool
  write_FP : write ∈ FP
  write_packet : ∀ I, write (tablePacket I) = SpernerPublicAllocationRelation.source I

/-- Immediate actual arithmetic/loop/parser children. The two loop equations
fix the exact copied table and the exact rational copy-count/Q result for
EVERY supplied owner allocation; no fairness or PO promise is used here. -/
structure ReplicationWorkers (f : Polynomial ℚ) where
  copy : Sign → List Bool → List Bool
  copy_FP : ∀ sign, copy sign ∈ FP
  copy_packet : ∀ (sign : Sign) (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u → copy sign (tablePacket (squareInstance hn u)) =
      tablePacket (replicatedInstance f sign hn u)
  ownerParser : List Bool → List Bool
  ownerParser_FP : ownerParser ∈ FP
  ownerParser_on_code : ∀ (n : ℕ) (hn : 0 < n) (u : Fin n → Fin n → ℚ),
    Normalized u → ∀ A : Allocation n (n * copies f n),
      ownerParser (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) = countPacket A
  countDivide : List Bool → List Bool
  countDivide_FP : countDivide ∈ FP
  countDivide_packet : ∀ (n : ℕ) (hn : 0 < n), 0 < copies f n →
    ∀ A : Allocation n (n * copies f n),
      countDivide (countPacket A) = tablePacket (aggregateInstance hn A)
  sourceValid_FP : FPPred sourceValid

/-- The same normalized-source guard and same count/Q decoder serve both
signs and both fairness requirements. Invalid original inputs return []. -/
def guardedCountAnswer {f : Polynomial ℚ} (codec : TableCodecServices)
    (workers : ReplicationWorkers f) : List Bool → List Bool := by
  classical
  exact fun z => if sourceValid (_root_.Complexity.pairFst z) then
    codec.write (workers.countDivide (workers.ownerParser z)) else []

/-- Select the valid-source branch before any caller unfolds the guard.
Only the proposition proof is transported along pairFst_pair; the conditional
and its Decidable argument retain their original, identical source term. -/
theorem guardedCountAnswer_on_pair {f : Polynomial ℚ} (codec : TableCodecServices)
    (workers : ReplicationWorkers f) (input answer : List Bool)
    (hValid : sourceValid input) :
    guardedCountAnswer codec workers (_root_.Complexity.pair input answer) =
      codec.write (workers.countDivide
        (workers.ownerParser (_root_.Complexity.pair input answer))) := by
  have hGuard : sourceValid
      (_root_.Complexity.pairFst (_root_.Complexity.pair input answer)) := by
    simpa only [_root_.Complexity.pairFst_pair] using hValid
  exact ite_eq_left hGuard

/-- The same opaque-guard interface for malformed or off-promise sources. -/
theorem guardedCountAnswer_off_pair {f : Polynomial ℚ} (codec : TableCodecServices)
    (workers : ReplicationWorkers f) (input answer : List Bool)
    (hInvalid : ¬sourceValid input) :
    guardedCountAnswer codec workers (_root_.Complexity.pair input answer) = [] := by
  have hGuard : ¬sourceValid
      (_root_.Complexity.pairFst (_root_.Complexity.pair input answer)) := by
    simpa only [_root_.Complexity.pairFst_pair] using hInvalid
  exact ite_eq_right hGuard

theorem guardedCountAnswer_FP {f : Polynomial ℚ} (codec : TableCodecServices)
    (workers : ReplicationWorkers f) : guardedCountAnswer codec workers ∈ FP := by
  classical
  have hRaw : (fun z => codec.write (workers.countDivide (workers.ownerParser z))) ∈ FP :=
    mem_FP_comp (mem_FP_comp workers.ownerParser_FP workers.countDivide_FP) codec.write_FP
  exact (workers.sourceValid_FP.comp Cobham.fstBlock_mem_FP).ite_mem_FP
    hRaw (constFn_mem_FP [])

/-- Assemble the final FP functions and their actual public-codec equations
from the immediate reader, arithmetic-loop, parser and writer contracts. -/
def programs_from_workers (f : Polynomial ℚ) (hCeil : CeilingArithmetic f)
    (codec : TableCodecServices) (workers : ReplicationWorkers f)
    (sign : Sign) (mode : Fairness) : ReplicationPrograms f sign mode where
  instanceMap := fun input => codec.write (workers.copy sign (codec.read input))
  instanceMap_mem_FP :=
    mem_FP_comp (mem_FP_comp codec.read_FP (workers.copy_FP sign)) codec.write_FP
  decode := fun v => guardedCountAnswer codec workers (_root_.Complexity.pair (v 0) (v 1))
  decode_mem_FPn :=
    Hardness.PublicAnswerPairFP.paired_mem_FPn (guardedCountAnswer_FP codec workers)
  instance_on_source := by
    intro n hn u hu
    change codec.write (workers.copy sign
      (codec.read (SpernerPublicAllocationRelation.source (squareInstance hn u)))) = _
    rw [codec.read_source, workers.copy_packet sign n hn u hu, codec.write_packet]
  decode_on_owner := by
    intro n hn u hu A
    have hValid : sourceValid (rationalInstanceBits u) := ⟨n, hn, u, hu, rfl⟩
    change guardedCountAnswer codec workers
      (_root_.Complexity.pair (rationalInstanceBits u) (allocationBits A)) = _
    rw [guardedCountAnswer_on_pair codec workers _ _ hValid]
    rw [workers.ownerParser_on_code n hn u hu A,
      workers.countDivide_packet n hn (hCeil.positive n hn) A]
    exact codec.write_packet (aggregateInstance hn A)
  decode_off_source := by
    intro input answer hInvalid
    change guardedCountAnswer codec workers (_root_.Complexity.pair input answer) = []
    exact guardedCountAnswer_off_pair codec workers input answer hInvalid

/-- The current exact headline with every mathematical replication child
supplied. What remains explicit is the external source theorem and the actual
polynomial parser/loop/codec services, not the final hardness conclusion. -/
theorem exact_hardness_from_workers (f : Polynomial ℚ)
    (hSource : NormalizedSourceHardness f) (codec : TableCodecServices)
    (workers : ReplicationWorkers f) : ExactHardnessStatement := by
  have hCeil := ceiling_arithmetic f hSource.delta_pos
  exact exact_hardness_from_children f hSource hCeil fairness_children
    (fun sign mode => programs_from_workers f hCeil codec workers sign mode)

end FEBlueprint.CurrentExactHardness

#print axioms FEBlueprint.CurrentExactHardness.programs_from_workers
#print axioms FEBlueprint.CurrentExactHardness.exact_hardness_from_workers
