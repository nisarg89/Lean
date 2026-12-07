import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentHardnessPrograms
import BalancedEF1fPO.Proofs.Shared.Verification.Padding.ComputationalPaddingInstanceCodec
import ArithmeticPrograms.Machines.FiniteTM2Totalization
import ArithmeticPrograms.Machines.BooleanWordCodecsTM2
import ArithmeticPrograms.Machines.TM2HeterogeneousComposition
import Complexitylib.Interop.Mathlib.TM2.FP

/-!
# Reuse the existing native ordinary-table writer

The serializer is the already checked ComputationalPaddingInstanceCodec
machine. Decode its existing two-bit symbol packet and use the existing
polynomial clock totalization. No new RAM program, codec or promise on
malformed packets is introduced. The ordinary reader remains a separate
provider obligation.
-/

set_option autoImplicit false

noncomputable section

namespace FEBlueprint.CurrentExactHardness.TableWriter

open FairDivision.FE FairDivision.Optimization
open FiniteTM2 BooleanWordCodecsTM2 TM2HeterogeneousComposition
open Lax759944.BinaryWordEncoding

/-- The existing grouped-table serializer, with its finite working alphabets
and polynomial running-time certificate retained. -/
def computer : FiniteComputer
    (fun I : SpernerPublicAllocationRelation.Instance =>
      encode (ComputationalPaddingInstanceCodec.words I))
    (id : List Bool → List Bool) ComputationalPaddingInstanceCodec.outputBits :=
  Classical.choice ComputationalPaddingInstanceCodec.finitePolytime

/-- A total native Boolean function extending that same serializer. -/
def write (bits : List Bool) : List Bool :=
  FiniteTM2Totalization.total computer (decodeSymbols bits)

theorem write_finitePolytime :
    FinitePolytime (id : List Bool → List Bool) id write := by
  change FinitePolytime id id (FiniteTM2Totalization.total computer ∘ decodeSymbols)
  exact finite_comp decodeSymbols_finitePolytime
    (FiniteTM2Totalization.total_finitePolytime computer)

theorem write_mem_FP : write ∈ Complexity.FP := by
  obtain ⟨M⟩ := write_finitePolytime
  letI : ∀ k, Fintype (M.tm.Γ k) := M.workingAlphabetFinite
  exact Complexity.MathlibTM2.mem_FP M.toTM2ComputableInPolyTime

/-- Agreement is for every actual public Instance, including zero items. -/
theorem write_packet (I : SpernerPublicAllocationRelation.Instance) :
    write (tablePacket I) = SpernerPublicAllocationRelation.source I := by
  change FiniteTM2Totalization.total computer
    (decodeSymbols (encodeSymbols (encode (ComputationalPaddingInstanceCodec.words I)))) =
      ComputationalPaddingInstanceCodec.outputBits I
  rw [decodeSymbols_encode]
  exact FiniteTM2Totalization.total_agreement computer I

/-- Supply the already implemented writer to the shared codec contract. Only
the native ordinary-source reader is still required by this constructor. -/
def codec_of_reader (read : List Bool → List Bool) (hRead : read ∈ Complexity.FP)
    (hReadSource : ∀ I : SpernerPublicAllocationRelation.Instance,
      read (SpernerPublicAllocationRelation.source I) = tablePacket I) :
    TableCodecServices where
  read := read
  read_FP := hRead
  read_source := hReadSource
  write := write
  write_FP := write_mem_FP
  write_packet := write_packet

end FEBlueprint.CurrentExactHardness.TableWriter

#print axioms FEBlueprint.CurrentExactHardness.TableWriter.write_mem_FP
#print axioms FEBlueprint.CurrentExactHardness.TableWriter.write_packet
#print axioms FEBlueprint.CurrentExactHardness.TableWriter.codec_of_reader
