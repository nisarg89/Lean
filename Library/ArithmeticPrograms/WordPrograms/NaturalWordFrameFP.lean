import ArithmeticPrograms.Machines.NaturalWordFrameTM2
import ArithmeticPrograms.WordPrograms.FiniteNaturalWordFP

/-!
# Total actual FP wrappers for fixed literal natural-word frames

The clocked wrapper supplies total behavior on every Boolean word. On a
valid natural-word frame it executes the actual fixed reader/writer plan.
This is shared glue; all numerical data retain their binary encodings.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.NaturalWordFrame

open FiniteTM2 Lax759944.BinaryWordEncoding

noncomputable section

def computer (plan : Plan) := Classical.choice (finitePolytime plan)

def source (plan : Plan) := FiniteNaturalWordFP.symbolRun (computer plan)

theorem source_mem_FP (plan : Plan) : source plan ∈ Complexity.FP :=
  FiniteNaturalWordFP.symbolRun_mem_FP (computer plan)

theorem source_on_words (plan : Plan) (xs : List ℕ) (h : Valid xs plan) :
    source plan (BooleanWordCodecsTM2.encodeSymbols (encode xs)) =
      BooleanWordCodecsTM2.encodeSymbols (encode (output plan xs)) := by
  exact FiniteNaturalWordFP.symbolRun_agreement (computer plan) ⟨xs,h⟩

end

end FairDivision.Optimization.NaturalWordFrame
