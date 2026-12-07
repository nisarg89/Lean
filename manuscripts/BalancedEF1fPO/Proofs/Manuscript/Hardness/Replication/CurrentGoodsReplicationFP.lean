import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentReplicationTableFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentCopyCountFP
import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalHeaderFP

/-!
# The ordinary goods replication word map

Prefix the two existing ordinary natural headers to the checked repeated-entry
body. This is exactly the existing public n by nQ valuation spelling; there
is no grouped packet or second table reader/writer. The source construction's
fixed linear f supplies its unary-polynomial Q. The agreement holds for every
square rational table, independently of its normalization promise.
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.GoodsReplication

open FairDivision.FE Complexity SpernerPublicInputValidation

abbrev Word := List Bool

/-- Literal public headers n,nQ followed by the same row-major copy loop. -/
def replicate (f : Polynomial ℚ) (input : Word) : Word :=
  lengthPrefixedNatBits (agents input) ++
    lengthPrefixedNatBits (agents input * copies f (agents input)) ++
    CopyTable.body f id input

theorem replicate_mem_FP (f : Polynomial ℚ)
    (hCopies : UnaryFn (fun input => copies f (agents input))) :
    replicate f ∈ FP := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Hardness.PublicAnswerPairFP.lengthHeader_mem_FP agents_unary)
      (Hardness.PublicAnswerPairFP.lengthHeader_mem_FP (agents_unary.mul hCopies)))
    (CopyTable.body_mem_FP f id_mem_FP hCopies))
  intro input
  simp only [replicate, List.append_assoc]

/-- No new instance implementation: exact equality to the existing
replicatedInstance data and ordinary source word, in its labeled-copy order. -/
theorem replicate_on_source (f : Polynomial ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) :
    replicate f (rationalInstanceBits u) =
      SpernerPublicAllocationRelation.source (replicatedInstance f .goods hn u) := by
  have hN := (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  unfold replicate
  rw [hN, CopyTable.goods_body_on_source f hn u]
  rfl

/-- The actual chosen source tolerance has a closed FP replication map. -/
theorem linear_replicate_mem_FP (c : ℚ) (hc : 0 ≤ c) :
    replicate (Polynomial.X + Polynomial.C c) ∈ FP :=
  replicate_mem_FP _ (CopyCount.copies_linear_unary c hc agents_unary)

end FEBlueprint.CurrentExactHardness.GoodsReplication

#print axioms FEBlueprint.CurrentExactHardness.GoodsReplication.replicate_on_source
#print axioms FEBlueprint.CurrentExactHardness.GoodsReplication.linear_replicate_mem_FP
