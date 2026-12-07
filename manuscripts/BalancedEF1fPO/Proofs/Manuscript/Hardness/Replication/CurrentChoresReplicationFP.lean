import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentChoresEntryFP
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.CurrentGoodsReplicationFP
import BalancedEF1fPO.Proofs.Manuscript.Hardness.Replication.NormalizedSourceFromExistingRatioInvariant

/-!
# The literal ordinary chores replication on the actual source promise

The actual normalized old source has entries in ratioAlphabet T. Use the
specific finite q-2 worker, then the SAME Q-repeat entry loop and the SAME
ordinary n,nQ headers as goods. This is exactly the paper's arithmetic table,
not an alternative reduction. Its agreement needs only the fixed source
alphabet, whose invariant is proved separately for the actual producer.
The final target remains unrestricted rational chores in [-2,-1].
-/

set_option autoImplicit false

namespace FEBlueprint.CurrentExactHardness.ChoresReplication

open FairDivision.FE Complexity SpernerPublicInputValidation SpernerCanonicalStreamFP
open FEBlueprint.NormalizedSourceFromExisting

abbrev Word := List Bool

def replicate (T : ℕ) (f : Polynomial ℚ) (input : Word) : Word :=
  lengthPrefixedNatBits (agents input) ++
    lengthPrefixedNatBits (agents input * copies f (agents input)) ++
    CopyTable.body f (ChoresEntry.shift (ratioAlphabet T)) input

theorem replicate_mem_FP (T : ℕ) (f : Polynomial ℚ)
    (hCopies : UnaryFn (fun input => copies f (agents input))) :
    replicate T f ∈ FP := by
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Hardness.PublicAnswerPairFP.lengthHeader_mem_FP agents_unary)
      (Hardness.PublicAnswerPairFP.lengthHeader_mem_FP (agents_unary.mul hCopies)))
    (CopyTable.body_mem_FP f (ChoresEntry.shift_mem_FP (ratioAlphabet T)) hCopies))
  intro input
  simp only [replicate, List.append_assoc]

/-- The two existing loops write the exact shifted copied table in its
existing row-major, original-good/copy order. -/
theorem body_on_source (T : ℕ) (f : Polynomial ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (hEntries : ∀ i g, u i g ∈ ratioAlphabet T) :
    CopyTable.body f (ChoresEntry.shift (ratioAlphabet T)) (rationalInstanceBits u) =
      rationalTableBits (replicatedInstance f .chores hn u).values := by
  obtain ⟨hAgents, hItems⟩ := NativeTableInputAgreement.agents_items_on_table hn hn u
  have hCount : count (rationalInstanceBits u) = n * n := by
    unfold count
    rw [hAgents, hItems]
  have hRange : List.range (n * n) = (List.finRange (n * n)).map Fin.val := by
    apply List.ext_getElem <;> simp
  unfold CopyTable.body CopyTable.ByQuota.body CopyTable.ByQuota.repeatedEntry CopyTable.entry
  simp only [_root_.Complexity.pairFst_pair, hAgents, hCount]
  rw [hRange, List.flatMap_map]
  simp only [NativeTableInputAgreement.indexed_entry_on_table]
  change _ = rationalTableBits
    (fun (i : Fin n) (h : Fin (n * copies f n)) =>
      (fun i g => u i g - 2) i (finProdFinEquiv.symm h).1)
  have hCopied := CopyTable.copied_bits (Q := copies f n)
    (fun (i : Fin n) (g : Fin n) => u i g - 2)
  refine Eq.trans ?_ hCopied.symm
  rw [rationalTableEntries_eq_ofFn, List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro k hk
  apply List.flatMap_congr
  intro c hc
  exact ChoresEntry.shift_on_entry (ratioAlphabet T) (fixedAgentFlatRationalValues u k)
    (hEntries (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Exact existing public target word; no target alphabet restriction is added. -/
theorem replicate_on_source (T : ℕ) (f : Polynomial ℚ) {n : ℕ} (hn : 0 < n)
    (u : Fin n → Fin n → ℚ) (hEntries : ∀ i g, u i g ∈ ratioAlphabet T) :
    replicate T f (rationalInstanceBits u) =
      SpernerPublicAllocationRelation.source (replicatedInstance f .chores hn u) := by
  have hN := (NativeTableInputAgreement.agents_items_on_table hn hn u).1
  unfold replicate
  rw [hN, body_on_source T f hn u hEntries]
  rfl

/-- Actual closed FP worker for the fixed linear source tolerance. -/
theorem linear_replicate_mem_FP (T : ℕ) (c : ℚ) (hc : 0 ≤ c) :
    replicate T (Polynomial.X + Polynomial.C c) ∈ FP :=
  replicate_mem_FP T _ (CopyCount.copies_linear_unary c hc agents_unary)

end FEBlueprint.CurrentExactHardness.ChoresReplication

#print axioms FEBlueprint.CurrentExactHardness.ChoresReplication.replicate_on_source
#print axioms FEBlueprint.CurrentExactHardness.ChoresReplication.linear_replicate_mem_FP
