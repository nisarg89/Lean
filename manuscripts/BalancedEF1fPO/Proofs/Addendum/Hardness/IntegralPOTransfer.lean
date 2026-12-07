import BalancedEF1fPO.Proofs.Shared.Hardness.DivisibleMarkets.HardnessDivisiblePublicRelations
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZRationalAnswerCodec
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalGrid
import BalancedEF1fPO.Proofs.Addendum.Hardness.MarketTransfer.HardnessBalancedScaledTransfer
import BalancedEF1fPO.Proofs.Addendum.Hardness.Replication.HardnessIntegralPublicRelationsCore
import Algorithms.Complexity.WordPrograms.HardnessPublicNaturalHeaderFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicAllocationRelation
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentReplicationTableFP
import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.CurrentOrdinaryHistogramFP

/-! Ordinary balanced integral PO and the canonical public word reduction from copied items. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Hardness

open FairDivision FairDivision.FE FairDivision.FE.Hardness
open FairDivision.FE.Hardness.ExpandedPublicSourcePromises

/-- The pure sign alphabets are independent of the input dimensions. -/
def integralPOValid (chores : Bool) (T : ℕ) (ε : ℝ) (input : List Bool) : Prop :=
  if chores then IntegralPublicRelations.choresValid T ε input
  else IntegralPublicRelations.goodsValid T ε input

/-- EF1 with at most one removed labeled copy. The empty deletion is allowed
at the same multiplicative tolerance as a singleton deletion. -/
def integralEF1 {n Q : ℕ} (chores : Bool) (ε : ℝ)
    (v : Fin n → Fin (n * Q) → ℝ) (B : ReplicatedAssignment n Q) : Prop :=
  let cost := fun i g => -v i g
  if chores then
    ∀ i j, physicalCopiedValue cost B i i ≤ (1 + ε) * physicalCopiedValue cost B i j ∨
      ∃ gc : Fin n × Fin Q, B gc = i ∧
        physicalCopiedValue cost B i i - cost i (finProdFinEquiv gc) ≤
          (1 + ε) * physicalCopiedValue cost B i j
  else
    ∀ i j, physicalCopiedValue v B i j ≤ (1 + ε) * physicalCopiedValue v B i i ∨
      ∃ gc : Fin n × Fin Q, B gc = j ∧
        physicalCopiedValue v B i j - v i (finProdFinEquiv gc) ≤
          (1 + ε) * physicalCopiedValue v B i i

/-- The word has one ordinary owner per item. For the promised divisible
item counts, balancedness is exactly the common quota `Q`. -/
def integralPOAnswer (chores : Bool) (ε : ℝ) (input answer : List Bool) : Prop :=
  ∃ I : SpernerPublicAllocationRelation.Instance,
    input = SpernerPublicAllocationRelation.source I ∧
    ∃ (Q : ℕ) (hItems : I.m = I.n * Q),
      ∃ A : Allocation I.n (I.n * Q),
        answer = allocationBits A ∧
        IsPhysicalCopiedPO (fun i g => (I.values i (Fin.cast hItems.symm g) : ℝ))
          (SpernerExactToIntegralHardness.copied A) ∧
        integralEF1 chores ε (fun i g => (I.values i (Fin.cast hItems.symm g) : ℝ))
          (SpernerExactToIntegralHardness.copied A)

/-- Totalized public words for the pure-goods or pure-chores search problem. -/
def integralPORelation (chores : Bool) (T : ℕ) (ε : ℝ) : List Bool → List Bool → Prop :=
  FairDivision.Optimization.PromiseTotalization.totalize
    (integralPOValid chores T ε) (integralPOAnswer chores ε)

namespace IntegralPO

/-- `Q` grows quadratically in the number of agents in the square market. -/
def quota (ζ : ℚ) (n : ℕ) : ℕ :=
  replicationCount n (expandedRationalReplicationE ζ) (expandedRationalReplicationD ζ)

/-- Each labeled copy has the original rational entry of its item type. -/
def copyTable {n Q : ℕ} (v : Fin n → Fin n → ℚ) : Fin n → Fin (n * Q) → ℚ :=
  fun i g => v i (finProdFinEquiv.symm g).1

noncomputable abbrev error (ζ : ℚ) : ℝ := DivisiblePublicRelations.envyError ζ / 12

abbrev signedTable (chores : Bool) (ζ : ℚ) {n : ℕ} (u : Fin n → Fin n → ℚ) :=
  if chores then DivisiblePublicRelations.choresTable ζ u
  else DivisiblePublicRelations.goodsTable ζ u

/-- Canonical interpretation of every accepted owner word. -/
theorem answer_on_table {n Q : ℕ} (hn : 0 < n) (v : Fin n → Fin (n * Q) → ℚ)
    (chores : Bool) (ε : ℝ) (answer : List Bool)
    (h : integralPOAnswer chores ε (rationalInstanceBits v) answer) :
    ∃ A : Allocation n (n * Q), answer = allocationBits A ∧
      IsPhysicalCopiedPO (fun i g => (v i g : ℝ)) (SpernerExactToIntegralHardness.copied A) ∧
      integralEF1 chores ε (fun i g => (v i g : ℝ)) (SpernerExactToIntegralHardness.copied A) := by
  obtain ⟨I, hI, Q', hItems, A, hAnswer, hPO, hEF⟩ := h
  let J : SpernerPublicAllocationRelation.Instance := ⟨n, n * Q, hn, v⟩
  change SpernerPublicAllocationRelation.source J = SpernerPublicAllocationRelation.source I at hI
  have hJI : J = I := by
    simpa only [SpernerPublicAllocationRelation.decode_source, Option.some.injEq] using
      congrArg SpernerPublicAllocationRelation.decode hI
  subst I
  have hQ : Q' = Q := Nat.eq_of_mul_eq_mul_left hn hItems.symm
  subst Q'
  exact ⟨A, hAnswer, hPO, hEF⟩

/-- Copying preserves the input promise, including the fixed integer alphabet. -/
theorem copy_valid {n Q : ℕ} (hn : 0 < n) (v : Fin n → Fin n → ℚ)
    (chores : Bool) (T : ℕ) (ε : ℝ)
    (h : integralPOValid chores T ε (rationalInstanceBits v)) :
    integralPOValid chores T ε (rationalInstanceBits (copyTable (Q := Q) v)) := by
  cases chores <;> rcases h with ⟨hT, hε, a, m, ha, _, w, hWord, hRange, hRows⟩
  all_goals
    let J : SpernerPublicAllocationRelation.Instance := ⟨n, n, hn, v⟩
    let I : SpernerPublicAllocationRelation.Instance := ⟨a, m, ha, fun i g => (w i g : ℚ)⟩
    have hSource : SpernerPublicAllocationRelation.source J = SpernerPublicAllocationRelation.source I := hWord
    have hJI : J = I := by
      simpa only [SpernerPublicAllocationRelation.decode_source, Option.some.injEq] using
        congrArg SpernerPublicAllocationRelation.decode hSource
    change SpernerPublicAllocationRelation.Instance.mk n n hn v =
      SpernerPublicAllocationRelation.Instance.mk a m ha (fun i g => (w i g : ℚ)) at hJI
    injection hJI with hA hM hV
    subst a
    subst m
    have hv : v = fun i g => (w i g : ℚ) := eq_of_heq hV
    rw [hv]
    refine ⟨hT, hε, n, n * Q, hn, dvd_mul_right n Q,
      (fun i gc => w i (finProdFinEquiv.symm gc).1), rfl, ?_, ?_⟩
    · exact fun i g => hRange i (finProdFinEquiv.symm g).1
    · intro i
      obtain ⟨r, hr⟩ := hRows i
      exact ⟨r, fun g => hr (finProdFinEquiv.symm g).1⟩

/-- PO among exact-quota integral allocations, with signed multiplicative
EF1, recovers the robust rational fractional allocation by the literal histogram. -/
theorem aggregate_robust {ζ : ℚ} (hζ : 0 < ζ) {n : ℕ}
    (u : Fin n → Fin n → ℚ) (hP : RestrictedHZThreeValuePromise u) (chores : Bool)
    (B : ReplicatedAssignment (expandedFixedAgentCount ζ n) (quota ζ (expandedFixedAgentCount ζ n)))
    (hPO : IsPhysicalCopiedPO (fun i g => (copyTable (signedTable chores ζ u) i g : ℝ)) B)
    (hFair : integralEF1 chores (error ζ)
      (fun i g => (copyTable (signedTable chores ζ u) i g : ℝ)) B) :
    IsPolynomialExpandedRobustAllocation (expandedRationalDimension ζ)
      (expandedRationalInterpolation ζ) (expandedRationalCopyCoefficient ζ) n
      (fun i g => (u i g : ℝ)) (ζ : ℝ)
      (fun i g => (ReplicatedRationalCounts.allocation B i g : ℝ)) := by
  let N := expandedFixedAgentCount ζ n
  let T := expandedRationalInterpolation ζ
  let d := expandedRationalDimension ζ
  let w := DivisiblePublicRelations.sourceValue ζ u
  let e := DivisiblePublicRelations.envyError ζ
  let c := expandedRecoveryRobustTolerance (144 * (d : ℝ)) (min ((ζ : ℝ) / 100) (1 / 100))
  let Q := quota ζ N
  have hn : 0 < N := expandedFixedAgentCount_pos ζ hP.1
  have hQ : 0 < Q := replicationCount_pos _ _ _
  have hs := expandedRationalScales_real_spec hζ
  have hT : 0 < T := hs.2.1
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hs.1
  have hρ : 0 < min ((ζ : ℝ) / 100) (1 / 100) := hs.2.2.1
  have he : 0 < e := by
    have hf := DivisiblePublicRelations.fairnessError_pos hζ
    change 0 < e / 2 at hf
    linarith
  have hc : 0 < c := by
    unfold c expandedRecoveryRobustTolerance
    exact lt_min (by norm_num) (div_pos hρ (by positivity))
  obtain ⟨_, _, hE, hD⟩ := expandedRationalReplicationScales_spec hζ
  have hwGrid : ThreeValueGrid T w := expandedSquareValueExplicit_threeValueGrid
    (k := ComputedFixedRecovery.copies ζ n) (d := d) hT u hP.2.1
  have hw := threeValueGrid_unit_interval hT w hwGrid
  have hscale : 0 ≤ ((2 * T : ℕ) : ℝ) := Nat.cast_nonneg _
  have owner (j : Fin N) : ∃ gc : Fin N × Fin Q, B gc = j := by
    have hcard := copiedBundle_card B hPO.1 j
    have hpos : 0 < (copiedBundle B j).card := hcard.symm ▸ hQ
    obtain ⟨gc, hg⟩ := Finset.card_pos.mp hpos
    exact ⟨gc, (Finset.mem_filter.mp hg).2⟩
  cases chores
  · let v : Fin N → Fin (N * Q) → ℝ := fun i g => (copyTable (signedTable false ζ u) i g : ℝ)
    have hTypes : IsTypeConstantCopiedTable v (fun i g => ((2 * T : ℕ) : ℝ) * goodsShift w i g) := by
      intro i gc
      change ((DivisiblePublicRelations.goodsTable ζ u i
        (finProdFinEquiv.symm (finProdFinEquiv gc)).1 : ℚ) : ℝ) = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (congrFun (DivisiblePublicRelations.goodsTable_real ζ u hP.2.1) i) gc.1
    have hFairPhysical : IsPhysicalCopiedGoodsEF1 (error ζ) v B := by
      intro i j
      rcases hFair i j with hDirect | hDelete
      · obtain ⟨gc, hg⟩ := owner j
        right
        refine ⟨gc, hg, (sub_le_self _ ?_).trans hDirect⟩
        rw [hTypes i gc]
        exact mul_nonneg hscale (by simpa [goodsShift] using add_nonneg (hw i gc.1).1 zero_le_one)
      · exact Or.inr hDelete
    have hTransfer := balancedGoods_scaledTransfer hn hT e c he hc hE hD w hwGrid B
      (replicatedPO_of_physicalCopiedPO v _ hTypes B hPO)
      (Or.inl (copiedGoodsEF1On_of_physical (error ζ) v _ hTypes B hFairPhysical))
    have hAgg : (fun i g => (ReplicatedRationalCounts.allocation B i g : ℝ)) = aggregateCopies B := by
      funext i g
      exact ReplicatedRationalCounts.allocation_cast B i g
    rw [hAgg]
    exact hTransfer
  · let v : Fin N → Fin (N * Q) → ℝ := fun i g => (copyTable (signedTable true ζ u) i g : ℝ)
    let costs : Fin N → Fin (N * Q) → ℝ := fun i g => -v i g
    have hTypes : IsTypeConstantCopiedTable v (fun i g => ((2 * T : ℕ) : ℝ) * choresUtility w i g) := by
      intro i gc
      change ((DivisiblePublicRelations.choresTable ζ u i
        (finProdFinEquiv.symm (finProdFinEquiv gc)).1 : ℚ) : ℝ) = _
      rw [Equiv.symm_apply_apply]
      exact congrFun (congrFun (DivisiblePublicRelations.choresTable_real ζ u hP.2.1) i) gc.1
    have hCostTypes : IsTypeConstantCopiedTable costs
        (fun i g => ((2 * T : ℕ) : ℝ) * choresCost w i g) := by
      intro i gc
      dsimp only [costs]
      rw [hTypes i gc]
      simp only [choresUtility, choresCost]
      ring
    have hFairPhysical : IsPhysicalCopiedChoresEF1 (error ζ) costs B := by
      intro i j
      rcases hFair i j with hDirect | hDelete
      · obtain ⟨gc, hg⟩ := owner i
        right
        refine ⟨gc, hg, (sub_le_self _ ?_).trans hDirect⟩
        rw [hCostTypes i gc]
        exact mul_nonneg hscale (by unfold choresCost; linarith [(hw i gc.1).2])
      · exact Or.inr hDelete
    have hTransfer := balancedChores_scaledTransfer hn hT e c he hc hE hD w hwGrid B
      (replicatedPO_of_physicalCopiedPO v _ hTypes B hPO)
      (Or.inl (copiedChoresEF1On_of_physical (error ζ) costs _ hCostTypes B hFairPhysical))
    have hAgg : (fun i g => (ReplicatedRationalCounts.allocation B i g : ℝ)) = aggregateCopies B := by
      funext i g
      exact ReplicatedRationalCounts.allocation_cast B i g
    rw [hAgg]
    exact hTransfer

/-- Write the existing public rectangular rational-table encoding. -/
def replicateBits (ζ : ℚ) (input : List Bool) : List Bool :=
  lengthPrefixedNatBits (SpernerPublicInputValidation.agents input) ++
    lengthPrefixedNatBits (SpernerPublicInputValidation.agents input *
      quota ζ (SpernerPublicInputValidation.agents input)) ++
    FEBlueprint.CurrentExactHardness.CopyTable.ByQuota.body (quota ζ) id input

noncomputable abbrev histogramBits (ζ : ℚ) :=
  FEBlueprint.CurrentExactHardness.OrdinaryHistogram.ByQuota.decode (quota ζ)

private theorem quota_unary (ζ : ℚ) : _root_.Complexity.UnaryFn
    (fun input => quota ζ (SpernerPublicInputValidation.agents input)) := by
  have hN := SpernerPublicInputValidation.agents_unary
  have hE : _root_.Complexity.UnaryFn (fun _ : List Bool => 1 + expandedRationalReplicationE ζ) :=
    _root_.Complexity.UnaryFn.const _
  have hD : _root_.Complexity.UnaryFn (fun _ : List Bool => expandedRationalReplicationD ζ) :=
    _root_.Complexity.UnaryFn.const _
  exact hE.add ((hD.mul hN).mul hN)

theorem replicate_mem_FP (ζ : ℚ) : replicateBits ζ ∈ _root_.Complexity.FP := by
  apply _root_.Complexity.mem_FP_of_eq (_root_.Complexity.Cobham.appendFn_mem_FP
    (_root_.Complexity.Cobham.appendFn_mem_FP
      (PublicAnswerPairFP.lengthHeader_mem_FP SpernerPublicInputValidation.agents_unary)
      (PublicAnswerPairFP.lengthHeader_mem_FP
        (SpernerPublicInputValidation.agents_unary.mul (quota_unary ζ))))
    (FEBlueprint.CurrentExactHardness.CopyTable.ByQuota.body_mem_FP
      (quota ζ) _root_.Complexity.id_mem_FP (quota_unary ζ)))
  intro input
  simp only [replicateBits, List.append_assoc]

theorem replicate_on_table (ζ : ℚ) {n : ℕ} (hn : 0 < n) (v : Fin n → Fin n → ℚ) :
    replicateBits ζ (rationalInstanceBits v) = rationalInstanceBits (copyTable (Q := quota ζ n) v) := by
  unfold replicateBits
  rw [(FEBlueprint.NativeTableInputAgreement.agents_items_on_table hn hn v).1,
    FEBlueprint.CurrentExactHardness.CopyTable.ByQuota.body_on_table (quota ζ) hn v]
  rfl

theorem histogram_mem_FP (ζ : ℚ) : histogramBits ζ ∈ _root_.Complexity.FP :=
  FEBlueprint.CurrentExactHardness.OrdinaryHistogram.ByQuota.decode_mem_FP _ (quota_unary ζ)

theorem histogram_on_owner (ζ : ℚ) {n : ℕ} (hn : 0 < n) (v : Fin n → Fin n → ℚ)
    (A : Allocation n (n * quota ζ n)) :
    histogramBits ζ (_root_.Complexity.pair (rationalInstanceBits v) (allocationBits A)) =
      rationalInstanceBits (ReplicatedRationalCounts.allocation (SpernerExactToIntegralHardness.copied A)) :=
  FEBlueprint.CurrentExactHardness.OrdinaryHistogram.ByQuota.decode_on_owner (quota ζ) hn v A

end IntegralPO
end FairDivision.FE.MixedManna.Hardness
