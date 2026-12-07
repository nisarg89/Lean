import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotMeshFrameRAM
import BalancedEF1fPO.Proofs.Manuscript.ExactAlgorithms.FixedAgents.FixedAgentProductInputWordBits
import Mathlib.Tactic

/-!
# Original-input polynomial resources for the physical mesh frame

Dimensions are bounded by the number of rational entries actually on the
input tape. Binary lengths of V,D are charged directly from their input
words. The large explicit constants below avoid repeated tuning of the
mathematical Gram denominator; both width and source time are genuine
polynomials in the complete ordinary frame length.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace FairDivision.FE.SpernerRecordedSlotMeshFrameRAM

open FairDivision.FE
open SpernerUniformIntegerPreprocessRAM
open SpernerRecordedSlotIntegerMeshBudget SpernerGramDenominatorRAM
open Lax109476Proofs.RationalSizeBounds
open Lax759944.BinaryWordEncoding

/-- Input controls dimensions because the full scaled table is present. -/
theorem fields_le_bits (a : Case) :
    let R := bitSize (inputWords a)
    n a ≤ R ∧ a.m ≤ R ∧ n a * a.m ≤ R ∧
      (V a).size ≤ R ∧ (D a).size ≤ R ∧
      dataSize (n a) a.m (V a) (D a) ≤ 20 * (R + 1) := by
  dsimp only
  let R := bitSize (inputWords a)
  have htable : bitSize (fixedAgentValuationWordTape (scaled a)) ≤ R := by
    simp only [R, inputWords, SpernerUniformIntegerPreprocessRAM.outputWords,
      List.cons_append, List.nil_append, Lax759944Proofs.Encoding.bitSize_cons]
    omega
  have hN : n a * a.m ≤ R := (fixedAgentValuation_coordinates_le_bits (scaled a)).trans htable
  have hn : 1 ≤ n a := by unfold n; omega
  have hm : 1 ≤ a.m := hn.trans a.enoughItems
  have hnR : n a ≤ R := (Nat.le_mul_of_pos_right _ (by omega)).trans hN
  have hmR : a.m ≤ R := (Nat.le_mul_of_pos_left _ (by omega)).trans hN
  have hV : (V a).size ≤ R := by
    apply Lax109476Proofs.WordSolverSize.member_size_le
    simp [input_literal]
  have hD : (D a).size ≤ R := by
    apply Lax109476Proofs.WordSolverSize.member_size_le
    simp [input_literal]
  have hnS := (size_le_self (n a)).trans hnR
  have hmS := (size_le_self a.m).trans hmR
  refine ⟨hnR, hmR, hN, hV, hD, ?_⟩
  unfold dataSize
  omega

/-- Explicit polynomial envelopes for every numerical exponent and count. -/
theorem count_exponent_bounds (a : Case) :
    let R := bitSize (inputWords a) + 1
    SpernerRecordedSlotCommonLP.rows (n a) a.m ≤ 256 * R ^ 5 ∧
    SpernerRecordedSlotCommonLP.freeColumns (n a) a.m ≤ 64 * R ^ 4 ∧
    SpernerRecordedSlotCommonLP.augmentedEntries (n a) a.m ≤ 100000 * R ^ 10 ∧
    coefficientBits (n a) a.m (V a) (D a) ≤ 2000000 * R ^ 5 ∧
    exponent (n a) a.m (V a) (D a) ≤ 300000000000 * R ^ 15 := by
  dsimp only
  let R := bitSize (inputWords a) + 1
  have hR : 1 ≤ R := by unfold R; omega
  obtain ⟨hn, hm, hN, hV, hD, hdata⟩ := fields_le_bits a
  have hn1 : n a + 1 ≤ R := Nat.add_le_add_right hn 1
  have hm1 : a.m + 1 ≤ R := Nat.add_le_add_right hm 1
  have hdata' : dataSize (n a) a.m (V a) (D a) ≤ 20 * R := hdata
  have power (i : ℕ) : 1 ≤ R ^ i := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hrows, hfree⟩ := SpernerRecordedSlotCommonLP.code_counts_le (n a) a.m
  have hr : SpernerRecordedSlotCommonLP.rows (n a) a.m ≤ 256 * R ^ 5 := by
    rw [SpernerRecordedSlotCommonLP.rows, SpernerRecordedSlotCommonLP.card_rows]
    apply hrows.trans
    calc
      _ ≤ 256 * R ^ 3 * R ^ 2 := by gcongr
      _ = _ := by ring
  have hc : SpernerRecordedSlotCommonLP.freeColumns (n a) a.m ≤ 64 * R ^ 4 := by
    rw [SpernerRecordedSlotCommonLP.freeColumns, SpernerRecordedSlotCommonLP.card_freeColumns]
    apply hfree.trans
    calc
      _ ≤ 64 * R ^ 2 * R ^ 2 := by gcongr
      _ = _ := by ring
  have hE : SpernerRecordedSlotCommonLP.augmentedEntries (n a) a.m ≤ 100000 * R ^ 10 := by
    have hp : R ^ 4 ≤ R ^ 5 := Nat.pow_le_pow_right hR (by decide)
    unfold SpernerRecordedSlotCommonLP.augmentedEntries SpernerRecordedSlotCommonLP.columns
    calc
      _ ≤ (256 * R ^ 5) * (385 * R ^ 5) := Nat.mul_le_mul hr (by
        have hc' := hc.trans (Nat.mul_le_mul_left 64 hp)
        have unit := power 5
        omega)
      _ = 98560 * R ^ 10 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hK : coefficientBits (n a) a.m (V a) (D a) ≤ 2000000 * R ^ 5 := by
    have hnm' : n a * a.m ≤ R := hN.trans (Nat.le_succ _)
    have hnm : n a * a.m + 66 ≤ 67 * R ^ 2 := by
      have unit := power 2
      have hr2 : R ≤ R ^ 2 := Nat.le_self_pow (by decide) _
      omega
    unfold coefficientBits
    calc
      _ ≤ 5 + 1024 * R * R * (67 * R ^ 2) * (20 * R) := by gcongr
      _ = 5 + 1372160 * R ^ 5 := by ring
      _ ≤ _ := by have unit := power 5; omega
  have hI : exponent (n a) a.m (V a) (D a) ≤ 300000000000 * R ^ 15 := by
    unfold exponent
    calc
      _ ≤ 2 + (100000 * R ^ 10 + 1) * (2000000 * R ^ 5) := by gcongr
      _ ≤ 2 + (100001 * R ^ 10) * (2000000 * R ^ 5) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have unit := power 10; omega)) _
      _ = 2 + 200002000000 * R ^ 15 := by ring
      _ ≤ _ := by have unit := power 15; omega
  exact ⟨hr, hc, hE, hK, hI⟩

/-- Uniform Gram numerical resources have polynomial *binary* length. -/
theorem gram_mesh_base_size (a : Case) :
    let R := bitSize (inputWords a) + 1
    (gramBase (SpernerRecordedSlotCommonLP.rows (n a) a.m)
      (bound (n a) a.m (V a) (D a))).size ≤ 1000000000000000000 * R ^ 22 ∧
    (meshBase (n a) (gap (n a) a.m (V a) (D a))).size ≤
      100000000000000000000 * R ^ 24 := by
  dsimp only
  let R := bitSize (inputWords a) + 1
  let r := SpernerRecordedSlotCommonLP.rows (n a) a.m
  let C := bound (n a) a.m (V a) (D a)
  let G := gap (n a) a.m (V a) (D a)
  have hn := (fields_le_bits a).1
  have hr : r ≤ 256 * R ^ 5 := (count_exponent_bounds a).1
  have hI : exponent (n a) a.m (V a) (D a) ≤ 300000000000 * R ^ 15 :=
    (count_exponent_bounds a).2.2.2.2
  have hR : 1 ≤ R := by unfold R; omega
  have wider (i j : ℕ) (h : i ≤ j) : R ^ i ≤ R ^ j := Nat.pow_le_pow_right hR h
  have unit (i : ℕ) : 1 ≤ R ^ i := Nat.one_le_pow _ _ (by omega)
  have hrS : r.size ≤ 256 * R ^ 5 := (size_le_self r).trans hr
  have hCS : C.size = exponent (n a) a.m (V a) (D a) + 1 := by simp [C, bound, Nat.size_pow]
  have hCB : C.size ≤ 300000000001 * R ^ 15 := by
    have := unit 15
    omega
  have hR5 : R ^ 5 ≤ R ^ 15 := wider 5 15 (by decide)
  have hinner : r + 2 + r.size + 2 * C.size ≤ 600000000516 * R ^ 15 := by
    have u := unit 15
    omega
  have hterm : r * (r + 2 + r.size + 2 * C.size) ≤ 153600000132096 * R ^ 20 := by
    calc
      _ ≤ (256 * R ^ 5) * (600000000516 * R ^ 15) := Nat.mul_le_mul hr hinner
      _ = _ := by ring
  have hterm' := hterm.trans (Nat.mul_le_mul_left 153600000132096 (wider 20 22 (by decide)))
  have rsize22 := hrS.trans (Nat.mul_le_mul_left 256 (wider 5 22 (by decide)))
  have csize22 := hCB.trans (Nat.mul_le_mul_left 300000000001 (wider 15 22 (by decide)))
  have Gbits : G.size ≤ 2 + r * (r + 2 + r.size + 2 * C.size) := by
    change (gramGapDenominator r C).size ≤ _
    have h := natSize_uniformGramDenominator_le r C
    change (gramGapDenominator r C).size ≤ _ at h
    simpa only [Nat.add_assoc] using h
  have hgs : G.size ≤ 1000000000000000000 * R ^ 22 := by
    have u := unit 22
    omega
  have hgb : (gramBase r C).size ≤ 1000000000000000000 * R ^ 22 := by
    have next := gramBase_size r C
    rw [Nat.mul_assoc 4 r] at next
    have u := unit 22
    omega
  refine ⟨hgb, ?_⟩
  have hnS : (n a).size ≤ bitSize (inputWords a) := (size_le_self _).trans hn
  have h4n := size_mul_le 4 (n a)
  have h4nG := size_mul_le (4 * n a) G
  have hGbits : (4 * n a * G).size.size ≤ (4 * n a * G).size := size_le_self _
  have hqS : (spernerMeshScale (n a) G).size = (4 * n a * G).size + 1 := spernerMeshScale_size _ _
  have h1 := size_add_le (n a) G
  have h2 := size_add_le (n a + G) (4 * n a)
  have h3 := size_add_le (n a + G + 4 * n a) (4 * n a * G)
  have h4 := size_add_le (n a + G + 4 * n a + 4 * n a * G) (4 * n a * G).size
  have h5 := size_add_le (n a + G + 4 * n a + 4 * n a * G + (4 * n a * G).size) (spernerMeshScale (n a) G)
  have h6 := size_add_le (n a + G + 4 * n a + 4 * n a * G + (4 * n a * G).size + spernerMeshScale (n a) G) 32
  rw [show (4 : ℕ).size = 3 by decide] at h4n
  rw [show (32 : ℕ).size = 6 by decide] at h6
  change Nat.size (n a + G + 4 * n a + 4 * n a * G + (4 * n a * G).size + spernerMeshScale (n a) G + 32) ≤
    100000000000000000000 * R ^ 24
  have rn : (n a).size ≤ R := hnS.trans (Nat.le_succ _)
  have byBits : R ≤ R ^ 24 := Nat.le_self_pow (by decide) _
  have byGram := hgs.trans (Nat.mul_le_mul_left 1000000000000000000 (wider 22 24 (by decide)))
  have one := unit 24
  omega

theorem source_width (a : Case) :
    (wordBound a).size ≤ 10000000000000000000000 * (bitSize (inputWords a) + 1) ^ 26 := by
  let R := bitSize (inputWords a) + 1
  obtain ⟨_, _, _, _, _, hdata⟩ := fields_le_bits a
  have hbase := SpernerRecordedSlotIntegerMeshBudget.base_size (n a) a.m (V a) (D a)
  obtain ⟨hgram, hmesh⟩ := gram_mesh_base_size a
  have hpow := size_pow_le (SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a)) 32768
  have h1 := size_add_le (SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a) ^ 32768)
    (gramBase (SpernerRecordedSlotCommonLP.rows (n a) a.m) (bound (n a) a.m (V a) (D a)))
  have h2 := size_add_le
    (SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a) ^ 32768 +
      gramBase (SpernerRecordedSlotCommonLP.rows (n a) a.m) (bound (n a) a.m (V a) (D a)))
    (meshBase (n a) (gap (n a) a.m (V a) (D a)))
  have h3 := size_add_le
    (SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a) ^ 32768 +
      gramBase (SpernerRecordedSlotCommonLP.rows (n a) a.m) (bound (n a) a.m (V a) (D a)) +
      meshBase (n a) (gap (n a) a.m (V a) (D a))) 64
  rw [show (64 : ℕ).size = 7 by decide] at h3
  change (SpernerRecordedSlotMeshRAM.A (n a) a.m (V a) (D a)).size ≤ _ at hbase
  change dataSize (n a) a.m (V a) (D a) ≤ 20 * R at hdata
  change _ ≤ 10000000000000000000000 * R ^ 26
  unfold wordBound SpernerRecordedSlotMeshRAM.sourceBound
  change (gramBase (SpernerRecordedSlotCommonLP.rows (n a) a.m)
    (bound (n a) a.m (V a) (D a))).size ≤ 1000000000000000000 * R ^ 22 at hgram
  change (meshBase (n a) (gap (n a) a.m (V a) (D a))).size ≤ 100000000000000000000 * R ^ 24 at hmesh
  have hr : 1 ≤ R := by unfold R; omega
  have wR : R ≤ R ^ 26 := Nat.le_self_pow (by decide) _
  have wG := hgram.trans (Nat.mul_le_mul_left 1000000000000000000 (Nat.pow_le_pow_right hr (by decide : 22 ≤ 26)))
  have wM := hmesh.trans (Nat.mul_le_mul_left 100000000000000000000 (Nat.pow_le_pow_right hr (by decide : 24 ≤ 26)))
  have unit : 1 ≤ R ^ 26 := Nat.one_le_pow _ _ (by omega)
  omega

theorem source_time (a : Case) :
    runCost a ≤ 1000000000000000000000000 * (bitSize (inputWords a) + 1) ^ 26 := by
  let R := bitSize (inputWords a) + 1
  obtain ⟨hn, hm, hN, hV, hD, hdata⟩ := fields_le_bits a
  obtain ⟨hr, _, _, _, hI⟩ := count_exponent_bounds a
  obtain ⟨_, hmesh⟩ := gram_mesh_base_size a
  have hG : (gap (n a) a.m (V a) (D a)).size ≤
      (meshBase (n a) (gap (n a) a.m (V a) (D a))).size := by
    exact Nat.size_le_size (by unfold meshBase; omega)
  have h4n := size_mul_le 4 (n a)
  have h4nG := size_mul_le (4 * n a) (gap (n a) a.m (V a) (D a))
  have hnS := (size_le_self (n a)).trans hn
  have hmS := (size_le_self a.m).trans hm
  have hconstant : SpernerRecordedSlotMeshRAM.expressionCost ≤ 10000 := by decide
  rw [show (4 : ℕ).size = 3 by decide] at h4n
  have hr1 : 1 ≤ R := by unfold R; omega
  have wR : bitSize (inputWords a) ≤ R ^ 26 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have hrows := hr.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right hr1 (by decide : 5 ≤ 26)))
  have hgm := hG.trans (hmesh.trans (Nat.mul_le_mul_left 100000000000000000000 (Nat.pow_le_pow_right hr1 (by decide : 24 ≤ 26))))
  have unit : 1 ≤ R ^ 26 := Nat.one_le_pow _ _ (by omega)
  change _ ≤ 1000000000000000000000000 * R ^ 26
  unfold runCost SpernerRecordedSlotMeshRAM.runCost SpernerRecordedSlotMeshRAM.arithmeticCost
  omega

theorem all_words_bounded (a : Case) :
    ∀ z ∈ (inputWords a).length :: inputWords a ++ outputWords a, z < wordBound a := by
  obtain ⟨h2, hn, hm, hV, hD, hN, hq⟩ := resources a
  intro z hz
  rw [List.cons_append, List.mem_cons, List.mem_append] at hz
  rcases hz with rfl | hin | hout
  · rw [input_literal, List.length_append, payload_length]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [input_literal, List.mem_append] at hin
    rcases hin with hheader | hpayload
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hheader
      rcases hheader with rfl | rfl | rfl | rfl | rfl <;> omega
    · exact payload_bounded a z hpayload
  · rw [outputWords, List.mem_append] at hout
    rcases hout with hheader | hpayload
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hheader
      rcases hheader with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact payload_bounded a z hpayload

end FairDivision.FE.SpernerRecordedSlotMeshFrameRAM
