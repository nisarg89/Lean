import FairDivision.Markets.Matching.Cloning
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicValuationRowsFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInputStreamFP
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawGridDirectStreamWordBound
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP
import Lax109476Proofs.RamReadMatrix

/-! Square valuation cloning on the canonical public matrix word. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.MixedManna.DivisibleMembership.CloneWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP Lax109476.RationalEncoding Lax109476Proofs.WordDecoding
open SpernerPublicInputValidation

def squareSize (input : Word) : ℕ := count input

def squareEntries (input : Word) : ℕ := squareSize input * squareSize input

def nativePlan : NaturalWordFrame.Plan :=
  [.emitSlice (.literal 2) (.mul (.literal 3) (.mul (.cell 0) (.cell 1)))]

noncomputable def originalValues : Word → Word :=
  NaturalWordFrame.source nativePlan ∘ SpernerPublicValuationRowsFP.run

def entryIndex (z : Word) : ℕ :=
  let k := (pairSnd z).length
  let input := pairFst z
  let n := squareSize input
  let m := items input
  3 * (m * ((k / n) / m) + (k % n) % m)

noncomputable def entry : Word → Word :=
  RationalWordInputsFP.readAt entryIndex (originalValues ∘ pairFst)

noncomputable def expandedTable : Word → Word := emit squareEntries entry

theorem expandedTable_fp : expandedTable ∈ FP := by
  have sz : UnaryFn squareSize := count_unary
  have hnative : originalValues ∈ FP := mem_FP_comp SpernerPublicValuationRowsFP.run_mem_FP
    (NaturalWordFrame.source_mem_FP nativePlan)
  have fst := Cobham.fstBlock_mem_FP
  have n := sz.comp fst
  have m := items_unary.comp fst
  have i := (UnaryFn.index.div n).div m
  have g := (UnaryFn.index.mod n).mod m
  have access : UnaryFn entryIndex := (UnaryFn.const 3).mul ((m.mul i).add g)
  exact emit_fp (sz.mul sz) (RationalWordInputsFP.readAt_fp access
    (mem_FP_comp fst hnative))

theorem dimensions_on_input {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    agents (rationalInstanceBits v) = n ∧ items (rationalInstanceBits v) = m := by
  let w := rationalInstanceBits v
  let t := rationalTableBits v
  have hN : decodeLengthPrefixedNatPrefix w = some (n, lengthPrefixedNatBits m ++ t) := by
    simpa [w, t, rationalInstanceBits, List.append_assoc] using
      decodeLengthPrefixedNatPrefix_append n (lengthPrefixedNatBits m ++ t)
  have hskip := (Hardness.PublicNaturalFieldFP.parser_success _ _ _ hN).1
  have hM : decodeLengthPrefixedNatPrefix (Hardness.PublicNaturalFieldFP.skip w) = some (m, t) := by
    rw [hskip]
    exact decodeLengthPrefixedNatPrefix_append m t
  have hcap : n * m ≤ cap w := by
    have h := SpernerRawGridDirectStreamWordBound.table_count_le_bits v
    dsimp [cap, w, rationalInstanceBits]
    simp only [List.length_append]
    omega
  constructor
  · change Hardness.PublicNaturalFieldFP.readCapped cap id w = n
    rw [Hardness.PublicNaturalFieldFP.readCapped_success cap id w _ _ hN]
    exact min_eq_left ((Nat.le_mul_of_pos_right n hm).trans hcap)
  · change Hardness.PublicNaturalFieldFP.readCapped cap Hardness.PublicNaturalFieldFP.skip w = m
    rw [Hardness.PublicNaturalFieldFP.readCapped_success cap Hardness.PublicNaturalFieldFP.skip w _ _ hM]
    exact min_eq_left ((Nat.le_mul_of_pos_left m hn).trans hcap)

theorem squareSize_on_input {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    squareSize (rationalInstanceBits v) = n * m := by
  obtain ⟨hn', hm'⟩ := dimensions_on_input hn hm v
  simp [squareSize, count, hn', hm']

private theorem native_on_input {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℚ) :
    originalValues (rationalInstanceBits v) = block (encodeRows v) := by
  let a : SpernerPublicAllocationRelation.Instance := ⟨n, m, hn, v⟩
  let xs := [n, m] ++ encodeRows v
  have hr : SpernerPublicValuationRowsFP.run (rationalInstanceBits v) = block xs :=
    SpernerPublicValuationRowsFP.run_on_source a
  have hlen : (encodeRows v).length = 3 * (n * m) := by simp [encodeRows_length, Nat.mul_assoc]
  have hvalid : NaturalWordFrame.Valid xs nativePlan := by
    simp [nativePlan, NaturalWordFrame.Valid, NaturalWordFrame.Piece.Valid,
      NaturalWordFrame.Expr.eval, xs, hlen]
    omega
  have ho : NaturalWordFrame.output nativePlan xs = encodeRows v := by
    simp [nativePlan, NaturalWordFrame.output, NaturalWordFrame.Piece.output,
      NaturalWordFrame.Expr.eval, xs, ← hlen]
  unfold originalValues
  rw [Function.comp_apply, hr]
  have hframe := NaturalWordFrame.source_on_words nativePlan xs hvalid
  change NaturalWordFrame.source nativePlan (block xs) = block (NaturalWordFrame.output nativePlan xs) at hframe
  rwa [ho] at hframe

theorem expandedTable_on_input {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℚ) :
    expandedTable (rationalInstanceBits v) = block (encodeRows (cloneValues v)) := by
  let N := n * m
  let w := rationalInstanceBits v
  let f (k : Fin (N * N)) := cloneValues v k.divNat k.modNat
  have hN : squareSize w = N := squareSize_on_input hn hm v
  have hM : items w = m := (dimensions_on_input hn hm v).2
  have hcount : squareEntries w = N * N := by simp [squareEntries, hN]
  rw [Lax109476Proofs.RamReadMatrix.encodeRows_flat]
  change emit squareEntries entry w = block (encodeVector f)
  apply OptimalPrimalWordFP.emit_vector squareEntries entry w f hcount
  intro k
  let i := ((cloneIndex n m).symm k.divNat).1
  let g := ((copyIndex n m).symm k.modNat).1
  have hi : i.val = (k.val / N) / m := rfl
  have hg : g.val = (k.val % N) % m := rfl
  change RationalWordInputsFP.readAt entryIndex (originalValues ∘ pairFst) (child w k) = rat (v i g)
  apply RationalWordInputsFP.readAt_agrees (child w k.val) (encodeRows v) (v i g)
    (3 * (m * i.val + g.val)) _ _ _ (FixedBlockWordSlices.rows_slice v i g)
  · simp only [Function.comp_apply, child, pairFst_pair, w, native_on_input hn]
  · simp [entryIndex, child, hN, hM, hi, hg]
  · rw [encodeRows_length, Nat.mul_assoc]
    have h := (finProdFinEquiv (i, g)).isLt
    change g.val + m * i.val < n * m at h
    omega

end FairDivision.FE.MixedManna.DivisibleMembership.CloneWords
