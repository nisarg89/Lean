import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.CloneWords
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.Relation
import BalancedEF1fPO.Proofs.Addendum.DivisibleMembership.SquareUpdateWords
import BalancedEF1fPO.Proofs.Addendum.Interval.Verification.Encoding.NonnegativeOutput
import ArithmeticPrograms.LinearProgramming.OptimalPrimalWordFP

/-! Project the actual square LP reply to the canonical original rational matrix encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace FairDivision.FE.MixedManna.DivisibleMembership.AggregateWords

open Complexity Complexity.Tactic.PolyTime FairDivision.Optimization
open RationalWordOpsFP UniformLaxProgramFP SquareUpdateWords
open Lax109476.RationalEncoding Lax109476.RationalCertificates
open SpernerPublicInputValidation

def sourceWord (z : Word) : Word := pairFst z
def agents (z : Word) : ℕ := SpernerPublicInputValidation.agents (sourceWord z)
def items (z : Word) : ℕ := SpernerPublicInputValidation.items (sourceWord z)

def headers (input : Word) : Word :=
  input.take (input.length - (table input).length)

def leafRoot (z : Word) : Word := pairFst (pairFst (pairFst (pairFst z)))
def ownerIdx (z : Word) : ℕ := idx (pairFst (pairFst (pairFst z)))
def itemIdx (z : Word) : ℕ := idx (pairFst (pairFst z))
def cloneIdx (z : Word) : ℕ := idx (pairFst z)

def primalIndex (z : Word) : ℕ :=
  let w := leafRoot z
  let n := agents w
  let m := items w
  (n * m) * (m * ownerIdx z + cloneIdx z) + (m * idx z + itemIdx z)

noncomputable def primalEntry (z : Word) : Word :=
  OptimalPrimalWordFP.read primalIndex (pairSnd ∘ leafRoot) z

noncomputable def cloneColumns (z : Word) : Word :=
  RationalWordSumFP.sum (fun y => agents (pairFst (pairFst (pairFst y)))) primalEntry z

noncomputable def aggregateEntry (z : Word) : Word :=
  run .mul
    (RationalWordSumFP.sum (fun y => items (pairFst (pairFst y))) cloneColumns z)
    (RationalWordOrderFP.inverseNat (agents (pairFst (pairFst z))))

noncomputable def answer (z : Word) : Word :=
  headers (sourceWord z) ++ emit agents (emit (fun y => items (pairFst y))
    (Interval.NonnegativeOutput.output ∘ aggregateEntry)) z

theorem answer_fp : answer ∈ FP := by
  have fst := Cobham.fstBlock_mem_FP
  have snd := Cobham.sndBlock_mem_FP
  have f₂ := mem_FP_comp fst fst
  have f₃ := mem_FP_comp f₂ fst
  have f₄ : leafRoot ∈ FP := mem_FP_comp f₃ fst
  have hn : UnaryFn agents := agents_unary.comp fst
  have hm : UnaryFn items := items_unary.comp fst
  have k : UnaryFn idx := UnaryFn.index
  have n := hn.comp f₄
  have m := hm.comp f₄
  have g : UnaryFn itemIdx := k.comp f₂
  have i : UnaryFn ownerIdx := k.comp f₃
  have a : UnaryFn cloneIdx := k.comp fst
  have col : UnaryFn primalIndex := ((n.mul m).mul ((m.mul i).add a)).add ((m.mul k).add g)
  have hcell : primalEntry ∈ FP := OptimalPrimalWordFP.read_fp col (mem_FP_comp f₄ snd)
  have hcolumns : cloneColumns ∈ FP := RationalWordSumFP.sum_fp (hn.comp f₃) hcell
  have hRows : aggregateEntry ∈ FP := run_mem_FP .mul
    (RationalWordSumFP.sum_fp (hm.comp f₂) hcolumns) (RationalWordOrderFP.inverse_fp (hn.comp f₂))
  have hOut := emit_fp hn (emit_fp (hm.comp fst)
    (mem_FP_comp hRows Interval.NonnegativeOutput.output_fp))
  have hhead : headers ∈ FP := take_mem_FP id_mem_FP
    ((UnaryFn.length id_mem_FP).sub (UnaryFn.length table_mem_FP))
  exact Cobham.appendFn_mem_FP (mem_FP_comp fst hhead) hOut

private theorem headers_exact {n m : ℕ} (v : Fin n → Fin m → ℚ) :
    headers (rationalInstanceBits v) = lengthPrefixedNatBits n ++ lengthPrefixedNatBits m := by
  have htable : SpernerPublicInputValidation.table (rationalInstanceBits v) = rationalTableBits v := by
    simp [SpernerPublicInputValidation.table, rationalInstanceBits, List.append_assoc]
  rw [headers, htable]
  let pfx := lengthPrefixedNatBits n ++ lengthPrefixedNatBits m
  change (pfx ++ rationalTableBits v).take ((pfx ++ rationalTableBits v).length -
    (rationalTableBits v).length) = pfx
  rw [List.length_append, Nat.add_sub_cancel, List.take_left]

private theorem emit_fin (d : ℕ) (f : ℕ → Word) :
    (List.range d).flatMap f = (List.finRange d).flatMap (fun i => f i.val) := by
  have h : List.range d = (List.finRange d).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  rw [h, List.flatMap_map]

theorem answer_exact {n m a r : ℕ} (hn : 0 < n) (hm : 0 < m)
    (v : Fin n → Fin m → ℚ) (hA : (n * m) * (n * m) ≤ a)
    (x : Fin a → ℚ) (dual : Fin r → ℚ) (hx : ∀ j, 0 ≤ x j) :
    let z (i g : Fin (n * m)) := x (⟨(finProdFinEquiv (i, g)).val,
      (finProdFinEquiv (i, g)).isLt.trans_le hA⟩ : Fin a)
    answer (pair (rationalInstanceBits v) (block (encodeCertificate (.optimal x dual)))) =
      rationalInstanceBits (aggregate z) := by
  dsimp only
  let rep := block (encodeCertificate (.optimal x dual))
  let w := rationalInstanceBits v
  let q := pair w rep
  let z (i g : Fin (n * m)) := x (⟨(finProdFinEquiv (i, g)).val,
      (finProdFinEquiv (i, g)).isLt.trans_le hA⟩ : Fin a)
  have hdims := CloneWords.dimensions_on_input hn hm v
  have hn' : agents q = n := by simpa [agents, sourceWord, q, w] using hdims.1
  have hm' : items q = m := by simpa [items, sourceWord, q, w] using hdims.2
  have hentry (i : Fin n) (g : Fin m) (c : Fin m) (d : Fin n) :
      primalEntry (child (child (child (child q i) g) c) d) =
        rat (z (cloneIndex n m (i,c)) (copyIndex n m (g,d))) := by
    let t := child (child (child (child q i) g) c) d
    let j : Fin (n * m * (n * m)) := finProdFinEquiv (cloneIndex n m (i,c), copyIndex n m (g,d))
    let k : Fin a := ⟨j.val, j.isLt.trans_le hA⟩
    have hleaf : leafRoot t = q := by simp [leafRoot, t, child]
    have haddr : primalIndex t = k.val := by
      rw [primalIndex, hleaf, hn', hm']
      simp only [ownerIdx, itemIdx, cloneIdx, idx, t, child, pairFst_pair, pairSnd_pair,
        List.length_replicate]
      simp [k, j, cloneIndex, copyIndex, finProdFinEquiv_apply_val, Nat.add_comm]
    have hreply : (pairSnd ∘ leafRoot) t = chunk (encodeCertificate (.optimal x dual)) := by
      rw [Function.comp_apply, hleaf]
      simpa only [q, pairSnd_pair] using (show rep = chunk (encodeCertificate (.optimal x dual)) from rfl)
    exact OptimalPrimalWordFP.read_correct x dual k primalIndex (pairSnd ∘ leafRoot) t haddr hreply
  have hcols (i : Fin n) (g : Fin m) (c : Fin m) :
      cloneColumns (child (child (child q i) g) c) =
        rat (∑ d : Fin n, z (cloneIndex n m (i,c)) (copyIndex n m (g,d))) := by
    apply sum_fin_exact _ _ _ _ (by simp [child, hn'])
    intro d
    exact hentry i g c d
  have hagg (i : Fin n) (g : Fin m) :
      aggregateEntry (child (child q i) g) = rat (aggregate z i g) := by
    let u := child (child q i) g
    have hsum : RationalWordSumFP.sum (fun y => items (pairFst (pairFst y))) cloneColumns u =
        rat (∑ c : Fin m, ∑ d : Fin n, z (cloneIndex n m (i,c)) (copyIndex n m (g,d))) := by
      apply sum_fin_exact _ _ _ _ (by simp [u, child, hm'])
      intro c
      exact hcols i g c
    have hN : agents (pairFst (pairFst u)) = n := by simp [u, child, hn']
    rw [aggregateEntry, hsum, hN, RationalWordOrderFP.inverse_exact hn, run_rat]
    simp [aggregate, Op.eval, div_eq_mul_inv]
  have hnonneg (i : Fin n) (g : Fin m) : 0 ≤ aggregate z i g := by
    exact div_nonneg
      (Finset.sum_nonneg fun c _ => Finset.sum_nonneg (fun d _ => hx _))
      (Nat.cast_nonneg _)
  change answer q = rationalInstanceBits (aggregate z)
  have hhead : headers (sourceWord q) = lengthPrefixedNatBits n ++ lengthPrefixedNatBits m := by
    simpa [sourceWord, q, w] using headers_exact v
  unfold answer rationalInstanceBits
  simp only [hhead, List.append_assoc]
  apply congrArg (fun body => lengthPrefixedNatBits n ++ (lengthPrefixedNatBits m ++ body))
  rw [emit, hn', emit_fin]
  unfold rationalTableBits
  apply List.flatMap_congr
  intro i _
  rw [emit, show items (pairFst (child q i.val)) = m by simp [child, hm'], emit_fin]
  apply List.flatMap_congr
  intro g _
  rw [Function.comp_apply, hagg i g, Interval.NonnegativeOutput.spells _ (hnonneg i g)]

end FairDivision.FE.MixedManna.DivisibleMembership.AggregateWords
