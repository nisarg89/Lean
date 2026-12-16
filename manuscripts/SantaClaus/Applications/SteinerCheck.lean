import SantaClaus.Applications.SteinerBounds
import SantaClaus.Hardness.ScanControl
import SantaClaus.Gap.RankOps

/-! Count selected arcs and run the integer comparison with all variable
powers capped strictly above its left-hand side. -/
noncomputable section
namespace SantaClaus.SteinerCheck
open Complexity QueryNetwork.Index

def cost (w : Word) :=
  ∑ i ∈ Finset.range (packedCount w), ∑ j ∈ Finset.range (packedCount w),
    if (fieldAt (fieldAt w i) j)[0]?.getD false = true then 1 else 0

def test (w : Word) : Prop :=
  let x := cost (frameRest w)^32
  let r := cappedNat (fieldAt (frameBody w) 2) (x+1)
  let Λ := cappedNat (fieldAt (frameBody w) 3) (x+1)
  x < Λ^32 * min (16384^r) (x+1)

-- uses: Index.sum_fp fieldAt_fp packedCount_fp cappedNat_fp
theorem test_fp : FPPred test := by
  have fst := Cobham.fstBlock_mem_FP
  have n := packedCount_fp.comp frameRest_fp
  have e := fieldAt_fp (mem_FP_comp fst (mem_FP_comp fst frameRest_fp)) UnaryFn.index.lift
  have entry := FPPred.getBit (fieldAt_fp e UnaryFn.index) (UnaryFn.const 0)
  have hc : UnaryFn (fun z => cost (frameRest z)) := by
    unfold cost
    apply sum_fp n
    apply sum_fp n.lift
    exact UnaryFn.ite entry (UnaryFn.const 1) (UnaryFn.const 0)
  have x := hc.pow_const 32
  have cap := x.add (UnaryFn.const 1)
  have r := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 2)) cap
  have l := cappedNat_fp (fieldAt_fp frameBody_fp (UnaryFn.const 3)) cap
  exact FPPred.lt x ((l.pow_const 32).mul ((UnaryFn.const 16384).powMin r cap))

set_option maxHeartbeats 900000 in
-- uses: frame_split fieldAt_tab packedCount_pack
theorem test_exact (g : DSTInput) (a : ArcSet g) (J r Λ : ℕ) (hl : 0 < Λ) :
    test (frame (pack [dstBits g,natBits J,natBits r,natBits Λ]) ++ arcBits g a) ↔
      dstTest a.card Λ r = true := by
  have cnt : packedCount (arcBits g a) = g.M := by
    rw [arcBits,tab,packedCount_pack,List.length_ofFn]
  have num : cost (arcBits g a) = a.card := by
    rw [cost,cnt,← Fin.sum_univ_eq_sum_range]
    have count := Finset.card_filter (fun p => p ∈ a) (Finset.univ : ArcSet g)
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Fintype.sum_prod_type] at count
    rw [count]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [arcBits,fieldAt_tab _ i,fieldAt_tab _ j]
    simp
  let x := a.card^32
  have capR : min (16384 ^ min r (x+1)) (x+1) = min (16384^r) (x+1) := by
    rcases le_total r (x+1) with h | h
    · rw [min_eq_left h]
    · have h₁ : x+1 ≤ 16384^(x+1) :=
        (show x+1 < 2^(x+1) from Nat.lt_two_pow_self).le.trans
          (Nat.pow_le_pow_left (by decide) _)
      have h₂ := h₁.trans (Nat.pow_le_pow_right (by decide) h)
      rw [min_eq_right h,min_eq_right h₁,min_eq_right h₂]
  have cap (a c : ℕ) : cappedNat (natBits a) c = min a c := by
    rw [cappedNat,natBits,Nat.fromBitsLE_bits]
  obtain ⟨head,rest⟩ := frame_split
    (pack [dstBits g,natBits J,natBits r,natBits Λ]) (arcBits g a)
  rw [test]
  rw [head,rest,num,fieldAt_pack _ 2 (by simp),fieldAt_pack _ 3 (by simp),
    dstTest,decide_eq_true_eq]
  change x < (cappedNat (natBits Λ) (x+1))^32 *
    min (16384^(cappedNat (natBits r) (x+1))) (x+1) ↔ _
  rw [cap,cap,capR]
  constructor
  · exact fun h => h.trans_le (Nat.mul_le_mul
      (Nat.pow_le_pow_left (min_le_left _ _) _) (min_le_left _ _))
  · intro h
    have pos : 0 < min (16384^r) (x+1) := by positivity
    rcases le_total Λ (x+1) with hΛ | hΛ
    · rw [min_eq_left hΛ]
      rcases le_total (16384^r) (x+1) with hq | hq
      · rw [min_eq_left hq]
        exact h
      · rw [min_eq_right hq]
        exact lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_mul_of_pos_left _ (by positivity))
    · rw [min_eq_right hΛ]
      exact lt_of_lt_of_le (Nat.lt_succ_self x)
        ((Nat.le_self_pow (by decide : 32 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ pos))

end SantaClaus.SteinerCheck
