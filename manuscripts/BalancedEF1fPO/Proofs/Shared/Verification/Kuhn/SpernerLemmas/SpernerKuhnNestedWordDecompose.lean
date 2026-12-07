import BalancedEF1fPO.Proofs.Shared.Verification.Kuhn.SpernerLemmas.SpernerKuhnNestedStateReadAgreement
import Mathlib.Tactic

/-!
# Every raw nested word has the physical reader's exact field decomposition

These are representation facts for arbitrary words, without cell validity
or canonical-padding assumptions. They connect the three actual dispatch
branches to the public decoder on all fixed-width input words.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnNestedWordDecompose

open FairDivision.FE CRNT.Analysis.SpernerN
open SpernerKuhnNestedWordListLayout SpernerKuhnNestedCellPayloadRAM
open SpernerKuhnFixedWidthBitsRAM SpernerKuhnFixedWidthReadRAM

/-- All raw dimension bits, including out-of-range tags, have an exact
padded-natural spelling. -/
theorem fixed_word_bits {w : ℕ} (v : EOLWord w) :
    eolWordToList v = bits (bitVecOfFn v).toNat w := by
  rw [bits_eq_bitVec]
  apply congrArg List.ofFn
  funext i
  have exactNat : BitVec.ofNat w (bitVecOfFn v).toNat = bitVecOfFn v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bitVecOfFn v).isLt]
  rw [exactNat]
  exact (bitVecOfFn_getLsb v i).symm

/-- The three public projections reconstruct the entire fixed word. -/
theorem projections {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) :
    w = Fin.append
      (Fin.append (fun _ : Fin 1 => kuhnNestedWordSourceFlag w)
        (kuhnNestedWordDimension w)) (kuhnNestedWordPayload w) := by
  funext i
  refine Fin.addCases (fun h => ?_) (fun p => ?_) i
  · refine Fin.addCases (fun b => ?_) (fun d => ?_) h
    · have hb : b = 0 := Fin.eq_zero b
      subst b
      simp [kuhnNestedWordSourceFlag]
      rfl
    · simp [kuhnNestedWordDimension]
  · simp [kuhnNestedWordPayload]

/-- Exact serialized flag, binary tag and payload, for malformed words too. -/
theorem projection_list {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) :
    eolWordToList w = kuhnNestedWordSourceFlag w ::
      (eolWordToList (kuhnNestedWordDimension w) ++
        eolWordToList (kuhnNestedWordPayload w)) := by
  calc
    _ = eolWordToList (Fin.append
      (Fin.append (fun _ : Fin 1 => kuhnNestedWordSourceFlag w)
        (kuhnNestedWordDimension w)) (kuhnNestedWordPayload w)) := congrArg eolWordToList (projections w)
    _ = _ := by simp [eolWordToList, List.ofFn_fin_append]

/-- The unused high-end bits after trimming, without assuming they vanish. -/
def trailing {a b : ℕ} (h : a ≤ b) (w : EOLWord b) : List Bool :=
  (eolWordToList w).drop a

theorem trim_toList {a b : ℕ} (h : a ≤ b) (w : EOLWord b) :
    eolWordToList (eolWordTrim h w) = (eolWordToList w).take a := by
  apply List.ext_getElem
  · simp [eolWordToList,Nat.min_eq_left h]
  · intro i hi hj
    simp [eolWordToList,eolWordTrim,List.getElem_take]

theorem payload_split {a b : ℕ} (h : a ≤ b) (w : EOLWord b) :
    eolWordToList w = eolWordToList (eolWordTrim h w) ++ trailing h w := by
  rw [trim_toList]
  exact (List.take_append_drop a (eolWordToList w)).symm

/-- Natural tag decoded by the actual padded-field reader. -/
def tag {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) : ℕ :=
  (bitVecOfFn (kuhnNestedWordDimension w)).toNat

theorem tag_bound {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) :
    tag w < 2 ^ n.size := (bitVecOfFn (kuhnNestedWordDimension w)).isLt

/-- The true-source branch's exact remaining bits. -/
def sourceRest {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) : List Bool :=
  eolWordToList (kuhnNestedWordDimension w) ++ eolWordToList (kuhnNestedWordPayload w)

@[simp] theorem sourceRest_length {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) :
    (sourceRest w).length = kuhnNestedWordBits n q - 1 := by
  simp [sourceRest,kuhnNestedWordBits]
  omega

/-- Raw cell fields selected by a known in-range dimension tag. -/
def rawFields {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) (j : Fin n) :
    KuhnCellFields (j.val + 1) q :=
  kuhnCellWordFields (eolWordTrim (kuhnCellWordBits_le_nested (q := q) j)
    (kuhnNestedWordPayload w))

def rawPadding {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) (j : Fin n) : List Bool :=
  trailing (kuhnCellWordBits_le_nested (q := q) j) (kuhnNestedWordPayload w)

@[simp] theorem rawPadding_length {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q)) (j : Fin n) :
    (rawPadding w j).length = paddingLength n q (j.val + 1) := by
  simp [rawPadding,trailing,paddingLength]

/-- This equality supplies the physical valid-tag parser theorem on every
fixed word, rather than only on words constructed from geometric cells. -/
theorem valid_tag_list {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q))
    (hf : kuhnNestedWordSourceFlag w = false) (j : Fin n) (hj : tag w = j.val) :
    eolWordToList w = rawCellList j (rawFields w j) (rawPadding w j) := by
  rw [projection_list,hf,fixed_word_bits]
  change false :: (bits (tag w) n.size ++ eolWordToList (kuhnNestedWordPayload w)) = _
  rw [hj]
  unfold rawCellList rawFields rawPadding
  rw [kuhnCellFieldsWord_decode]
  rw [payload_split (kuhnCellWordBits_le_nested (q := q) j) (kuhnNestedWordPayload w)]
  simp only [List.append_assoc]

/-- Every fixed-width word also has this prefix when the tag is outside
Fin n; the machine can reject immediately after that prefix. -/
theorem raw_tag_list {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q)) :
    eolWordToList w = kuhnNestedWordSourceFlag w ::
      (bits (tag w) n.size ++ eolWordToList (kuhnNestedWordPayload w)) := by
  rw [projection_list,fixed_word_bits]
  rfl

/-- On true-source words, exact canonical zero padding is also the public
decoder's complete acceptance test. -/
theorem source_decode_success {n q : ℕ}
    (w : EOLWord (kuhnNestedWordBits n q))
    (hf : kuhnNestedWordSourceFlag w = true) :
    (kuhnRecursiveStateFromList? n q (eolWordToList w)).isSome = true ↔
      (sourceRest w).all Bool.not = true := by
  rw [show kuhnRecursiveStateFromList? n q (eolWordToList w) =
      kuhnRecursiveStateFromWord? w by
        simp [kuhnRecursiveStateFromList?,eolWordOfList?_toList]]
  have hcanon : w = kuhnNestedSourceWord n q ↔
      sourceRest w = List.replicate (sourceRest w).length false := by
    constructor
    · intro h
      subst w
      have proj := projection_list (kuhnNestedSourceWord n q)
      rw [kuhnNestedSourceFlag_true] at proj
      change kuhnRecursiveStateToList (none : KuhnRecursiveState n q) = true :: sourceRest _ at proj
      rw [source_toList] at proj
      rw [sourceRest_length]
      exact (List.cons.inj proj).2.symm
    · intro h
      have hlist : eolWordToList w =
          kuhnRecursiveStateToList (none : KuhnRecursiveState n q) := by
        rw [projection_list,hf]
        change true :: sourceRest w = _
        rw [h,source_toList,sourceRest_length]
      funext i
      have hi := congrArg (fun l : List Bool => l[i.val]!) hlist
      simpa [eolWordToList,kuhnRecursiveStateToList,kuhnRecursiveStateWord,
        getElem!_pos, i.isLt] using hi
  simp only [kuhnRecursiveStateFromWord?,hf,ite_true]
  by_cases hw : w = kuhnNestedSourceWord n q
  · have good := (SpernerKuhnZeroPaddingRAM.all_not_iff (sourceRest w)).mpr (hcanon.mp hw)
    simp only [hw, ↓reduceIte, Option.isSome_some, true_iff] at ⊢
    simpa only [hw] using good
  · have hz : ¬ (sourceRest w).all Bool.not = true := by
      intro h
      exact hw (hcanon.mpr ((SpernerKuhnZeroPaddingRAM.all_not_iff (sourceRest w)).mp h))
    simp [hw,hz]

/-- An out-of-range binary tag is rejected by the public decoder, with no
assumption on any payload bit. -/
theorem invalid_tag_decode {n q : ℕ} (w : EOLWord (kuhnNestedWordBits n q))
    (hf : kuhnNestedWordSourceFlag w = false) (htag : n ≤ tag w) :
    kuhnRecursiveStateFromList? n q (eolWordToList w) = none := by
  have outside : ¬ (bitVecOfFn (kuhnNestedWordDimension w)).toNat < n :=
    Nat.not_lt.mpr htag
  simp [kuhnRecursiveStateFromList?,eolWordOfList?_toList,
    kuhnRecursiveStateFromWord?,hf,kuhnNestedDimensionFromBits?,outside]

end FairDivision.FE.SpernerKuhnNestedWordDecompose
