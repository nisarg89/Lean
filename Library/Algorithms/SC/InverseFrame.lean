import Algorithms.SC.Frame

/-! Convert binary solver fields to length-framed rational words.
Each valid field has a two-bit separator, then a sequence of complementary
bit pairs. False padding at the end also terminates the last field. -/
namespace SantaClaus
open Complexity

def symbolWidth (w : Word) : ℕ :=
  (List.range w.length).findIdx fun i =>
    decide (¬ (w[2 * i + 2]?.getD false = true ∨ w[2 * i + 3]?.getD false = true))

def recoverField (w : Word) : Word :=
  (List.range (symbolWidth w)).map fun i => w[2 * i + 2]?.getD false

def skipField (w : Word) : Word := w.drop (2 * symbolWidth w + 2)

def recoverRat (w : Word) : Word :=
  pack [[(recoverField w)[0]?.getD false], recoverField (skipField w),
    recoverField (skipField (skipField w))]

theorem symbolWidth_fp : UnaryFn symbolWidth := by
  have p := (FPPred.getBit Cobham.fstBlock_mem_FP
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 2))).or
    (FPPred.getBit Cobham.fstBlock_mem_FP
      (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 3)))
  have h := (UnaryFn.length id_mem_FP).find p.not
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, id_eq] at h
  exact h

theorem recoverField_fp : recoverField ∈ FP := by
  have h := getBit_mem_FP Cobham.fstBlock_mem_FP
    (((UnaryFn.const 2).mul UnaryFn.index).add (UnaryFn.const 2))
  apply mem_FP_of_eq (flatMap_range_mem_FP h symbolWidth_fp.mem_FP)
  intro z
  simp only [List.length_replicate, pairFst_pair, pairSnd_pair, recoverField]
  rw [← List.flatMap_singleton' ((List.range (symbolWidth z)).map _), List.flatMap_map]

theorem skipField_fp : skipField ∈ FP := by
  exact drop_mem_FP id_mem_FP (((UnaryFn.const 2).mul symbolWidth_fp).add (UnaryFn.const 2))

theorem recoverRat_fp : recoverRat ∈ FP := by
  have h1 := frame_fp (getBit_mem_FP recoverField_fp (UnaryFn.const 0))
  have h2 := frame_fp (mem_FP_comp skipField_fp recoverField_fp)
  have h3 := frame_fp (mem_FP_comp (mem_FP_comp skipField_fp skipField_fp) recoverField_fp)
  have hf := Cobham.appendFn_mem_FP h1
    (Cobham.appendFn_mem_FP h2 (Cobham.appendFn_mem_FP h3 (constFn_mem_FP [])))
  exact hf

private theorem digits_at (w y : Word) (i : ℕ) (hi : i < w.length) :
    (binaryField w ++ y)[2*i + 2]? = some w[i] ∧
    (binaryField w ++ y)[2*i + 3]? = some (!w[i]) := by
  simp only [binaryField, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  induction i generalizing w with
  | zero =>
    rcases w with _|⟨a,w⟩
    · contradiction
    · cases a <;> exact ⟨rfl,rfl⟩
  | succ i ih =>
    rcases w with _|⟨a,w⟩
    · contradiction
    · have hh := ih w (by simpa using hi)
      cases a <;> rw [Nat.mul_succ] <;> exact hh

theorem binaryField_decode (w y : Word) (hy : y = [] ∨ ∃ t, y = false :: false :: t) :
    recoverField (binaryField w ++ y) = w ∧ skipField (binaryField w ++ y) = y := by
  have hdlen (v : Word) : (v.flatMap symbolDigit).length = 2 * v.length := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      have hb : (symbolDigit b).length = 2 := by cases b <;> rfl
      rw [List.flatMap_cons, List.length_append, hb, ih, List.length_cons]
      omega
  have hl : (binaryField w).length = 2 * w.length + 2 := by
    simp only [binaryField, List.length_append, hdlen]
    simp [Nat.add_comm]
  have ht : symbolWidth (binaryField w ++ y) = w.length := by
    unfold symbolWidth
    apply (List.findIdx_eq (by simp [hl]; omega)).mpr
    constructor
    · rw [List.getElem_range, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), hl]
      rcases hy with rfl|⟨u,rfl⟩ <;> simp
    · intro i hi
      rw [List.getElem_range]
      obtain ⟨h1,h2⟩ := digits_at w y i hi
      rw [h1,h2]
      cases w[i] <;> rfl
  constructor
  · unfold recoverField
    rw [ht]
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map, List.getElem_range, (digits_at w y i hj).1]
    rfl
  · unfold skipField
    rw [ht, ← hl, List.drop_left]

theorem recoverRat_rationalFields (q : ℚ) :
    recoverRat (rationalFields (ratBits q)) = ratBits q := by
  let s := decide (q < 0)
  let a : Word := if s then [true] else []
  let b := natBits q.num.natAbs
  let c := natBits q.den
  have he : rationalFields (ratBits q) = binaryField a ++ (binaryField b ++ binaryField c) := by
    have h0 : fieldAt (ratBits q) 0 = [s] := fieldAt_pack [[s],b,c] 0 (by simp)
    have h1 : fieldAt (ratBits q) 1 = b := fieldAt_pack [[s],b,c] 1 (by simp)
    have h2 : fieldAt (ratBits q) 2 = c := fieldAt_pack [[s],b,c] 2 (by simp)
    rw [rationalFields, h0, h1, h2, List.append_assoc]
    rfl
  obtain ⟨ha,sa⟩ := binaryField_decode a (binaryField b ++ binaryField c)
    (.inr ⟨_, rfl⟩)
  obtain ⟨hb,sb⟩ := binaryField_decode b (binaryField c) (.inr ⟨_, rfl⟩)
  have hc : recoverField (binaryField c) = c := by
    simpa using (binaryField_decode c [] (.inl rfl)).1
  have hs : a[0]?.getD false = s := by unfold a; cases s <;> rfl
  rw [he, recoverRat, ha, sa, hb, sb, hc, hs]
  rfl

end SantaClaus
