import SantaClaus.Appendix.CappedLP
import Algorithms.SC.Frame

/-! Word accessors for the capped LP. A query carries the encoded instance
and the threshold in the original rational framing. Indices of a coefficient
are appended in unary by the uniform LP writer. -/

noncomputable section
namespace SantaClaus.Capped
open Complexity

def queryWord (I : Inst) (T : ℚ) := pack [encode I, ratBits T]

def agentsField (w : Word) : ℕ :=
  cappedNat (fieldAt (fieldAt w 0) 0) ((fieldAt w 0).length + 1)

def goodsField (w : Word) : ℕ :=
  cappedNat (fieldAt (fieldAt w 0) 1) ((fieldAt w 0).length + 1)

def valueField (w : Word) (i g : ℕ) : Word :=
  fieldAt (fieldAt (fieldAt (fieldAt w 0) 2) i) g

def dimensionRows (w : Word) := goodsField w + agentsField w + 1

def dimensionCols (w : Word) := agentsField w * goodsField w + 1

def writeA (zero one : Word) (negativeCap : Word → Word → Word) (w : Word) : Word :=
  let z := pairFst (pairFst w)
  tableA zero one (fun i g => negativeCap (fieldAt z 1) (valueField z i g))
    (goodsField z) (pairSnd (pairFst w)).length (pairSnd w).length

def writeB (zero one : Word) (readRat : Word → Word) (w : Word) : Word :=
  let z := pairFst w
  tableB zero one (readRat (fieldAt z 1)) (goodsField z) (pairSnd w).length

def writeC (zero one : Word) (w : Word) : Word :=
  if (pairSnd w).length = 0 then one else zero

theorem access (I : Inst) (T : ℚ) :
    agentsField (queryWord I T) = I.n ∧ goodsField (queryWord I T) = I.m ∧
    fieldAt (queryWord I T) 1 = ratBits T ∧
    ∀ (i : Fin I.n) (g : Fin I.m), valueField (queryWord I T) i g = ratBits (I.v i g) := by
  have h0 : fieldAt (queryWord I T) 0 = encode I :=
    fieldAt_pack [encode I, ratBits T] 0 (by simp)
  have h1 : fieldAt (queryWord I T) 1 = ratBits T :=
    fieldAt_pack [encode I, ratBits T] 1 (by simp)
  have hb : I.m + I.n ≤ (encode I).length + 1 := by
    have hs := support_bound I
    rw [one_mul] at hs
    change I.m + I.n ≤ bits I + 1
    by_contra! hn
    exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left hn (by decide))
  refine ⟨?_, ?_, h1, ?_⟩
  · unfold agentsField
    rw [h0]
    have he : fieldAt (encode I) 0 = natBits I.n := by
      unfold encode
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    rw [he, cappedNat_bits (by omega)]
  · unfold goodsField
    rw [h0]
    have he : fieldAt (encode I) 1 = natBits I.m := by
      unfold encode
      rw [fieldAt_pack _ _ (by simp)]
      rfl
    rw [he, cappedNat_bits (by omega)]
  · intro i g
    unfold valueField
    rw [h0]
    unfold encode
    rw [fieldAt_pack _ _ (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, fieldAt_tab]

theorem field_dimensions_fp : UnaryFn agentsField ∧ UnaryFn goodsField := by
  have hin : (fun w => fieldAt w 0) ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have hlen := (UnaryFn.length hin).add (UnaryFn.const 1)
  exact ⟨cappedNat_fp (fieldAt_fp hin (UnaryFn.const 0)) hlen,
    cappedNat_fp (fieldAt_fp hin (UnaryFn.const 1)) hlen⟩

theorem writeC_fp (zero one : Word) : writeC zero one ∈ FP := by
  exact (FPPred.eq UnaryFn.index (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP one) (constFn_mem_FP zero)

theorem dimensionRows_fp : UnaryFn dimensionRows := by
  exact (field_dimensions_fp.2.add field_dimensions_fp.1).add (UnaryFn.const 1)

theorem dimensionCols_fp : UnaryFn dimensionCols := by
  exact (field_dimensions_fp.1.mul field_dimensions_fp.2).add (UnaryFn.const 1)

theorem writeA_fp (zero one : Word) (f : Word → Word → Word)
    (hf : ∀ {x y : Word → Word}, x ∈ FP → y ∈ FP → (fun z => f (x z) (y z)) ∈ FP) :
    writeA zero one f ∈ FP := by
  have hz := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hi := UnaryFn.index.comp Cobham.fstBlock_mem_FP
  have hj := UnaryFn.index
  have hm := field_dimensions_fp.2.comp hz
  have hi' := hi.sub (UnaryFn.const 1)
  have hj' := hj.sub (UnaryFn.const 1)
  have hdiv := hj'.div hm
  have hmod := hj'.mod hm
  have hv := hf (fieldAt_fp hz (UnaryFn.const 1))
    (fieldAt_fp (fieldAt_fp (fieldAt_fp (fieldAt_fp hz (UnaryFn.const 0)) (UnaryFn.const 2)) hdiv) hmod)
  have h0 := constFn_mem_FP zero
  have h1 := constFn_mem_FP one
  have hj0 := FPPred.eq hj (UnaryFn.const 0)
  exact (FPPred.eq hi (UnaryFn.const 0)).ite_mem_FP (hj0.ite_mem_FP h1 h0)
    ((FPPred.lt hi' hm).ite_mem_FP
      (hj0.ite_mem_FP h0 ((FPPred.eq hmod hi').ite_mem_FP h1 h0))
      (hj0.ite_mem_FP h1 ((FPPred.eq hdiv (hi'.sub hm)).ite_mem_FP hv h0)))

theorem writeB_fp (zero one : Word) {f : Word → Word} (hf : f ∈ FP) :
    writeB zero one f ∈ FP := by
  have hm := field_dimensions_fp.2.comp Cobham.fstBlock_mem_FP
  have ht := mem_FP_comp (fieldAt_fp Cobham.fstBlock_mem_FP (UnaryFn.const 1)) hf
  exact (FPPred.eq UnaryFn.index (UnaryFn.const 0)).ite_mem_FP ht
    ((FPPred.lt (UnaryFn.index.sub (UnaryFn.const 1)) hm).ite_mem_FP
      (constFn_mem_FP one) (constFn_mem_FP zero))

/-- Correctness for any concrete rational word representation. -/
theorem writer_spec (I : Inst) (T : ℚ) (code : ℚ → Word)
    (read : Word → Word) (negative : Word → Word → Word)
    (hr : ∀ q, read (ratBits q) = code q)
    (hf : ∀ t v, negative (ratBits t) (ratBits v) = code (-min t v)) :
    let z := queryWord I T
    let child := fun w (j : ℕ) => pair w (List.replicate j true)
    dimensionRows z = I.m + I.n + 1 ∧ dimensionCols z = I.n * I.m + 1 ∧
    (∀ (i : Fin (I.m + I.n + 1)) (j : Fin (I.n * I.m + 1)),
      writeA (code 0) (code 1) negative (child (child z i) j) = code ((program I T).A i j)) ∧
    (∀ i : Fin (I.m + I.n + 1),
      writeB (code 0) (code 1) read (child z i) = code ((program I T).b i)) ∧
    ∀ j : Fin (I.n * I.m + 1), writeC (code 0) (code 1) (child z j) = code ((program I T).c j) := by
  obtain ⟨hn, hm, ht, hv⟩ := access I T
  have hf' (i : Fin I.n) (g : Fin I.m) :
      negative (ratBits T) (valueField (queryWord I T) i g) = code (-min T (I.v i g)) := by
    rw [hv, hf]
  obtain ⟨hA, hb, hc⟩ := table_entries I T code
    (fun i g => negative (ratBits T) (valueField (queryWord I T) i g)) hf'
  simp only [dimensionRows, dimensionCols, writeA, writeB, writeC, pairFst_pair,
    pairSnd_pair, List.length_replicate, ht, hr, hn, hm]
  exact ⟨trivial, trivial, hA, hb, hc⟩

end SantaClaus.Capped
