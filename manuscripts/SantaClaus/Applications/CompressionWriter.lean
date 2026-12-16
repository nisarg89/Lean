import SantaClaus.Applications.CompressionBinary
import SantaClaus.Applications.CompressionAttempts
import SantaClaus.Applications.CompressionSigned
import Algorithms.SC.FiniteFieldElimination

/-! Polynomial-time assembly of every lift and exact verification of
a recovered witness on the original words. -/
noncomputable section
namespace SantaClaus.Compression
open Complexity ExchangeTree.Writer
open FairDivision.Optimization.UniformLaxProgramFP (child)
open scoped Classical

def shorter (r : Raw) (seed v : Word) (j : ℕ) :=
  if r.tag = 2 then natBits (shrink (matrix r.d (r.budget+4) seed) (Nat.fromBitsLE v))
  else Source.intWord (lift (signed v) (modulus seed) j)

def cells (r : Raw) (seed w : Word) :=
  FFE.fields r.k fun i => FFE.fields (2^r.q) fun j => shorter r seed (r.selected w i j) 0

-- uses: FFE.fields_tab
theorem query_bits (r : Raw) (seed w : Word) (j : ℕ) :
    (r.query seed w j).bits =
      pack [if r.tag = 2 then natBits 2 else natBits 3, cells r seed w, shorter r seed r.target j] := by
  by_cases h : r.tag = 2 <;>
    simp only [Raw.query,h,↓reduceIte,intQuery,xorQuery,Source.bits,cells,FFE.fields_tab,
      rows,tab,List.map_ofFn,Function.comp_def,shorter,Raw.selected,Raw.integers,Raw.naturals,
      masked,lift,Nat.cast_zero,zero_mul,add_zero]

variable {x v seed w : Word → Word} {j : Word → ℕ}

-- uses: read_natural natural_bits read_lift emit_integer compressed_fp compressed_eq budget_fp d_fp tag_fp
theorem shorter_fp (hx : x ∈ FP) (hs : seed ∈ FP) (hv : v ∈ FP) (hj : UnaryFn j) :
    (fun z => shorter (read (x z)) (seed z) (v z) (j z)) ∈ FP := by
  have hp : W id (fun z => compressed (v z) (seed z) (read (x z)).d
      ((read (x z)).budget+4)) :=
    ⟨_,compressed_fp hv hs (d_fp hx) ((budget_fp hx).add (UnaryFn.const 4)),fun _ => rfl⟩
  obtain ⟨_,hu,he⟩ := natural_bits (read_natural hp)
  have hm : Q id fun z => (modulus (seed z):ℚ) := by
    have hh : W id seed := ⟨_,hs,fun _ => rfl⟩
    apply ((read_natural hh).add (Q.const 1)).congr
    intro z
    simp [modulus]
  obtain ⟨_,ht,hh⟩ := emit_integer (read_lift (x:=v) (j:=j)
    ⟨_,hv,fun _ => rfl⟩ hm ⟨_,hj,fun _ => rfl⟩)
  apply mem_FP_of_eq ((FPPred.eq (tag_fp hx) (UnaryFn.const 2)).ite_mem_FP hu ht)
  intro z
  simp only [id_eq] at he hh
  simp only [he,hh,shorter,compressed_eq]

-- uses: k_fp selected_fp read_integer ExchangeTree.Writer.Q.sum recovered
theorem signed_check (hx : x ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => value (read (x z)).integers
      (recover (read (x z)).k (read (x z)).q (w z)) = signed (read (x z)).target) := by
  let f := fun z => (read (x z)).k
  have hq : N id f := ⟨_,k_fp hx,fun _ => rfl⟩
  have hv : W (ask id f) (fun u =>
      (read (x u.1)).selected (w u.1) u.2.val 0) := by
    refine ⟨_,selected_fp (mem_FP_comp pairFst_mem_FP hx) (mem_FP_comp pairFst_mem_FP hw)
      UnaryFn.index (UnaryFn.const 0),?_⟩
    intro u
    simp only [ask,child,id_eq,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  have hs := Q.sum hq (fun z i => (signed ((read (x z)).selected (w z) i.val 0):ℚ))
    (read_integer hv)
  have ht : W id (fun z => (read (x z)).target) :=
    ⟨_,fieldAt_fp hx (UnaryFn.const 2),fun _ => rfl⟩
  have hu := read_integer ht
  obtain ⟨_,hp,he⟩ := (hs.le hu).and (hu.le hs)
  refine hp.of_iff fun z => (he z).trans ?_
  dsimp only
  rw [← le_antisymm_iff]
  simp only [f,Raw.selected,recovered (read (x z)).k,← Int.cast_sum,Int.cast_inj,value,Raw.integers]

-- uses: tag_fp parity_fp signed_check
theorem certify_fp (hx : x ∈ FP) (hw : w ∈ FP) :
    FPPred (fun z => certify (read (x z)) (w z)) := by
  have ht := FPPred.eq (tag_fp hx) (UnaryFn.const 2)
  refine ((ht.and (parity_fp hx hw)).or (ht.not.and (signed_check hx hw))).of_iff fun z => ?_
  by_cases h : (read (x z)).tag = 2 <;> simp only [certify,Raw.accepts,h,↓reduceIte] <;> tauto

-- uses: shorter_fp selected_fp k_fp columns_fp FFE.fields_fp
theorem cells_fp (hx : x ∈ FP) (hs : seed ∈ FP) (hw : w ∈ FP) :
    (fun z => cells (read (x z)) (seed z) (w z)) ∈ FP := by
  unfold cells
  apply FFE.fields_fp (k_fp hx)
  apply FFE.fields_fp (columns_fp hx).lift
  have h := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hx)
  have hs' := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hs)
  have hw' := mem_FP_comp pairFst_mem_FP (mem_FP_comp pairFst_mem_FP hw)
  have hv := selected_fp h hw' UnaryFn.index.lift UnaryFn.index
  exact shorter_fp h hs' hv (UnaryFn.const 0)

-- uses: shorter_fp tag_fp query_bits cells_fp frame_fp fieldAt_fp
theorem query_fp (hx : x ∈ FP) (hs : seed ∈ FP) (hw : w ∈ FP) (hj : UnaryFn j) :
    (fun z => ((read (x z)).query (seed z) (w z) (j z)).bits) ∈ FP := by
  have ht := (FPPred.eq (tag_fp hx) (UnaryFn.const 2)).ite_mem_FP
    (constFn_mem_FP (natBits 2)) (constFn_mem_FP (natBits 3))
  have hv := shorter_fp hx hs (fieldAt_fp hx (UnaryFn.const 2)) hj
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP (frame_fp ht)
    (Cobham.appendFn_mem_FP (frame_fp (cells_fp hx hs hw))
      (Cobham.appendFn_mem_FP (frame_fp hv) (constFn_mem_FP []))))
  intro z
  rw [query_bits]
  rfl

end SantaClaus.Compression
