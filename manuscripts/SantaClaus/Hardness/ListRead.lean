import SantaClaus.Hardness.ListMeter
import Algorithms.SC.RatioLog

/-! Parse bounded list instances and the ordinary and row-constrained Clique
inputs. The number of rows of an adjacency matrix pays for decoding the
vertex count. Normalization is applied before reading a large binary k. -/
noncomputable section
namespace SantaClaus.ListRead
open Complexity ListReader ListMeter
open scoped Classical

def Clean : Source → Prop
  | .sat _ => False
  | .clique g => g.k ≤ g.V+1
  | _ => True

def tag (w : Word) := cappedNat (fieldAt w 0) 5

def k (w : Word) :=
  let x := fieldAt w 1
  if tag w = 1 then cappedNat (fieldAt x 1) (packedCount (fieldAt x 2)+1)
  else if tag w = 5 then cappedNat x (packedCount (fieldAt w 2))
  else packedCount x

def V (w : Word) :=
  let x := fieldAt w 1
  if tag w = 1 then max 1 (packedCount (fieldAt x 2))
  else if tag w = 5 then packedCount (fieldAt w 2)
  else if tag w = 4 then 1
  else readWidth x (x.length+1)

def a (w : Word) := if tag w = 2 then 4 else 6

def Spec (s : Source) :=
  k s.bits = s.k ∧ V s.bits = s.V ∧ a s.bits = s.a


-- uses: cappedNat_fp fieldAt_fp
theorem tag_fp : UnaryFn tag := by
  exact cappedNat_fp (fieldAt_fp id_mem_FP (UnaryFn.const 0)) (UnaryFn.const 5)

-- uses: tag_fp fieldAt_fp packedCount_fp cappedNat_fp ListReader.width_fp
theorem params_fp : UnaryFn k ∧ UnaryFn V ∧ UnaryFn a := by
  have x := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have v := packedCount_fp.comp (fieldAt_fp x (UnaryFn.const 2))
  have n := packedCount_fp.comp (fieldAt_fp id_mem_FP (UnaryFn.const 2))
  have test (i : ℕ) := FPPred.eq tag_fp (UnaryFn.const i)
  have hk := cappedNat_fp (fieldAt_fp x (UnaryFn.const 1)) (v.add (UnaryFn.const 1))
  have hw := width_fp x ((UnaryFn.length x).add (UnaryFn.const 1))
  exact ⟨UnaryFn.ite (test 1) hk
    (UnaryFn.ite (test 5) (cappedNat_fp x n) (packedCount_fp.comp x)),
    UnaryFn.ite (test 1) ((UnaryFn.const 1).max v)
      (UnaryFn.ite (test 5) n (UnaryFn.ite (test 4) (UnaryFn.const 1) hw)),
    UnaryFn.ite (test 2) (UnaryFn.const 4) (UnaryFn.const 6)⟩

-- uses: fieldAt_pack cappedNat_bits
theorem triple {n : ℕ} (hn : n ≤ 5) (x y : Word) :
    let w := pack [natBits n,x,y]
    tag w = n ∧ fieldAt w 1 = x ∧ fieldAt w 2 = y := by
  simp (disch := simp) only [tag,fieldAt_pack,List.getElem_cons_zero,
    List.getElem_cons_succ,cappedNat_bits hn,and_self]

-- uses: packedCount_pack
theorem rows {n : ℕ} (e : Fin n → Fin n → Bool) :
    packedCount (tab fun i => List.ofFn (e i)) = n := by
  rw [tab,packedCount_pack,List.length_ofFn]

-- uses: triple rows fieldAt_pack cappedNat_bits
theorem clique (g : CliqueInput) (hg : g.k ≤ g.V+1) : Spec (.clique g) := by
  have ht : tag (Source.clique g).bits = 1 := by
    rw [tag,Source.bits,fieldAt_pack _ 0 (by simp)]
    exact cappedNat_bits (by decide : 1 ≤ 5)
  have hw : fieldAt (Source.clique g).bits 1 = cliqueBits g :=
    fieldAt_pack _ _ (by simp)
  have hr : packedCount (fieldAt (cliqueBits g) 2) = g.V := by
    rw [cliqueBits,fieldAt_pack _ 2 (by simp)]
    exact rows g.edge
  have hk : fieldAt (cliqueBits g) 1 = natBits g.k := by
    rw [cliqueBits,fieldAt_pack _ 1 (by simp)]
    rfl
  simp only [Spec,k,V,a,ht,hw,hr,hk,↓reduceIte,cappedNat_bits hg]
  exact ⟨rfl,rfl,rfl⟩

-- uses: triple rows cappedNat_bits
theorem grid (n : ℕ) (e : Fin (n*n) → Fin (n*n) → Bool) : Spec (.grid n e) := by
  obtain ⟨ht,hw,hr⟩ := triple (by decide : 5 ≤ 5) (natBits n) (tab fun i => List.ofFn (e i))
  have h : n ≤ n*n := by nlinarith
  simp only [Spec,Source.bits,k,V,a,ht,hw,hr,rows,cappedNat_bits h]
  exact ⟨rfl,rfl,rfl⟩

-- uses: triple ListReader.table_size ListMeter.read_width packedCount_pack grid clique
theorem exact_read {s : Source} (hs : Clean s) : Spec s := by
  cases s with
  | sat => exact hs.elim
  | clique g => exact clique g hs
  | grid n e => exact grid n e
  | xor rs u =>
    obtain ⟨ht,hw,_⟩ := triple (by decide : 2 ≤ 5) (table natBits rs) (natBits u)
    unfold table at ht hw
    simp only [Spec,Source.bits,k,V,a,ht,hw]
    exact ⟨table_size natBits rs,read_width natBits rs,rfl⟩
  | sum rs u =>
    obtain ⟨ht,hw,_⟩ := triple (by decide : 3 ≤ 5) (table Source.intWord rs) (Source.intWord u)
    unfold table at ht hw
    simp only [Spec,Source.bits,k,V,a,ht,hw]
    exact ⟨table_size Source.intWord rs,read_width Source.intWord rs,rfl⟩
  | subset xs u =>
    obtain ⟨ht,hw,_⟩ := triple (by decide : 4 ≤ 5) (pack (xs.map Source.intWord)) (Source.intWord u)
    simp only [Spec,Source.bits,k,V,a,ht,hw,packedCount_pack,List.length_map]
    exact ⟨rfl,rfl,rfl⟩

end SantaClaus.ListRead
