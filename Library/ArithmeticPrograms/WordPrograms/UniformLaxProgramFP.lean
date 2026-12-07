import ArithmeticPrograms.WordPrograms.BoundedLaxFieldsFP
import Lax109476.RationalEncoding

/-! Uniform row-major serialization of variable-dimensional rational LPs on binary input. -/
set_option autoImplicit false
namespace FairDivision.Optimization.UniformLaxProgramFP
open Complexity Complexity.Tactic.PolyTime BooleanWordCodecsTM2 BoundedLaxFieldsFP
open Lax759944.BinaryWordEncoding Lax109476.RationalEncoding Lax109476.LinearProgram

abbrev W := List Bool
def chunk (xs : List ℕ) : W := encodeSymbols (encode xs)
def child (z : W) (i : ℕ) := pair z (List.replicate i true)
def emit (count : W → ℕ) (entry : W → W) (z : W) : W :=
  (List.range (count z)).flatMap fun i => entry (child z i)
def table (rows cols : W → ℕ) (A b c : W → W) (z : W) :=
  field (rows z) ++ field (cols z) ++ emit rows (emit (fun y => cols (pairFst y)) A) z ++
    emit rows b z ++ emit cols c z

theorem emit_fp {count : W → ℕ} {entry : W → W} (hc : UnaryFn count) (he : entry ∈ FP) :
    emit count entry ∈ FP := by
  unfold emit child
  simpa only [List.length_replicate] using flatMap_range_mem_FP he hc.mem_FP

theorem table_fp {rows cols : W → ℕ} {A b c : W → W} (hr : UnaryFn rows)
    (hc : UnaryFn cols) (hA : A ∈ FP) (hb : b ∈ FP) (hcost : c ∈ FP) :
    table rows cols A b c ∈ FP := by
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (field_fp hr) (field_fp hc))
    (emit_fp hr (emit_fp (hc.comp Cobham.fstBlock_mem_FP) hA)))
    (emit_fp hr hb)) (emit_fp hc hcost)

private theorem chunk_flat (xs : List (List ℕ)) :
    xs.flatMap chunk = chunk xs.flatten := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.flatMap_cons, List.flatten_cons, ih]
    simp [chunk,encodeSymbols,encode,List.flatMap_append]

private theorem gather (z : W) (k : ℕ) (f : W → W) (v : Fin k → List ℕ)
    (h : ∀ i, f (child z i.val) = chunk (v i)) :
    (List.range k).flatMap (fun i => f (child z i)) = chunk (List.ofFn v).flatten := by
  rw [←chunk_flat]
  change ((List.range k).map (fun i => f (child z i))).flatten =
    ((List.ofFn v).map chunk).flatten
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hk : i < k := by simpa using hi
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact h ⟨i,hk⟩

theorem table_agrees (rows cols : W → ℕ) (A b c : W → W) (z : W) {m n : ℕ}
    (P : Program ℚ m n) (hr : rows z=m) (hc : cols z=n)
    (hA : ∀ (i : Fin m) (j : Fin n), A (child (child z i) j)=chunk (encodeRational (P.A i j)))
    (hb : ∀ i : Fin m, b (child z i)=chunk (encodeRational (P.b i)))
    (hcost : ∀ j : Fin n, c (child z j)=chunk (encodeRational (P.c j))) :
    table rows cols A b c z=chunk (encodeProgram P)  := by
  have vec {d : ℕ} (w : W) (f : W → W) (u : Fin d → ℚ)
      (h : ∀ i, f (child w i.val)=chunk (encodeRational (u i))) :
      (List.range d).flatMap (fun i => f (child w i))=chunk (encodeVector u) := by
    simpa only [encodeVector, List.flatMap_def, List.map_ofFn, Function.comp_def] using gather w d f _ h
  have one (i : Fin m) : emit (fun y => cols (pairFst y)) A (child z i.val)=chunk (encodeVector (P.A i)) := by
    simpa only [emit,child,pairFst_pair,hc] using vec (child z i.val) A (P.A i) (hA i)
  have allRows := gather z m (emit (fun y => cols (pairFst y)) A) (fun i => encodeVector (P.A i)) one
  have hbody : (List.ofFn (fun i => encodeVector (P.A i))).flatten =
      (List.ofFn (fun i => List.ofFn (P.A i))).flatten.flatMap encodeRational := by
    have stack (xs : List (List ℚ)) : (xs.map (List.flatMap encodeRational)).flatten =
        xs.flatten.flatMap encodeRational := by
      induction xs with
      | nil => rfl
      | cons u us ih => simp only [List.map_cons,List.flatten_cons,List.flatMap_append,ih]
    simpa only [List.map_ofFn, Function.comp_def, encodeVector] using stack (List.ofFn (fun i => List.ofFn (P.A i)))
  rw [hbody] at allRows
  unfold table
  simp only [emit,hr,hc] at *
  rw [allRows,vec z b P.b hb,vec z c P.c hcost]
  simp [chunk,field,encodeProgram,encodeSymbols,encode,List.flatMap_append,List.append_assoc]

end FairDivision.Optimization.UniformLaxProgramFP
