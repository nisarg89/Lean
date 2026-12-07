import Mathlib.Data.List.GetD
import Lax109476Proofs.WordDecoding
import Mathlib.Tactic

/-! Exact slices of literal fixed-width records. These are word-list codec
identities, independent of any numerical algorithm or machine semantics. -/

set_option autoImplicit false

namespace FairDivision.Optimization.FixedBlockWordSlices

variable {α β : Type}

theorem flatMap_length (xs : List α) (f : α → List β) (width : ℕ)
    (h : ∀ x ∈ xs,(f x).length=width) : (xs.flatMap f).length=width*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      rw [h x (by simp),ih (by intro y hy; exact h y (by simp [hy]))]
      simp only [Nat.mul_succ,Nat.add_comm]

theorem flatMap_slice (xs : List α) (f : α → List β) (width : ℕ)
    (h : ∀ x ∈ xs,(f x).length=width) (i : Fin xs.length) :
    ((xs.flatMap f).drop (width*i.val)).take width=f xs[i] := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
      have hHead : (f x).length=width:=h x (by simp)
      have hTail : ∀y∈xs,(f y).length=width:=by
        intro y hy
        exact h y (by simp [hy])
      refine Fin.cases ?_ (fun j=>?_) i
      · change ((f x++xs.flatMap f).drop (width*0)).take width=f x
        simp only [Nat.mul_zero,List.drop_zero]
        rw [←hHead,List.take_left]
      · have hIndex : width*(j.val+1)=(f x).length+width*j.val := by
          rw [hHead]
          ring
        have hDrop : (f x).drop ((f x).length+width*j.val)=[] :=
          List.drop_eq_nil_of_le (Nat.le_add_right _ _)
        simpa only [List.flatMap_cons,Fin.val_succ,hIndex,List.drop_append,hDrop,
          Nat.add_sub_cancel_left,List.nil_append,Fin.getElem_fin,List.getElem_cons_succ] using ih hTail j

theorem flatMap_field [Inhabited β] (xs : List α) (f : α → List β) (width : ℕ)
    (h : ∀ x ∈ xs,(f x).length=width) (i : Fin xs.length) (j : Fin width) :
    (xs.flatMap f).getD (width*i.val+j.val) default=(f xs[i]).getD j.val default := by
  have hSlice:=congrArg (fun ys : List β=>ys.getD j.val default) (flatMap_slice xs f width h i)
  change (((xs.flatMap f).drop (width*i.val)).take width)[j.val]?.getD default=
    (f xs[i])[j.val]?.getD default at hSlice
  rw [List.getElem?_take_of_lt j.isLt,List.getElem?_drop] at hSlice
  simpa only [List.getD_eq_getElem?_getD,Nat.add_comm] using hSlice

theorem vector_slice {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    ((Lax109476.RationalEncoding.encodeVector x).drop (3*i.val)).take 3=
      Lax109476.RationalEncoding.encodeRational (x i) := by
  simpa [Lax109476.RationalEncoding.encodeVector] using
    flatMap_slice (List.ofFn x) Lax109476.RationalEncoding.encodeRational 3
      (by intro q h; simp [Lax109476.RationalEncoding.encodeRational])
      (Fin.cast (by simp) i)

theorem rows_slice {n m : ℕ} (v : Fin n → Fin m → ℚ) (i : Fin n) (g : Fin m) :
    ((Lax109476Proofs.WordDecoding.encodeRows v).drop (3*(m*i.val+g.val))).take 3=
      Lax109476.RationalEncoding.encodeRational (v i g) := by
  have hRow:=flatMap_slice (List.ofFn (fun i=>Lax109476.RationalEncoding.encodeVector (v i)))
    id (3*m) (by intro xs h; rcases List.mem_ofFn.mp h with ⟨i,rfl⟩; exact
      Lax109476Proofs.WordDecoding.encodeVector_length m (v i)) (Fin.cast (by simp) i)
  have hRow' : ((Lax109476Proofs.WordDecoding.encodeRows v).drop ((3*m)*i.val)).take (3*m)=
      Lax109476.RationalEncoding.encodeVector (v i) := by
    simpa [Lax109476Proofs.WordDecoding.encodeRows,List.flatMap_id] using hRow
  have hSlice:=vector_slice (v i) g
  have hg : 3*g.val+3≤3*m:=by omega
  have hRemain : 3≤3*m-3*g.val:=by omega
  have h:=congrArg (fun xs : List ℕ=>(xs.drop (3*g.val)).take 3) hRow'
  simpa [Lax109476Proofs.WordDecoding.encodeRows,List.flatMap_id,List.drop_take,
    List.take_take,List.drop_drop,Nat.mul_add,Nat.mul_assoc,hg,hRemain,Nat.min_eq_left,Nat.min_eq_right,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h.trans hSlice

/-- A fixed block remains unchanged when placed between literal prefixes and
suffixes; no assumption about the padding or suffix is needed. -/
theorem append_slice («prefix» middle suffix : List β) (start width : ℕ)
    (h : start+width≤middle.length) :
    (((«prefix»++middle++suffix).drop («prefix».length+start)).take width)=
      ((middle.drop start).take width) := by
  have hDrop : («prefix»++middle++suffix).drop («prefix».length+start)=
      (middle++suffix).drop start := by
    rw [List.append_assoc,List.drop_append]
    simp only [List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.nil_append]
  rw [hDrop,List.drop_append]
  exact List.take_append_of_le_length (by rw [List.length_drop]; omega)

end FairDivision.Optimization.FixedBlockWordSlices
