import SantaClaus.Hardness.CellProgram
import SantaClaus.Hardness.GroupingCore

/-! The common signed cell compiler, with an immediate negative result if
an integer summand list is empty. Each subset item offers zero or itself. -/
noncomputable section
namespace SantaClaus.IntegerProgram
open Complexity ListRows ListReader LocalProgram GroupingCore
open scoped Classical

def output (B : ℕ) (sub : Bool) (w u : Word) (t H y : ℕ) :=
  if sub = true ∨ ready w then
    emit (CellProgram.tests (plan B sub w t H y) sub w u y)
  else []

section
variable {p : ListPlan} {u : ℤ} {y : ℕ}

-- uses: ListReader.plan_fp ListReader.ready_fp LocalProgram.Ready.emit_fp CellProgram.tests_ready
theorem output_fp (B : ℕ) (sub : Bool) {w u : Word → Word} {t H y : Word → ℕ}
    (hw : w ∈ FP) (hu : u ∈ FP) (ht : UnaryFn t) (hH : UnaryFn H) (hy : UnaryFn y) :
    (fun z => output B sub (w z) (u z) (t z) (H z) (y z)) ∈ FP := by
  have hs := CellProgram.tests_ready (plan_fp B sub hw ht hH hy) sub hw hu hy
  exact ((FPPred.const (sub = true)).or (ready_fp hw)).ite_mem_FP hs.emit_fp (constFn_mem_FP _)

-- uses: CellProgram.correct
theorem reduce (s : Source) (ha : s.a = 6) (h : p.Valid) (hy : 2^p.H ≤ y)
    {w : Word} {sub : Bool} {f : ListCells.Values} (he : CellProgram.Exact p sub w f)
    (hf : ∀ i < p.k, ∀ j < 2^p.q, (f i j).natAbs ≤ p.magnitude)
    (hu : u.natAbs ≤ p.magnitude) (hs : ListCells.choices p f u ↔ s.yes) :
    Prepared s p.t p.H (emit (CellProgram.tests p sub w (Source.intWord u) y)) := by
  rcases CellProgram.correct h hy he hf hu with ⟨hz,hn⟩|⟨x,hx,hv,he',hd,hk,hg⟩
  · exact Or.inl ⟨hz,mt hs.mpr hn⟩
  · refine Or.inr ⟨x,hx,hv,he',?_,hg.trans hs⟩
    rw [ha,hd,hk,← pow_two,← pow_mul]

-- uses: reduce ListRows.sum_iff ListRows.sum_bounds ListRows.available_of_mem ListReader.table_size ListReader.width_eq ListReader.ready_iff ListReader.entry_eq ListPlan.Valid.padding
theorem sum_correct {rs : List (List ℤ)} (h : p.Valid) (hk : p.k = rs.length)
    (hw : p.V = width rs) (hy : 2^p.H ≤ y) (hb : (Source.sum rs u).bounded p.B) :
    Prepared (.sum rs u) p.t p.H
      (output p.B false (table Source.intWord rs) (Source.intWord u) p.t p.H y) := by
  rw [output]
  by_cases hr : available rs
  · rw [ite_eq_left (Or.inr ((ready_iff Source.intWord rs).mpr hr))]
    have hp : plan p.B false (table Source.intWord rs) p.t p.H y = p := by
      have hv : width rs ≤ y := hw.ge.trans (h.padding.2.2.1.trans hy)
      simp only [plan,table_size,width_eq _ _ hv,Bool.false_eq_true,↓reduceIte,← hk,← hw]
    rw [hp]
    obtain ⟨hf,hu⟩ := sum_bounds h hr hk hw hb
    refine reduce _ rfl h hy ?_ hf hu (sum_iff hr hk hw)
    intro i hi j
    exact entry_eq Source.intWord rs hr ⟨i,hi.trans_eq hk⟩ j
  · refine Or.inl ⟨ite_eq_right ?_,?_⟩
    · simpa only [ready_iff,Bool.false_eq_true,false_or] using hr
    · rintro ⟨_,hf,_⟩
      exact hr (available_of_mem hf)

-- uses: reduce ListRows.subset_iff ListRows.subset_bounds ListReader.item_eq packedCount_pack
theorem subset_correct {xs : List ℤ} (h : p.Valid) (hk : p.k = xs.length)
    (hw : p.V = 1) (hy : 2^p.H ≤ y) (hb : (Source.subset xs u).bounded p.B) :
    Prepared (.subset xs u) p.t p.H
      (output p.B true (pack (xs.map Source.intWord)) (Source.intWord u) p.t p.H y) := by
  rw [output,ite_eq_left (Or.inl rfl)]
  have hp : plan p.B true (pack (xs.map Source.intWord)) p.t p.H y = p := by
    simp only [plan,packedCount_pack,List.length_map,↓reduceIte,← hk,← hw]
  rw [hp]
  obtain ⟨hf,hu⟩ := subset_bounds h hk hw hb
  refine reduce _ rfl h hy ?_ hf hu (subset_iff hk)
  intro i hi j
  exact item_eq xs ⟨i,hi.trans_eq hk⟩ j

end
end SantaClaus.IntegerProgram
