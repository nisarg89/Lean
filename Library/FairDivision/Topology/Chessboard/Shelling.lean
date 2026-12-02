import FairDivision.Topology.Chessboard.RookPacking
import FairDivision.Topology.Chessboard.ShellingOrder
import Mathlib.Data.List.Find
import Mathlib.Data.List.Nodup

namespace FairDivision.Topology.Chessboard.Shelling

open Finset OrderDual FairDivision.Topology.Chessboard.RookPacking FairDivision.Topology.Chessboard.ShellingOrder

variable {Row Col : Type*} [LinearOrder Row] [LinearOrder Col]

private theorem trace_lt_of_stage_lt {first : Row} {rows : List Row} {columns : Finset Col}
    {left right : Placement Row Col}
    (hkey : (stage first rows columns left).1 < (stage first rows columns right).1) :
    Earlier (first :: rows) columns left right := by
  exact List.Lex.rel hkey

omit [LinearOrder Row] in
private theorem stage_top' (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Placement Row Col) :
    ofColex (ofLex (stage first rows columns facet).1).1 = facet first ∩ columns := by
  by_cases hempty : facet first ∩ columns = ∅ <;> simp [stage, hempty]

omit [LinearOrder Row] in
private theorem firstRowEarlier_iff_colex {first : Row} {left right : Placement Row Col} :
    FirstRowEarlier first left right ↔ toColex (left first) < toColex (right first) := by
  rw [Finset.Colex.lt_iff_exists_filter_lt]
  constructor
  · rintro ⟨pivot, hnot, hmem, hagree⟩
    refine ⟨pivot, mem_sdiff.mpr ⟨hmem, hnot⟩, ?_⟩
    ext column
    by_cases hlt : pivot < column
    · simpa only [mem_filter, hlt, and_true] using hagree column hlt
    · simp [hlt]
  · rintro ⟨pivot, hpivot, hfilter⟩
    obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hpivot
    refine ⟨pivot, hnot, hmem, fun column hlt => ?_⟩
    simpa only [mem_filter, hlt, and_true] using
      (show column ∈ (left first).filter (pivot < ·) ↔
        column ∈ (right first).filter (pivot < ·) by rw [hfilter])

theorem earlier_of_first_row {first : Row} {rows : List Row} {columns : Finset Col}
    {left right : Placement Row Col} (hl : left first ⊆ columns) (hr : right first ⊆ columns)
    (hfirst : FirstRowEarlier first left right) : Earlier (first :: rows) columns left right := by
  apply trace_lt_of_stage_lt
  apply Prod.Lex.left
  change toColex (ofColex (ofLex (stage first rows columns left).1).1) <
    toColex (ofColex (ofLex (stage first rows columns right).1).1)
  rw [stage_top', stage_top', inter_eq_left.mpr hl, inter_eq_left.mpr hr]
  exact firstRowEarlier_iff_colex.mp hfirst

private theorem scanPrefix_lt_of_pivot (rows : List Row) (left right : Placement Row Col)
    (scan : List Col) (before : Col → Col → Prop) (pivot : Col)
    (hpivot : pivot ∈ scan) (hsort : scan.Pairwise before)
    (hprefix : ∀ column ∈ scan, before column pivot →
      (∃ row ∈ rows, column ∈ right row) ∧ ∀ row ∈ rows, column ∈ left row ↔ column ∈ right row)
    (hleft : Vacant left pivot) (hright : ∃ row ∈ rows, pivot ∈ right row) :
    (scanPrefix rows left scan).1 < (scanPrefix rows right scan).1 := by
  induction scan with
  | nil => simp at hpivot
  | cons head tail ih =>
    obtain ⟨hbefore, htail⟩ := List.pairwise_cons.mp hsort
    rcases List.mem_cons.mp hpivot with rfl | hmem
    · have hn : rows.find? (fun row => decide (pivot ∈ left row)) = none :=
        List.find?_eq_none.mpr (fun row _ h => hleft row (of_decide_eq_true h))
      obtain ⟨row, hm, hp⟩ := hright
      cases hfind : rows.find? (fun row => decide (pivot ∈ right row)) with
      | none => exact ((List.find?_eq_none.mp hfind) row hm (decide_eq_true hp)).elim
      | some owner =>
        simp only [scanPrefix, hn, hfind]
        exact List.Lex.nil
    · obtain ⟨⟨row, hm, hp⟩, hagree⟩ := hprefix head (by simp) (hbefore pivot hmem)
      have heq : rows.find? (fun row => decide (head ∈ left row)) =
          rows.find? (fun row => decide (head ∈ right row)) :=
        List.find?_congr (fun item hitem => by simp [hagree item hitem])
      cases hfind : rows.find? (fun row => decide (head ∈ right row)) with
      | none => exact ((List.find?_eq_none.mp hfind) row hm (decide_eq_true hp)).elim
      | some owner =>
        simp only [scanPrefix, heq.trans hfind, hfind]
        exact List.Lex.cons (ih hmem htail (fun col hc => hprefix col (List.mem_cons_of_mem _ hc)))

private theorem mem_scanColumns {top columns : Finset Col} {column : Col} :
    column ∈ scanColumns top columns ↔ column ∈ columns ∧ column ∉ top := by
  simp [scanColumns]

private theorem scanColumns_pairwise (top columns : Finset Col) :
    (scanColumns top columns).Pairwise (LacunaBefore top) := by
  have hle : (scanColumns top columns).Pairwise
      (fun left right => lacunaKey top left ≤ lacunaKey top right) := by
    unfold scanColumns
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun left right => decide (lacunaKey top left ≤ lacunaKey top right))
        (fun _ _ _ huv hvw => decide_eq_true ((of_decide_eq_true huv).trans (of_decide_eq_true hvw)))
        (fun left right => by rcases le_total (lacunaKey top left) (lacunaKey top right) with h | h <;> simp [h])
        (columns \ top).toList)
  have hn : (scanColumns top columns).Nodup := by
    exact (List.nodup_mergeSort).2 (nodup_toList _)
  refine List.Pairwise.imp_of_mem ?_ (hle.and hn)
  intro left right hl hr h
  have hlt := lt_of_le_of_ne h.1 (fun heq => h.2 (congrArg
    (fun key : Lex (ℕ × Colᵒᵈ) => ofDual (ofLex key).2) heq))
  exact ⟨(mem_scanColumns.mp hl).2, (mem_scanColumns.mp hr).2,
    (lacunaKey_lt_iff (mem_scanColumns.mp hl).2 (mem_scanColumns.mp hr).2).mp hlt⟩

theorem earlier_of_scan_vacancy {first : Row} {rows : List Row} {columns : Finset Col}
    {left right : Placement Row Col} (htop : left first = right first)
    (htopCols : right first ⊆ columns) (hne : right first ≠ ∅)
    (hcols : ∀ row, right row ⊆ columns)
    (hrows : ∀ row, row ∈ first :: rows ∨ right row = ∅)
    (hscan : ScanVacancyEarlier (LacunaBefore (right first)) left right) :
    Earlier (first :: rows) columns left right := by
  obtain ⟨pivot, hpref, hvac, owner, howner⟩ := hscan
  have hnot : pivot ∉ right first := by
    intro hp
    exact hvac first (htop ▸ hp)
  have tailOwner {column : Col} {row : Row} (hm : column ∈ right row)
      (hof : column ∉ right first) : row ∈ rows := by
    rcases hrows row with hr | hr
    · exact (List.mem_cons.mp hr).resolve_left (fun heq => hof (heq ▸ hm))
    · simp [hr] at hm
  have hkey := scanPrefix_lt_of_pivot rows left right (scanColumns (right first) columns)
    (LacunaBefore (right first)) pivot (mem_scanColumns.mpr ⟨hcols owner howner, hnot⟩)
    (scanColumns_pairwise _ _)
    (fun column _ hb => by
      obtain ⟨⟨row, hm⟩, hagree⟩ := hpref column hb
      exact ⟨⟨row, tailOwner hm hb.1, hm⟩, fun row _ => hagree row⟩)
    hvac ⟨owner, tailOwner howner hnot, howner⟩
  apply trace_lt_of_stage_lt
  simp only [stage, htop, inter_eq_left.mpr htopCols, ite_eq_right hne]
  exact Prod.Lex.right _ hkey

private theorem scan_disagreement (rows : List Row) (left right : Placement Row Col)
    (before : Col → Col → Prop) (hasymm : ∀ {a b}, before a b → ¬ before b a)
    (scan : List Col) (hsort : scan.Pairwise before)
    (hlt : (scanPrefix rows left scan).1 < (scanPrefix rows right scan).1) :
    ∃ pivot ∈ scan, ∃ owner,
      rows.find? (fun row => decide (pivot ∈ right row)) = some owner ∧
      rows.find? (fun row => decide (pivot ∈ left row)) ≠ some owner ∧
      ∀ column ∈ scan, before column pivot → ∃ r,
        rows.find? (fun row => decide (column ∈ right row)) = some r := by
  induction scan with
  | nil => exact (lt_irrefl _ hlt).elim
  | cons head tail ih =>
    obtain ⟨hbefore, htail⟩ := List.pairwise_cons.mp hsort
    cases hright : rows.find? (fun row => decide (head ∈ right row)) with
    | none =>
      simp only [scanPrefix, hright] at hlt
      exact (List.not_lex_nil hlt).elim
    | some owner =>
      by_cases hleft : rows.find? (fun row => decide (head ∈ left row)) = some owner
      · simp only [scanPrefix, hleft, hright] at hlt
        obtain ⟨pivot, hp, r, hr, hl, hpref⟩ := ih htail (List.lex_cons_iff.mp hlt)
        refine ⟨pivot, List.mem_cons_of_mem _ hp, r, hr, hl, ?_⟩
        intro column hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨owner, hright⟩
        · exact hpref column hm hc
      · refine ⟨head, List.mem_cons_self, owner, hright, hleft, ?_⟩
        intro column hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (hasymm hc hc).elim
        · exact (hasymm (hbefore column hm) hc).elim

def ShellingWitness (rows : List Row) (columns : Finset Col)
    (Valid : Placement Row Col → Prop) (left right : Placement Row Col) : Prop :=
  ∃ earlier row pivot, Valid earlier ∧ Earlier rows columns earlier right ∧ pivot ∈ right row ∧
    ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
      earlier r ∩ right r = if r = row then (right r).erase pivot else right r

theorem exchange_of_stage_lt [Fintype Row] [Fintype Col]
    {capacity : Row → ℕ} {first : Row} {rows : List Row} {left right : Placement Row Col}
    (hrows : ∀ row, row ∈ first :: rows)
    (hwidth : (∑ r, capacity r) + Fintype.card Row - 1 ≤ Fintype.card Col)
    (hleft : IsSaturated capacity left) (hright : IsSaturated capacity right)
    (hlt : (stage first rows univ left).1 < (stage first rows univ right).1) :
    ShellingWitness (first :: rows) univ (IsSaturated capacity) left right := by
  classical
  have htopLeft : ofColex (ofLex (stage first rows univ left).1).1 = left first := by
    simp [stage_top']
  have htopRight : ofColex (ofLex (stage first rows univ right).1).1 = right first := by
    simp [stage_top']
  have hboard : ∀ row, right row ⊆ (univ : Finset Col) := fun _ => subset_univ _
  have hcover : ∀ row, row ∈ first :: rows ∨ right row = ∅ := fun row => Or.inl (hrows row)
  rcases Prod.Lex.lt_iff.mp hlt with hfirst | ⟨htop, hscan⟩
  · have hfirst' : FirstRowEarlier first left right := firstRowEarlier_iff_colex.mpr (by
      rw [← htopLeft, ← htopRight]
      exact hfirst)
    obtain ⟨earlier, row, column, hmem, _, hear, horder, hinter⟩ :=
      exchange_at_first_row hwidth hleft hright hfirst'
    obtain ⟨pivot, _, hpivot, _⟩ := hfirst'
    refine ⟨earlier, row, column, hear, ?_, hmem, hinter⟩
    rcases horder with hfirst | ⟨htop, hscan⟩
    · exact earlier_of_first_row (subset_univ _) (subset_univ _) hfirst
    · exact earlier_of_scan_vacancy htop (hboard first) (ne_empty_of_mem hpivot) hboard hcover hscan
  · have heq : left first = right first := htopLeft.symm.trans
      ((congrArg ofColex htop).trans htopRight)
    have hn : right first ≠ ∅ := by
      intro hempty
      simp [stage, heq, hempty] at hscan
    let before := LacunaBefore (right first)
    have hasymm {a b : Col} (hab : before a b) : ¬ before b a := by
      intro hba
      exact lt_asymm ((lacunaKey_lt_iff hab.1 hab.2.1).mpr hab.2.2)
        ((lacunaKey_lt_iff hba.1 hba.2.1).mpr hba.2.2)
    have hscan' : (scanPrefix rows left (scanColumns (right first) univ)).1 <
        (scanPrefix rows right (scanColumns (right first) univ)).1 := by
      simpa only [stage, inter_univ, heq, ite_eq_right hn, ofLex_toLex] using hscan
    obtain ⟨pivot, hpivot, owner, howner, hnotOwner, hpref⟩ :=
      scan_disagreement rows left right before hasymm _ (scanColumns_pairwise _ _) hscan'
    have hmem := of_decide_eq_true
      (List.find?_some (p := fun row : Row => decide (pivot ∈ right row)) howner)
    have hpivotOff := (mem_scanColumns.mp hpivot).2
    have hrowNe : owner ≠ first := fun he => hpivotOff (he ▸ hmem)
    have hrowCount : 2 ≤ Fintype.card Row := calc
      2 = ({owner, first} : Finset Row).card := by simp [hrowNe]
      _ ≤ _ := card_le_univ _
    have hdecision : Vacant left pivot ∨ ∃ other, other ≠ owner ∧ pivot ∈ left other := by
      cases hf : rows.find? (fun row => decide (pivot ∈ left row)) with
      | none =>
        left
        intro row hm
        rcases List.mem_cons.mp (hrows row) with rfl | hr
        · exact hpivotOff (heq ▸ hm)
        · exact List.find?_eq_none.mp hf row hr (decide_eq_true hm)
      | some other =>
        exact Or.inr ⟨other, fun he => hnotOwner (he ▸ hf), of_decide_eq_true
          (List.find?_some (p := fun row : Row => decide (pivot ∈ left row)) hf)⟩
    have hprefix (column : Col) (hb : before column pivot) : ∃ row, column ∈ right row := by
      obtain ⟨row, hfind⟩ := hpref column (mem_scanColumns.mpr ⟨mem_univ _, hb.1⟩) hb
      exact ⟨row, of_decide_eq_true
        (List.find?_some (p := fun item : Row => decide (column ∈ right item)) hfind)⟩
    obtain ⟨earlier, hear, htop, hscan, hinter⟩ := exchange_at_lacuna_disagreement
      hrowCount hwidth hleft hright hmem hpivotOff hdecision hprefix
    exact ⟨earlier, owner, pivot, hear,
      earlier_of_scan_vacancy htop (hboard first) hn hboard hcover hscan, hmem, hinter⟩

omit [LinearOrder Row] in
private theorem scan_retained_subset (rows : List Row) (facet : Placement Row Col)
    (scan : List Col) : (scanPrefix rows facet scan).2 ⊆ scan := by
  induction scan with
  | nil => simp [scanPrefix]
  | cons head tail ih =>
    cases hfind : rows.find? (fun row => decide (head ∈ facet row)) <;>
      simp only [scanPrefix, hfind]
    · exact fun _ hmem => List.mem_cons_of_mem _ hmem
    · exact fun _ hmem => List.mem_cons_of_mem _ (ih hmem)

omit [LinearOrder Row] in
private theorem scan_local (rows : List Row) (scan : List Col)
    (left right : Placement Row Col) (hnodup : scan.Nodup)
    (hagree : ∀ column ∈ scan, column ∉ (scanPrefix rows right scan).2 →
      ∀ row ∈ rows, column ∈ left row ↔ column ∈ right row) :
    scanPrefix rows left scan = scanPrefix rows right scan := by
  induction scan with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hnodup
    cases hfind : rows.find? (fun row => decide (head ∈ right row)) with
    | none =>
      have hleft : rows.find? (fun row => decide (head ∈ left row)) = none := by
        rw [← hfind]
        exact List.find?_congr fun row hrow => by
          simp [hagree head (by simp) (by simpa [scanPrefix, hfind] using hhead) row hrow]
      simp [scanPrefix, hfind, hleft]
    | some owner =>
      have hout : head ∉ (scanPrefix rows right (head :: tail)).2 := by
        simp only [scanPrefix, hfind]
        exact fun hm => hhead (scan_retained_subset rows right tail hm)
      have hleft : rows.find? (fun row => decide (head ∈ left row)) = some owner := by
        rw [← hfind]
        exact List.find?_congr fun row hrow => by
          simp [hagree head (by simp) hout row hrow]
      have hrest := ih htail (fun column hmem hnot =>
        hagree column (List.mem_cons_of_mem _ hmem) (by simpa [scanPrefix, hfind] using hnot))
      simp [scanPrefix, hfind, hleft, hrest]

omit [LinearOrder Row] in
private theorem stage_retained_subset (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Placement Row Col) : (stage first rows columns facet).2 ⊆ columns := by
  by_cases hempty : facet first ∩ columns = ∅
  · simp [stage, hempty]
  · intro column hmem
    simp only [stage, ite_eq_right hempty, List.mem_toFinset] at hmem
    exact (mem_scanColumns.mp (scan_retained_subset _ _ _ hmem)).1

omit [LinearOrder Row] in
private theorem stage_local (first : Row) (rows : List Row) (columns : Finset Col)
    (left right : Placement Row Col)
    (hagree : ∀ row ∈ first :: rows, ∀ column ∈ columns,
      (row = first ∨ column ∉ (stage first rows columns right).2) →
      (column ∈ left row ↔ column ∈ right row)) :
    stage first rows columns left = stage first rows columns right := by
  have htop : left first ∩ columns = right first ∩ columns := by
    ext column
    by_cases hcol : column ∈ columns
    · simpa only [mem_inter, hcol, and_true] using
        hagree first (by simp) column hcol (Or.inl rfl)
    · simp [hcol]
  by_cases hempty : right first ∩ columns = ∅
  · simp [stage, htop, hempty]
  · simp only [stage, htop, ite_eq_right hempty]
    have hnodup : (scanColumns (right first ∩ columns) columns).Nodup :=
      List.nodup_mergeSort.mpr (nodup_toList _)
    rw [scan_local rows _ left right hnodup]
    intro column hmem hnot row hrow
    exact hagree row (List.mem_cons_of_mem _ hrow) column (mem_scanColumns.mp hmem).1
      (Or.inr (by simpa [stage, hempty] using hnot))

omit [LinearOrder Row] in
private theorem scan_key_agreement (rows : List Row) (scan : List Col)
    (left right : Placement Row Col)
    (hkey : (scanPrefix rows left scan).1 = (scanPrefix rows right scan).1) :
    (scanPrefix rows left scan).2 = (scanPrefix rows right scan).2 ∧
      ∀ column ∈ scan, column ∉ (scanPrefix rows right scan).2 →
        rows.find? (fun row => decide (column ∈ left row)) =
          rows.find? (fun row => decide (column ∈ right row)) := by
  induction scan with
  | nil => simp [scanPrefix]
  | cons head tail ih =>
    cases hleft : rows.find? (fun row => decide (head ∈ left row)) <;>
      cases hright : rows.find? (fun row => decide (head ∈ right row))
    · refine ⟨by simp [scanPrefix, hleft, hright], ?_⟩
      intro column hmem hout
      have hout' : column ∉ tail := by simpa [scanPrefix, hright] using hout
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hleft.trans hright.symm
      · exact (hout' hmem).elim
    · simp [scanPrefix, hleft, hright] at hkey
    · simp [scanPrefix, hleft, hright] at hkey
    · simp only [scanPrefix, hleft, hright, List.cons.injEq] at hkey
      have howner := congrArg (fun key : ScanKey Row Col => ofDual (ofLex key).1) hkey.1
      obtain ⟨hret, hagree⟩ := ih hkey.2
      refine ⟨by simpa [scanPrefix, hleft, hright] using hret, ?_⟩
      intro column hmem hout
      rcases List.mem_cons.mp hmem with rfl | hmem
      · rw [hleft, hright]
        exact congrArg some howner
      · exact hagree column hmem (by simpa [scanPrefix, hright] using hout)

omit [LinearOrder Row] in
private theorem member_iff_found (rows : List Row) (facet : Placement Row Col)
    (hdisj : ∀ {row other}, row ≠ other → Disjoint (facet row) (facet other))
    {row : Row} (hrow : row ∈ rows) (column : Col) :
    column ∈ facet row ↔ rows.find? (fun owner => decide (column ∈ facet owner)) = some row := by
  constructor
  · intro hmem
    cases hfind : rows.find? (fun owner => decide (column ∈ facet owner)) with
    | none => exact ((List.find?_eq_none.mp hfind) row hrow (decide_eq_true hmem)).elim
    | some owner =>
      apply congrArg some
      by_contra hne
      exact disjoint_left.mp (hdisj hne)
        (of_decide_eq_true (List.find?_some (p := fun item : Row => decide (column ∈ facet item)) hfind)) hmem
  · intro hfind
    exact of_decide_eq_true (List.find?_some (p := fun item : Row => decide (column ∈ facet item)) hfind)

omit [LinearOrder Row] in
private theorem stage_key_agreement (first : Row) (rows : List Row) (columns : Finset Col)
    (left right : Placement Row Col)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (hkey : (stage first rows columns left).1 = (stage first rows columns right).1) :
    (stage first rows columns left).2 = (stage first rows columns right).2 ∧
      ∀ row ∈ first :: rows, ∀ column ∈ columns,
        (row = first ∨ column ∉ (stage first rows columns right).2) →
        (column ∈ left row ↔ column ∈ right row) := by
  have htop : left first ∩ columns = right first ∩ columns := by
    simpa only [stage_top'] using congrArg (fun key => ofColex (ofLex key).1) hkey
  have hfirst (column : Col) (hcol : column ∈ columns) :
      column ∈ left first ↔ column ∈ right first := by
    simpa only [mem_inter, hcol, and_true] using (show column ∈ left first ∩ columns ↔
      column ∈ right first ∩ columns by rw [htop])
  by_cases hempty : right first ∩ columns = ∅
  · refine ⟨by simp [stage, htop, hempty], ?_⟩
    intro row _ column hcol hcase
    rcases hcase with rfl | hout
    · exact hfirst column hcol
    · exact (hout (by simpa [stage, hempty] using hcol)).elim
  · let scan := scanColumns (right first ∩ columns) columns
    have hpref : (scanPrefix rows left scan).1 = (scanPrefix rows right scan).1 := by
      simpa only [stage, htop, ite_eq_right hempty, ofLex_toLex, scan] using
        congrArg (fun key => (ofLex key).2) hkey
    obtain ⟨hret, hagree⟩ := scan_key_agreement rows scan left right hpref
    refine ⟨?_, ?_⟩
    · simpa only [stage, htop, ite_eq_right hempty, scan] using
      congrArg (fun cols : List Col => cols.toFinset) hret
    intro row hrow column hcol hcase
    by_cases heq : row = first
    · subst row
      exact hfirst column hcol
    · have htail := (List.mem_cons.mp hrow).resolve_left heq
      by_cases htopMem : column ∈ right first
      · exact iff_of_false
          (fun hm => disjoint_left.mp (hleft heq) hm ((hfirst column hcol).mpr htopMem))
          (fun hm => disjoint_left.mp (hright heq) hm htopMem)
      · have hscan : column ∈ scan := mem_scanColumns.mpr
          ⟨hcol, fun hm => htopMem (mem_inter.mp hm).1⟩
        have hout : column ∉ (scanPrefix rows right scan).2 := by
          simpa [stage, hempty, scan] using hcase.resolve_left heq
        rw [member_iff_found rows left hleft htail, member_iff_found rows right hright htail,
          hagree column hscan hout]

omit [LinearOrder Row] in
private theorem scan_vacancy_budget (rows : List Row) (facet : Placement Row Col)
    (occupied : Finset Col) (hoccupied : ∀ row, facet row ⊆ occupied) (scan : List Col) :
    (scan.toFinset \ occupied).card ≤ ((scanPrefix rows facet scan).2.toFinset \ occupied).card + 1 := by
  induction scan with
  | nil => simp [scanPrefix]
  | cons head tail ih =>
    cases hfind : rows.find? (fun row => decide (head ∈ facet row)) with
    | none =>
      simp only [scanPrefix, hfind]
      calc
        _ ≤ (insert head (tail.toFinset \ occupied)).card := card_le_card (by
          intro column hm
          obtain ⟨hscan, hout⟩ := mem_sdiff.mp hm
          rcases List.mem_cons.mp (List.mem_toFinset.mp hscan) with rfl | htail
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨List.mem_toFinset.mpr htail, hout⟩))
        _ ≤ _ := card_insert_le _ _
    | some owner =>
      have hhead : head ∈ occupied := hoccupied owner (of_decide_eq_true
        (List.find?_some (p := fun row : Row => decide (head ∈ facet row)) hfind))
      have heq : ((head :: tail).toFinset \ occupied) = (tail.toFinset \ occupied) := by
        ext column
        by_cases he : column = head
        · subst column
          simp [hhead]
        · simp [he]
      simpa only [scanPrefix, hfind, heq] using ih

omit [LinearOrder Row] in
private theorem stage_vacancy_budget (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Placement Row Col) (occupied : Finset Col) (hoccupied : ∀ row, facet row ⊆ occupied) :
    (columns \ occupied).card ≤ ((stage first rows columns facet).2 \ occupied).card + 1 := by
  by_cases hempty : facet first ∩ columns = ∅
  · simp only [stage, ite_eq_left hempty]
    omega
  · have heq : ((scanColumns (facet first ∩ columns) columns).toFinset \ occupied) =
        columns \ occupied := by
      ext column
      simp only [mem_sdiff, List.mem_toFinset, mem_scanColumns]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, fun ht => h.2 (hoccupied first (mem_inter.mp ht).1)⟩, h.2⟩⟩
    simpa only [stage, ite_eq_right hempty, heq] using
      scan_vacancy_budget rows facet occupied hoccupied (scanColumns (facet first ∩ columns) columns)

omit [LinearOrder Row] in
private theorem stage_first_absent (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Placement Row Col) : Disjoint (facet first) (stage first rows columns facet).2 := by
  rw [disjoint_left]
  intro column hrow hret
  by_cases hempty : facet first ∩ columns = ∅
  · have hm : column ∈ facet first ∩ columns := mem_inter.mpr
      ⟨hrow, stage_retained_subset first rows columns facet hret⟩
    simp [hempty] at hm
  · simp only [stage, ite_eq_right hempty, List.mem_toFinset] at hret
    obtain ⟨hcol, hout⟩ := mem_scanColumns.mp (scan_retained_subset _ _ _ hret)
    exact hout (mem_inter.mpr ⟨hrow, hcol⟩)

private def OnBoard (rows : List Row) (columns : Finset Col) (facet : Placement Row Col) : Prop :=
  ∀ row column, column ∈ facet row → column ∈ columns → row ∈ rows

private def BoardMove (rows : List Row) (columns : Finset Col)
    (left right : Placement Row Col) : Prop :=
  ∃ row ∈ rows, ∃ pivot ∈ right row ∩ columns, ∃ free ∈ columns,
    pivot ∉ left row ∧ Vacant right free ∧
      Earlier rows columns (moveRook right row pivot free) right

omit [LinearOrder Row] in
private theorem restrict_rows {first : Row} {rows : List Row} {columns : Finset Col}
    {facet : Placement Row Col} (hboard : OnBoard (first :: rows) columns facet) :
    OnBoard rows (stage first rows columns facet).2 facet := by
  intro row column hm hret
  rcases List.mem_cons.mp (hboard row column hm (stage_retained_subset _ _ _ _ hret)) with rfl | hr
  · exact (disjoint_left.mp (stage_first_absent _ _ _ _) hm hret).elim
  · exact hr

omit [LinearOrder Row] in
private theorem restrict_card_eq {columns retained left right : Finset Col}
    (hret : retained ⊆ columns) (hcard : (left ∩ columns).card = (right ∩ columns).card)
    (hagree : ∀ column ∈ columns, column ∉ retained → (column ∈ left ↔ column ∈ right)) :
    (left ∩ retained).card = (right ∩ retained).card := by
  have hclip (part : Finset Col) : (part ∩ columns).filter (· ∈ retained) = part ∩ retained := by
    ext column
    simp only [mem_filter, mem_inter]
    exact ⟨fun hm => ⟨hm.1.1, hm.2⟩, fun hm => ⟨⟨hm.1, hret hm.2⟩, hm.2⟩⟩
  have hfixed : (left ∩ columns).filter (· ∉ retained) =
      (right ∩ columns).filter (· ∉ retained) := by
    ext column
    simp only [mem_filter, mem_inter]
    exact ⟨fun hm => ⟨⟨(hagree column hm.1.2 hm.2).mp hm.1.1, hm.1.2⟩, hm.2⟩,
      fun hm => ⟨⟨(hagree column hm.1.2 hm.2).mpr hm.1.1, hm.1.2⟩, hm.2⟩⟩
  have hl := card_filter_add_card_filter_not (s := left ∩ columns) (· ∈ retained)
  have hr := card_filter_add_card_filter_not (s := right ∩ columns) (· ∈ retained)
  rw [hclip, hfixed] at hl
  rw [hclip] at hr
  omega

private theorem recursive_move {left right : Placement Row Col} (occupied : Finset Col)
    (hoccupied : ∀ col, col ∈ occupied ↔ ∃ row, col ∈ right row)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (hhead : ∀ first rows columns, (first :: rows).Nodup →
      OnBoard (first :: rows) columns left → OnBoard (first :: rows) columns right →
      (∀ row ∈ first :: rows, (left row ∩ columns).card = (right row ∩ columns).card) →
      rows.length ≤ (columns \ occupied).card →
      (stage first rows columns left).1 < (stage first rows columns right).1 →
      BoardMove (first :: rows) columns left right)
    (rows : List Row) (columns : Finset Col) (hnodup : rows.Nodup)
    (hboardL : OnBoard rows columns left) (hboardR : OnBoard rows columns right)
    (hcard : ∀ row ∈ rows, (left row ∩ columns).card = (right row ∩ columns).card)
    (hbudget : rows.length - 1 ≤ (columns \ occupied).card)
    (hlt : Earlier rows columns left right) : BoardMove rows columns left right := by
  induction rows generalizing columns with
  | nil => exact (lt_irrefl _ hlt).elim
  | cons first rows ih =>
    rcases lt_trichotomy (stage first rows columns left).1 (stage first rows columns right).1 with
      hstep | hkey | hrev
    · exact hhead first rows columns hnodup hboardL hboardR hcard (by simpa using hbudget) hstep
    · obtain ⟨hret, hagree⟩ := stage_key_agreement first rows columns left right hleft hright hkey
      let retained := (stage first rows columns right).2
      have habudget := stage_vacancy_budget first rows columns right occupied
        (fun row _ hm => (hoccupied _).mpr ⟨row, hm⟩)
      have hbudget' : rows.length - 1 ≤ (retained \ occupied).card := by
        simp only [List.length_cons, Nat.add_sub_cancel] at hbudget
        change (columns \ occupied).card ≤ (retained \ occupied).card + 1 at habudget
        omega
      have hlt' : Earlier rows retained left right := by
        simp only [Earlier, shellingTrace, hkey, hret] at hlt
        exact List.lex_cons_iff.mp hlt
      obtain ⟨row, hr, pivot, hp, free, hf, hnot, hfree, hmove⟩ := ih retained
        (List.nodup_cons.mp hnodup).2 (by simpa only [retained, ← hret] using restrict_rows hboardL)
        (restrict_rows hboardR)
        (fun row hr => restrict_card_eq (stage_retained_subset _ _ _ _) (hcard row (by simp [hr]))
          (fun col hc hout => hagree row (by simp [hr]) col hc (Or.inr hout))) hbudget' hlt'
      have hp' := mem_inter.mp hp
      have hfirst : row ≠ first := fun he => (List.nodup_cons.mp hnodup).1 (he ▸ hr)
      have hrestore := stage_local first rows columns (moveRook right row pivot free) right (by
        intro item _ col _ hcase
        rcases hcase with rfl | hout
        · simp [moveRook, Ne.symm hfirst]
        · have hpne : col ≠ pivot := fun he => hout (he.symm ▸ hp'.2)
          have hfne : col ≠ free := fun he => hout (he.symm ▸ hf)
          by_cases he : item = row <;> simp [moveRook, he, hpne, hfne])
      exact ⟨row, by simp [hr], pivot, mem_inter.mpr
        ⟨hp'.1, stage_retained_subset _ _ _ _ hp'.2⟩, free, stage_retained_subset _ _ _ _ hf,
        hnot, hfree, earlier_of_shared_stage hrestore rfl hmove⟩
    · exact (lt_asymm hlt (trace_lt_of_stage_lt hrev)).elim

private theorem lacuna_asymm {top : Finset Col} {left right : Col}
    (h : LacunaBefore top left right) : ¬ LacunaBefore top right left := by
  intro hrev
  exact lt_asymm ((lacunaKey_lt_iff h.1 h.2.1).mpr h.2.2)
    ((lacunaKey_lt_iff hrev.1 hrev.2.1).mpr hrev.2.2)

private theorem board_scan_move {left right : Placement Row Col}
    {first row : Row} {rows : List Row} {columns : Finset Col} {pivot free : Col}
    (hne : row ≠ first) (hrow : row ∈ rows)
    (hright : ∀ {item other}, item ≠ other → Disjoint (right item) (right other))
    (htop : right first ∩ columns ≠ ∅) (hpivot : pivot ∈ right row ∩ columns)
    (hnot : pivot ∉ left row) (hf : free ∈ columns) (hfree : Vacant right free)
    (hprefix : ∀ column ∈ columns, LacunaBefore (right first ∩ columns) column pivot →
      ∃ owner ∈ rows, column ∈ right owner) :
    BoardMove (first :: rows) columns left right := by
  let earlier := moveRook right row pivot free
  have hp := mem_inter.mp hpivot
  have hpOff : pivot ∉ right first ∩ columns := fun hm =>
    disjoint_left.mp (hright hne) hp.1 (mem_inter.mp hm).1
  have hpne : pivot ≠ free := fun he => hfree row (he ▸ hp.1)
  have hvac : Vacant earlier pivot := by
    intro item hm
    by_cases he : item = row
    · subst item
      simp [earlier, moveRook, hpne] at hm
    · exact disjoint_left.mp (hright he) (by simpa [earlier, moveRook, he] using hm) hp.1
  have hscan := scanPrefix_lt_of_pivot rows earlier right
    (scanColumns (right first ∩ columns) columns) (LacunaBefore (right first ∩ columns)) pivot
    (mem_scanColumns.mpr ⟨hp.2, hpOff⟩) (scanColumns_pairwise _ _)
    (fun column hc hb => by
      obtain ⟨owner, ho, hm⟩ := hprefix column (mem_scanColumns.mp hc).1 hb
      have hcf : column ≠ free := fun he => hfree owner (he ▸ hm)
      have hcp : column ≠ pivot := fun he => by
        subst column
        exact lacuna_asymm hb hb
      refine ⟨⟨owner, ho, hm⟩, fun r _ => ?_⟩
      by_cases he : r = row <;> simp [earlier, moveRook, he, hcf, hcp])
    hvac ⟨row, hrow, hp.1⟩
  refine ⟨row, by simp [hrow], pivot, hpivot, free, hf, hnot, hfree, ?_⟩
  apply trace_lt_of_stage_lt
  change (stage first rows columns earlier).1 < (stage first rows columns right).1
  have hearlier : earlier first = right first := by simp [earlier, moveRook, Ne.symm hne]
  simp only [stage, hearlier, ite_eq_right htop]
  exact Prod.Lex.right _ hscan

private theorem board_stage_move {left right : Placement Row Col} (occupied : Finset Col)
    (hoccupied : ∀ col, col ∈ occupied ↔ ∃ row, col ∈ right row)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (first : Row) (rows : List Row) (columns : Finset Col)
    (hboard : OnBoard (first :: rows) columns right)
    (hcard : (left first ∩ columns).card = (right first ∩ columns).card)
    (hbudget : rows.length ≤ (columns \ occupied).card)
    (hlt : (stage first rows columns left).1 < (stage first rows columns right).1) :
    BoardMove (first :: rows) columns left right := by
  classical
  let top := right first ∩ columns
  have hfreeOfRow {row : Row} (hr : row ∈ rows) : ∃ free ∈ columns, Vacant right free := by
    have hpos : 0 < rows.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hr)
    obtain ⟨free, hf⟩ := card_pos.mp (hpos.trans_le hbudget)
    obtain ⟨hc, ho⟩ := mem_sdiff.mp hf
    exact ⟨free, hc, fun item hm => ho ((hoccupied free).mpr ⟨item, hm⟩)⟩
  have htail {row : Row} {col : Col} (hm : col ∈ right row) (hc : col ∈ columns)
      (hout : col ∉ top) : row ∈ rows :=
    (List.mem_cons.mp (hboard row col hm hc)).resolve_left
      (fun he => hout (mem_inter.mpr ⟨he ▸ hm, hc⟩))
  rcases Prod.Lex.lt_iff.mp hlt with hfirst | ⟨htop, hscan⟩
  · have hcolex : toColex (left first ∩ columns) < toColex top := by
      simpa only [← stage_top' first rows columns left, ← stage_top' first rows columns right,
        toColex_ofColex, top] using hfirst
    have hp : FirstRowEarlier first (fun row => left row ∩ columns)
        (fun row => right row ∩ columns) := firstRowEarlier_iff_colex.mpr hcolex
    obtain ⟨pivot, hpnot, hpivot, hagree⟩ := hp
    have hpc := mem_inter.mp hpivot
    by_cases hlow : ∃ free ∈ columns, Vacant right free ∧ free < pivot
    · obtain ⟨free, hf, hfree, hfp⟩ := hlow
      refine ⟨first, by simp, pivot, hpivot, free, hf,
        fun hm => hpnot (mem_inter.mpr ⟨hm, hpc.2⟩), hfree, ?_⟩
      apply trace_lt_of_stage_lt
      apply Prod.Lex.left
      change toColex (ofColex (ofLex (stage first rows columns (moveRook right first pivot free)).1).1) <
        toColex (ofColex (ofLex (stage first rows columns right).1).1)
      rw [stage_top', stage_top']
      apply (firstRowEarlier_iff_colex (first := first)
        (left := fun row => moveRook right first pivot free row ∩ columns)
        (right := fun row => right row ∩ columns)).mp
      refine ⟨pivot, by simp [moveRook, ne_of_gt hfp], hpivot, ?_⟩
      intro col hc
      simp [moveRook, ne_of_gt hc, ne_of_gt (hfp.trans hc)]
    · have hmissing : ∃ col ∈ left first ∩ columns, col ∉ top := by
        by_contra hn
        have hsub : left first ∩ columns ⊆ top := fun col hm => by
          by_contra hout
          exact hn ⟨col, hm, hout⟩
        apply hpnot
        change pivot ∈ left first ∩ columns
        rw [eq_of_subset_of_card_le hsub hcard.ge]
        exact hpivot
      obtain ⟨missing, hml, hmr⟩ := hmissing
      have hmc := mem_inter.mp hml
      have hmp : missing < pivot := by
        rcases lt_trichotomy missing pivot with hm | hm | hm
        · exact hm
        · exact (hpnot (hm ▸ hml)).elim
        · exact (hmr ((hagree missing hm).mp hml)).elim
      have hused (col : Col) (hc : col ∈ columns) (hcp : col < pivot) :
          ∃ row, col ∈ right row := by
        by_contra hn
        exact hlow ⟨col, hc, fun item hm => hn ⟨item, hm⟩, hcp⟩
      obtain ⟨row, hr⟩ := hused missing hmc.2 hmp
      have hrne : row ≠ first := fun he => hmr (mem_inter.mpr ⟨he ▸ hr, hmc.2⟩)
      have hrTail := htail hr hmc.2 hmr
      obtain ⟨free, hf, hfree⟩ := hfreeOfRow hrTail
      apply board_scan_move hrne hrTail hright (ne_empty_of_mem hpivot)
        (mem_inter.mpr ⟨hr, hmc.2⟩)
        (fun hm => disjoint_left.mp (hleft hrne) hm hmc.1) hf hfree
      intro col hc hb
      have hused' : ∃ owner, col ∈ right owner := by
        by_contra hn
        have hvac : Vacant right col := fun item hm => hn ⟨item, hm⟩
        have hgt : pivot < col := lt_of_le_of_ne
          (le_of_not_gt (fun hc' => hlow ⟨col, hc, hvac, hc'⟩))
          (fun he => hvac first (he ▸ hpc.1))
        exact lacuna_asymm (show LacunaBefore top missing col from
          ⟨hmr, hb.1, Or.inl ⟨pivot, hpivot, hmp, hgt⟩⟩) hb
      obtain ⟨owner, ho⟩ := hused'
      exact ⟨owner, htail ho hc hb.1, ho⟩
  · have htopEq : left first ∩ columns = top := by
      simpa only [stage_top', top] using congrArg ofColex htop
    have hne : top ≠ ∅ := by
      intro hempty
      simp [stage, htopEq, top, hempty] at hscan
    have hscan' : (scanPrefix rows left (scanColumns top columns)).1 <
        (scanPrefix rows right (scanColumns top columns)).1 := by
      simpa only [stage, htopEq, ite_eq_right hne, ofLex_toLex, top] using hscan
    obtain ⟨pivot, hpivot, owner, howner, hnotOwner, hpref⟩ := scan_disagreement rows left right
      (LacunaBefore top) lacuna_asymm _ (scanColumns_pairwise _ _) hscan'
    have hrow := List.mem_of_find?_eq_some howner
    have hmem := (member_iff_found rows right hright hrow pivot).mpr howner
    have hcols := (mem_scanColumns.mp hpivot).1
    have hrowNe : owner ≠ first := fun he => (mem_scanColumns.mp hpivot).2
      (mem_inter.mpr ⟨he ▸ hmem, hcols⟩)
    obtain ⟨free, hf, hfree⟩ := hfreeOfRow hrow
    apply board_scan_move hrowNe hrow hright hne (mem_inter.mpr ⟨hmem, hcols⟩)
      (fun hm => hnotOwner ((member_iff_found rows left hleft hrow pivot).mp hm)) hf hfree
    intro col hc hb
    obtain ⟨row, hfind⟩ := hpref col (mem_scanColumns.mpr ⟨hc, hb.1⟩) hb
    have hm := List.mem_of_find?_eq_some hfind
    exact ⟨row, hm, (member_iff_found rows right hright hm col).mpr hfind⟩

theorem fixed_capacity_one_rook_criterion [Fintype Row] [Fintype Col]
    {capacity : Row → ℕ} {rows : List Row} {left right : Placement Row Col}
    (hnodup : rows.Nodup) (hrows : ∀ row, row ∈ rows)
    (hwidth : (∑ row, capacity row) + Fintype.card Row - 1 ≤ Fintype.card Col)
    (hleft : IsSaturated capacity left) (hright : IsSaturated capacity right)
    (hlt : Earlier rows univ left right) :
    ShellingWitness rows univ (IsSaturated capacity) left right := by
  classical
  let occupied := (univ : Finset Row).biUnion right
  have hoccupied (col : Col) : col ∈ occupied ↔ ∃ row, col ∈ right row := by
    simp [occupied]
  have hrowSet : rows.toFinset = (univ : Finset Row) := by
    ext row
    simp [hrows row]
  have hrowCount : rows.length = Fintype.card Row := by
    rw [← List.toFinset_card_of_nodup hnodup, hrowSet, card_univ]
  have hused : occupied.card ≤ ∑ row, capacity row := calc
    occupied.card ≤ ∑ row, (right row).card := card_biUnion_le
    _ = _ := by simp only [hright.1]
  have hpartition : ((univ : Finset Col) \ occupied).card + occupied.card = Fintype.card Col := by
    rw [card_sdiff_add_card_eq_card (subset_univ occupied), card_univ]
  have hbudget : rows.length - 1 ≤ ((univ : Finset Col) \ occupied).card := by omega
  obtain ⟨row, _, pivot, hpivot, free, _, hnot, hfree, hearlier⟩ :=
    recursive_move (left := left) (right := right) occupied hoccupied
      (fun hne => hleft.2 hne) (fun hne => hright.2 hne)
      (fun first tail columns _ _ hboard hc hb hs =>
        board_stage_move (left := left) (right := right) occupied hoccupied
          (fun hne => hleft.2 hne) (fun hne => hright.2 hne) first tail columns
          hboard (hc first (by simp)) hb hs)
      rows univ hnodup (fun row _ _ _ => hrows row) (fun row _ _ _ => hrows row)
      (fun row _ => by simp [hleft.1 row, hright.1 row]) hbudget hlt
  have hmem := (mem_inter.mp hpivot).1
  refine ⟨moveRook right row pivot free, row, pivot, moveRook_saturated hright hmem hfree,
    hearlier, hmem, ?_⟩
  intro item
  have hinter := moveRook_intersection (row := row) (old := pivot) hfree item
  refine ⟨?_, hinter⟩
  rw [hinter]
  intro col hcol
  obtain ⟨hl, hr⟩ := mem_inter.mp hcol
  split_ifs with he
  · subst item
    exact mem_erase.mpr ⟨fun heq => hnot (heq ▸ hl), hr⟩
  · exact hr


end FairDivision.Topology.Chessboard.Shelling
