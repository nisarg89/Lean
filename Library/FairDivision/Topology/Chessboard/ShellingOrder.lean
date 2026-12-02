import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic

namespace FairDivision.Topology.Chessboard.ShellingOrder

open Finset OrderDual

variable {Col : Type*} [LinearOrder Col]

def lacunaKey (top : Finset Col) (column : Col) : Lex (ℕ × Colᵒᵈ) :=
  toLex ((top.filter (· < column)).card, toDual column)

theorem lacunaKey_lt_iff {top : Finset Col} {left right : Col}
    (hleft : left ∉ top) (hright : right ∉ top) :
    lacunaKey top left < lacunaKey top right ↔
      (∃ separator ∈ top, left < separator ∧ separator < right) ∨
        (right < left ∧ ¬ ∃ separator ∈ top, right < separator ∧ separator < left) := by
  have hsubset {lower upper : Col} (hle : lower ≤ upper) :
      top.filter (· < lower) ⊆ top.filter (· < upper) := by
    intro column hmem
    obtain ⟨htop, hlt⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨htop, hlt.trans_le hle⟩
  have hcount {lower upper : Col} (hle : lower ≤ upper) (hnot : lower ∉ top) :
      (top.filter (· < lower)).card < (top.filter (· < upper)).card ↔
        ∃ separator ∈ top, lower < separator ∧ separator < upper := by
    constructor
    · intro h
      obtain ⟨column, hu, hl⟩ := (ssubset_iff_of_subset (hsubset hle)).mp
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset hle, fun heq => by rw [heq] at h; exact lt_irrefl _ h⟩)
      obtain ⟨htop, hcolumn⟩ := mem_filter.mp hu
      exact ⟨column, htop, lt_of_le_of_ne (le_of_not_gt (fun hlt =>
        hl (mem_filter.mpr ⟨htop, hlt⟩))) (fun heq => hnot (heq.symm ▸ htop)), hcolumn⟩
    · rintro ⟨separator, htop, hlo, hhi⟩
      exact card_lt_card ((ssubset_iff_of_subset (hsubset hle)).mpr
        ⟨separator, mem_filter.mpr ⟨htop, hhi⟩, fun hm => (not_lt_of_ge hlo.le) (mem_filter.mp hm).2⟩)
  rw [lacunaKey, lacunaKey, Prod.Lex.lt_iff]
  change (_ < _ ∨ _ = _ ∧ right < left) ↔ _
  rcases lt_trichotomy left right with hlt | rfl | hgt
  · simp [not_lt_of_gt hlt, hcount hlt.le hleft]
  · simp
    exact fun _ _ hlt => hlt.le
  · have hle := card_le_card (hsubset hgt.le)
    have heq : (top.filter (· < left)).card = (top.filter (· < right)).card ↔
        ¬ ∃ separator ∈ top, right < separator ∧ separator < left := by
      rw [← hcount hgt.le hright, not_lt]
      exact ⟨fun h => h.le, fun h => le_antisymm h hle⟩
    have hno : ¬ ∃ separator ∈ top, left < separator ∧ separator < right := by
      rintro ⟨_, _, hlo, hhi⟩
      exact (not_lt_of_gt hgt) (hlo.trans hhi)
    simp [not_lt_of_ge hle, hgt, heq, hno]

variable {Row : Type*} [LinearOrder Row]

abbrev ScanKey (Row Col : Type*) := Lex (Rowᵒᵈ × Col)

abbrev StageKey (Row Col : Type*) := Lex (Colex (Finset Col) × List (ScanKey Row Col))

def scanPrefix (rows : List Row) (facet : Row → Finset Col) :
    List Col → List (ScanKey Row Col) × List Col
  | [] => ([], [])
  | column :: rest =>
    match rows.find? (fun row => decide (column ∈ facet row)) with
    | none => ([], rest)
    | some owner =>
      let result := scanPrefix rows facet rest
      (toLex (toDual owner, column) :: result.1, result.2)

omit [LinearOrder Row] in
private theorem scanPrefix_agreement (rows : List Row) (left right : Row → Finset Col)
    (scan : List Col) (hkey : (scanPrefix rows left scan).1 = (scanPrefix rows right scan).1) :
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
      intro column hmem hnot
      have hnotTail : column ∉ tail := by simpa [scanPrefix, hright] using hnot
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hleft.trans hright.symm
      · exact (hnotTail htail).elim
    · simp [scanPrefix, hleft, hright] at hkey
    · simp [scanPrefix, hleft, hright] at hkey
    · rename_i leftOwner rightOwner
      simp only [scanPrefix, hleft, hright, List.cons.injEq] at hkey
      obtain ⟨howner, hkeys⟩ := hkey
      have heq : leftOwner = rightOwner :=
        congrArg (fun key : ScanKey Row Col => ofDual (ofLex key).1) howner
      obtain ⟨hret, hagree⟩ := ih hkeys
      refine ⟨by simpa [scanPrefix, hleft, hright] using hret, ?_⟩
      intro column hmem hnot
      rcases List.mem_cons.mp hmem with rfl | htail
      · rw [hleft, hright, heq]
      · exact hagree column htail (by simpa [scanPrefix, hright] using hnot)

omit [LinearOrder Row] in
private theorem mem_iff_owner (rows : List Row) (facet : Row → Finset Col)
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
      have howner := List.find?_some (p := fun owner : Row => decide (column ∈ facet owner)) hfind
      exact disjoint_left.mp (hdisj hne) (of_decide_eq_true howner) hmem
  · intro hfind
    exact of_decide_eq_true
      (List.find?_some (p := fun owner : Row => decide (column ∈ facet owner)) hfind)

noncomputable def scanColumns (top columns : Finset Col) : List Col :=
  (columns \ top).toList.mergeSort (fun left right => decide (lacunaKey top left ≤ lacunaKey top right))

noncomputable def stage (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Row → Finset Col) : StageKey Row Col × Finset Col :=
  let top := facet first ∩ columns
  if top = ∅ then (toLex (toColex top, []), columns) else
    let result := scanPrefix rows facet (scanColumns top columns)
    (toLex (toColex top, result.1), result.2.toFinset)

omit [LinearOrder Row] in
private theorem stage_top (first : Row) (rows : List Row) (columns : Finset Col)
    (facet : Row → Finset Col) :
    ofColex (ofLex (stage first rows columns facet).1).1 = facet first ∩ columns := by
  by_cases hempty : facet first ∩ columns = ∅ <;> simp [stage, hempty]

omit [LinearOrder Row] in
private theorem stage_agreement (first : Row) (rows : List Row) (columns : Finset Col)
    (left right : Row → Finset Col)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (hkey : (stage first rows columns left).1 = (stage first rows columns right).1) :
    (stage first rows columns left).2 = (stage first rows columns right).2 ∧
      ∀ row ∈ first :: rows, ∀ column ∈ columns,
        (row = first ∨ column ∉ (stage first rows columns right).2) →
        (column ∈ left row ↔ column ∈ right row) := by
  have htop : left first ∩ columns = right first ∩ columns := by
    simpa only [stage_top] using congrArg (fun key => ofColex (ofLex key).1) hkey
  have hfirst (column : Col) (hcol : column ∈ columns) :
      column ∈ left first ↔ column ∈ right first := by
    simpa only [mem_inter, hcol, and_true] using (show column ∈ left first ∩ columns ↔
      column ∈ right first ∩ columns by rw [htop])
  by_cases hempty : left first ∩ columns = ∅
  · refine ⟨by simp [stage, ← htop, hempty], ?_⟩
    intro row _ column hcol hcase
    rcases hcase with rfl | hnot
    · exact hfirst column hcol
    · exact (hnot (by simpa [stage, ← htop, hempty] using hcol)).elim
  · let scan := scanColumns (left first ∩ columns) columns
    have hpref : (scanPrefix rows left scan).1 = (scanPrefix rows right scan).1 := by
      simpa only [stage, ← htop, ite_eq_right hempty, ofLex_toLex, scan] using
        congrArg (fun key => (ofLex key).2) hkey
    obtain ⟨hret, hagree⟩ := scanPrefix_agreement rows left right scan hpref
    refine ⟨?_, ?_⟩
    · simp only [stage, ← htop, ite_eq_right hempty]
      exact congrArg (fun cols : List Col => cols.toFinset) hret
    intro row hrow column hcol hcase
    rcases List.mem_cons.mp hrow with rfl | hrow
    · exact hfirst column hcol
    by_cases heq : row = first
    · subst row
      exact hfirst column hcol
    · by_cases htopMem : column ∈ left first
      · have htopMem' := (hfirst column hcol).mp htopMem
        exact iff_of_false (fun hmem => disjoint_left.mp (hleft heq) hmem htopMem)
          (fun hmem => disjoint_left.mp (hright heq) hmem htopMem')
      · have hscan : column ∈ scan := by simp [scan, scanColumns, hcol, htopMem]
        have hnot := hcase.resolve_left heq
        have hnot' : column ∉ (scanPrefix rows right scan).2 := by
          simpa [stage, ← htop, hempty, scan] using hnot
        rw [mem_iff_owner rows left hleft hrow, mem_iff_owner rows right hright hrow,
          hagree column hscan hnot']

noncomputable def shellingTrace : List Row → Finset Col → (Row → Finset Col) →
    List (StageKey Row Col)
  | [], _, _ => []
  | first :: rows, columns, facet =>
    let result := stage first rows columns facet
    result.1 :: shellingTrace rows result.2 facet

omit [LinearOrder Row] in
theorem shellingTrace_agreement (rows : List Row) (columns : Finset Col) (left right : Row → Finset Col)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (heq : shellingTrace rows columns left = shellingTrace rows columns right) :
    ∀ row ∈ rows, ∀ column ∈ columns, column ∈ left row ↔ column ∈ right row := by
  induction rows generalizing columns with
  | nil => simp
  | cons first rows ih =>
    simp only [shellingTrace, List.cons.injEq] at heq
    obtain ⟨hret, hagree⟩ := stage_agreement first rows columns left right hleft hright heq.1
    intro row hrow column hcol
    rcases List.mem_cons.mp hrow with rfl | htail
    · exact hagree _ hrow column hcol (Or.inl rfl)
    · by_cases hmem : column ∈ (stage first rows columns right).2
      · exact ih _ (by simpa only [hret] using heq.2) row htail column hmem
      · exact hagree row hrow column hcol (Or.inr hmem)

def Earlier (rows : List Row) (columns : Finset Col) (left right : Row → Finset Col) : Prop :=
  shellingTrace rows columns left < shellingTrace rows columns right

theorem earlier_trans {rows : List Row} {columns : Finset Col} {left middle right : Row → Finset Col}
    (hleft : Earlier rows columns left middle) (hright : Earlier rows columns middle right) :
    Earlier rows columns left right :=
  lt_trans hleft hright

theorem earlier_wellFounded [Fintype Row] [Fintype Col] (rows : List Row) (columns : Finset Col) :
    WellFounded (Earlier rows columns) := by
  let : IsTrans (Row → Finset Col) (Earlier rows columns) := ⟨fun _ _ _ => earlier_trans⟩
  let : Std.Irrefl (Earlier rows columns) := ⟨fun _ => lt_irrefl _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem earlier_trichotomy {rows : List Row} {columns : Finset Col}
    (left right : Row → Finset Col) :
    Earlier rows columns left right ∨
      shellingTrace rows columns left = shellingTrace rows columns right ∨
      Earlier rows columns right left := by
  exact lt_trichotomy _ _

theorem earlier_total_of_ne {rows : List Row} {columns : Finset Col} {left right : Row → Finset Col}
    (hrows : ∀ row, row ∈ rows) (hleftCols : ∀ row, left row ⊆ columns)
    (hrightCols : ∀ row, right row ⊆ columns)
    (hleft : ∀ {row other}, row ≠ other → Disjoint (left row) (left other))
    (hright : ∀ {row other}, row ≠ other → Disjoint (right row) (right other))
    (hne : left ≠ right) : Earlier rows columns left right ∨ Earlier rows columns right left := by
  rcases earlier_trichotomy (rows := rows) (columns := columns) left right with hlt | heq | hgt
  · exact Or.inl hlt
  · exfalso
    apply hne
    funext row
    ext column
    by_cases hcol : column ∈ columns
    · exact shellingTrace_agreement rows columns left right hleft hright heq row (hrows row) column hcol
    · exact iff_of_false (fun hm => hcol (hleftCols row hm)) (fun hm => hcol (hrightCols row hm))
  · exact Or.inr hgt

theorem earlier_of_shared_stage {first : Row} {rows : List Row} {columns retained : Finset Col}
    {left right : Row → Finset Col} {key : StageKey Row Col}
    (hleft : stage first rows columns left = (key, retained))
    (hright : stage first rows columns right = (key, retained))
    (hresidual : Earlier rows retained left right) : Earlier (first :: rows) columns left right := by
  simp only [Earlier, shellingTrace, hleft, hright]
  exact lt_of_le_of_ne (List.cons_le_cons key (le_of_lt hresidual))
    (fun heq => (ne_of_lt hresidual) (List.cons.inj heq).2)

omit [LinearOrder Row] [LinearOrder Col] in
theorem restore_one_rook [DecidableEq Row] [DecidableEq Col]
    {fixed left right earlier : Row → Finset Col} {row : Row} {pivot : Col}
    (hpivot : pivot ∈ right row) (hfixed : pivot ∉ fixed row)
    (hinter : ∀ r, left r ∩ right r ⊆ earlier r ∩ right r ∧
      earlier r ∩ right r = if r = row then (right r).erase pivot else right r) :
    pivot ∈ fixed row ∪ right row ∧
      ∀ r, (fixed r ∪ left r) ∩ (fixed r ∪ right r) ⊆
        (fixed r ∪ earlier r) ∩ (fixed r ∪ right r) ∧
      (fixed r ∪ earlier r) ∩ (fixed r ∪ right r) =
        if r = row then (fixed r ∪ right r).erase pivot else fixed r ∪ right r := by
  refine ⟨mem_union_right _ hpivot, ?_⟩
  have distribute (common part whole : Finset Col) :
      (common ∪ part) ∩ (common ∪ whole) = common ∪ (part ∩ whole) := by
    ext column
    by_cases hmem : column ∈ common <;> simp [hmem]
  intro r
  simp only [distribute]
  refine ⟨union_subset_union Subset.rfl (hinter r).1, ?_⟩
  rw [(hinter r).2]
  split_ifs with hrow
  · subst r
    ext column
    by_cases hcol : column = pivot
    · subst column
      simp [hfixed]
    · simp [hcol]
  · rfl

theorem shared_vacancy_exchange {first : Row} {rows : List Row} {columns retained : Finset Col}
    {fixed left right : Row → Finset Col} {key : StageKey Row Col}
    (Valid ResidualValid : (Row → Finset Col) → Prop)
    (hright : stage first rows columns (fun r => fixed r ∪ right r) = (key, retained))
    (hrestore : ∀ residual, ResidualValid residual →
      Valid (fun r => fixed r ∪ residual r) ∧
      stage first rows columns (fun r => fixed r ∪ residual r) = (key, retained))
    (hcompare : ∀ residual, Earlier rows retained residual right →
      Earlier rows retained (fun r => fixed r ∪ residual r) (fun r => fixed r ∪ right r))
    (hfixed : ∀ r, Disjoint (fixed r) (right r))
    (hexchange : ∃ residual row pivot, ResidualValid residual ∧ Earlier rows retained residual right ∧
      pivot ∈ right row ∧ ∀ r, left r ∩ right r ⊆ residual r ∩ right r ∧
        residual r ∩ right r = if r = row then (right r).erase pivot else right r) :
    ∃ earlier row pivot, Valid earlier ∧
      Earlier (first :: rows) columns earlier (fun r => fixed r ∪ right r) ∧
      pivot ∈ fixed row ∪ right row ∧
      ∀ r, (fixed r ∪ left r) ∩ (fixed r ∪ right r) ⊆ earlier r ∩ (fixed r ∪ right r) ∧
        earlier r ∩ (fixed r ∪ right r) =
          if r = row then (fixed r ∪ right r).erase pivot else fixed r ∪ right r := by
  obtain ⟨residual, row, pivot, hvalid, hlt, hpivot, hinter⟩ := hexchange
  obtain ⟨hvalid', hstage⟩ := hrestore residual hvalid
  obtain ⟨hmem, hlift⟩ := restore_one_rook hpivot
    (fun hmem => disjoint_left.mp (hfixed row) hmem hpivot) hinter
  exact ⟨fun r => fixed r ∪ residual r, row, pivot, hvalid',
    earlier_of_shared_stage hstage hright (hcompare residual hlt), hmem, hlift⟩


end FairDivision.Topology.Chessboard.ShellingOrder
