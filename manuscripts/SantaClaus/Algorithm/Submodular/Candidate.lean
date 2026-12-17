import SantaClaus.Algorithm.Submodular.RoundProgram
import SantaClaus.Algorithm.Submodular.Deletion
import Algorithms.SC.Oracle.EllipsoidProgram
import SantaClaus.Algorithm.ExchangePadding
import SantaClaus.Algorithm.TrialWords
import SantaClaus.Algorithm.TrailRead
import Algorithms.SC.Scale
import SantaClaus.Appendix.GridSearch

/-! A charged callback with a violated short row or a certified exchange. -/
noncomputable section
namespace SantaClaus.Submodular
open SantaClaus.Oracle

abbrev SearchInput :=
  {s : SMExchangeInput // lossSC s.projection.I.n s.projection.h < s.projection.I.m}

abbrev CandidateDecision (p : SearchInput) :=
  Oracle.Decision (Layout.system p.val) (SMExchange p.val)

def searchFamily (decidePoint : ∀ p : SearchInput, CandidateDecision p) :
    SearchFamily SearchInput where
  dim p := Layout.cols p.val
  system p := Layout.system p.val
  Output p := SMExchange p.val
  publicProblem p := p.val.word
  outputWord _ := SMExchange.word
  oracle p := valueOracle p.val.rawInstance
  callback := decidePoint

theorem explicit_violation {s : SMExchangeInput} {x : Layout.Point s} {k : Layout.ExplicitId s}
    (h : Layout.firstExplicitViolation s x = some k) :
    (Layout.system s).ValidRow (Layout.writeExplicit s k) ∧
      (Layout.writeExplicit s k).Violated x := by
  refine ⟨Or.inl (Or.inl ⟨k,rfl⟩),?_⟩
  classical
  unfold Layout.firstExplicitViolation at h
  have hb := List.find?_some h
  exact of_decide_eq_true hb

def checkedRoundReply (p : SearchInput) (x : Layout.Point p.val)
    (r : RoundReply (Layout.readFlow p.val x)) :
    CutOrOutput (Layout.system p.val) (SMExchange p.val) x :=
  match r with
  | .inl ⟨k,hk⟩ =>
    .cut (Layout.writeCut p.val k) (Or.inl (Or.inr ⟨k,rfl⟩))
      (lt_of_not_ge fun h => hk ((Layout.cut_iff p.val k x (Nat.zero_lt_of_lt p.property)).mp h))
  | .inr ⟨_,_,a⟩ => .output (deleteOverloaded a).choose

theorem checkedRoundReply_trails (p : SearchInput) (x : Layout.Point p.val)
    {D : PathData (Layout.readFlow p.val x)} {r : RootChoice D} (a : Finished r) :
    ∃ e : SMExchange p.val, checkedRoundReply p x (.inr ⟨D,r,a⟩) = .output e ∧
      e.initial = r.initial ∧ e.endpoints = r.endpoints ∧ e.active = a.state.labels ∧
        e.paths = (surviving a.state).map (fun P => P.path.trail) :=
  ⟨(deleteOverloaded a).choose,rfl,(deleteOverloaded a).choose_spec⟩

end SantaClaus.Submodular

open scoped Classical
namespace SantaClaus.Submodular.ExplicitScan
open Complexity SantaClaus.Oracle ExchangeTree.Writer

def resultWord {d : ℕ} : Option (ShortRow d) → Word
  | none => pack [[true]]
  | some r => pack [[false], rowWord r]

private def score {d : ℕ} (row : ShortRow d) (x : Point d) : ℚ :=
  row.value x - (row.rhs : ℚ)

private theorem read_score {α : Type} {enc : α → Word} {d : α → ℕ}
    {x : ∀ a, Point (d a)} {r : ∀ a, ShortRow (d a)}
    (hx : ExchangeTree.Writer.W enc (fun a => pointWord (x a)))
    (hr : ExchangeTree.Writer.W enc (fun a => rowWord (r a))) :
    Q enc (fun a => score (r a) (x a)) := by
  have hd : N enc d := by
    exact hx.size.congr (fun a => by simp)
  let view := ask enc d
  have he := ask_outer enc d
  have hi := ask_inner enc d
  have hRow : ExchangeTree.Writer.W enc (fun a => pointWord (fun j => ((r a).coeff j : ℚ))) :=
    (hr.field (N.const 0)).congr (fun a => by simp [rowWord, fieldAt_pack])
  have hCoef : Q view (fun z => ((r z.1).coeff z.2 : ℚ)) :=
    ((hRow.pull Sigma.fst he).field hi).congr (fun z => by simp [pointWord, fieldAt_tab])
  have hPoint : Q view (fun z => x z.1 z.2) :=
    ((hx.pull Sigma.fst he).field hi).congr (fun z => by simp [pointWord, fieldAt_tab])
  have hRhs : Q enc (fun a => ((r a).rhs : ℚ)) :=
    (hr.field (N.const 1)).congr (fun a => by simp [rowWord, fieldAt_pack])
  exact (Q.sum hd (fun a i => ((r a).coeff i : ℚ) * x a i) (hCoef.mul hPoint)).sub hRhs

-- uses: TrialWords.maximum
theorem scan {α : Type} {enc : α → Word} {d : α → ℕ}
    {x : ∀ a, Point (d a)} {rows : ∀ a, List (ShortRow (d a))}
    (hne : ∀ a, rows a ≠ [])
    (hx : ExchangeTree.Writer.W enc (fun a => pointWord (x a)))
    (hr : ExchangeTree.Writer.W enc (fun a => pack ((rows a).map rowWord))) :
    ∃ found : ∀ a, Option (ShortRow (d a)),
      ExchangeTree.Writer.W enc (fun a => resultWord (found a)) ∧
      (∀ a r, found a = some r → r ∈ rows a ∧ r.Violated (x a)) ∧
      (∀ a, found a = none → ∀ r ∈ rows a, r.Holds (x a)) := by
  let n := fun a => (rows a).length
  let f (z : Index n) := (rows z.1).get z.2
  have hn : N enc n := BatchWords.size (l := rows) (code := fun _ => rowWord) hr
  have he := ask_outer enc n
  have hi := ask_inner enc n
  have hRows : ExchangeTree.Writer.W (ask enc n) (fun z => rowWord (f z)) :=
    BatchWords.atIndex (l := fun z : Index n => rows z.1) (code := fun _ => rowWord)
      (hr.pull Sigma.fst he) (fun z => z.2) hi
  have hScore := read_score (hx.pull Sigma.fst he) hRows
  obtain ⟨i, hIndex, hMax⟩ := TrialWords.maximum hn (fun a => List.length_pos_iff.mpr (hne a))
    (fun a j => score (rows a |>.get j) (x a)) hScore
  let chosen (a : α) := (rows a).get (i a)
  let found (a : α) := if (chosen a).Violated (x a) then some (chosen a) else none
  have hf := RoundCode.ask_code (n := n) id (ExchangeTree.Writer.W.self enc) i hIndex
  have hScoreChosen := hScore.pull (fun a => ⟨a, i a⟩) hf
  have hViol : ExchangeTree.Writer.P enc (fun a => (chosen a).Violated (x a)) :=
    ((Q.const 0).lt hScoreChosen).congr fun a => by
      change 0 < score (chosen a) (x a) ↔ _
      exact sub_pos
  have hChosen := hRows.pull (fun a => ⟨a, i a⟩) hf
  have hy : ExchangeTree.Writer.W enc (fun _ => [false]) :=
    ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  have hn : ExchangeTree.Writer.W enc (fun _ => pack [[true]]) :=
    ⟨_, constFn_mem_FP _, fun _ => rfl⟩
  refine ⟨found, ?_, ?_, ?_⟩
  · refine (ForestWords.choice hViol (hy.pair hChosen) hn).congr fun a => ?_
    change (if (chosen a).Violated (x a) then pack [[false], rowWord (chosen a)] else pack [[true]]) =
      resultWord (found a)
    simp only [found]
    split <;> rfl
  · intro a r ha
    have h : (chosen a).Violated (x a) := by by_contra hi; simp [found, hi] at ha
    have heq : chosen a = r := Option.some.inj (by simpa only [found, ite_eq_left h] using ha)
    exact heq ▸ ⟨List.get_mem _ _, h⟩
  · intro a ha r hr
    have h : ¬(chosen a).Violated (x a) := by intro hi; simp [found, hi] at ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
    have hMax' := hMax a j
    unfold score at hMax'
    unfold chosen ShortRow.Violated at h
    unfold ShortRow.Holds
    linarith

end SantaClaus.Submodular.ExplicitScan

noncomputable section
open scoped Classical
namespace SantaClaus.Submodular.ExplicitScan
open Complexity SantaClaus.Oracle ExchangeTree.Writer

private abbrev oldCols (s : SMExchangeInput) := ExchangeTree.Layout.cols s.projection

private theorem oldCols_pos (s : SMExchangeInput) : 0 < oldCols s := by
  have hCount : 0 < ExchangeTree.Layout.count s.projection.I.n s.projection.h := by
    cases s.projection.h <;> simp [ExchangeTree.Layout.count]
  have hWidth : 0 < ExchangeTree.Layout.width s.projection := by
    unfold ExchangeTree.Layout.width
    omega
  exact Nat.mul_pos hCount hWidth

private theorem count_le_cols (s : SMExchangeInput) :
    ExchangeTree.Layout.count s.projection.I.n s.projection.h ≤ Layout.cols s := by
  have hWidth : 0 < ExchangeTree.Layout.width s.projection := by
    unfold ExchangeTree.Layout.width
    omega
  exact (Nat.le_mul_of_pos_right _ hWidth).trans (Nat.le_add_right _ _)

private theorem oldPoint_inside (s : SMExchangeInput) (j : Fin (Layout.cols s))
    (h : j.val < oldCols s) :
    Layout.oldPoint s (Pi.single j (1 : ℚ)) = Pi.single ⟨j.val, h⟩ 1 := by
  funext k
  let i : Fin (Layout.cols s) := Fin.castAdd _ k
  let j' : Fin (oldCols s) := ⟨j.val, h⟩
  change (Pi.single j (1 : ℚ) : Layout.Point s) i =
    (Pi.single j' (1 : ℚ) : ExchangeTree.Layout.Vec s.projection) k
  by_cases hk : k.val = j.val
  · rw [show i = j from Fin.ext hk, show k = j' from Fin.ext hk, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun he : i = j => hk (congrArg Fin.val he)),
      Pi.single_eq_of_ne (fun he : k = j' => hk (congrArg Fin.val he))]

private theorem oldPoint_outside (s : SMExchangeInput) (j : Fin (Layout.cols s))
    (h : oldCols s ≤ j.val) : Layout.oldPoint s (Pi.single j (1 : ℚ)) = 0 := by
  funext k
  let i : Fin (Layout.cols s) := Fin.castAdd _ k
  have hn : i ≠ j := fun he => k.isLt.not_ge ((congrArg Fin.val he).symm ▸ h)
  change (Pi.single j (1 : ℚ) : Layout.Point s) i = 0
  rw [Pi.single_eq_of_ne hn]

structure Tape (α : Type) (enc : α → Word) (s : α → SMExchangeInput)
    (x : ∀ a, Layout.Point (s a)) : Prop where
  src : ExchangeTree.Writer.Source enc (fun a => (s a).projection)
  position : ExchangeTree.Writer.W enc (fun a => pointWord (x a))

variable {α β : Type} {enc : α → Word} {s : α → SMExchangeInput} {x : ∀ a, Layout.Point (s a)}

theorem Tape.pull (h : Tape α enc s x) {view : β → Word} (f : β → α)
    (hf : ExchangeTree.Writer.W view (fun a => enc (f a))) :
    Tape β view (fun a => s (f a)) (fun a => x (f a)) :=
  ⟨ExchangeTree.Writer.W.pull h.src f hf, h.position.pull f hf⟩

theorem Tape.read : Tape α (fun a => pack [(s a).word, pointWord (x a)]) s x := by
  let view (a : α) := pack [(s a).word, pointWord (x a)]
  have hw := ExchangeTree.Writer.W.self view
  have hEx : ExchangeTree.Writer.W view (fun a => exchangeBits (s a).projection) := by
    refine ((hw.field (N.const 0)).field (N.const 0)).congr fun a => ?_
    simp [view, SMExchangeInput.word, fieldAt_pack]
  have hPoint : ExchangeTree.Writer.W view (fun a => pointWord (x a)) :=
    (hw.field (N.const 1)).congr (fun a => by simp [view, fieldAt_pack])
  have hPacket := ForestWords.append (ForestWords.framed hEx) hPoint
  have hWriter : ExchangeTree.Writer.Source view (fun a => (s a).projection) := by
    refine (ExchangeTree.Writer.W.pull
      (show ExchangeTree.Writer.W (fun v : Word => v) exchangeTrim from
        ⟨_, exchangeTrim_fp, fun _ => rfl⟩) _ hPacket).congr fun a => ?_
    have hlen := count_le_cols (s a)
    have hp : Layout.cols (s a) ≤ (pointWord (x a)).length :=
      table_width (fun j => ratBits (x a j))
    change exchangeTrim (frame (exchangeBits (s a).projection) ++ pointWord (x a)) =
      exchangeExpanded (s a).projection
    simp only [exchangeTrim, exchangeExpanded, frame_split, exchangeN_exact, exchangeH_exact,
      min_eq_left (hlen.trans hp)]
  exact ⟨hWriter, hPoint⟩

theorem Tape.oldColumns (h : Tape α enc s x) : N enc (fun a => oldCols (s a)) :=
  h.src.count.mul h.src.width

theorem Tape.columns (h : Tape α enc s x) : N enc (fun a => Layout.cols (s a)) :=
  h.oldColumns.add (h.src.count.mul h.src.goods)

private def oldIndex (s : SMExchangeInput) (j : Fin (Layout.cols s)) : Fin (oldCols s) :=
  ⟨min j.val (oldCols s - 1), lt_of_le_of_lt (min_le_right _ _) (by have h := oldCols_pos s; omega)⟩

private theorem oldIndex_eq (s : SMExchangeInput) (j : Fin (Layout.cols s)) (h : j.val < oldCols s) :
    oldIndex s j = ⟨j.val, h⟩ := by
  apply Fin.ext
  exact min_eq_left (by omega)

private theorem Tape.oldIndex_read (h : Tape α enc s x)
    {j : ∀ a, Fin (Layout.cols (s a))} (hj : N enc (fun a => (j a).val)) :
    N enc (fun a => (oldIndex (s a) (j a)).val) := by
  obtain ⟨f, hf, he⟩ := hj
  obtain ⟨g, hg, hgEq⟩ := h.oldColumns.sub (N.const 1)
  exact ⟨_, hf.min hg, fun a => by simp [oldIndex, he, hgEq]⟩

-- Use the legacy basis reader on an old column, and zero on a budget column.
private theorem Tape.read_old_basis (h : Tape α enc s x)
    {j : ∀ a, Fin (Layout.cols (s a))} (hj : N enc (fun a => (j a).val))
    (L : ∀ a, ExchangeTree.Layout.Vec (s a).projection →ₗ[ℚ] ℚ)
    (hBasis : Q enc (fun a => L a (Pi.single (oldIndex (s a) (j a)) 1))) :
    Q enc (fun a => L a (Layout.oldPoint (s a) (Pi.single (j a) 1))) := by
  refine ((hj.lt h.oldColumns).choose hBasis (Q.const 0)).congr fun a => ?_
  by_cases hj' : (j a).val < oldCols (s a)
  · rw [ite_eq_left hj', oldPoint_inside (s a) (j a) hj', oldIndex_eq (s a) (j a) hj']
  · rw [ite_eq_right hj', oldPoint_outside (s a) (j a) (Nat.le_of_not_gt hj'), map_zero]

set_option maxHeartbeats 1000000

theorem Tape.write_row (h : Tape α enc s x) (k : ∀ a, Layout.ExplicitId (s a))
    (hCoef : Q (ask enc (fun a => Layout.cols (s a))) (fun z =>
      (Layout.explicitExpr (s z.1) (k z.1) (Pi.single z.2 1)).1))
    (hRhs : Q enc (fun a => (Layout.explicitExpr (s a) (k a) 0).2)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) (k a))) := by
  let n := fun a => Layout.cols (s a)
  let hLoss := h.src.loss.rat
  have hr := W.table h.columns
    (fun a j => ratBits ((Layout.lossNat (s a) : ℚ) * (Layout.explicitExpr (s a) (k a) (Pi.single j 1)).1))
    (((hLoss.pull Sigma.fst (ask_outer enc n)).mul hCoef))
  exact (hr.pair (hLoss.mul hRhs)).congr fun a => (Layout.writeExplicit_word_eq (s a) (k a)).symm

private theorem Tape.nonneg_row (h : Tape α enc s x)
    (r : ∀ a, Fin (Layout.cols (s a))) (hr : N enc (fun a => (r a).val)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) (.nonneg (r a)))) := by
  let n := fun a => Layout.cols (s a)
  have hCut := ((ask_inner enc n).eq (hr.pull Sigma.fst (ask_outer enc n))).choose (Q.const (-1)) (Q.const 0)
  refine h.write_row (fun a => .nonneg (r a)) (hCut.congr fun z => ?_) (Q.const 0)
  change (if z.2.val = (r z.1).val then (-1 : ℚ) else 0) =
    -((Pi.single z.2 1 : Layout.Point (s z.1)) (r z.1))
  by_cases he : r z.1 = z.2
  · simp [he, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he]
    rw [neg_zero, ite_eq_right (fun hh => he (Fin.ext hh).symm)]

private def oldTag (s : SMExchangeInput) (i : Fin (ExchangeTree.Layout.rows s.projection)) :
    ExchangeTree.Layout.Node s.projection × ExchangeTree.Layout.Row s.projection :=
  (ExchangeTree.Layout.row s.projection).symm i

private def dropped {s : ExchangeInput} : ExchangeTree.Layout.Row s → Prop
  | .inl k => k.val = 5 ∨ k.val = 6
  | .inr _ => False

private theorem Tape.dropped_old_row (h : Tape α enc s x)
    (r : ∀ a, Fin (ExchangeTree.Layout.rows (s a).projection)) (hr : N enc (fun a => (r a).val)) :
    ExchangeTree.Writer.P enc (fun a => dropped (oldTag (s a) (r a)).2) := by
  have hKind := (h.src.row_number hr).2
  refine ((hKind.eq (N.const 5)).or (hKind.eq (N.const 6))).congr fun a => ?_
  let tag := (oldTag (s a) (r a)).2
  have hTag (k : Fin 9) :
      (ExchangeTree.Layout.rowIndex (s a).projection tag).val = k.val ↔ tag = .inl k := by
    change (ExchangeTree.Layout.rowIndex (s a).projection tag).val =
      (ExchangeTree.Layout.rowIndex (s a).projection (.inl k)).val ↔ _
    rw [Fin.val_inj, Equiv.apply_eq_iff_eq]
  change ((ExchangeTree.Layout.rowIndex (s a).projection tag).val = (5 : Fin 9).val ∨
    (ExchangeTree.Layout.rowIndex (s a).projection tag).val = (6 : Fin 9).val) ↔ dropped tag
  rw [hTag, hTag]
  cases tag <;> simp [dropped, Fin.ext_iff]

set_option maxHeartbeats 1200000 in
theorem Tape.old_row (h : Tape α enc s x)
    (r : ∀ a, Fin (ExchangeTree.Layout.rows (s a).projection)) (hr : N enc (fun a => (r a).val)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a)
      (.old (oldTag (s a) (r a)).1 (oldTag (s a) (r a)).2))) := by
  let n := fun a => Layout.cols (s a)
  let he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hR := hr.pull Sigma.fst he
  have hj := ask_inner enc n
  let L (z : Index n) : ExchangeTree.Layout.Vec (s z.1).projection →ₗ[ℚ] ℚ :=
    ExchangeTree.Layout.line (s z.1).projection (oldTag (s z.1) (r z.1)).1.val
      (oldTag (s z.1) (r z.1)).2
  have hBasis : Q (ask enc n) (fun z => L z (Pi.single (oldIndex (s z.1) z.2) 1)) :=
    Source.entry (s := fun z : Index n => (s z.1).projection) (r := fun z => r z.1)
      (j := fun z => oldIndex (s z.1) z.2) h'.src hR (h'.oldIndex_read hj)
  have hL : Q (ask enc n) (fun z => L z (Layout.oldPoint (s z.1) (Pi.single z.2 1))) :=
    h'.read_old_basis hj L hBasis
  have hBound := h.src.bound (r := r) hr
  have hDrop := h.dropped_old_row r hr
  have hCoeff := (h'.dropped_old_row (fun z : Index n => r z.1) hR).choose (Q.const 0) hL
  have hRight := hDrop.choose (Q.const 0) hBound
  refine h.write_row (fun a => .old (oldTag (s a) (r a)).1 (oldTag (s a) (r a)).2)
    (hCoeff.congr fun z => ?_) (hRight.congr fun a => ?_)
  · cases hk : (oldTag (s z.1) (r z.1)).2 <;>
      simp [Layout.explicitExpr, dropped, hk, L] <;> split <;> rfl
  · change (if dropped (oldTag (s a) (r a)).2 then 0 else
      ExchangeTree.Layout.upper (s a).projection (oldTag (s a) (r a)).2) = _
    cases hk : (oldTag (s a) (r a)).2 with
    | inl j =>
      by_cases hd : j.val = 5 ∨ j.val = 6 <;> simp [Layout.explicitExpr, dropped, hk, hd]
    | inr j => simp [Layout.explicitExpr, dropped, hk]

private theorem Tape.mass_coeff (h : Tape α enc s x)
    {u : ∀ a, FlowNode (s a)} {j : ∀ a, Fin (Layout.cols (s a))}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hj : N enc (fun a => (j a).val)) :
    Q enc (fun a => (Layout.readFlow (s a) (Pi.single (j a) 1) |>.flow (u a).val).mass) := by
  have hb : Basis enc (fun a => (s a).projection) (fun a => (u a).val) (fun a => oldIndex (s a) (j a)) :=
    ⟨h.src, hu, h.oldIndex_read hj⟩
  exact h.read_old_basis hj (fun a => ExchangeTree.Layout.mass (s a).projection (u a).val) hb.mass

private theorem root_number (s : SMExchangeInput) :
    ExchangeTree.Layout.number s.projection ([] : FlowHistory s) = 0 := rfl

theorem Tape.root_lower_row (h : Tape α enc s x) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) .rootLower)) := by
  let n := fun a => Layout.cols (s a)
  have he := ask_outer enc n
  have hx := h.pull Sigma.fst he
  have hu : N (ask enc n) (fun z => ExchangeTree.Layout.number (s z.1).projection ([] : FlowHistory (s z.1))) :=
    (N.const 0).congr (fun z => (root_number (s z.1)).symm)
  have hm := hx.mass_coeff (u := fun z : Index n => ⟨[], by simp⟩) (j := fun z => z.2) hu (ask_inner enc n)
  exact h.write_row (fun _ => .rootLower) ((Q.const 0).sub hm |>.congr fun z => by simp [Layout.explicitExpr])
    (Q.const (-1))

private theorem Tape.budget_column (h : Tape α enc s x)
    {u : ∀ a, FlowNode (s a)} {g : ∀ a, Good (s a)}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hg : N enc (fun a => (g a).val)) :
    N enc (fun a => (Layout.budgetColumn (s a) (u a) (g a)).val) := by
  refine (h.oldColumns.add ((hu.mul h.src.goods).add hg)).congr fun a => ?_
  simp [Layout.budgetColumn, ExchangeTree.Layout.numbering_val, Nat.mul_comm, Nat.add_comm]

private theorem Tape.budget_coeff (h : Tape α enc s x)
    {u : ∀ a, FlowNode (s a)} {g : ∀ a, Good (s a)} {j : ∀ a, Fin (Layout.cols (s a))}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hg : N enc (fun a => (g a).val)) (hj : N enc (fun a => (j a).val)) :
    Q enc (fun a => (Layout.readFlow (s a) (Pi.single (j a) 1)).budget (u a).val (g a)) := by
  refine ((hj.eq (h.budget_column hu hg)).choose (Q.const 1) (Q.const 0)).congr fun a => ?_
  have hLen := (u a).property
  change (if (j a).val = (Layout.budgetColumn (s a) (u a) (g a)).val then (1 : ℚ) else 0) =
    (Layout.readFlow (s a) (Pi.single (j a) 1)).budget (u a).val (g a)
  change _ = if h' : (u a).val.length ≤ (s a).projection.h then
    (Pi.single (j a) 1 : Layout.Point (s a)) (Layout.budgetColumn (s a) ⟨(u a).val, h'⟩ (g a)) else 0
  rw [dite_eq_left hLen]
  by_cases he : Layout.budgetColumn (s a) (u a) (g a) = j a
  · simp [he]
  · rw [Pi.single_eq_of_ne he]
    exact ite_eq_right (fun hh => he (Fin.ext hh.symm))

private theorem Tape.first_coeff (h : Tape α enc s x)
    {u : ∀ a, FlowNode (s a)} {g : ∀ a, Good (s a)} {j : ∀ a, Fin (Layout.cols (s a))}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hg : N enc (fun a => (g a).val)) (hj : N enc (fun a => (j a).val)) :
    Q enc (fun a => firstFlow (Layout.readFlow (s a) (Pi.single (j a) 1)) (u a).val (g a)) := by
  let n := fun a => (s a).projection.I.n
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hu' := hu.pull Sigma.fst he
  have hg' := hg.pull Sigma.fst he
  have hj' := hj.pull Sigma.fst he
  let basis : Basis (ask enc n) (fun z : Index n => (s z.1).projection) (fun z => u z.1)
      (fun z => oldIndex (s z.1) (j z.1)) := ⟨h'.src, hu', h'.oldIndex_read hj'⟩
  have hFirst := basis.first (i := fun z : Index n => z.2) (b := fun z => g z.1)
    (ask_inner enc n) hg'
  exact Q.sum h.src.agents
    (fun a i => ExchangeTree.Layout.first (s a).projection (u a).val i (g a)
      (Layout.oldPoint (s a) (Pi.single (j a) 1)))
    (h'.read_old_basis hj' (fun z => ExchangeTree.Layout.first
      (s z.1).projection (u z.1).val z.2 (g z.1)) hFirst)

theorem Tape.budget_cap_row (h : Tape α enc s x) {u : ∀ a, FlowNode (s a)} {g : ∀ a, Good (s a)}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val))
    (hg : N enc (fun a => (g a).val)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) (.budgetCap (u a) (g a)))) := by
  let n := fun a => Layout.cols (s a)
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hu' := hu.pull Sigma.fst he
  have hg' := hg.pull Sigma.fst he
  have hj := ask_inner enc n
  have hCap := h'.budget_coeff (u := fun z : Index n => u z.1) (g := fun z => g z.1)
    (j := fun z => z.2) hu' hg' hj
  have hFirst := h'.first_coeff (u := fun z : Index n => u z.1) (g := fun z => g z.1)
    (j := fun z => z.2) hu' hg' hj
  have hDelta : Q (ask enc n) (fun z => (s z.1).delta) := (Q.const 1).div h'.src.loss.rat
  exact h.write_row (fun a => .budgetCap (u a) (g a)) (hCap.sub (hDelta.mul hFirst)) (Q.const 0)

theorem Tape.budget_mass_row (h : Tape α enc s x) {u : ∀ a, FlowNode (s a)}
    (hu : N enc (fun a => ExchangeTree.Layout.number (s a).projection (u a).val)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) (.budgetMass (u a)))) := by
  let n := fun a => Layout.cols (s a)
  let m := fun z : Index n => (s z.1).projection.I.m
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hu' := hu.pull Sigma.fst he
  have hj := ask_inner enc n
  have hf := ask_outer (ask enc n) m
  have h'' := h'.pull Sigma.fst hf
  have hBudget := Q.sum h'.src.goods
    (fun z g => (Layout.readFlow (s z.1) (Pi.single z.2 1)).budget (u z.1).val g)
    (h''.budget_coeff (u := fun z : Index m => u z.1.1) (g := fun z => z.2) (j := fun z => z.1.2)
      (hu'.pull Sigma.fst hf) (ask_inner (ask enc n) m) (hj.pull Sigma.fst hf))
  have hMass := h'.mass_coeff (u := fun z : Index n => u z.1) (j := fun z => z.2) hu' hj
  exact h.write_row (fun a => .budgetMass (u a)) (hBudget.sub hMass) (Q.const 0)

theorem Tape.root_budget_row (h : Tape α enc s x) {g : ∀ a, Good (s a)}
    (hg : N enc (fun a => (g a).val)) :
    ExchangeTree.Writer.W enc (fun a => rowWord (Layout.writeExplicit (s a) (.rootBudget (g a)))) := by
  let n := fun a => Layout.cols (s a)
  have he := ask_outer enc n
  have h' := h.pull Sigma.fst he
  have hj := ask_inner enc n
  have hu : N (ask enc n) (fun z => ExchangeTree.Layout.number (s z.1).projection ([] : FlowHistory (s z.1))) :=
    (N.const 0).congr (fun z => (root_number (s z.1)).symm)
  exact h.write_row (fun a => .rootBudget (g a))
    (h'.budget_coeff (u := fun z : Index n => ⟨[], by simp⟩) (g := fun z => g z.1)
      (j := fun z => z.2) hu (hg.pull Sigma.fst he) hj) (Q.const 0)

private abbrev histories (s : SMExchangeInput) :=
  ExchangeTree.Layout.count s.projection.I.n s.projection.h

private def history (s : SMExchangeInput) (j : Fin (histories s)) : FlowNode s :=
  (ExchangeTree.Layout.numbering s.projection s.projection.h).symm j

private theorem history_number (s : SMExchangeInput) (j : Fin (histories s)) :
    ExchangeTree.Layout.number s.projection (history s j).val = j.val := by
  rw [← ExchangeTree.Layout.numbering_val, history, Equiv.apply_symm_apply]

private def allIds (s : SMExchangeInput) : List (Layout.ExplicitId s) :=
  List.ofFn (fun j : Fin (Layout.cols s) => .nonneg j) ++
    List.ofFn (fun j : Fin (ExchangeTree.Layout.rows s.projection) =>
      .old (oldTag s j).1 (oldTag s j).2) ++
    [.rootLower] ++
    (List.ofFn (fun j : Fin (histories s) =>
      List.ofFn (fun g : Good s => Layout.ExplicitId.budgetCap (history s j) g))).flatten ++
    List.ofFn (fun j : Fin (histories s) => .budgetMass (history s j)) ++
    List.ofFn (fun g : Good s => .rootBudget g)

private theorem allIds_complete (s : SMExchangeInput) (k : Layout.ExplicitId s) : k ∈ allIds s := by
  cases k with
  | nonneg j =>
    have hh : Layout.ExplicitId.nonneg j ∈ List.ofFn (fun k => Layout.ExplicitId.nonneg k) :=
      List.mem_ofFn.mpr ⟨j, rfl⟩
    simp [allIds, hh]
  | old u r =>
    have hh : Layout.ExplicitId.old u r ∈ List.ofFn (fun j =>
        Layout.ExplicitId.old (oldTag s j).1 (oldTag s j).2) :=
      List.mem_ofFn.mpr ⟨ExchangeTree.Layout.row s.projection (u, r), by simp [oldTag]⟩
    simp [allIds, hh]
  | rootLower => simp [allIds]
  | budgetCap u g =>
    let j := ExchangeTree.Layout.numbering s.projection s.projection.h u
    have hj : history s j = u := by simp [history, j]
    have hh : Layout.ExplicitId.budgetCap u g ∈
        (List.ofFn (fun j : Fin (histories s) =>
          List.ofFn (fun g : Good s => Layout.ExplicitId.budgetCap (history s j) g))).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨g, by rw [hj]⟩⟩
    simp [allIds, hh]
  | budgetMass u =>
    let j := ExchangeTree.Layout.numbering s.projection s.projection.h u
    have hh : Layout.ExplicitId.budgetMass u ∈
        List.ofFn (fun j : Fin (histories s) => Layout.ExplicitId.budgetMass (history s j)) :=
      List.mem_ofFn.mpr ⟨j, by simp [history, j]⟩
    simp [allIds, hh]
  | rootBudget g =>
    have hh : Layout.ExplicitId.rootBudget g ∈ List.ofFn (fun g => Layout.ExplicitId.rootBudget g) :=
      List.mem_ofFn.mpr ⟨g, rfl⟩
    simp [allIds, hh]

private def allRows (s : SMExchangeInput) : List (ShortRow (Layout.cols s)) :=
  (allIds s).map (Layout.writeExplicit s)

private theorem allRows_complete (s : SMExchangeInput) (k : Layout.ExplicitId s) :
    Layout.writeExplicit s k ∈ allRows s := List.mem_map.mpr ⟨k, allIds_complete s k, rfl⟩

private theorem allRows_nonempty (s : SMExchangeInput) : allRows s ≠ [] := by
  intro he
  simpa [he] using allRows_complete s .rootLower

set_option maxHeartbeats 1700000 in
theorem Tape.all_rows (h : Tape α enc s x) :
    ExchangeTree.Writer.W enc (fun a => pack ((allRows (s a)).map rowWord)) := by
  let n := fun a => Layout.cols (s a)
  let o := fun a => ExchangeTree.Layout.rows (s a).projection
  let k := fun a => histories (s a)
  let m := fun a => (s a).projection.I.m
  let row (a : α) (id : Layout.ExplicitId (s a)) := rowWord (Layout.writeExplicit (s a) id)
  have hNonneg : ExchangeTree.Writer.W enc (fun a => tab (fun j : Fin (n a) => row a (.nonneg j))) :=
    W.table h.columns _ ((h.pull Sigma.fst (ask_outer enc n)).nonneg_row (fun z => z.2) (ask_inner enc n))
  have hRows := h.src.count.mul h.src.height
  have hOld : ExchangeTree.Writer.W enc (fun a => tab (fun j : Fin (o a) =>
      row a (.old (oldTag (s a) j).1 (oldTag (s a) j).2))) :=
    W.table hRows _ ((h.pull Sigma.fst (ask_outer enc o)).old_row (fun z => z.2) (ask_inner enc o))
  have hRoot := ForestWords.framed h.root_lower_row
  have hk := ask_outer enc k
  have h' := h.pull Sigma.fst hk
  have hId : N (ask enc k) (fun z =>
      ExchangeTree.Layout.number (s z.1).projection (history (s z.1) z.2).val) :=
    (ask_inner enc k).congr (fun z => (history_number (s z.1) z.2).symm)
  let m' := fun z : Index k => m z.1
  have hm := ask_outer (ask enc k) m'
  have h'' := h'.pull Sigma.fst hm
  have hCap : ExchangeTree.Writer.W (ask enc k) (fun z => tab (fun g : Good (s z.1) =>
      row z.1 (.budgetCap (history (s z.1) z.2) g))) :=
    W.table h'.src.goods _ (h''.budget_cap_row (u := fun z : Index m' => history (s z.1.1) z.1.2)
      (g := fun z => z.2) (hId.pull Sigma.fst hm) (ask_inner (ask enc k) m'))
  have hCapFlat : ExchangeTree.Writer.W enc (fun a =>
      pack (((List.ofFn (fun j : Fin (k a) =>
        List.ofFn (fun g : Good (s a) => Layout.ExplicitId.budgetCap (history (s a) j) g))).flatten).map (row a))) := by
    refine (ForestWords.gather h.src.count (fun a j => tab fun g => row a (.budgetCap (history (s a) j) g)) hCap).congr ?_
    intro a
    rw [ForestWords.pack_flatten, List.map_ofFn]
    simp only [tab, List.map_ofFn, Function.comp_def]
    rfl
  have hMass : ExchangeTree.Writer.W enc (fun a => tab (fun j : Fin (k a) =>
      row a (.budgetMass (history (s a) j)))) :=
    W.table h.src.count _ (h'.budget_mass_row (u := fun z : Index k => history (s z.1) z.2) hId)
  have hGood : ExchangeTree.Writer.W enc (fun a => tab (fun g : Good (s a) => row a (.rootBudget g))) :=
    W.table h.src.goods _ ((h.pull Sigma.fst (ask_outer enc m)).root_budget_row
      (g := fun z : Index m => z.2) (ask_inner enc m))
  refine (ForestWords.append hNonneg (ForestWords.append hOld (ForestWords.append hRoot
    (ForestWords.append hCapFlat (ForestWords.append hMass hGood))))).congr fun a => ?_
  simp only [allRows, allIds, List.map_append, List.map_map, List.map_ofFn, List.map_cons,
    List.map_nil, tab, pack, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, Function.comp_def, row]
  rfl

def input (s : SMExchangeInput) (x : Layout.Point s) : Word :=
  pack [s.word, pointWord x]

-- uses: Layout.explicit_of_no_violation
theorem run :
    ∃ (pick : ∀ s : SMExchangeInput, Layout.Point s → Option (ShortRow (Layout.cols s)))
      (P : OracleProgram) (C d : ℕ),
      (∀ s x r, pick s x = some r → (Layout.system s).ValidRow r ∧ r.Violated x) ∧
      (∀ s x, pick s x = none → Explicit (Layout.readFlow s x)) ∧
      ∀ s x pointCap, (pointWord x).length ≤ pointCap →
        OracleRuns P (valueOracle s.rawInstance) (input s x) (resultWord (pick s x)) 0
          (candidateTime C d s pointCap : ℝ) := by
  let A := Σ s : SMExchangeInput, Layout.Point s
  let req (a : A) := input a.1 a.2
  let tape : Tape A req Sigma.fst Sigma.snd := Tape.read
  obtain ⟨pick, hPick, hFound, hNone⟩ := scan (rows := fun a : A => allRows a.1)
    (fun a => allRows_nonempty a.1) tape.position tape.all_rows
  obtain ⟨f, hf, hFeq⟩ := hPick
  obtain ⟨P, C, d, hP⟩ := OracleProgram.implementPure hf
  refine ⟨fun s x => pick ⟨s, x⟩, P, C * 3 ^ d, d, ?_, ?_, ?_⟩
  · intro s x r hr
    obtain ⟨hMem, hViolation⟩ := hFound ⟨s, x⟩ r hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨Or.inl (Or.inl ⟨k, rfl⟩), hViolation⟩
  · intro s x hn
    apply Layout.explicit_of_no_violation s x
    cases he : Layout.firstExplicitViolation s x with
    | none => rfl
    | some k =>
      have hh := hNone ⟨s, x⟩ hn _ (allRows_complete s k)
      unfold Layout.firstExplicitViolation at he
      have hTrue := List.find?_some he
      have hv : (Layout.writeExplicit s k).Violated x := of_decide_eq_true hTrue
      exact (not_lt_of_ge hh hv).elim
  · intro s x pointCap hc
    have hx := hP (valueOracle s.rawInstance) (req ⟨s, x⟩)
    rw [hFeq ⟨s, x⟩] at hx
    apply hx.mono
    let b := Layout.cols s + s.bits + s.word.length + pointCap + 1
    have he : (input s x).length + 1 ≤ 3 * b := by
      simp only [input, b, pack, List.flatMap_cons, List.flatMap_nil, List.length_append,
        frame, List.length_replicate, List.length_cons, List.length_nil]
      omega
    have hr : ((input s x).length : ℝ) + 1 ≤ 3 * (b : ℝ) := by exact_mod_cast he
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr d) (by positivity)).trans ?_
    change (C : ℝ) * (3 * (b : ℝ)) ^ d ≤ ((C * 3 ^ d * b ^ d : ℕ) : ℝ)
    push_cast
    rw [mul_pow]
    exact le_of_eq (by ring)

end SantaClaus.Submodular.ExplicitScan

open scoped Classical
namespace SantaClaus.Submodular.DeletionWire

open Complexity FairDivision.Optimization ExchangeTree.Writer

private structure OutputCase where
  problem : SearchInput
  point : Layout.Point problem.val
  data : PathData (Layout.readFlow problem.val point)
  root : RootChoice data
  done : Finished root

private def request (p : SearchInput) (x : Layout.Point p.val) : Word :=
  pack [p.val.word, Oracle.pointWord x]

private def roundReply (a : OutputCase) : RoundReply (Layout.readFlow a.problem.val a.point) :=
  .inr ⟨a.data, a.root, a.done⟩

private def packet (a : OutputCase) : Word :=
  pack [request a.problem a.point, (roundReply a).word]

private def recordWord {s : SMExchangeInput} (p : RecordedPath s) : Word :=
  pack [trailBits s.projection p.path.trail, ratBits p.charge]

private def records (a : OutputCase) := a.done.state.recorded

private theorem readReply : ExchangeTree.Writer.W packet (fun a => (roundReply a).word) :=
  ((ExchangeTree.Writer.W.self packet).field (N.const 1)).congr fun a => by simp [packet, fieldAt_pack]

private theorem readRecords : ExchangeTree.Writer.W packet (fun a => pack ((records a).map recordWord)) :=
  (readReply.field (N.const 4)).congr fun a => by
    simp [roundReply, RoundReply.word, records, fieldAt_pack]
    rfl

private theorem readProblem : ExchangeTree.Writer.W packet (fun a => a.problem.val.word) :=
  (((ExchangeTree.Writer.W.self packet).field (N.const 0)).field (N.const 0)).congr fun a =>
    by simp [packet, request, fieldAt_pack]

private theorem readRequest : ExchangeTree.Writer.W packet (fun a => SantaClaus.request a.problem.val.projection.I
    a.problem.val.projection.h) :=
  ((readProblem.field (N.const 0)).field (N.const 0)).congr fun a =>
    by simp [SMExchangeInput.word, exchangeBits, fieldAt_pack]

private theorem readInstance : ExchangeTree.Writer.W packet (fun a => encode a.problem.val.projection.I) :=
  (readRequest.field (N.const 0)).congr fun a => by simp [SantaClaus.request, fieldAt_pack]

private theorem readAgents : N packet (fun a => a.problem.val.projection.I.n) := by
  have hb := readInstance.length.add (N.const 1)
  have hn : ExchangeTree.Writer.W packet (fun a => natBits a.problem.val.projection.I.n) :=
    (readInstance.field (N.const 0)).congr fun a => by simp [encode, fieldAt_pack]
  exact (hn.decode hb).congr fun a => cappedNat_bits (Capped.dimensions a.problem.val.projection.I).2

private theorem readLog : N packet (fun a => roundsLog a.problem.val.projection.I.n) := by
  refine (((N.const 2).mul readAgents).sub (N.const 1)).bits.length.congr fun a => ?_
  rw [roundsLog_eq, natBits, Nat.size_eq_bits_len]
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.size_le, Nat.clog_le_iff_le_pow (by decide)]
  have hn := a.problem.val.projection.hn
  omega

private theorem readKappa : N packet (fun a => a.problem.val.kappa) := by
  have hh : N packet (fun a => a.problem.val.projection.h) :=
    ((readRequest.field (N.const 1)).decode readLog).congr fun a => by
      simp [SantaClaus.request, fieldAt_pack, cappedNat_bits a.problem.val.projection.depth.2]
  exact (N.const 256).mul ((((N.const 2).mul readLog).add hh).add (N.const 10))

private def count (a : OutputCase) : ℕ := (records a).length
private abbrev RecordIndex := Index count
private def indexed (z : RecordIndex) := (records z.1).get z.2
private def trails (z : RecordIndex) := (indexed z).path.trail

private theorem readCount : N packet count :=
  BatchWords.size (l := records) (code := fun _ => recordWord) readRecords

private theorem readTrail : ExchangeTree.Writer.W (ask packet count) (fun z : RecordIndex =>
    trailBits z.1.problem.val.projection (trails z)) := by
  have h := readRecords.pull Sigma.fst (ask_outer packet count)
  have hpath := BatchWords.atIndex (l := fun z : RecordIndex => records z.1) (code := fun _ => recordWord)
    h (fun z => z.2) (ask_inner packet count)
  exact (hpath.field (N.const 0)).congr fun z => by simp [recordWord, trails, indexed, fieldAt_pack]

private def tipIndex (z : RecordIndex) : Fin (trails z).2.length :=
  ⟨(trails z).2.length - 1, by
    have h := (indexed z).path.first_eq
    have hp : 0 < (trails z).2.length := by
      apply List.length_pos_iff.mpr
      intro hn
      change (trails z).2.head? = some _ at h
      simp [hn] at h
    omega⟩

private def tip (z : RecordIndex) : Good z.1.problem.val := (trails z).2.get (tipIndex z)

private theorem tip_exact (z : RecordIndex) : (trails z).2.getLast? = some (tip z) := by
  rw [List.getLast?_eq_getElem?]
  change (trails z).2[(tipIndex z).val]? = some (tip z)
  simp [tip]

private theorem readTip : ExchangeTree.Writer.W (ask packet count) (fun z : RecordIndex => natBits (tip z).val) := by
  have hg : ExchangeTree.Writer.W (ask packet count) (fun z : RecordIndex => pack ((trails z).2.map fun g => natBits g.val)) :=
    (readTrail.field (N.const 1)).congr fun z => by simp [trailBits, fieldAt_pack]
  have hn := BatchWords.size (l := fun z : RecordIndex => (trails z).2)
    (code := fun _ g => natBits g.val) hg
  have hi : N (ask packet count) (fun z : RecordIndex => (tipIndex z).val) := hn.sub (N.const 1)
  exact BatchWords.atIndex (l := fun z : RecordIndex => (trails z).2)
    (code := fun _ g => natBits g.val) hg tipIndex hi

private theorem readMember {X : Type} {e : X → Word} {n : X → ℕ}
    (g : ∀ x, Fin (n x)) (xs : ∀ x, List (Fin (n x)))
    (hGood : ExchangeTree.Writer.W e (fun x => natBits (g x).val))
    (hList : ExchangeTree.Writer.W e (fun x => pack ((xs x).map fun g => natBits g.val))) : P e (fun x => g x ∈ xs x) := by
  let k (x : X) := (xs x).length
  let entry (z : Index k) := (xs z.1).get z.2
  have hk : N e k := BatchWords.size (l := xs) (code := fun _ g => natBits g.val) hList
  have hOuter := ask_outer e k
  have hEntries : ExchangeTree.Writer.W (ask e k) (fun z => natBits (entry z).val) :=
    BatchWords.atIndex (l := fun z : Index k => xs z.1) (code := fun _ g => natBits g.val)
      (hList.pull Sigma.fst hOuter) (fun z => z.2) (ask_inner e k)
  obtain ⟨u,hu,eu⟩ := hEntries
  obtain ⟨v,hv,ev⟩ := hGood.pull Sigma.fst hOuter
  have hEq : P (ask e k) (fun z => entry z = g z.1) := by
    refine ⟨_, FPWordPredicates.wordEq hu hv, ?_⟩
    intro z
    rw [eu,ev]
    exact ⟨fun h => Fin.ext (natBits_injective h), fun h => congrArg (fun x => natBits x.val) h⟩
  refine (ExchangeTree.RouteWords.test hk (fun x j => (xs x).get j = g x) hEq).congr ?_
  intro x
  exact (List.mem_iff_get).symm

private theorem listCount_sum {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.map (fun x => if p x then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih, Nat.add_comm]

private theorem readTipLoad : N (ask packet count) (fun z : RecordIndex =>
    z.1.done.state.load (tip z)) := by
  let k (z : RecordIndex) := count z.1
  let y (u : Index k) := (records u.1.1).get u.2
  let goods (u : Index k) := (y u).path.trail.2
  let g (u : Index k) := tip u.1
  let v (z : RecordIndex) (j : Fin (k z)) :=
    if tip z ∈ ((records z.1).get j).path.trail.2 then 1 else 0
  have hA := ask_outer packet count
  have hB := ask_outer (ask packet count) k
  have hCount : N (ask packet count) k := readCount.pull Sigma.fst hA
  have ha := (readRecords.pull Sigma.fst hA).pull Sigma.fst hB
  have hEntry : ExchangeTree.Writer.W (ask (ask packet count) k) (fun u => recordWord (y u)) :=
    BatchWords.atIndex (l := fun u : Index k => records u.1.1) (code := fun _ => recordWord)
      ha (fun u => u.2) (ask_inner (ask packet count) k)
  have hGoods : ExchangeTree.Writer.W (ask (ask packet count) k) (fun u => pack ((goods u).map fun j => natBits j.val)) :=
    ((hEntry.field (N.const 0)).field (N.const 1)).congr fun u =>
      by simp [goods, recordWord, trailBits, fieldAt_pack]
  have hMem := readMember g goods (readTip.pull Sigma.fst hB) hGoods
  have hn : N (ask (ask packet count) k) (fun u => v u.1 u.2) :=
    hMem.selectNat (N.const 1) (N.const 0)
  refine (N.sum hCount v hn).congr fun z => ?_
  have hsum : (∑ j : Fin (k z), v z j) =
      ((records z.1).map (fun p => if tip z ∈ p.path.trail.2 then 1 else 0)).sum := by
    have hh := List.sum_ofFn
      (f := (fun p : RecordedPath z.1.problem.val => if tip z ∈ p.path.trail.2 then 1 else 0)
        ∘ (records z.1).get)
    rw [← List.map_ofFn, List.ofFn_get] at hh
    exact hh.symm
  rw [hsum, listCount_sum]
  simp [ProcessState.load, trailLoad, records, List.filter_map, Function.comp_def]

private theorem keep_iff (z : RecordIndex) :
    ¬ (z.1.problem.val.kappa < z.1.done.state.load (tip z)) ↔
      ¬ ∃ g, (indexed z).path.freeEnd g ∧ z.1.problem.val.kappa < z.1.done.state.load g := by
  apply not_congr
  constructor
  · intro h
    exact ⟨tip z, ⟨tip_exact z, overloaded_is_free z.1.done (tip z) h⟩, h⟩
  · rintro ⟨g, ⟨hg, _⟩, h⟩
    have htip := Option.some.inj ((tip_exact z).symm.trans hg)
    simpa only [htip] using h


private theorem packFilter {α : Type} (p : α → Prop) [DecidablePred p]
    (code : α → Word) (l : List α) :
    pack ((l.filter p).map code) =
      (l.map fun a => if p a then frame (code a) else []).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hi : ((l.filter p).map code).flatMap frame =
        (l.map fun x => if p x then frame (code x) else []).flatten := ih
    by_cases hh : p a <;> simp [pack, hh, hi]

private theorem readSurvivors : ExchangeTree.Writer.W packet (fun a =>
    pack (((surviving a.done.state).map fun p => p.path.trail).map (trailBits a.problem.val.projection))) := by
  have hc := readKappa.pull Sigma.fst (ask_outer packet count)
  have hKeep : P (ask packet count) (fun z : RecordIndex =>
      ¬ ∃ g, (indexed z).path.freeEnd g ∧ z.1.problem.val.kappa < z.1.done.state.load g) :=
    (hc.lt readTipLoad).not.congr keep_iff
  have hEntry := ForestWords.choice hKeep (ForestWords.framed readTrail)
    (ForestWords.empty (ask packet count))
  refine (ForestWords.gather readCount (fun a j =>
    if ¬ ∃ g, ((records a).get j).path.freeEnd g ∧ a.problem.val.kappa < a.done.state.load g
    then frame (trailBits a.problem.val.projection ((records a).get j).path.trail) else []) hEntry).congr ?_
  intro a
  have hw := List.map_ofFn (f := (records a).get) (g := fun p =>
    if ¬ ∃ g, p.path.freeEnd g ∧ a.problem.val.kappa < a.done.state.load g
    then frame (trailBits a.problem.val.projection p.path.trail) else [])
  rw [List.ofFn_get] at hw
  unfold surviving
  change (List.ofFn ((fun p =>
    if ¬ ∃ g, p.path.freeEnd g ∧ a.problem.val.kappa < a.done.state.load g
    then frame (trailBits a.problem.val.projection p.path.trail) else []) ∘ (records a).get)).flatten = _
  rw [← hw, List.map_map]
  exact (packFilter _ _ _).symm

private theorem packFour {X : Type} {enc : X → Word}
    {w₀ w₁ w₂ w₃ : X → Word} (h₀ : ExchangeTree.Writer.W enc w₀) (h₁ : ExchangeTree.Writer.W enc w₁) (h₂ : ExchangeTree.Writer.W enc w₂) (h₃ : ExchangeTree.Writer.W enc w₃) :
    ExchangeTree.Writer.W enc (fun a => pack [w₀ a,w₁ a,w₂ a,w₃ a]) := by
  have h := ForestWords.append (ForestWords.framed h₀)
    (ForestWords.append (ForestWords.framed h₁)
      (ForestWords.append (ForestWords.framed h₂) (ForestWords.framed h₃)))
  simpa only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

private theorem readSuccess : ExchangeTree.Writer.W packet (fun a =>
    (checkedRoundReply a.problem a.point (roundReply a)).word SMExchange.word) := by
  have hInitial := readReply.field (N.const 1)
  have hEndpoints := readReply.field (N.const 2)
  have hActive := readReply.field (N.const 3)
  have hPayload := packFour hInitial hEndpoints hActive readSurvivors
  have hTag : ExchangeTree.Writer.W packet (fun _ => [true]) := ⟨_, constFn_mem_FP [true], fun _ => rfl⟩
  refine (hTag.pair hPayload).congr ?_
  intro a
  obtain ⟨e, he, hInit, hEnd, hAct, hPaths⟩ := checkedRoundReply_trails a.problem a.point a.done
  simp [roundReply, he, Oracle.CutOrOutput.word, SMExchange.word,
    RoundReply.word, fieldAt_pack, hInit, hEnd, hAct, hPaths]

open scoped Classical in
private def finishWire (f : Word → Word) (w : Word) : Word :=
  let r := fieldAt w 1
  if fieldAt r 0 = [false] then r else f w

private theorem finishWire_fp {f : Word → Word} (hf : f ∈ FP) : finishWire f ∈ FP := by
  let r (w : Word) := fieldAt w 1
  let tag (w : Word) := fieldAt (r w) 0
  have hr : r ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have ht : tag ∈ FP := fieldAt_fp hr (UnaryFn.const 0)
  have hp := FPWordPredicates.wordEq ht (constFn_mem_FP [false])
  exact mem_FP_of_eq (g := finishWire f) (hp.ite_mem_FP hr hf) (fun _ => rfl)

theorem compile :
    ∃ finish : Word → Word, finish ∈ FP ∧
      ∀ (p : SearchInput) (x : Layout.Point p.val) (r : RoundReply (Layout.readFlow p.val x)),
      finish (pack [request p x, r.word]) = (checkedRoundReply p x r).word SMExchange.word := by
  obtain ⟨f, hf, he⟩ := readSuccess
  refine ⟨finishWire f, finishWire_fp hf, ?_⟩
  intro p x r
  cases r with
  | inl cut =>
    simp [finishWire, checkedRoundReply, Oracle.CutOrOutput.word, RoundReply.word, fieldAt_pack]
  | inr successful =>
    obtain ⟨D,root,done⟩ := successful
    let a : OutputCase := ⟨p,x,D,root,done⟩
    have ha := he a
    change finishWire f (packet a) = _
    have hh : fieldAt (fieldAt (packet a) 1) 0 = [true] := by
      simp [packet, roundReply, RoundReply.word, fieldAt_pack]
    simp only [finishWire, hh, List.cons.injEq, Bool.true_eq_false, false_and, ite_false, ha]
    rfl

end SantaClaus.Submodular.DeletionWire

open scoped Classical

namespace SantaClaus.Submodular.CandidateOuter

open Complexity SantaClaus.Oracle FairDivision.Optimization

private theorem traceOutputLength {P : OracleProgram} {oracle : WordOracle} {M : Machine}
    {input output : Word} {calls : List OracleCall} {time : ℕ}
    (h : OracleTrace P oracle M input output calls time) : output.length ≤ time := by
  induction h with
  | done hr => omega
  | ask hr hreply hrest ih => omega

private theorem runOutputLength {P : OracleProgram} {oracle : WordOracle}
    {input output : Word} {q : ℕ} {t : ℝ}
    (h : OracleRuns P oracle input output q t) : (output.length : ℝ) ≤ t := by
  obtain ⟨calls, elapsed, trace, _, ht⟩ := h
  exact (show (output.length : ℝ) ≤ elapsed by exact_mod_cast traceOutputLength trace).trans ht

private theorem fpPackPair {a b : Word → Word} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun w => pack [a w, b w]) ∈ FP := by
  simpa only [pack, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    Cobham.appendFn_mem_FP (frame_fp ha) (frame_fp hb)

private theorem pairLength (a b : Word) :
    (pack [a,b]).length = 2 * a.length + 2 * b.length + 2 := by
  simp [pack, frame]
  omega

private def Dialogue {X : Type} (T : Scale X) (oracle : X → WordOracle)
    (input output : X → Word) (budget : X → ℕ) : Prop :=
  ∃ (P : OracleProgram) (t : X → ℝ), T.Small t ∧ ∀ x,
    ∃ q ≤ budget x, OracleRuns P (oracle x) (input x) (output x) q (t x)

private theorem Dialogue.size {X : Type} {T : Scale X} {oracle : X → WordOracle}
    {input output : X → Word} {budget : X → ℕ}
    (h : Dialogue T oracle input output budget) : T.Small (fun x => (output x).length) := by
  obtain ⟨P,t,ht,hP⟩ := h
  refine ht.mono fun x => ?_
  obtain ⟨q,hq,hr⟩ := hP x
  exact runOutputLength hr

private theorem Dialogue.pure {X : Type} {T : Scale X} {oracle : X → WordOracle}
    {input output : X → Word} {budget : X → ℕ}
    (hinput : T.Small (fun x => (input x).length))
    {f : Word → Word} (hf : f ∈ FP) (he : ∀ x, f (input x) = output x) :
    Dialogue T oracle input output budget := by
  obtain ⟨P,C,d,hP⟩ := OracleProgram.implementPure hf
  refine ⟨P, _, hinput.poly (fun _ => by positivity) C d, fun x => ⟨0, Nat.zero_le _, ?_⟩⟩
  exact he x ▸ hP (oracle x) (input x)

private theorem Dialogue.seq {X : Type} {T : Scale X} {oracle : X → WordOracle}
    {input mid output : X → Word} {b c : X → ℕ}
    (h : Dialogue T oracle input mid b) (k : Dialogue T oracle mid output c) :
    Dialogue T oracle input output (fun x => b x + c x) := by
  obtain ⟨P,t,ht,hP⟩ := h
  obtain ⟨Q,u,hu,hQ⟩ := k
  obtain ⟨R,C,d,hR⟩ := OracleProgram.seq P Q
  have h0 (x : X) : 0 ≤ t x + u x := by
    obtain ⟨q,hq,hr⟩ := hP x
    obtain ⟨r,hs,hsr⟩ := hQ x
    exact add_nonneg ((Nat.cast_nonneg _).trans (runOutputLength hr))
      ((Nat.cast_nonneg _).trans (runOutputLength hsr))
  refine ⟨R, _, (ht.add hu).poly h0 C d, fun x => ?_⟩
  obtain ⟨q,hq,hr⟩ := hP x
  obtain ⟨r,hs,hsr⟩ := hQ x
  exact ⟨q+r, Nat.add_le_add hq hs, hR _ _ _ _ _ _ _ _ hr hsr⟩

private theorem Dialogue.retainInput {X : Type} {T : Scale X} {oracle : X → WordOracle}
    {input output : X → Word} {budget : X → ℕ}
    (h : Dialogue T oracle input output budget)
    (hinput : T.Small (fun x => (input x).length)) :
    Dialogue T oracle input (fun x => pack [input x, output x]) budget := by
  obtain ⟨P,t,ht,hP⟩ := h
  obtain ⟨R,C,d,hR⟩ := OracleProgram.retain P
  have h0 (x : X) : 0 ≤ t x + (input x).length + (input x).length := by
    obtain ⟨q,hq,hr⟩ := hP x
    have hh := (Nat.cast_nonneg _).trans (runOutputLength hr)
    positivity
  have joined : Dialogue T oracle (fun x => pack [input x, input x])
      (fun x => pack [input x, output x]) budget := by
    refine ⟨R, _, ((ht.add hinput).add hinput).poly h0 C d, fun x => ?_⟩
    obtain ⟨q,hq,hr⟩ := hP x
    exact ⟨q,hq,hR _ _ _ _ _ _ hr⟩
  have duplicate : Dialogue T oracle input (fun x => pack [input x, input x]) (fun _ => 0) :=
    Dialogue.pure hinput (fpPackPair id_mem_FP id_mem_FP) (fun _ => rfl)
  simpa only [Nat.zero_add] using duplicate.seq joined

private def subtypeScale {X : Type} (T : Scale X) (p : X → Prop) : Scale {x // p x} where
  bound x := T.bound x.1
  one x := T.one x.1

private theorem subtypeScale_small {X : Type} {T : Scale X} {g : X → ℝ}
    (h : T.Small g) (p : X → Prop) : (subtypeScale T p).Small (fun x => g x.1) := by
  obtain ⟨C,d,h⟩ := h
  exact ⟨C,d,fun x => h x.1⟩

private theorem choiceDialogue {X : Type} {T : Scale X} {oracle : X → WordOracle}
    {input choice output : X → Word} {test : X → Bool} {budget : X → ℕ}
    (select : T.Call input (fun x => branchInput (test x) (choice x)))
    (yes : Dialogue (subtypeScale T (fun x => test x = true)) (fun x => oracle x.1)
      (fun x => choice x.1) (fun x => output x.1) (fun x => budget x.1))
    (no : Dialogue (subtypeScale T (fun x => test x = false)) (fun x => oracle x.1)
      (fun x => choice x.1) (fun x => output x.1) (fun x => budget x.1)) :
    Dialogue T oracle input output budget := by
  obtain ⟨M,t,ht,hM⟩ := select
  obtain ⟨Y,v,hv,hY⟩ := yes
  obtain ⟨N,u,hu,hN⟩ := no
  obtain ⟨P,C,d,hP⟩ := OracleProgram.branch M Y N
  let stageTime (x : X) : ℝ :=
    if h : test x = true then v ⟨x,h⟩ else u ⟨x,Bool.eq_false_iff.mpr h⟩
  obtain ⟨Cv,dv,hv⟩ := hv
  obtain ⟨Cu,du,hu⟩ := hu
  have hv' : T.Small stageTime := by
    refine ⟨Cv + Cu, dv + du, fun x => ?_⟩
    have h₀ : 0 ≤ T.bound x := zero_le_one.trans (T.one x)
    by_cases hx : test x = true
    · rw [show stageTime x = v ⟨x,hx⟩ by simp [stageTime,hx]]
      exact (hv ⟨x,hx⟩).trans (mul_le_mul
        (by exact_mod_cast Nat.le_add_right Cv Cu)
        (pow_le_pow_right₀ (T.one x) (Nat.le_add_right dv du))
        (pow_nonneg h₀ _) (Nat.cast_nonneg _))
    · rw [show stageTime x = u ⟨x,Bool.eq_false_iff.mpr hx⟩ by simp [stageTime,hx]]
      exact (hu ⟨x,Bool.eq_false_iff.mpr hx⟩).trans (mul_le_mul
        (by exact_mod_cast Nat.le_add_left Cu Cv)
        (pow_le_pow_right₀ (T.one x) (Nat.le_add_left du dv))
        (pow_nonneg h₀ _) (Nat.cast_nonneg _))
  have hRun (x : X) : ∃ q ≤ budget x,
      OracleRuns (if test x then Y else N) (oracle x) (choice x) (output x) q (stageTime x) := by
    cases hx : test x with
    | false => simpa [stageTime,hx] using hN ⟨x,hx⟩
    | true => simpa [stageTime,hx] using hY ⟨x,hx⟩
  have h0 (x : X) : 0 ≤ t x + stageTime x := by
    obtain ⟨q,hq,hr⟩ := hRun x
    exact add_nonneg ((Nat.cast_nonneg _).trans (hM x).length_le)
      ((Nat.cast_nonneg _).trans (runOutputLength hr))
  refine ⟨P, _, (ht.add hv').poly h0 C d, fun x => ?_⟩
  obtain ⟨q,hq,hr⟩ := hRun x
  exact ⟨q,hq,hP _ _ _ _ _ _ _ _ (hM x) hr⟩


private def request (p : SearchInput) (x : Layout.Point p.val) : Word :=
  pack [p.val.word, Oracle.pointWord x]

private def scanWord {d : ℕ} : Option (ShortRow d) → Word
  | none => pack [[true]]
  | some r => pack [[false], rowWord r]

private def selectResult (w : Word) : Word :=
  let reply := fieldAt w 1
  if fieldAt reply 0 = [true] then branchInput true (fieldAt w 0) else branchInput false reply

private theorem selectResult_fp : selectResult ∈ FP := by
  let reply (w : Word) := fieldAt w 1
  let carry (w : Word) := fieldAt w 0
  let tag (w : Word) := fieldAt (reply w) 0
  have hr : reply ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 1)
  have hc : carry ∈ FP := fieldAt_fp id_mem_FP (UnaryFn.const 0)
  have ht : tag ∈ FP := fieldAt_fp hr (UnaryFn.const 0)
  have hp := FPWordPredicates.wordEq ht (constFn_mem_FP [true])
  have htrue := fpPackPair (constFn_mem_FP [true]) hc
  have hfalse := fpPackPair (constFn_mem_FP [false]) hr
  have he := hp.ite_mem_FP htrue hfalse
  exact mem_FP_of_eq (g := selectResult) he (fun _ => rfl)

private theorem selectResult_exact {d : ℕ} (input : Word) (answer : Option (ShortRow d)) :
    selectResult (pack [input, scanWord answer]) =
      branchInput answer.isNone (if answer.isNone then input else scanWord answer) := by
  cases answer <;> simp [selectResult, scanWord, fieldAt_pack]

private structure Case where
  problem : SearchInput
  point : Layout.Point problem.val
  cap : ℕ
  point_bound : (Oracle.pointWord point).length ≤ cap

private def caseScale : Scale Case where
  bound z := (Layout.cols z.problem.val + z.problem.val.bits +
    z.problem.val.word.length + z.cap + 1 : ℕ)
  one z := by
    exact_mod_cast (Nat.succ_pos
      (Layout.cols z.problem.val + z.problem.val.bits + z.problem.val.word.length + z.cap))

private theorem caseInput_small : caseScale.Small
    (fun z => (request z.problem z.point).length) := by
  refine ⟨2, 1, fun z => ?_⟩
  have he : (request z.problem z.point).length ≤
      2 * (Layout.cols z.problem.val + z.problem.val.bits + z.problem.val.word.length + z.cap + 1) := by
    rw [request, pairLength]
    have hh := z.point_bound
    omega
  simp only [caseScale, Nat.cast_ofNat, pow_one]
  exact_mod_cast he

private theorem candidateTime_small (C d : ℕ) :
    caseScale.Small (fun z => (candidateTime C d z.problem.val z.cap : ℝ)) := by
  refine ⟨C, d, fun z => ?_⟩
  simp only [candidateTime, caseScale, Nat.cast_mul, Nat.cast_pow, le_refl]

open scoped Classical in
private def candidateDecision
    (pick : ∀ s : SMExchangeInput, Layout.Point s → Option (ShortRow (Layout.cols s)))
    (hfound : ∀ s x r, pick s x = some r → (Layout.system s).ValidRow r ∧ r.Violated x)
    (roundReply : ∀ p : SearchInput, ∀ x : Layout.Point p.val, pick p.val x = none →
      RoundReply (Layout.readFlow p.val x))
    (p : SearchInput) (x : Layout.Point p.val) :
    CutOrOutput (Layout.system p.val) (SMExchange p.val) x :=
  match h : pick p.val x with
  | some r => .cut r (hfound p.val x r h).1 (hfound p.val x r h).2
  | none => checkedRoundReply p x (roundReply p x h)

private theorem candidateDecision_hit
    (pick : ∀ s : SMExchangeInput, Layout.Point s → Option (ShortRow (Layout.cols s)))
    (hfound : ∀ s x r, pick s x = some r → (Layout.system s).ValidRow r ∧ r.Violated x)
    (roundReply : ∀ p : SearchInput, ∀ x : Layout.Point p.val, pick p.val x = none →
      RoundReply (Layout.readFlow p.val x))
    (p : SearchInput) (x : Layout.Point p.val) {r : ShortRow (Layout.cols p.val)}
    (h : pick p.val x = some r) :
    (candidateDecision pick hfound roundReply p x).word SMExchange.word = scanWord (some r) := by
  unfold candidateDecision
  split
  · rename_i row hrow
    have eq : row = r := Option.some.inj (hrow.symm.trans h)
    subst row
    rfl
  · rename_i hnone
    simp [h] at hnone

private theorem candidateDecision_pass
    (pick : ∀ s : SMExchangeInput, Layout.Point s → Option (ShortRow (Layout.cols s)))
    (hfound : ∀ s x r, pick s x = some r → (Layout.system s).ValidRow r ∧ r.Violated x)
    (roundReply : ∀ p : SearchInput, ∀ x : Layout.Point p.val, pick p.val x = none →
      RoundReply (Layout.readFlow p.val x))
    (p : SearchInput) (x : Layout.Point p.val) (h : pick p.val x = none) :
    candidateDecision pick hfound roundReply p x = checkedRoundReply p x (roundReply p x h) := by
  unfold candidateDecision
  split
  · rename_i row hrow
    simp [h] at hrow
  · rfl

set_option maxHeartbeats 7000000 in
theorem compose_candidate
    (pick : ∀ s : SMExchangeInput, Layout.Point s → Option (ShortRow (Layout.cols s)))
    (scan : OracleProgram) (S sDegree : ℕ)
    (hfound : ∀ s x r, pick s x = some r → (Layout.system s).ValidRow r ∧ r.Violated x)
    (hpass : ∀ s x, pick s x = none → Explicit (Layout.readFlow s x))
    (hscan : ∀ (p : SearchInput) (x : Layout.Point p.val) (cap : ℕ), (Oracle.pointWord x).length ≤ cap →
      OracleRuns scan (valueOracle p.val.rawInstance) (request p x) (scanWord (pick p.val x)) 0
        (candidateTime S sDegree p.val cap : ℝ))
    (round : OracleProgram) (R rDegree : ℕ)
    (hround : ∀ (s : SMExchangeInput) (x : Layout.Point s) (cap : ℕ),
      (Oracle.pointWord x).length ≤ cap →
      lossSC s.projection.I.n s.projection.h < s.projection.I.m →
      Explicit (Layout.readFlow s x) →
      ∃ z : RoundReply (Layout.readFlow s x),
        StageRuns round s.rawInstance (pack [s.word, Oracle.pointWord x]) z.word
          (candidateQueryBound s) (candidateTime R rDegree s cap : ℝ))
    (finish : Word → Word) (hfinishFP : finish ∈ FP)
    (hfinish : ∀ (p : SearchInput) (x : Layout.Point p.val) (roundReply : RoundReply (Layout.readFlow p.val x)),
      finish (pack [request p x, roundReply.word]) = (checkedRoundReply p x roundReply).word SMExchange.word) :
    ∃ (decidePoint : ∀ p : SearchInput, CandidateDecision p) (P : OracleProgram) (C d : ℕ),
      (searchFamily decidePoint).CallbackRuns P (fun p => candidateQueryBound p.val)
        (fun p cap => candidateTime C d p.val cap) := by
  let typedRound (p : SearchInput) (x : Layout.Point p.val) (h : pick p.val x = none) :=
    (hround p.val x (Oracle.pointWord x).length le_rfl p.property (hpass _ _ h)).choose
  let decidePoint := candidateDecision pick hfound typedRound
  let req (z : Case) := request z.problem z.point
  let oracle (z : Case) := valueOracle z.problem.val.rawInstance
  let scanned (z : Case) := scanWord (pick z.problem.val z.point)
  let picked (z : Case) := pick z.problem.val z.point
  let test (z : Case) := (picked z).isNone
  let choice (z : Case) := if test z then req z else scanned z
  let output (z : Case) := (decidePoint z.problem z.point).word SMExchange.word
  let budget (z : Case) := candidateQueryBound z.problem.val
  let passType := {z : Case // test z = true}
  let failType := {z : Case // test z = false}
  have hpicked (z : passType) : pick z.val.problem.val z.val.point = none := by
    have hz := z.property
    change (pick z.val.problem.val z.val.point).isNone = true at hz
    cases h : pick z.val.problem.val z.val.point <;> simp_all
  let roundReply (z : passType) := typedRound z.val.problem z.val.point (hpicked z)
  have hScanRun : Dialogue caseScale oracle req scanned (fun _ => 0) := by
    refine ⟨scan, _, candidateTime_small S sDegree, fun z => ?_⟩
    exact ⟨0, le_rfl, hscan z.problem z.point z.cap z.point_bound⟩
  have hScanned := hScanRun.retainInput caseInput_small
  have hselector : caseScale.Call (fun z => pack [req z, scanned z])
      (fun z => branchInput (test z) (choice z)) := by
    apply Scale.fp hScanned.size selectResult_fp
    intro z
    exact selectResult_exact (req z) (picked z)
  have hRawRound : Dialogue (subtypeScale caseScale (fun z => test z = true))
      (fun z : passType => oracle z.val) (fun z => req z.val) (fun z => (roundReply z).word)
      (fun z => budget z.val) := by
    refine ⟨round, _, subtypeScale_small (candidateTime_small R rDegree) _, fun z => ?_⟩
    let minCap := (Oracle.pointWord z.val.point).length
    obtain ⟨q,hq,hr⟩ := (hround z.val.problem.val z.val.point minCap le_rfl
      z.val.problem.property (hpass _ _ (hpicked z))).choose_spec
    refine ⟨q,hq,hr.mono ?_⟩
    have hh := z.val.point_bound
    have ht : candidateTime R rDegree z.val.problem.val minCap ≤
        candidateTime R rDegree z.val.problem.val z.val.cap := by
      unfold candidateTime
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      dsimp only [minCap]
      omega
    exact_mod_cast ht
  have hRetRound := hRawRound.retainInput (subtypeScale_small caseInput_small _)
  have hFinish : Dialogue (subtypeScale caseScale (fun z => test z = true))
      (fun z : passType => oracle z.val) (fun z => pack [req z.val, (roundReply z).word])
      (fun z => output z.val) (fun _ => 0) := by
    apply Dialogue.pure hRetRound.size hfinishFP
    intro z
    rw [hfinish]
    have he := candidateDecision_pass pick hfound typedRound z.val.problem z.val.point (hpicked z)
    change (checkedRoundReply z.val.problem z.val.point (roundReply z)).word SMExchange.word =
      (candidateDecision pick hfound typedRound z.val.problem z.val.point).word SMExchange.word
    rw [he]
  have hYes : Dialogue (subtypeScale caseScale (fun z => test z = true))
      (fun z : passType => oracle z.val) (fun z => choice z.val) (fun z => output z.val)
      (fun z => budget z.val) := by
    have hy := hRetRound.seq hFinish
    obtain ⟨P,t,ht,hP⟩ := hy
    refine ⟨P,t,ht,fun z => ?_⟩
    simpa only [choice, z.property, ite_true, Nat.add_zero] using hP z
  have hNo : Dialogue (subtypeScale caseScale (fun z => test z = false))
      (fun z : failType => oracle z.val) (fun z => choice z.val) (fun z => output z.val)
      (fun z => budget z.val) := by
    have hlen : (subtypeScale caseScale (fun z => test z = false)).Small
        (fun z : failType => (choice z.val).length) := by
      have hreply := subtypeScale_small hScanRun.size (fun z => test z = false)
      apply hreply.mono
      intro z
      simp [choice,z.property]
    apply Dialogue.pure hlen id_mem_FP
    intro z
    have hz := z.property
    change (pick z.val.problem.val z.val.point).isNone = false at hz
    cases hs : pick z.val.problem.val z.val.point with
    | none => simp [hs] at hz
    | some row =>
      have hw := candidateDecision_hit pick hfound typedRound z.val.problem z.val.point hs
      change choice z.val = (candidateDecision pick hfound typedRound z.val.problem z.val.point).word SMExchange.word
      rw [hw]
      simp [choice, test, picked, scanned, hs]
  have h := hScanned.seq (choiceDialogue hselector hYes hNo)
  obtain ⟨P,t,⟨C,d,ht⟩,hP⟩ := h
  refine ⟨decidePoint, P, C, d, ?_⟩
  intro p x cap hcap
  let z : Case := ⟨p,x,cap,hcap⟩
  obtain ⟨q,hq,hr⟩ := hP z
  change q ≤ 0 + candidateQueryBound p.val at hq
  rw [Nat.zero_add] at hq
  have htime : t z ≤ (candidateTime C d p.val cap : ℝ) := by
    have h := ht z
    change t z ≤ (C : ℝ) *
      ((Layout.cols p.val + p.val.bits + p.val.word.length + cap + 1 : ℕ) : ℝ) ^ d at h
    simpa only [candidateTime, Nat.cast_mul, Nat.cast_pow] using h
  exact ⟨q, hq, hr.mono htime⟩

end SantaClaus.Submodular.CandidateOuter

namespace SantaClaus.Submodular
open SantaClaus.Oracle

private theorem candidate_of_roundPoint
    (hRound : ∃ (P : OracleProgram) (C d : ℕ), ∀ (s : SMExchangeInput) (x : Layout.Point s)
      (pointCap : ℕ), (Oracle.pointWord x).length ≤ pointCap →
      lossSC s.projection.I.n s.projection.h < s.projection.I.m →
      Explicit (Layout.readFlow s x) →
      ∃ z : RoundReply (Layout.readFlow s x),
        StageRuns P s.rawInstance (pack [s.word, Oracle.pointWord x]) z.word
          (candidateQueryBound s) (candidateTime C d s pointCap : ℝ)) :
    ∃ (decidePoint : ∀ p : SearchInput, CandidateDecision p) (P : OracleProgram) (C d : ℕ),
      (searchFamily decidePoint).CallbackRuns P (fun p => candidateQueryBound p.val)
        (fun p cap => candidateTime C d p.val cap) := by
  obtain ⟨pick, scan, S, sDegree, hfound, hpass, hscan⟩ := ExplicitScan.run
  obtain ⟨round, R, rDegree, hround⟩ := hRound
  obtain ⟨finish, hfinishFP, hfinish⟩ := DeletionWire.compile
  exact CandidateOuter.compose_candidate pick scan S sDegree hfound hpass
    (fun p x cap hx => hscan p.val x cap hx) round R rDegree hround finish hfinishFP hfinish

-- uses: Layout.explicit_of_no_violation Layout.cut_iff roundPoint deleteOverloaded
theorem candidate :
    ∃ (decidePoint : ∀ p : SearchInput, CandidateDecision p) (P : OracleProgram) (C d : ℕ),
      (searchFamily decidePoint).CallbackRuns P (fun p => candidateQueryBound p.val)
        (fun p cap => candidateTime C d p.val cap) := by
  exact candidate_of_roundPoint roundPoint

end SantaClaus.Submodular
