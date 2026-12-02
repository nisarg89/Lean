import FairDivision.Cake.Probability.GridMoments
import RandomizedProportionalCake.Upper.TrialReplay
import RandomizedProportionalCake.Upper.GridMoments
import RandomizedProportionalCake.Upper.BurntListLaw

/-!
# Physical replay of the burnt probe sweep

The probe ranks are reserved after the reference row. The replay reads the
analytical attempts in their actual order, including all rejected batches.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

noncomputable section

namespace RandomizedProportionalCake.Upper.BurntProbeReplay

open FairDivision.Cake

open TrialReplay
open BurntListStage (Cell Config Cursor Input Attempts Row)
open MeasureTheory Set
open scoped ENNReal BigOperators

private def gridCell {b : ℕ} (G : Grid b) (hG : Monotone G) (j : Fin b) : Cell :=
  ⟨G j.castSucc,G j.succ,hG (by exact Nat.le_succ j.val)⟩

/-- Keep the order of cells, including degenerate ones. -/
def cells {b : ℕ} (G : Grid b) (hG : Monotone G) : List Cell :=
  List.ofFn (gridCell G hG)

private theorem cells_length {b : ℕ} (G : Grid b) (hG : Monotone G) : (cells G hG).length=b := by
  simp [cells]

private abbrev Transcript (k : ℕ) := History k × QueryHistory k

private def pushRow {k : ℕ} (start : Transcript k) (row : Row k) : Transcript k :=
  (start.1.push (.inl row),start.2.push (.inl row))

/-- Append each measured evaluation to both physical transcripts. -/
def rowsToHistory {k : ℕ} (start : Transcript k) (rows : List (Row k)) : Transcript k :=
  rows.foldl pushRow start

/-- Each retained row occurs at the same cell and with the same measured value. -/
def Retains {k b : ℕ} (r : Fin b → ℝ) (D : RepairData k b)
    (lists : List (List (Row k))) : Prop :=
  D.2.1=r ∧ ∀ j : Fin b, ∃ l : List (Row k), lists[j.val]?=some l ∧
    D.1 j=BurntListStage.roster l ∧ ∀ row ∈ l,D.2.2 j row.1.1=row.2

private theorem rows_append {k : ℕ} (start : Transcript k) (a b : List (Row k)) :
    rowsToHistory start (a++b) = rowsToHistory (rowsToHistory start a) b := List.foldl_append

private theorem rows_count {k : ℕ} (start : Transcript k) (rows : List (Row k)) :
    (rowsToHistory start rows).1.1=start.1.1+rows.length ∧
      (rowsToHistory start rows).2.1=start.2.1+rows.length := by
  induction rows generalizing start with
  | nil => simp [rowsToHistory]
  | cons a as ih =>
    obtain ⟨h₁,h₂⟩ := ih (pushRow start a)
    constructor
    · change (rowsToHistory (pushRow start a) as).1.1 = _
      rw [h₁]
      change start.1.1+1+as.length = start.1.1+(as.length+1)
      omega
    · change (rowsToHistory (pushRow start a) as).2.1 = _
      rw [h₂]
      change start.2.1+1+as.length=start.2.1+(as.length+1)
      omega

private def Reads {k b : ℕ} (next : History k → ProbeSweepResult k b) (profile : Profile k) :
    Transcript k → List (Row k) → Prop
  | _,[] => True
  | start,q::qs => next start.1=.inr (.inl q.1) ∧ q.2=runEval profile q.1 ∧
      Reads next profile (pushRow start q) qs

private theorem reads_join {k b : ℕ} (next : History k → ProbeSweepResult k b)
    (profile : Profile k) (start : Transcript k) (a b : List (Row k))
    (h₁ : Reads next profile start a) (h₂ : Reads next profile (rowsToHistory start a) b) :
    Reads next profile start (a++b) := by
  induction a generalizing start with
  | nil => exact h₂
  | cons q qs ih => exact ⟨h₁.1,h₁.2.1,ih (pushRow start q) h₁.2.2 h₂⟩

private theorem reads_congr {k b : ℕ} {cmd cmd' : History k → ProbeSweepResult k b}
    (profile : Profile k) (start : Transcript k) (rows : List (Row k))
    (he : ∀ extra : List (Row k), cmd (rowsToHistory start extra).1=cmd' (rowsToHistory start extra).1)
    (h : Reads cmd' profile start rows) : Reads cmd profile start rows := by
  induction rows generalizing start with
  | nil => trivial
  | cons q qs ih =>
    refine ⟨(he []).trans h.1,h.2.1,ih (pushRow start q) ?_ h.2.2⟩
    intro extra
    exact he (q::extra)

private theorem row_reads {k b : ℕ} (cmd : History k → ProbeSweepResult k b)
    (profile : Profile k) (start : Transcript k) (rows : List (Row k))
    (h : ∀ j : Fin rows.length,
      let row := rows.get j
      cmd (rowsToHistory start (rows.take j.val)).1=.inr (.inl row.1) ∧
        row.2=runEval profile row.1) :
    Reads cmd profile start rows := by
  induction rows generalizing start with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨h₁,h₂⟩ := h ⟨0,by simp⟩
    refine ⟨h₁,h₂,ih (pushRow start r) ?_⟩
    intro j
    exact h j.succ

private theorem evalBlock_eq_rows {k n : ℕ} (profile : Profile k) (requests : Fin n → EvalQuery k)
    (start : Transcript k) (t : ℕ) (ht : t≤n) :
    let rows := List.ofFn fun j => (requests j,runEval profile (requests j))
    evalBlock profile requests start t=rowsToHistory start (rows.take t) := by
  dsimp only
  let rows := List.ofFn fun j => (requests j,runEval profile (requests j))
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t<n := ht
    have hl : t<rows.length := by simpa [rows] using hlt
    have hRow : rows[t] = (requests ⟨t,hlt⟩,runEval profile (requests ⟨t,hlt⟩)) := by
      simp [rows]
    change evalBlock profile requests start (t+1)=rowsToHistory start (rows.take (t+1))
    rw [List.take_succ_eq_append_getElem hl,rows_append,evalBlock,dite_eq_left hlt,ih hlt.le,hRow]
    rfl


private def ranksOf {k : ℕ} (cfg : Config k) (seed : Seed) (offset : ℕ) : Fin cfg.cap → Point :=
  fun j => seed (offset+j.val)

private def batchCmd {k : ℕ} {cfg : Config k} (x : Input cfg) (i : ℕ)
    (hg : x.spentAt (i+1) ≤ cfg.cap) (seed : Seed) (offset base : ℕ)
    (H : History k) : ProbeBatchCommand k :=
  probeBatchAction cfg x.cursor.used (x.spentAt i) (show 0<(2:ℕ)^i by positivity)
    (x.cursor.used_le.trans (Nat.le_add_right _ _)) (x.spentAt_succ i ▸ hg)
    (cfg.a,(x.cell.left,x.cell.right),ranksOf cfg seed offset,base,H)

private def keepBatch {k n : ℕ} (b : ProbeStage.Batch k n) : ProbeRetention k :=
  (BurntListStage.roster (BurntListStage.cheapest b),probeValue b.picked b.observed)

private theorem batch_rows_list {k n : ℕ} (profile : Profile k) (ctx : ProbeStage.Context k n)
    (rank : ProbeBatchReplay.Ranks n) :
    let B := ProbeBatchReplay.run ctx (fun i => (profile i).eval ctx.left ctx.right) rank
    let req := probeRequests ctx rank
    B.rows=List.ofFn (fun j => (req j,runEval profile (req j))) := rfl

private theorem context_matches {k : ℕ} {cfg : Config k} (x : Input cfg) (i : ℕ)
    (hg : x.spentAt (i+1)≤cfg.cap) :
    probeContextWithEndpoints cfg x.cursor.used (x.spentAt i)
      (show 0 < (2:ℕ)^i by positivity)
      (x.cursor.used_le.trans (Nat.le_add_right _ _)) (x.spentAt_succ i ▸ hg)
      x.cell.left x.cell.right = x.context i hg := by
  unfold probeContextWithEndpoints Input.context
  simp only [min_eq_left x.cell.ordered,max_eq_right x.cell.ordered]

private theorem batch_physical {k : ℕ} {cfg : Config k}
    (x : Input cfg) (i : ℕ) (hg : x.spentAt (i+1)≤cfg.cap)
    (seed : Seed) (offset base : ℕ) (start : Transcript k)
    (hx : x.seed=Replay.seedTail offset seed)
    (hlen : start.1.1=base+x.spentAt i) :
    let B := x.batch i hg
    (∀ j : Fin B.rows.length,
      let row := B.rows.get j
      batchCmd x i hg seed offset base (rowsToHistory start (B.rows.take j.val)).1=.inl row.1 ∧
        row.2=runEval x.profile row.1) ∧
    batchCmd x i hg seed offset base (rowsToHistory start B.rows).1 =
      .inr (if x.decision i hg then .inr (keepBatch B) else .inl ()) := by
  let n := 2^i
  have hn : 0<n := by positivity
  have hu : x.cursor.used.card≤x.spentAt i := x.cursor.used_le.trans (Nat.le_add_right _ _)
  have hfit : x.spentAt i+4*n≤cfg.cap := x.spentAt_succ i ▸ hg
  let ctx := probeContextWithEndpoints cfg x.cursor.used (x.spentAt i) hn hu hfit x.cell.left x.cell.right
  let rank := reservedRanks (ranksOf cfg seed offset) (x.spentAt i) hfit
  let req := probeRequests ctx rank
  have hContext : ctx=x.context i hg := context_matches x i hg
  have hRank : rank=BurntListStage.slice x.seed (x.spentAt i) n := by
    rw [hx]
    funext j
    simp [rank,ranksOf,reservedRanks,BurntListStage.slice,Replay.seedTail]
  have hbatch : x.batch i hg=ProbeBatchReplay.run ctx (fun i => (x.profile i).eval ctx.left ctx.right) rank := by
    rw [hContext,hRank]
    rfl
  have hsem := probeBatchAction_replays cfg x.cursor.used (x.spentAt i) hn hu hfit
    x.cell.left x.cell.right (ranksOf cfg seed offset) cfg.a x.profile base start hlen
  have hrows : (x.batch i hg).rows=List.ofFn (fun j => (req j,runEval x.profile (req j))) :=
    hbatch.symm ▸ batch_rows_list x.profile ctx rank
  have hcount : (x.batch i hg).rows.length=4*n := by rw [hrows,List.length_ofFn]
  constructor
  · intro j
    let v : Fin (4*n) := j.cast hcount
    let atIndex := j.val
    have hGet := congrArg (fun rows : List (Row k) => rows[atIndex]?) hrows
    have hApplied : (x.batch i hg).rows[atIndex]?=some (req v,runEval x.profile (req v)) := by
      refine hGet.trans ?_
      simp [atIndex,v,j.isLt.trans_eq hcount]
      exact ⟨rfl,rfl⟩
    have hv : (x.batch i hg).rows.get j=(req v,runEval x.profile (req v)) := by
      rw [List.getElem?_eq_getElem j.isLt] at hApplied
      exact Option.some.inj hApplied
    have he : (rowsToHistory start ((x.batch i hg).rows.take j.val)).1 =
        (evalBlock x.profile req start v.val).1 := by
      have hh := evalBlock_eq_rows x.profile req start v.val v.isLt.le
      exact congrArg (fun rows => (rowsToHistory start rows).1)
        (congrArg (List.take atIndex) hrows) |>.trans (congrArg Prod.fst hh.symm)
    rw [he,hv]
    exact ⟨hsem.1 v,rfl⟩
  · have he : evalBlock x.profile req start (4*n)=rowsToHistory start (x.batch i hg).rows := by
      have hh := evalBlock_eq_rows x.profile req start (4*n) le_rfl
      change evalBlock x.profile req start (4*n) =
        rowsToHistory start ((List.ofFn (fun j => (req j,runEval x.profile (req j)))).take (4*n)) at hh
      rw [← hrows,List.take_of_length_le hcount.le] at hh
      exact hh
    rw [← he]
    have hd := hsem.2
    change batchCmd x i hg seed offset base (evalBlock x.profile req start (4*n)).1 = _ at hd
    have hh := congrArg (fun B : ProbeStage.Batch k n =>
      if B.decision cfg.a cfg.γ hn then (Sum.inr (keepBatch B) : Unit ⊕ ProbeRetention k) else .inl ())
      hbatch
    exact hd.trans (congrArg Sum.inr hh.symm)

private theorem batch_stays {k : ℕ} {cfg : Config k} (x : Input cfg) (i : ℕ)
    (hg : x.spentAt (i+1)≤cfg.cap) (seed : Seed) (offset base : ℕ)
    (start : Transcript k) (out : Unit ⊕ ProbeRetention k)
    (h : batchCmd x i hg seed offset base start.1=.inr out)
    (more : List (Row k)) :
    batchCmd x i hg seed offset base (rowsToHistory start more).1=.inr out := by
  induction more generalizing start with
  | nil => exact h
  | cons q qs ih =>
    have hp := probeBatchAction_push_after_observed cfg x.cursor.used (x.spentAt i)
      (show 0<(2:ℕ)^i by positivity) (x.cursor.used_le.trans (Nat.le_add_right _ _))
      (x.spentAt_succ i ▸ hg) (cfg.a,(x.cell.left,x.cell.right),ranksOf cfg seed offset,base,start.1)
      (.inl q) h
    have h' : batchCmd x i hg seed offset base (pushRow start q).1=.inr out := hp
    exact ih (pushRow start q) h'

private theorem kept_values {k n : ℕ} (b : ProbeStage.Batch k n) :
    ∀ row ∈ BurntListStage.cheapest b,(keepBatch b).2 row.1.1=row.2 := by
  intro row h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.1 (BurntListStage.cheapest_observed b h)
  exact probeValue_picked b.picked b.observed j

private def RetainsPrefix {k b : ℕ} (r : Fin b → ℝ) (D : RepairData k b)
    (lists : List (List (Row k))) : Prop :=
  D.2.1=r ∧ ∀ j : Fin b,
    match lists[j.val]? with
    | none => D.1 j=∅
    | some l => D.1 j=BurntListStage.roster l ∧
      ∀ row ∈ l,D.2.2 j row.1.1=row.2

private theorem prefix_done {k b : ℕ} (r : Fin b → ℝ) (D : RepairData k b)
    (lists : List (List (Row k))) (h : RetainsPrefix r D lists) (hn : lists.length=b) :
    Retains r D lists := by
  refine ⟨h.1,?_⟩
  intro j
  have hj : j.val<lists.length := hn ▸ j.isLt
  have he := h.2 j
  rw [List.getElem?_eq_getElem hj] at he
  exact ⟨lists[j.val],List.getElem?_eq_getElem hj,he⟩

private theorem prefix_initial {k b : ℕ} (r : Fin b → ℝ) :
    RetainsPrefix r (burntInitialState (k := k) r).2.2.2 [] := by
  refine ⟨rfl,?_⟩
  intro j
  rfl

private theorem prefix_extend {k b n : ℕ} (r : Fin b → ℝ) (D : RepairData k b)
    (ls : List (List (Row k))) (h : RetainsPrefix r D ls) (j : Fin b) (hj : j.val=ls.length)
    (batch : ProbeStage.Batch k n) :
    RetainsPrefix r (updateProbeData D j (keepBatch batch))
      (ls++[BurntListStage.cheapest batch]) := by
  refine ⟨h.1,?_⟩
  intro i
  by_cases hi : i=j
  · subst i
    have he : (ls++[BurntListStage.cheapest batch])[j.val]?=some (BurntListStage.cheapest batch) := by
      rw [hj]
      simp
    rw [he]
    exact ⟨Function.update_self _ _ _,fun row hr => by
      simp only [updateProbeData,Function.update_self]
      exact kept_values batch row hr⟩
  · have hv : i.val≠j.val := fun eq => hi (Fin.ext eq)
    have he : (ls++[BurntListStage.cheapest batch])[i.val]?=ls[i.val]? := by
      rw [List.getElem?_append]
      split
      · rfl
      · rename_i hgt
        have hn : i.val-ls.length≠0 := by omega
        simp [hn,List.getElem?_eq_none (show [BurntListStage.cheapest batch].length≤
          i.val-ls.length by simp; omega),List.getElem?_eq_none (Nat.le_of_not_gt hgt)]
    rw [he]
    simpa only [updateProbeData,Function.update_of_ne hi] using h.2 i

private theorem listed_update {k b : ℕ} (D : RepairData k b) (j : Fin b)
    (q : ProbeRetention k) (hj : D.1 j=∅) :
    RepairStage.listed (updateProbeData D j q).state = RepairStage.listed D.state∪q.1 := by
  ext i
  change i ∈ Finset.univ.biUnion (Function.update D.1 j q.1) ↔ i∈Finset.univ.biUnion D.1∪q.1
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨l,hl⟩
    by_cases hl' : l=j
    · subst l
      exact Or.inr (by simpa using hl)
    · exact Or.inl ⟨l,by simpa only [Function.update_of_ne hl'] using hl⟩
  · rintro (⟨l,hl⟩ | hq)
    · have hl' : l≠j := by
        intro he
        subst l
        simp [hj] at hl
      exact ⟨l,by simpa only [Function.update_of_ne hl'] using hl⟩
    · exact ⟨j,by simpa using hq⟩

private def frame {k b : ℕ} (cfg : Config k) (G : Grid b) (seed : Seed) (offset base : ℕ)
    (H : History k) : ProbeFrame k b cfg.cap :=
  (cfg.a,G,ranksOf cfg seed offset,base,H)

private def sweep {k b : ℕ} (cfg : Config k) (G : Grid b) (seed : Seed) (offset base fuel : ℕ)
    (j i spent : ℕ) (D : RepairData k b) (H : History k) : ProbeSweepResult k b :=
  probeSweep cfg fuel (frame cfg G seed offset base H,(j,i,spent,D))

private def nextWork {k b : ℕ} (j : Fin b) (i spent : ℕ) (D : RepairData k b) :
    Unit ⊕ ProbeRetention k → ProbeWork k b
  | .inl _ => (j.val,i+1,spent,D)
  | .inr keep => (j.val+1,0,spent,updateProbeData D j keep)

private def stepResult {k b : ℕ} (cfg : Config k) (x : Input cfg) (j : Fin b) (i : ℕ)
    (D : RepairData k b) : ProbeBatchCommand k → ProbeStep k b
  | .inl q => .inr (.inl q)
  | .inr out => .inr (.inr (.inl (nextWork j i (x.spentAt (i+1)) D out)))

private theorem step_fit {k b : ℕ} {cfg : Config k} (G : Grid b) (j : Fin b) (i : ℕ)
    (x : Input cfg) (D : RepairData k b) (seed : Seed) (offset base : ℕ) (H : History k)
    (hLeft : x.cell.left=G j.castSucc) (hRight : x.cell.right=G j.succ)
    (hUsed : RepairStage.listed D.state=x.cursor.used)
    (hg : x.spentAt (i+1)≤cfg.cap) :
    probeStep cfg (frame cfg G seed offset base H,(j.val,i,x.spentAt i,D)) =
      stepResult cfg x j i D (batchCmd x i hg seed offset base H) := by
  have hU : x.cursor.used.card≤x.spentAt i := x.cursor.used_le.trans (Nat.le_add_right _ _)
  have hf : x.spentAt i+4*2^i≤cfg.cap := x.spentAt_succ i ▸ hg
  unfold probeStep probeShape
  simp only [probeStepAt,hUsed,j.isLt,hU,hf,dite_eq_left,frame]
  unfold batchCmd stepResult
  rw [hLeft,hRight,x.spentAt_succ i]
  cases probeBatchAction cfg x.cursor.used (x.spentAt i)
    (show 0 < (2:ℕ)^i by positivity) hU hf
    (cfg.a,(G j.castSucc,G j.succ),ranksOf cfg seed offset,base,H) with
  | inl q => rfl
  | inr u => cases u <;> rfl

private theorem step_blocked {k b : ℕ} {cfg : Config k} (G : Grid b) (j : Fin b) (i : ℕ)
    (x : Input cfg) (D : RepairData k b) (seed : Seed) (offset base : ℕ) (H : History k)
    (hUsed : RepairStage.listed D.state=x.cursor.used) (hg : cfg.cap<x.spentAt (i+1)) :
    probeStep cfg (frame cfg G seed offset base H,(j.val,i,x.spentAt i,D)) = .inl () := by
  have hU : x.cursor.used.card≤x.spentAt i := x.cursor.used_le.trans (Nat.le_add_right _ _)
  have hf : ¬ x.spentAt i+4*2^i≤cfg.cap := not_le_of_gt (x.spentAt_succ i ▸ hg)
  simp only [probeStep,probeShape,probeStepAt,hUsed,j.isLt,hU,hf,dite_eq_left,dite_false]

private theorem step_finished {k b : ℕ} (cfg : Config k) (G : Grid b) (D : RepairData k b)
    (seed : Seed) (offset base : ℕ) (H : History k) (i spent : ℕ) :
    probeStep cfg (frame cfg G seed offset base H,(b,i,spent,D)) =
      .inr (.inr (.inr (spent,D))) := by
  simp [probeStep,probeShape,probeStepAt]

private theorem sweep_reads_batch {k b : ℕ} {cfg : Config k} (G : Grid b) (j : Fin b)
    (i fuel : ℕ) (x : Input cfg) (D : RepairData k b) (seed : Seed) (offset base : ℕ)
    (start : Transcript k) (hLeft : x.cell.left=G j.castSucc) (hRight : x.cell.right=G j.succ)
    (hUsed : RepairStage.listed D.state=x.cursor.used) (hg : x.spentAt (i+1)≤cfg.cap)
    (hx : x.seed=Replay.seedTail offset seed) (hLen : start.1.1=base+x.spentAt i) :
    Reads (sweep cfg G seed offset base (fuel+1) j.val i (x.spentAt i) D)
      x.profile start (x.batch i hg).rows := by
  apply row_reads
  intro t
  let H := (rowsToHistory start ((x.batch i hg).rows.take t.val)).1
  let q := (x.batch i hg).rows.get t
  have hBatch := (batch_physical x i hg seed offset base start hx hLen).1 t
  refine ⟨?_,hBatch.2⟩
  have he := step_fit G j i x D seed offset base H hLeft hRight hUsed hg
  simp only [sweep,probeSweep,he,stepResult,hBatch.1,H,q]

private theorem sweep_after_batch {k b : ℕ} {cfg : Config k} (G : Grid b) (j : Fin b)
    (i fuel : ℕ) (x : Input cfg) (D : RepairData k b) (seed : Seed) (offset base : ℕ)
    (start : Transcript k) (hLeft : x.cell.left=G j.castSucc) (hRight : x.cell.right=G j.succ)
    (hUsed : RepairStage.listed D.state=x.cursor.used) (hg : x.spentAt (i+1)≤cfg.cap)
    (hx : x.seed=Replay.seedTail offset seed) (hLen : start.1.1=base+x.spentAt i)
    (out : Unit ⊕ ProbeRetention k)
    (hOut : (if x.decision i hg then .inr (keepBatch (x.batch i hg)) else .inl ()) = out)
    (more : List (Row k)) :
    let after := rowsToHistory start (x.batch i hg).rows
    let H := (rowsToHistory after more).1
    sweep cfg G seed offset base (fuel+1) j.val i (x.spentAt i) D H =
      probeSweep cfg fuel (frame cfg G seed offset base H,nextWork j i (x.spentAt (i+1)) D out) := by
  let after := rowsToHistory start (x.batch i hg).rows
  let H := (rowsToHistory after more).1
  have hCmd : batchCmd x i hg seed offset base after.1=.inr out := by
    have hf := (batch_physical x i hg seed offset base start hx hLen).2
    rw [hOut] at hf
    exact hf
  have he := step_fit G j i x D seed offset base H hLeft hRight hUsed hg
  change sweep cfg G seed offset base (fuel+1) j.val i (x.spentAt i) D H =
    probeSweep cfg fuel (frame cfg G seed offset base H,nextWork j i (x.spentAt (i+1)) D out)
  have hB : batchCmd x i hg seed offset base H = .inr out :=
    batch_stays x i hg seed offset base after out hCmd more
  rw [sweep,probeSweep,he,hB]
  rfl

private theorem reads_prepend {k b : ℕ} {cmd next : History k → ProbeSweepResult k b}
    (profile : Profile k) (start : Transcript k) (a b : List (Row k))
    (h₁ : Reads cmd profile start a) (h₂ : Reads next profile (rowsToHistory start a) b)
    (he : ∀ extra, cmd (rowsToHistory (rowsToHistory start a) extra).1 =
      next (rowsToHistory (rowsToHistory start a) extra).1) :
    Reads cmd profile start (a++b) :=
  reads_join cmd profile start a b h₁ (reads_congr profile _ b he h₂)

private theorem batch_spend_decreases {k : ℕ} {cfg : Config k} (x : Input cfg) (i fuel : ℕ)
    (hg : x.spentAt (i+1)≤cfg.cap) (hFuel : cfg.cap-x.spentAt i+1≤fuel+1) :
    cfg.cap-x.spentAt (i+1)+1≤fuel := by
  have hp : 0<(2:ℕ)^i := by positivity
  rw [x.spentAt_succ i] at hg ⊢
  omega

private theorem batch_start_count {k : ℕ} {cfg : Config k} (x : Input cfg) (i base : ℕ)
    (start : Transcript k) (hg : x.spentAt (i+1)≤cfg.cap)
    (hEntry : start.1.1=base+x.spentAt i) :
    (rowsToHistory start (x.batch i hg).rows).1.1=base+x.spentAt (i+1) := by
  rw [(rows_count _ _).1,hEntry,x.spentAt_succ i,ProbeStage.Batch.rows,List.length_ofFn]
  omega

private theorem sweep_attempts {k b : ℕ} {cfg : Config k} (G : Grid b) (j : Fin b)
    (x : Input cfg) (D : RepairData k b) (r : Fin b → ℝ)
    (done : List (List (Row k))) (seed : Seed) (offset base : ℕ)
    (hLeft : x.cell.left=G j.castSucc) (hRight : x.cell.right=G j.succ)
    (hUsed : RepairStage.listed D.state=x.cursor.used) (hx : x.seed=Replay.seedTail offset seed)
    (hD : RetainsPrefix r D done) (hj : j.val=done.length)
    {i : ℕ} (attempt : Attempts x i)
    (fuel : ℕ) (start : Transcript k) (hLen : start.1.1=base+x.spentAt i)
    (hFuel : cfg.cap-x.spentAt i+1≤fuel) :
    let cmd := sweep cfg G seed offset base fuel j.val i (x.spentAt i) D
    let finish := rowsToHistory start attempt.rows
    Reads cmd x.profile start attempt.rows ∧
      ((attempt.kept=none → cmd finish.1=.inl ()) ∧
      ∀ out : List (Row k), attempt.kept=some out →
        ∃ (fuel' : ℕ) (D' : RepairData k b),
          cfg.cap-attempt.schedule.actualAfter+1≤fuel' ∧
          RetainsPrefix r D' (done++[out]) ∧
          RepairStage.listed D'.state=x.cursor.used∪BurntListStage.roster out ∧
          ∀ more : List (Row k),
            let H := (rowsToHistory finish more).1
            cmd H = sweep cfg G seed offset base fuel' (j.val+1) 0
              attempt.schedule.actualAfter D' H) := by
  induction attempt generalizing fuel start with
  | blocked i hfit hover =>
    have hPos : 0<fuel := (Nat.succ_pos _).trans_le hFuel
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    have he := step_blocked G j i x D seed offset base start.1 hUsed hover
    refine ⟨trivial,fun _ => ?_,fun _ h => ?_⟩
    · exact (by simpa only [sweep,probeSweep,Attempts.rows,rowsToHistory,List.foldl_nil,he])
    · simp only [Attempts.kept,reduceCtorEq] at h
  | accepted i hg hPass =>
    have hPos : 0<fuel := (Nat.succ_pos _).trans_le hFuel
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    have hRead := sweep_reads_batch G j i f x D seed offset base start hLeft hRight hUsed hg hx hLen
    let kept := BurntListStage.cheapest (x.batch i hg)
    refine ⟨hRead,fun h => ?_,?_⟩
    · simp only [Attempts.kept,reduceCtorEq] at h
    · intro out hout
      have he : some kept=some out := hout
      have he' := Option.some.inj he
      subst out
      let D' := updateProbeData D j (keepBatch (x.batch i hg))
      have hEmpty : D.1 j=∅ := by
        have hh := hD.2 j
        rw [List.getElem?_eq_none hj.ge] at hh
        exact hh
      refine ⟨f,D',batch_spend_decreases x i f hg hFuel,prefix_extend r D done hD j hj _,?_,?_⟩
      · exact (listed_update D j _ hEmpty).trans (congrArg (fun z => z ∪ BurntListStage.roster kept) hUsed)
      · intro more
        have hOut : (if x.decision i hg then .inr (keepBatch (x.batch i hg)) else .inl ()) =
            (Sum.inr (keepBatch (x.batch i hg)) : Unit ⊕ ProbeRetention k) := by simp [hPass]
        exact sweep_after_batch G j i f x D seed offset base start hLeft hRight hUsed hg hx hLen
          _ hOut more
  | retry i hg hFail tail ih =>
    have hPos : 0<fuel := (Nat.succ_pos _).trans_le hFuel
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    let first := (x.batch i hg).rows
    let after := rowsToHistory start first
    have hRead := sweep_reads_batch G j i f x D seed offset base start hLeft hRight hUsed hg hx hLen
    have hRest := ih f after (batch_start_count x i base start hg hLen)
      (batch_spend_decreases x i f hg hFuel)
    have hOut : (if x.decision i hg then .inr (keepBatch (x.batch i hg)) else .inl ()) =
        (Sum.inl () : Unit ⊕ ProbeRetention k) := by simp [hFail]
    have hSame (more : List (Row k)) := sweep_after_batch G j i f x D seed offset base start
      hLeft hRight hUsed hg hx hLen _ hOut more
    constructor
    · exact reads_prepend x.profile start first tail.rows hRead hRest.1 hSame
    · constructor
      · intro ho
        rw [show (Attempts.retry i hg hFail tail).rows=first++tail.rows from rfl,rows_append]
        exact (hSame tail.rows).trans (hRest.2.1 ho)
      · intro out ho
        obtain ⟨fuel',D',hF,hP,hUses,hFinal⟩ := hRest.2.2 out ho
        refine ⟨fuel',D',hF,hP,hUses,?_⟩
        intro more
        rw [show (Attempts.retry i hg hFail tail).rows=first++tail.rows from rfl,rows_append]
        rw [← rows_append after tail.rows more]
        exact (hSame (tail.rows++more)).trans (by
          rw [rows_append after tail.rows more]
          exact hFinal more)

private def atCell {k : ℕ} {cfg : Config k} (profile : Profile k) (seed : Seed)
    (s : Cursor cfg) (cell : Cell) : Input cfg := ⟨s,cell,profile,seed⟩

private theorem initialFits {k : ℕ} {cfg : Config k} (x : Input cfg) : x.spentAt 0≤cfg.cap := by
  simpa [Input.spentAt,ProbeSchedule.chargeBefore] using x.cursor.fits

private theorem spentAt_zero {k : ℕ} {cfg : Config k} (x : Input cfg) : x.spentAt 0=x.cursor.spent :=
  by simp [Input.spentAt,ProbeSchedule.chargeBefore]

private def firstAttempts {k : ℕ} {cfg : Config k}
    (profile : Profile k) (seed : Seed) (s : Cursor cfg) (cell : Cell) :
    Attempts (atCell profile seed s cell) 0 :=
  BurntListStage.runAttempts (atCell profile seed s cell) 0 (initialFits _)

private theorem result_none {k : ℕ} {cfg : Config k} (profile : Profile k) (seed : Seed)
    (s : Cursor cfg) (cell : Cell) (rest : List Cell)
    (h : (firstAttempts profile seed s cell).kept=none) :
    let res := BurntListStage.runCells profile seed s (cell::rest)
    res.rows=(firstAttempts profile seed s cell).rows ∧ res.stopped=true := by
  dsimp only
  rw [BurntListStage.runCells]
  split
  · exact ⟨rfl,rfl⟩
  · rename_i out ho
    change (firstAttempts profile seed s cell).kept=some out at ho
    rw [h] at ho
    cases ho

private theorem result_some {k : ℕ} {cfg : Config k} (profile : Profile k) (seed : Seed)
    (s : Cursor cfg) (cell : Cell) (rest : List Cell)
    (out : List (Row k)) (h : (firstAttempts profile seed s cell).kept=some out) :
    let res := BurntListStage.runCells profile seed s (cell::rest)
    let head := firstAttempts profile seed s cell
    let tail := BurntListStage.runCells profile seed (head.advance out h) rest
    res.rows=head.rows++tail.rows ∧ res.stopped=tail.stopped ∧
      res.actualAfter=tail.actualAfter ∧ res.lists=out::tail.lists := by
  dsimp only
  rw [BurntListStage.runCells]
  split
  · rename_i ho
    change (firstAttempts profile seed s cell).kept=none at ho
    rw [h] at ho
    cases ho
  · rename_i l ho
    change (firstAttempts profile seed s cell).kept=some l at ho
    obtain rfl := Option.some.inj (ho.symm.trans h)
    exact ⟨rfl,rfl,rfl,rfl⟩

private theorem cell_from_drop {b : ℕ} (G : Grid b) (hG : Monotone G)
    (cell : Cell) (rest : List Cell) (j : ℕ) (hj : j<b)
    (he : cell::rest=(cells G hG).drop j) :
    cell=gridCell G hG ⟨j,hj⟩ ∧ rest=(cells G hG).drop (j+1) := by
  constructor
  · have h := congrArg (fun l : List Cell => l[0]?) he
    simp [List.getElem?_drop, cells, hj] at h
    exact h
  · have h := congrArg (List.drop 1) he
    simpa [List.drop_drop,Nat.add_comm] using h

private theorem sweep_cells {k b : ℕ} {cfg : Config k} (G : Grid b) (hG : Monotone G)
    (r : Fin b → ℝ) (profile : Profile k) (seed : Seed) (offset base : ℕ) (rest : List Cell)
    (done : List (List (Row k))) (s : Cursor cfg) (D : RepairData k b)
    (start : Transcript k) (fuel : ℕ)
    (hDrop : rest=(cells G hG).drop done.length) (hDone : done.length≤b)
    (hD : RetainsPrefix r D done) (hUsed : RepairStage.listed D.state=s.used)
    (hLen : start.1.1=base+s.spent) (hFuel : cfg.cap-s.spent+1≤fuel) :
    let res := BurntListStage.runCells profile (Replay.seedTail offset seed) s rest
    let cmd := sweep cfg G seed offset base fuel done.length 0 s.spent D
    let H := (rowsToHistory start res.rows).1
    Reads cmd profile start res.rows ∧
      (if res.stopped then cmd H=.inl () else
        ∃ D', cmd H=.inr (.inr (res.actualAfter,D')) ∧ RetainsPrefix r D' (done++res.lists)) := by
  induction rest generalizing done s D start fuel with
  | nil =>
    have hDLen : 0=b-done.length := by
      have he := congrArg List.length hDrop
      simp [cells_length] at he
      exact he
    have hAt : done.length=b := by omega
    have hPos : 0<fuel := (Nat.succ_pos _).trans_le hFuel
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
    have he : sweep cfg G seed offset base (f+1) b 0 s.spent D start.1 =
        .inr (.inr (s.spent,D)) := by
      simp only [sweep,probeSweep,step_finished]
    change True ∧ ∃ D', sweep cfg G seed offset base (f+1) done.length 0 s.spent D start.1 =
      .inr (.inr (s.spent,D')) ∧ RetainsPrefix r D' (done++[])
    exact ⟨trivial,D,by simpa only [hAt] using he,by simpa only [List.append_nil] using hD⟩
  | cons cell rest ih =>
    have hJ : done.length<b := by
      have hh := congrArg List.length hDrop
      simp only [List.length_cons,List.length_drop,cells_length] at hh
      omega
    let j : Fin b := ⟨done.length,hJ⟩
    obtain ⟨heCell,heRest⟩ := cell_from_drop G hG cell rest done.length hJ hDrop
    let tailSeed := Replay.seedTail offset seed
    let x := atCell profile tailSeed s cell
    let a := firstAttempts profile tailSeed s cell
    have hL : x.cell.left=G j.castSucc := congrArg Cell.left heCell
    have hR : x.cell.right=G j.succ := congrArg Cell.right heCell
    have hEntry : start.1.1=base+x.spentAt 0 := by rw [spentAt_zero]; exact hLen
    have hCredits : cfg.cap-x.spentAt 0+1≤fuel := by rw [spentAt_zero]; exact hFuel
    have hooks := sweep_attempts G j x D r done seed offset base hL hR hUsed rfl hD rfl a
      fuel start hEntry hCredits
    let after := rowsToHistory start a.rows
    let cmd := sweep cfg G seed offset base fuel done.length 0 s.spent D
    have hSpent : x.cursor.spent=s.spent := rfl
    have hProfile : x.profile=profile := rfl
    have hRead : Reads cmd profile start a.rows := by
      simpa only [j,spentAt_zero,cmd,hSpent,hProfile] using hooks.1
    cases hKept : a.kept with
    | none =>
      have hR0 := result_none profile tailSeed s cell rest hKept
      dsimp only
      rw [hR0.1,hR0.2]
      exact ⟨hRead,by simpa only [j,spentAt_zero,cmd,hSpent,ite_true] using hooks.2.1 hKept⟩
    | some retained =>
      let next := a.advance retained hKept
      let old := done++[retained]
      let remaining := BurntListStage.runCells profile tailSeed next rest
      have hR0 := result_some profile tailSeed s cell rest retained hKept
      obtain ⟨remainingFuel,D',hCredit,hP,hUses,hSame⟩ := hooks.2.2 retained hKept
      have hDLen : old.length=done.length+1 := by simp [old]
      have hd : rest=(cells G hG).drop old.length := by rw [hDLen]; exact heRest
      have hUsed' : RepairStage.listed D'.state=next.used := hUses
      have hNextCount : after.1.1=base+next.spent := by
        rw [(rows_count _ _).1,hLen]
        change (base+s.spent)+a.rows.length=base+a.schedule.actualAfter
        rw [Nat.add_assoc]
        exact congrArg (fun d => base+d) a.spend_zero
      have hOld : old.length≤b := by rw [hDLen]; exact Nat.succ_le_of_lt hJ
      have hTail := ih old next D' after remainingFuel hd hOld hP hUsed' hNextCount hCredit
      let new := sweep cfg G seed offset base remainingFuel old.length 0 next.spent D'
      have hNewSpent : next.spent=a.schedule.actualAfter := rfl
      have hAgree (more : List (Row k)) :
          cmd (rowsToHistory after more).1=new (rowsToHistory after more).1 := by
        simpa only [cmd,new,j,spentAt_zero,hDLen,hSpent,hNewSpent,after] using hSame more
      have hRead' : Reads new profile after remaining.rows := hTail.1
      dsimp only
      rw [hR0.1,hR0.2.1,hR0.2.2.1,hR0.2.2.2,rows_append]
      refine ⟨reads_prepend profile start a.rows remaining.rows hRead hRead' hAgree,?_⟩
      have hReadAgree := hAgree remaining.rows
      change (if remaining.stopped then cmd (rowsToHistory after remaining.rows).1=.inl () else
        ∃ D'', cmd (rowsToHistory after remaining.rows).1=.inr (.inr (remaining.actualAfter,D'')) ∧
          RetainsPrefix r D'' (done++retained::remaining.lists))
      rw [hReadAgree]
      simpa only [old,List.append_assoc,List.singleton_append] using hTail.2

private def commandStep {k b : ℕ} : ProbeSweepResult k b → Step k
  | .inr (.inl q) => .inl (.inl q)
  | _ => .inr (.inr ⟨0,Fin.elim0⟩)

private theorem reads_index {k b : ℕ} (cmd : History k → ProbeSweepResult k b)
    (profile : Profile k) (start : Transcript k) (rows : List (Row k))
    (hRead : Reads cmd profile start rows) (t : ℕ) (ht : t<rows.length) :
    let row := rows[t]
    cmd (rowsToHistory start (rows.take t)).1=.inr (.inl row.1) ∧
      row.2=runEval profile row.1 := by
  induction rows generalizing start t with
  | nil => simp at ht
  | cons q qs ih =>
    cases t with
    | zero => exact ⟨hRead.1,hRead.2.1⟩
    | succ t =>
      have ht' : t<qs.length := by simpa using ht
      exact ih (pushRow start q) hRead.2.2 t ht'

private theorem rows_replayed {k b : ℕ} (pr : Protocol k) (cmd : History k → ProbeSweepResult k b)
    (profile : Profile k) (policy : CutPolicy k) (seed : Seed) (drawn : ℕ)
    (start : Transcript k) (rows : List (Row k)) (hPr : ∀ H, pr.next H=commandStep (cmd H))
    (hRead : Reads cmd profile start rows) (t : ℕ) (ht : t≤rows.length) :
    let now := rowsToHistory start (rows.take t)
    pr.runFrom profile policy seed (.running start.1 start.2 drawn) t=.running now.1 now.2 drawn := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t<rows.length := ht
    let now := rowsToHistory start (rows.take t)
    have he := reads_index cmd profile start rows hRead t hlt
    have hn : pr.next now.1=.inl (.inl rows[t].1) := (hPr _).trans (congrArg commandStep he.1)
    rw [Protocol.runFrom,ih hlt.le,Protocol.advance,hn,List.take_succ_eq_append_getElem hlt,
      rows_append]
    change RunState.running (now.1.push (.inl (rows[t].1,runEval profile rows[t].1)))
      (now.2.push (.inl (rows[t].1,runEval profile rows[t].1))) drawn =
      .running (rowsToHistory now [rows[t]]).1 (rowsToHistory now [rows[t]]).2 drawn
    rw [← he.2]
    rfl

private theorem sweep_stays {k b : ℕ} (cfg : Config k) (r : Fin b → ℝ)
    (G : Grid b) (seed : Seed) (offset base : ℕ) (H : History k)
    (out : ProbeSweepResult k b)
    (hOut : burntListProbe cfg r (frame cfg G seed offset base H) = out)
    (hNo : ∀ q : EvalQuery k,out≠.inr (.inl q))
    (events : List (Event k)) :
    burntListProbe cfg r (frame cfg G seed offset base (events.foldl History.push H)) = out := by
  induction events generalizing H with
  | nil => exact hOut
  | cons e es ih =>
    apply ih (H.push e)
    have he := probeSweep_push_after_decision cfg (cfg.cap+1)
      (frame cfg G seed offset base H) (burntInitialState r) e (fun q h => hNo q (hOut.symm.trans h))
    exact he.trans hOut

/-- The analytical burnt list builder and the physical query sweep execute
exactly the same ordered rows and retain exactly the same lists. -/
theorem probeReplay {k b : ℕ} (cfg : Config k)
    (G : Grid b) (hG : Monotone G) (r : Fin b → ℝ) (profile : Profile k)
    (policy : CutPolicy k) (seed : Seed) (offset : ℕ) (start : Transcript k) :
    let ranks := fun j : Fin cfg.cap => seed (offset+j.val)
    let result := BurntListStage.run cfg profile (Replay.seedTail offset seed) (cells G hG)
    let pr := burntProbeProtocol cfg (r,cfg.a,G,ranks) start.1.1
    let final := rowsToHistory start result.rows
    let showProbe := fun H => burntListProbe cfg r (cfg.a,G,ranks,start.1.1,H)
    (∀ t≤result.rows.length,
      let observed := rowsToHistory start (result.rows.take t)
      pr.runFrom profile policy seed (.running start.1 start.2 (offset+cfg.cap)) t =
        .running observed.1 observed.2 (offset+cfg.cap)) ∧
    pr.runFrom profile policy seed (.running start.1 start.2 (offset+cfg.cap))
        (result.rows.length+1) = .returned final.1 ⟨0,Fin.elim0⟩ final.2.1 ∧
    (if result.stopped then showProbe final.1 = .inl () else
      ∃ data : RepairData k b, showProbe final.1 = .inr (.inr (result.actualAfter,data)) ∧
        Retains r data result.lists) ∧
    ∀ events : List (Event k),
      showProbe (events.foldl History.push final.1) = showProbe final.1 := by
  let result := BurntListStage.run cfg profile (Replay.seedTail offset seed) (cells G hG)
  let pr := burntProbeProtocol cfg (r,cfg.a,G,ranksOf cfg seed offset) start.1.1
  let final := rowsToHistory start result.rows
  let showProbe (H : History k) := burntListProbe cfg r (frame cfg G seed offset start.1.1 H)
  let D := (burntInitialState (k := k) r).2.2.2
  have hUsed : RepairStage.listed D.state=(Cursor.initial cfg).used := by
    ext i
    simp [D,RepairStage.listed,RepairData.state,burntInitialState,Cursor.initial]
  have hCore := sweep_cells G hG r profile seed offset start.1.1 (cells G hG)
    [] (Cursor.initial cfg) D start (cfg.cap+1) (by simp) (by simp)
    (prefix_initial r) hUsed (by simp [Cursor.initial]) (by simp [Cursor.initial])
  have hReads : Reads showProbe profile start result.rows := hCore.1
  have hNext (H : History k) : pr.next H=commandStep (showProbe H) := by
    cases h : showProbe H with
    | inl _ =>
      change (showProbe H).elim (fun _ => _) _ = _
      rw [h]
      rfl
    | inr u =>
      cases u <;> (change (showProbe H).elim _ _ = _; rw [h]; rfl)
  have hRun := rows_replayed pr showProbe profile policy seed (offset+cfg.cap) start result.rows
    hNext hReads
  have hReady : (if result.stopped then showProbe final.1=.inl () else
      ∃ D',showProbe final.1=.inr (.inr (result.actualAfter,D')) ∧ Retains r D' result.lists) := by
    have hd : (if result.stopped then showProbe final.1=.inl () else
        ∃ D',showProbe final.1=.inr (.inr (result.actualAfter,D')) ∧
          RetainsPrefix r D' result.lists) := hCore.2
    cases hFlag : result.stopped with
    | true => simpa only [hFlag,ite_true] using hd
    | false =>
      have hData : ∃ D',showProbe final.1=.inr (.inr (result.actualAfter,D')) ∧
          RetainsPrefix r D' result.lists := by
        simpa only [hFlag,Bool.false_eq_true,ite_false] using hd
      obtain ⟨D',hD0,hD1⟩ := hData
      have hCount : result.lists.length=b := (result.complete hFlag).trans (cells_length G hG)
      simp only [Bool.false_eq_true,ite_false]
      exact ⟨D',hD0,prefix_done r D' _ hD1 hCount⟩
  have hRunFinal : pr.runFrom profile policy seed (.running start.1 start.2 (offset+cfg.cap))
      result.rows.length=.running final.1 final.2 (offset+cfg.cap) := by
    simpa only [List.take_length] using hRun result.rows.length le_rfl
  have hReadyNo : ∀ q : EvalQuery k, showProbe final.1≠.inr (.inl q) := by
    intro q
    cases hFlag : result.stopped with
    | true =>
      have he : showProbe final.1=.inl () := by simpa [hFlag] using hReady
      simp [he]
    | false =>
      obtain ⟨D',he,_⟩ := (show ∃ D',showProbe final.1=.inr (.inr (result.actualAfter,D')) ∧
        Retains r D' result.lists by simpa [hFlag] using hReady)
      simp [he]
  have hFin : commandStep (showProbe final.1) = .inr (.inr ⟨0,Fin.elim0⟩) := by
    cases hh : showProbe final.1 with
    | inl _ => rfl
    | inr u =>
      cases u with
      | inl q => exact (hReadyNo q hh).elim
      | inr _ => rfl
  refine ⟨hRun,?_,hReady,?_⟩
  · change pr.runFrom profile policy seed (.running start.1 start.2 (offset+cfg.cap))
      (result.rows.length+1)=.returned final.1 ⟨0,Fin.elim0⟩ final.2.1
    rw [Protocol.runFrom,hRunFinal,Protocol.advance,hNext,hFin]
  · intro events
    exact sweep_stays cfg r G seed offset start.1.1 final.1 _ rfl hReadyNo events

private theorem fold_event_old {k : ℕ} (h : History k) (events : List (Event k))
    (j : ℕ) (hj : j<h.1) :
    observedEvent (events.foldl History.push h) j=observedEvent h j := by
  induction events generalizing h with
  | nil => rfl
  | cons e events ih =>
    change observedEvent (events.foldl History.push (h.push e)) j=_
    rw [ih (h.push e) (hj.trans_le (Nat.le_succ _)),observedEvent_push_old h e j hj]

private theorem fixed_old {k : ℕ} (h : History k) (seed : Seed) (offset cap j : ℕ)
    (hj : j<h.1) :
    observedEvent (fixedDrawHistory h seed offset cap) j=observedEvent h j := by
  induction cap with
  | zero => rfl
  | succ cap ih =>
    change observedEvent ((fixedDrawHistory h seed offset cap).push _) j=_
    rw [observedEvent_push_old]
    · exact ih
    · rw [fixedDrawHistory_length]
      exact hj.trans_le (Nat.le_add_right _ _)

/-- The physical frame uses the original recorded grid, reference replies, and
already drawn private ranks at every extension of the completed draw block. -/
theorem burntProbeAt_fixed {k : ℕ} (cfg : Config k)
    (m entry : ℕ) (h : History k) (hLen : h.1=burntProbeDrawStart m entry)
    (seed : Seed) (offset : ℕ) (events : List (Event k)) :
    let pre := fixedDrawHistory h seed offset cfg.cap
    let H := events.foldl History.push pre
    let G := GridCells.grid (observedGridCuts m entry h)
    let r := observedReferenceMass m entry h
    let ranks := fun j : Fin cfg.cap => seed (offset+j.val)
    burntProbeAt cfg cfg.a m entry H = burntListProbe cfg r (cfg.a,G,ranks,pre.1,H) := by
  let pre := fixedDrawHistory h seed offset cfg.cap
  let H := events.foldl History.push pre
  have hLen' : pre.1=h.1+cfg.cap := fixedDrawHistory_length _ _ _ _
  have hOld (j : ℕ) (hj : j<h.1) : observedEvent H j=observedEvent h j :=
    (fold_event_old pre events j (hj.trans_le (by rw [hLen']; exact Nat.le_add_right _ _))).trans
      (fixed_old h seed offset cfg.cap j hj)
  have hCuts : observedGridCuts m entry H=observedGridCuts m entry h := by
    funext j
    have hj := j.isLt
    have hl : entry+3*j.val+2<h.1 := by rw [hLen,burntProbeDrawStart]; omega
    simp only [observedGridCuts,cutAt,hOld _ hl]
  have hRef : observedReferenceMass m entry H=observedReferenceMass m entry h := by
    funext j
    have hj := j.isLt
    have hl : entry+3*m+1+j.val<h.1 := by rw [hLen,burntProbeDrawStart]; omega
    simp only [observedReferenceMass,evalAt,hOld _ hl]
  have hDraw : observedDrawBlock cfg.cap h.1 H=ranksOf cfg seed offset := by
    have he : observedDrawBlock cfg.cap h.1 H=observedDrawBlock cfg.cap h.1 pre := by
      funext j
      have hj : h.1+j.val<pre.1 := by rw [hLen']; exact Nat.add_lt_add_left j.isLt _
      simp only [observedDrawBlock,drawAt,fold_event_old pre events _ hj,H]
    exact he.trans (observedDrawBlock_eq _ _ _ _)
  simp only [burntProbeAt,burntProbeArguments,burntProbeFrame]
  change burntListProbe cfg (observedReferenceMass m entry H)
    (cfg.a,GridCells.grid (observedGridCuts m entry H),observedDrawBlock cfg.cap
      (burntProbeDrawStart m entry) H,burntProbeDrawStart m entry+cfg.cap,H) = _
  rw [hRef,hCuts,← hLen,hDraw,← hLen']
  rfl


private instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

/-- Oversized test limits are charged only after successfully building every list. -/
def cubicCharge {k : ℕ} (cfg : Config k) (profile : Profile k) (cells : List Cell)
    (seed : Seed) : ℝ≥0∞ :=
  if (BurntListStage.run cfg profile seed cells).stopped=false then
    ∑ j : Fin cells.length,(1+(BurntListLaw.listLimit cfg profile cells j seed:ℝ≥0∞))^3
  else 0

/-- The actual blocked event remains bounded after sampling the cells. -/
theorem sampledBlockedProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (cfg : Config k) (profile : Profile k) (cells : Ω → List Cell)
    (hγ : cfg.γ=p.γ) (hδ : cfg.δ=Parameters.δ) (hLen : ∀ u,(cells u).length=p.cells k)
    (w : Agent k → ℝ) (hw : TrialTest.WeightsValid w cfg.a)
    (hm : ∀ u, (∑ j : Fin (cells u).length,BurntListLaw.cellMean profile ((cells u).get j))≤1)
    (stopped : Ω × Seed → Bool) (hSt : Measurable stopped)
    (hEq : ∀ u seed,stopped (u,seed)=(BurntListStage.run cfg profile seed (cells u)).stopped) :
    (μ.prod seedLaw) {z | stopped z=true}≤(1/100 : ℝ≥0∞) := by
  have hEvt : MeasurableSet {z | stopped z=true} := hSt (measurableSet_singleton true)
  rw [Measure.prod_apply hEvt]
  calc
    _ ≤ ∫⁻ _ : Ω, (1/100 : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro u
      have hset : (Prod.mk u) ⁻¹' {z | stopped z=true} =
          {seed | (BurntListStage.run cfg profile seed (cells u)).stopped=true} := by
        ext seed
        exact iff_of_eq (congrArg (·=true) (hEq u seed))
      change seedLaw ((Prod.mk u) ⁻¹' {z | stopped z=true})≤(1/100 : ℝ≥0∞)
      rw [hset]
      exact BurntListLaw.blockedProbability p hp hk cfg profile (cells u) hγ hδ (hLen u) w hw (hm u)
    _ = _ := by simp

private theorem cThree_nonneg (p : Parameters.RoundParameters) (hp : p.Valid) : 0≤p.C₃ := by
  apply le_trans _ hp.probe_three
  have hS : 0≤∑' j,ProbeMoments.powerGeometric 3 j :=
    tsum_nonneg fun j => by unfold ProbeMoments.powerGeometric; positivity
  unfold Parameters.probeConstant ProbeMoments.probeConstant ProbeMoments.momentFactor
  positivity

private theorem sum_means_cubes {k b : ℕ} (profile : Profile k) (cells : List Cell)
    (hn : cells.length=b) (mass : Fin b → ℝ≥0∞) (hfinite : ∀ j,mass j≠∞)
    (hMass : ∀ j,BurntListLaw.cellMean profile (cells.get (j.cast hn.symm))=(mass j).toReal) :
    ENNReal.ofReal (∑ j : Fin cells.length,(1+k*BurntListLaw.cellMean profile (cells.get j))^3)
        =∑ j : Fin b,(1+(k:ℝ≥0∞)*mass j)^3 ∧
    ENNReal.ofReal (∑ j : Fin cells.length,BurntListLaw.cellMean profile (cells.get j)^3)
        =∑ j : Fin b,(mass j)^3 := by
  let e := finCongr hn.symm
  have h₁ : (∑ j : Fin b,(1+k*BurntListLaw.cellMean profile (cells.get (e j)))^3) =
      ∑ j : Fin cells.length,(1+k*BurntListLaw.cellMean profile (cells.get j))^3 :=
    e.sum_comp (fun j => (1+k*BurntListLaw.cellMean profile (cells.get j))^3)
  have h₂ : (∑ j : Fin b,BurntListLaw.cellMean profile (cells.get (e j))^3) =
      ∑ j : Fin cells.length,BurntListLaw.cellMean profile (cells.get j)^3 :=
    e.sum_comp (fun j => BurntListLaw.cellMean profile (cells.get j)^3)
  have hPair (j : Fin b) : BurntListLaw.cellMean profile (cells.get (e j))=(mass j).toReal :=
    hMass j
  constructor
  · rw [← h₁]
    simp_rw [hPair]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.ofReal_one,ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) k),
      ENNReal.ofReal_natCast,ENNReal.ofReal_toReal (hfinite j)]
  · rw [← h₂]
    simp_rw [hPair]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hfinite j)]

private theorem lintegral_two_terms {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r a b c : ℝ≥0∞)
    (f g : Ω → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ u,r*(a+b*f u+c*g u) ∂μ)=r*(a+b*(∫⁻ u,f u ∂μ)+c*(∫⁻ u,g u ∂μ)) := by
  let X (u : Ω) := a+b*f u
  let Y (u : Ω) := c*g u
  have hX : Measurable X := measurable_const.add (measurable_const.mul hf)
  have hY : Measurable Y := measurable_const.mul hg
  have hS : Measurable (fun u : Ω => X u+Y u) := hX.add hY
  have hSum := lintegral_const_mul'' (μ := μ) r (f := fun u : Ω => X u+Y u) hS.aemeasurable
  change (∫⁻ u,r*(X u+Y u) ∂μ)=_
  rw [hSum,lintegral_add_left hX Y]
  unfold X Y
  have he := lintegral_add_left (μ:=μ) (f:=fun _ : Ω => a) measurable_const (fun u => b*f u)
  rw [he,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul'' b hf.aemeasurable,lintegral_const_mul'' c hg.aemeasurable]

/-- Integrate the exact stopped-sweep budget against the fresh-grid law and
apply Markov to the manuscript's actual finite cubic cap. -/
theorem sampledCubicFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2*p.g≤k)
    (cfg : Config k) (profile : Profile k) (cells : Ω → List Cell)
    (hγ : cfg.γ=p.γ) (hLen : ∀ u,(cells u).length=p.cells k)
    (w : Agent k → ℝ) (hw : TrialTest.WeightsValid w cfg.a)
    (mass : Fin (p.cells k) → Ω → ℝ≥0∞) (hm : ∀ j,Measurable (mass j))
    (hfinite : ∀ j u,mass j u≠∞)
    (hMass : ∀ j u,
      BurntListLaw.cellMean profile ((cells u).get (j.cast (hLen u).symm))=(mass j u).toReal)
    (hexact : ∀ j,(∫⁻ u,(mass j u)^3 ∂μ)=((Nat.choose (p.cells k+2) 3:ℕ):ℝ≥0∞)⁻¹)
    (bill : Ω × Seed → ℝ≥0∞) (hMeas : Measurable bill)
    (hEq : ∀ u seed,bill (u,seed)=cubicCharge cfg profile (cells u) seed) :
    (∫⁻ z,bill z ∂μ.prod seedLaw)≤ENNReal.ofReal (p.Cfour*k) ∧
      (μ.prod seedLaw) {z | ((p.C₀*k:ℕ):ℝ≥0∞)<bill z}≤(1/100:ℝ≥0∞) := by
  let cellsN := p.cells k
  let coeff := p.C₃/(8*p.γ^3)
  let A (u : Ω) : ℝ≥0∞ := ∑ j, (1+(k:ℝ≥0∞)*mass j u)^3
  let B (u : Ω) : ℝ≥0∞ := (k:ℝ≥0∞)^3*∑ j,(mass j u)^3
  let upper (u : Ω) : ℝ≥0∞ := 9*(8*(cellsN:ℝ≥0∞)+ENNReal.ofReal coeff*A u+8*B u)
  have hC₃ := cThree_nonneg p hp
  have hCoeff : 0≤coeff := by unfold coeff; positivity [hp.gamma_pos]
  have hG := (Parameters.trial_bounds p hp hk).g_pos
  have hK : 0<k := by omega
  have hA : Measurable A := Finset.measurable_sum _ fun j _ =>
    (measurable_const.add (measurable_const.mul (hm j))).pow_const _
  have hB : Measurable B := measurable_const.mul
    (Finset.measurable_sum _ fun j _ => (hm j).pow_const _)
  have hB' : Measurable fun u : Ω => ∑ j,(mass j u)^3 :=
    Finset.measurable_sum _ fun j _ => (hm j).pow_const _
  have hPoint (u : Ω) : (∫⁻ seed,bill (u,seed) ∂seedLaw)≤upper u := by
    simp_rw [hEq]
    have hpos : 0<cfg.γ := hγ ▸ hp.gamma_pos
    have hle : cfg.γ≤1 := by rw [hγ]; linarith only [hp.gamma_le_half]
    apply (BurntListLaw.cubicBudget cfg profile (cells u) w hw hpos hle p.C₃ hp.probe_three).trans
    obtain ⟨hA,hB⟩ := sum_means_cubes profile (cells u) (hLen u) (fun j => mass j u)
      (fun j => hfinite j u) (fun j => hMass j u)
    let x := ∑ j : Fin (cells u).length,(1+k*BurntListLaw.cellMean profile ((cells u).get j))^3
    let y := ∑ j : Fin (cells u).length,BurntListLaw.cellMean profile ((cells u).get j)^3
    have hM (j : Fin (cells u).length) : 0≤BurntListLaw.cellMean profile ((cells u).get j) := by
      have he := hMass (j.cast (hLen u)) u
      have hi : (j.cast (hLen u)).cast (hLen u).symm=j := Fin.ext rfl
      rw [hi] at he
      rw [he]
      exact ENNReal.toReal_nonneg
    have hx : 0≤x := Finset.sum_nonneg (fun j _ => by positivity [hM j])
    have hy : 0≤y := Finset.sum_nonneg (fun j _ => by positivity [hM j])
    rw [hγ]
    change ENNReal.ofReal (9*(8*((cells u).length:ℝ)+coeff*x+8*(k:ℝ)^3*y))≤upper u
    have hSize : ((cells u).length:ℝ)=(cellsN:ℝ) :=
      congrArg (fun n : ℕ => (n:ℝ)) (hLen u)
    rw [hSize]
    have hReal0 : ENNReal.ofReal (8*(cellsN:ℝ))=8*(cellsN:ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_natCast]
      norm_num
    have hReal1 : ENNReal.ofReal (coeff*x)=ENNReal.ofReal coeff*A u := by
      rw [ENNReal.ofReal_mul hCoeff,show ENNReal.ofReal x=A u from hA]
    have hReal2 : ENNReal.ofReal (8*(k:ℝ)^3*y)=8*B u := by
      rw [ENNReal.ofReal_mul (by positivity),show ENNReal.ofReal y=∑ j,(mass j u)^3 from hB,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      norm_num [B,mul_assoc]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), hReal0,hReal1,hReal2]
    norm_num [upper]
  obtain ⟨h₁,h₂⟩ := GridBudget.grid_budget_moments μ k p.g hG hk mass hm hexact
  have hBMean : (∫⁻ u,B u ∂μ)≤24*(p.g:ℝ≥0∞)^2*k := by
    unfold B
    rw [lintegral_const_mul'' _ hB'.aemeasurable,
      lintegral_finsetSum _ (f:=fun j u => (mass j u)^3) (fun j _ => (hm j).pow_const _)]
    exact h₁
  have hAMean : (∫⁻ u,A u ∂μ)≤100*(p.g:ℝ≥0∞)^2*k := h₂
  have hbN : cellsN≤k := Nat.div_le_self _ _
  have hMean : (∫⁻ z,bill z ∂μ.prod seedLaw)≤ENNReal.ofReal (p.Cfour*k) := by
    rw [lintegral_prod _ hMeas.aemeasurable]
    apply (lintegral_mono hPoint).trans
    have hIntegral := lintegral_two_terms μ 9 (8*(cellsN:ℝ≥0∞)) (ENNReal.ofReal coeff) 8 A B hA hB
    change (∫⁻ u,9*(8*(cellsN:ℝ≥0∞)+ENNReal.ofReal coeff*A u+8*B u) ∂μ)≤_
    rw [hIntegral]
    apply (show _ ≤ (9:ℝ≥0∞)*(8*k+ENNReal.ofReal coeff*(100*(p.g:ℝ≥0∞)^2*k)+
          8*(24*(p.g:ℝ≥0∞)^2*k)) from by gcongr).trans
    have hR : p.Cfour*(k:ℝ)=9*(8*k+coeff*(100*(p.g:ℝ)^2*k)+8*(24*(p.g:ℝ)^2*k)) := by
      unfold Parameters.RoundParameters.Cfour coeff
      ring
    rw [hR,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hCoeff]
    have hOne : ENNReal.ofReal (8*(k:ℝ))=8*(k:ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8), ENNReal.ofReal_natCast]
      norm_num
    have hScale (r : ℝ) (hr : 0≤r) :
        ENNReal.ofReal (r*(p.g:ℝ)^2*k)=ENNReal.ofReal r*(p.g:ℝ≥0∞)^2*k := by
      rw [ENNReal.ofReal_mul (show 0≤r*(p.g:ℝ)^2 by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul hr,ENNReal.ofReal_pow (Nat.cast_nonneg (α:=ℝ) p.g),
        ENNReal.ofReal_natCast]
    rw [hOne,hScale 100 (by norm_num),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
      hScale 24 (by norm_num)]
    norm_num
  refine ⟨hMean,?_⟩
  let cap : ℕ := p.C₀*k
  have hP : 0<p.Cfour := by
    unfold Parameters.RoundParameters.Cfour
    positivity [hp.gamma_pos]
  have hCapP : 0<(p.C₀:ℝ) := (by positivity : 0<100*p.Cfour).trans_le hp.burnt_cap
  have hCap : 0<(cap:ℝ) := by unfold cap; push_cast; positivity
  have hCapN : 0<cap := by exact_mod_cast hCap
  have hRatio : p.Cfour*k≤(cap:ℝ)/100 := by
    unfold cap
    push_cast
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).2
    have hm := mul_le_mul_of_nonneg_right hp.burnt_cap (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [hm]
  calc
    _ ≤ (μ.prod seedLaw) {z | (cap:ℝ≥0∞)≤bill z} :=
      measure_mono (fun z h => (show (cap:ℝ≥0∞)<bill z from h).le)
    _ ≤ (∫⁻ z,bill z ∂μ.prod seedLaw)/(cap:ℝ≥0∞) :=
      meas_ge_le_lintegral_div hMeas.aemeasurable (Nat.cast_ne_zero.mpr hCapN.ne') (by simp)
    _ ≤ ENNReal.ofReal ((cap:ℝ)/100)/(cap:ℝ≥0∞) := by
      gcongr
      exact hMean.trans (ENNReal.ofReal_le_ofReal hRatio)
    _ = _ := by
      rw [← ENNReal.ofReal_natCast cap,← ENNReal.ofReal_div_of_pos hCap,
        show (cap:ℝ)/100/(cap:ℝ)=1/100 by field_simp,
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<100)]
      norm_num


private theorem batch_row_truth {k : ℕ} {cfg : Config k} (x : Input cfg) (i : ℕ)
    {hg : x.spentAt (i+1)≤cfg.cap} {row : Row k} (hm : row ∈ (x.batch i hg).rows) :
    row.1=(row.1.1,x.cell.left,x.cell.right) ∧ row.2=runEval x.profile row.1 := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact ⟨rfl,rfl⟩

private theorem attempts_row_truth {k : ℕ} {cfg : Config k} {x : Input cfg} {i : ℕ}
    (t : Attempts x i) {row : Row k} (hm : row ∈ t.rows) :
    row.1=(row.1.1,x.cell.left,x.cell.right) ∧ row.2=runEval x.profile row.1 := by
  induction t with
  | blocked => simp [BurntListStage.Attempts.rows] at hm
  | accepted i hg ha => exact batch_row_truth x i hm
  | retry i hg hf tail ih =>
    rcases List.mem_append.mp hm with hm | hm
    · exact batch_row_truth x i hm
    · exact ih hm

private theorem runCells_list_truth {k : ℕ} {cfg : Config k} (profile : Profile k)
    (seed : Seed) (cs : List Cell) (s : Cursor cfg) (j : ℕ) (c : Cell)
    (hc : cs[j]?=some c) (l : List (Row k))
    (hl : (BurntListStage.runCells profile seed s cs).lists[j]?=some l)
    (row : Row k) (hm : row ∈ l) :
    row.1=(row.1.1,c.left,c.right) ∧ row.2=runEval profile row.1 := by
  induction cs generalizing s j with
  | nil => simp at hc
  | cons cell rest ih =>
    rw [BurntListStage.runCells] at hl
    split at hl
    · change ([] : List (List (Row k)))[j]?=some l at hl
      simp at hl
    · rename_i out ho
      let x : Input cfg := ⟨s,cell,profile,seed⟩
      let t := BurntListStage.runAttempts x 0 (show x.spentAt 0≤cfg.cap by
        simpa [x,BurntListStage.Input.spentAt,ProbeSchedule.chargeBefore] using s.fits)
      have ho' : t.kept=some out := ho
      let next := t.advance out ho'
      change (out :: (BurntListStage.runCells profile seed next rest).lists)[j]?=some l at hl
      cases j with
      | zero =>
        have he : cell=c := by simpa using hc
        have hOut : out=l := by simpa using hl
        subst c l
        exact attempts_row_truth t ((BurntListStage.Attempts.kept_valid t ho').1 row hm)
      | succ j =>
        have hc' : rest[j]?=some c := hc
        exact ih next j hc' hl

private theorem rows_event_old {k : ℕ} (start : Transcript k) (rows : List (Row k))
    (t : ℕ) (ht : t<start.1.1) :
    observedEvent (rowsToHistory start rows).1 t=observedEvent start.1 t := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
    change observedEvent (rowsToHistory (pushRow start row) rows).1 t=observedEvent start.1 t
    rw [ih (pushRow start row) (Nat.lt_succ_of_lt ht)]
    exact observedEvent_push_old start.1 (.inl row) t ht

private theorem rows_event_mem {k : ℕ} (start : Transcript k) (rows : List (Row k))
    (row : Row k) (hm : row∈rows) :
    ∃ t,start.1.1≤t ∧ t<(rowsToHistory start rows).1.1 ∧
      observedEvent (rowsToHistory start rows).1 t=.inl row := by
  induction rows generalizing start with
  | nil => simp at hm
  | cons q rows ih =>
    rcases List.mem_cons.mp hm with he | hm
    · subst q
      refine ⟨start.1.1,le_rfl,?_,?_⟩
      · rw [(rows_count start (row::rows)).1,List.length_cons]
        omega
      · change observedEvent (rowsToHistory (pushRow start row) rows).1 start.1.1=.inl row
        rw [rows_event_old (pushRow start row) rows _ (Nat.lt_succ_self _)]
        exact observedEvent_push_new start.1 (.inl row)
    · obtain ⟨t,ht,hEnd,hRow⟩ := ih (pushRow start q) hm
      exact ⟨t,(Nat.le_succ _).trans ht,hEnd,hRow⟩

/-- The physical probe rows initialize the observable repair state. -/
theorem retained_state_recorded {k b : ℕ} (cfg : Config k)
    (profile : Profile k) (seed : Seed) (G : Grid b) (hG : Monotone G)
    (M : Thresholds.MassTable k b) (ref : Agent k) (r : Fin b → ℝ)
    (hRef : ∀ j,r j=M.mass ref j)
    (hTruth : ∀ i j,runEval profile (G.request i j)=M.mass i j)
    (start : History k × QueryHistory k) (D : RepairData k b)
    (hD : Retains r D (BurntListStage.run cfg profile seed (cells G hG)).lists) :
    let final := rowsToHistory start (BurntListStage.run cfg profile seed (cells G hG)).rows
    D.state.Valid ∧ RepairStage.Agrees D.state M ref ∧ D.Recorded G start.1.1 final.1 := by
  let result := BurntListStage.run cfg profile seed (cells G hG)
  choose l hl hRoster hValue using hD.2
  have hMem (j : Fin b) : l j∈result.lists := List.mem_of_getElem? (hl j)
  have hIdx (j : Fin b) : j.val<result.lists.length := by
    by_contra! hj
    have h := hl j
    change result.lists[j.val]?=some (l j) at h
    rw [List.getElem?_eq_none hj] at h
    contradiction
  have hAt (j : Fin b) : result.lists[j.val]'(hIdx j)=l j := by
    have h := hl j
    change result.lists[j.val]?=some (l j) at h
    rw [List.getElem?_eq_getElem (hIdx j)] at h
    exact Option.some.inj h
  have hRow (j : Fin b) (i : Agent k) (hi : i∈D.1 j) :
      ∃ row ∈ l j, row.1=G.request i j ∧ row.2=runEval profile row.1 ∧ D.2.2 j i=row.2 := by
    rw [hRoster j,BurntListStage.roster,List.mem_toFinset] at hi
    obtain ⟨row,hr,hi⟩ := List.mem_map.mp hi
    have hc : (cells G hG)[j.val]?=some (gridCell G hG j) := by
      simp [cells,j.isLt]
    obtain ⟨hq,hReply⟩ := runCells_list_truth profile seed (cells G hG)
      (BurntListStage.Cursor.initial cfg) j.val _ hc _ (hl j) row hr
    refine ⟨row,hr,?_,hReply,?_⟩
    · simpa only [gridCell,Grid.request,hi] using hq
    · simpa only [hi] using hValue j row hr
  refine ⟨⟨?_,?_⟩,⟨fun j => congrFun hD.1 j |>.trans (hRef j),?_⟩,?_⟩
  · intro j
    change (D.1 j).Nonempty
    rw [hRoster j]
    obtain ⟨a,ha⟩ := (result.cheapest_ok (l j) (hMem j)).1
    have hp : 0<(l j).length := ha ▸ (by positivity : 0<2^a)
    let row := (l j)[0]'hp
    exact ⟨row.1.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,List.getElem_mem hp,rfl⟩)⟩
  · intro j t hjt
    change Disjoint (D.1 j) (D.1 t)
    rw [hRoster j,hRoster t,← hAt j,← hAt t]
    have hp := List.pairwise_iff_getElem.mp result.disjoint
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjt) with h | h
    · exact hp _ _ (hIdx j) (hIdx t) h
    · exact (hp _ _ (hIdx t) (hIdx j) h).symm
  · intro j i hi
    obtain ⟨_,_,hQ,hR,hD⟩ := hRow j i hi
    exact hD.trans (hR.trans (hQ ▸ hTruth i j))
  · intro j i hi
    obtain ⟨row,hr,hQ,_,hVal⟩ := hRow j i hi
    obtain ⟨t,hlo,hhi,hEval⟩ := rows_event_mem start result.rows row
      (result.observed _ (hMem j) row hr)
    have hPair : row=(G.request i j,D.2.2 j i) := Prod.ext hQ hVal.symm
    exact ⟨t,hlo,hhi,hEval.trans (congrArg Sum.inl hPair)⟩

end RandomizedProportionalCake.Upper.BurntProbeReplay
