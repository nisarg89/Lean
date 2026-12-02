import FairDivision.Cake.Probability.PrefixCode
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin

/-!
# Finite information for the APT hard distribution

A table protocol sees only previous cell queries and their replies. For fixed priorities,
its online replies are intended to be encoded by the signs on first visits to cells.
The finite length bound applies to any injective prefix-free ternary code.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Information

open FairDivision.Cake

open FairDivision.Cake.PrefixCode

open scoped BigOperators

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev History (n : ℕ) := List (Cell n × Fin n)
abbrev Symbol := Fin 3

abbrev HardTable {n : ℕ} (π : Perm n) :=
  {t : Fin n → Perm n // ∀ i p, compare (t i p) i = compare (π p) i}

abbrev HardInput (n : ℕ) := Σ π : Perm n, HardTable π

abbrev Priority (n : ℕ) :=
  (i : Fin n) → Equiv.Perm (Fin i.val) × Equiv.Perm (Fin (n - (i.val + 1)))

/-- A cell is (column, agent); a return is a permutation from positions to agents. -/
abbrev Protocol (n : ℕ) := History n → Cell n ⊕ Perm n

structure State (n : ℕ) where
  history : History n := []
  code : List Symbol := []
  output : Option (Perm n) := none

abbrev Reply (n : ℕ) := History n → Cell n → Fin n × Option Symbol

variable {n : ℕ}

def run (P : Protocol n) (reply : Reply n) : ℕ → State n
  | 0 => {}
  | fuel + 1 =>
    let s := run P reply fuel
    match s.output with
    | some _ => s
    | none =>
      match P s.history with
      | .inr order => {s with output := some order}
      | .inl cell =>
        let (slot, tag) := reply s.history cell
        {s with history := s.history ++ [(cell, slot)], code := s.code ++ tag.toList}

def staticRun (P : Protocol n) (h : HardInput n) (fuel : ℕ) : State n :=
  run P (fun _ cell => (h.2.val cell.1 cell.2, none)) fuel

def StopsAt (P : Protocol n) (fuel : ℕ) : Prop :=
  ∀ h : HardInput n, (staticRun P h fuel).output.isSome = true

def CorrectAt (P : Protocol n) (fuel : ℕ) : Prop :=
  ∀ h : HardInput n, (staticRun P h fuel).output = some h.1.symm

def rawQueries (P : Protocol n) (fuel : ℕ) (h : HardInput n) : ℕ :=
  (staticRun P h fuel).history.length

def signOf (π : Perm n) (cell : Cell n) : Ordering :=
  compare (π cell.2) cell.1

def symbol : Ordering → Symbol
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- The cache is the first stored reply for a cell. Repeats do not consume priorities. -/
def cached (history : History n) (cell : Cell n) : Option (Fin n) :=
  (history.find? (fun e => e.1 == cell)).map Prod.snd

def used (π : Perm n) (history : History n) (cell : Cell n) : ℕ :=
  ((history.map Prod.fst).toFinset.filter fun c =>
    c.1 = cell.1 ∧ signOf π c = signOf π cell).card

/-- The out-of-range defaults only totalize unreachable reply states. -/
def freshSlot (ρ : Priority n) (i : Fin n) (tag : Ordering) (k : ℕ) : Fin n :=
  match tag with
  | .lt =>
    if hk : k < i.val then
      let j := (ρ i).1 ⟨k, hk⟩
      ⟨j.val, j.isLt.trans i.isLt⟩
    else i
  | .eq => i
  | .gt =>
    if hk : k < n - (i.val + 1) then
      let j := (ρ i).2 ⟨k, hk⟩
      if hj : i.val + 1 + j.val < n then ⟨i.val + 1 + j.val, hj⟩ else i
    else i

def onlineReply (π : Perm n) (ρ : Priority n) : Reply n := fun history cell =>
  match cached history cell with
  | some slot => (slot, none)
  | none => (freshSlot ρ cell.1 (signOf π cell) (used π history cell),
      some (symbol (signOf π cell)))

def onlineRun (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) : State n :=
  run P (onlineReply π ρ) fuel

private def completionCells (n : ℕ) : List (Cell n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun p => (i, p)

private def completeStep (π : Perm n) (ρ : Priority n) (history : History n) (cell : Cell n) :
    History n :=
  match cached history cell with
  | some _ => history
  | none => history ++ [(cell, (onlineReply π ρ history cell).1)]

/-- Complete unqueried cells in a public column-major order, without running the protocol. -/
def completionHistory (π : Perm n) (ρ : Priority n) (history : History n) : History n :=
  (completionCells n).foldl (completeStep π ρ) history

/-- Agreement constrains every recorded reply, including repeated cells. -/
def AgreesWithTable (history : History n) (table : Fin n → Perm n) : Prop :=
  ∀ e ∈ history, table e.1.1 e.1.2 = e.2

private theorem run_static_eq_of_agree (P : Protocol n) (reply : Reply n) (fuel : ℕ)
    (table : Fin n → Perm n) (hagree : AgreesWithTable (run P reply fuel).history table) :
    let static := run P (fun _ cell => (table cell.1 cell.2, none)) fuel
    static.history = (run P reply fuel).history ∧ static.output = (run P reply fuel).output := by
  induction fuel with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
      simp only [run] at hagree ⊢
      set s := run P reply fuel
      cases hout : s.output with
      | some _ =>
          simp only [hout] at hagree
          have h := ih hagree
          dsimp only at h
          simp [h.1, h.2, hout]
      | none =>
          cases hP : P s.history with
          | inr _ =>
              simp only [hout, hP] at hagree
              have h := ih hagree
              dsimp only at h
              simp [h.1, h.2, hout, hP]
          | inl cell =>
              simp only [hout, hP] at hagree
              have h := ih fun e he => hagree e (List.mem_append_left _ he)
              dsimp only at h
              have hslot : table cell.1 cell.2 = (reply s.history cell).1 :=
                hagree _ (List.mem_append_right _ (List.mem_singleton_self _))
              simp [h.1, h.2, hout, hP, hslot]

/-- Any static table agreeing with the reached history reproduces it and the output. -/
theorem staticRun_eq_of_agree (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ)
    (h : HardInput n) (hagree : AgreesWithTable (onlineRun P π ρ fuel).history h.2.val) :
    (staticRun P h fuel).history = (onlineRun P π ρ fuel).history ∧
      (staticRun P h fuel).output = (onlineRun P π ρ fuel).output :=
  run_static_eq_of_agree P (onlineReply π ρ) fuel h.2.val hagree

/-- The number of slots in a column's comparison class. -/
def signCapacity (i : Fin n) : Ordering → ℕ
  | .lt => i.val
  | .eq => 1
  | .gt => n - (i.val + 1)

private theorem freshSlot_compare (ρ : Priority n) (i : Fin n) (tag : Ordering) (k : ℕ)
    (hk : k < signCapacity i tag) : compare (freshSlot ρ i tag k) i = tag := by
  cases tag with
  | lt =>
      change k < i.val at hk
      apply compare_lt_iff_lt.mpr
      simpa only [freshSlot, dite_eq_left hk, Fin.lt_def] using ((ρ i).1 ⟨k, hk⟩).isLt
  | eq => exact compare_eq_iff_eq.mpr rfl
  | gt =>
      change k < n - (i.val + 1) at hk
      have hj := ((ρ i).2 ⟨k, hk⟩).isLt
      have hlt : i.val + 1 + ((ρ i).2 ⟨k, hk⟩).val < n := by omega
      apply compare_gt_iff_gt.mpr
      simp only [freshSlot, dite_eq_left hk, dite_eq_left hlt, Fin.lt_def]
      omega

private theorem freshSlot_index_injective (ρ : Priority n) (i : Fin n) (tag : Ordering)
    {j k : ℕ} (hj : j < signCapacity i tag) (hk : k < signCapacity i tag)
    (h : freshSlot ρ i tag j = freshSlot ρ i tag k) : j = k := by
  cases tag with
  | lt =>
      change j < i.val at hj
      change k < i.val at hk
      have hv := congrArg Fin.val h
      simp only [freshSlot, dite_eq_left hj, dite_eq_left hk] at hv
      exact congrArg Fin.val ((ρ i).1.injective (Fin.ext hv))
  | eq =>
      change j < 1 at hj
      change k < 1 at hk
      omega
  | gt =>
      change j < n - (i.val + 1) at hj
      change k < n - (i.val + 1) at hk
      have hj' := ((ρ i).2 ⟨j, hj⟩).isLt
      have hk' := ((ρ i).2 ⟨k, hk⟩).isLt
      have hl : i.val + 1 + ((ρ i).2 ⟨j, hj⟩).val < n := by omega
      have hr : i.val + 1 + ((ρ i).2 ⟨k, hk⟩).val < n := by omega
      have hv := congrArg Fin.val h
      simp only [freshSlot, dite_eq_left hj, dite_eq_left hk,
        dite_eq_left hl, dite_eq_left hr] at hv
      have he : ((ρ i).2 ⟨j, hj⟩).val = ((ρ i).2 ⟨k, hk⟩).val := by omega
      exact congrArg Fin.val ((ρ i).2.injective (Fin.ext he))

private theorem card_sign_slots (i : Fin n) (tag : Ordering) :
    (Finset.univ.filter fun j : Fin n => compare j i = tag).card = signCapacity i tag := by
  cases tag with
  | lt =>
      have h : (Finset.univ.filter fun j : Fin n => compare j i = .lt) = Finset.Iio i := by
        ext j
        simp [compare_lt_iff_lt]
      rw [h, Fin.card_Iio]
      rfl
  | eq =>
      have h : (Finset.univ.filter fun j : Fin n => compare j i = .eq) = {i} := by
        ext j
        simp
      simp only [h, Finset.card_singleton, signCapacity]
  | gt =>
      have h : (Finset.univ.filter fun j : Fin n => compare j i = .gt) = Finset.Ioi i := by
        ext j
        simp [compare_gt_iff_gt]
      rw [h, Fin.card_Ioi, signCapacity]
      omega

private theorem used_lt_capacity (π : Perm n) (history : History n) (cell : Cell n)
    (hfresh : cell ∉ (history.map Prod.fst).toFinset) :
    used π history cell < signCapacity cell.1 (signOf π cell) := by
  let seen := (history.map Prod.fst).toFinset.filter fun c =>
    c.1 = cell.1 ∧ signOf π c = signOf π cell
  have hmem : ∀ c ∈ insert cell seen, c.1 = cell.1 ∧ signOf π c = signOf π cell := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨rfl, rfl⟩
    · exact (Finset.mem_filter.mp hc).2
  have hcard := Finset.card_le_card_of_injOn (s := insert cell seen)
    (t := Finset.univ.filter fun j : Fin n => compare j cell.1 = signOf π cell)
    (fun c : Cell n => π c.2)
    (fun c hc => by
      obtain ⟨hi, hs⟩ := hmem c hc
      simpa [← hi, signOf] using hs)
    (fun a ha b hb hab => Prod.ext ((hmem a ha).1.trans (hmem b hb).1.symm) (π.injective hab))
  rw [card_sign_slots, Finset.card_insert_of_notMem (fun hc =>
    hfresh (Finset.mem_filter.mp hc).1)] at hcard
  exact hcard

private theorem cells_append (history : History n) (e : Cell n × Fin n) :
    ((history ++ [e]).map Prod.fst).toFinset = insert e.1 (history.map Prod.fst).toFinset := by
  ext c
  simp

private theorem used_append_le (π : Perm n) (history : History n) (e : Cell n × Fin n)
    (c : Cell n) : used π history c ≤ used π (history ++ [e]) c := by
  unfold used
  rw [cells_append]
  exact Finset.card_le_card fun a ha => by
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hm, hp⟩

private theorem used_append_self (π : Perm n) (history : History n) (e : Cell n × Fin n)
    (hfresh : e.1 ∉ (history.map Prod.fst).toFinset) :
    used π (history ++ [e]) e.1 = used π history e.1 + 1 := by
  unfold used
  rw [cells_append, Finset.filter_insert]
  simp [Finset.card_insert_of_notMem, hfresh]

private theorem cached_some_recorded {history : History n} {cell : Cell n} {slot : Fin n}
    (h : cached history cell = some slot) : (cell, slot) ∈ history := by
  unfold cached at h
  cases hfind : history.find? (fun e => e.1 == cell) with
  | none => simp [hfind] at h
  | some e =>
      have he := List.mem_of_find?_eq_some hfind
      have hc : e.1 = cell := by simpa using List.find?_some hfind
      have hs : e.2 = slot := by simpa [hfind] using h
      have hentry : e = (cell, slot) := Prod.ext hc hs
      exact hentry ▸ he

private theorem cached_none_fresh {history : History n} {cell : Cell n}
    (h : cached history cell = none) : cell ∉ (history.map Prod.fst).toFinset := by
  unfold cached at h
  have hfind : history.find? (fun e => e.1 == cell) = none := by
    cases ha : history.find? (fun e => e.1 == cell) <;> simp_all
  intro hm
  obtain ⟨e, he, hec⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hn := List.find?_eq_none.mp hfind e he
  simp [hec] at hn

private theorem extend_agreeing_table {π : Perm n} {history : History n} (t : HardTable π)
    (ht : AgreesWithTable history t.val) (cell : Cell n) (slot : Fin n)
    (hlegal : compare slot cell.1 = signOf π cell)
    (hfresh : ∀ e ∈ history, e.1 ≠ cell)
    (hunused : ∀ e ∈ history, e.1.1 = cell.1 → e.2 ≠ slot) :
    ∃ u : HardTable π, AgreesWithTable (history ++ [(cell, slot)]) u.val := by
  let current := t.val cell.1 cell.2
  let swap := Equiv.swap current slot
  let table : Fin n → Perm n := fun i => if i = cell.1 then (t.val i).trans swap else t.val i
  have hsame : compare current cell.1 = compare slot cell.1 :=
    (t.property cell.1 cell.2).trans hlegal.symm
  have hswap (x : Fin n) : compare (swap x) cell.1 = compare x cell.1 := by
    dsimp only [swap]
    rw [Equiv.swap_apply_def]
    split
    · next h => rw [h]; exact hsame.symm
    · split
      · next h => rw [h]; exact hsame
      · rfl
  refine ⟨⟨table, ?_⟩, ?_⟩
  · intro i p
    by_cases hi : i = cell.1
    · subst i
      simpa only [table, ite_eq_left rfl, Equiv.trans_apply, hswap] using t.property cell.1 p
    · simpa only [table, ite_eq_right hi] using t.property i p
  · intro e he
    rcases List.mem_append.mp he with he | he
    · by_cases hi : e.1.1 = cell.1
      · have ha : t.val e.1.1 e.1.2 ≠ current := by
          intro h
          exact hfresh e he (Prod.ext hi ((t.val cell.1).injective (by
            simpa only [hi, current] using h)))
        have hb : t.val e.1.1 e.1.2 ≠ slot := ht e he ▸ hunused e he hi
        simp only [table, ite_eq_left hi, Equiv.trans_apply, swap,
          Equiv.swap_apply_of_ne_of_ne ha hb]
        exact ht e he
      · simpa only [table, ite_eq_right hi] using ht e he
    · obtain rfl := List.mem_singleton.mp he
      simp [table, swap, current]

private def HasSlotOrigins (π : Perm n) (ρ : Priority n) (history : History n) : Prop :=
  ∀ e ∈ history, ∃ k < used π history e.1, e.2 = freshSlot ρ e.1.1 (signOf π e.1) k

private theorem origin_append {π : Perm n} {ρ : Priority n} {history : History n}
    (h : HasSlotOrigins π ρ history) (e : Cell n × Fin n)
    (he : ∃ k < used π (history ++ [e]) e.1, e.2 = freshSlot ρ e.1.1 (signOf π e.1) k) :
    HasSlotOrigins π ρ (history ++ [e]) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨k, hk, hslot⟩ := h f hf
    exact ⟨k, hk.trans_le (used_append_le π history e f.1), hslot⟩
  · obtain rfl := List.mem_singleton.mp hf
    exact he

private theorem append_onlineReply_agrees_and_origins (π : Perm n) (ρ : Priority n)
    (history : History n) (cell : Cell n)
    (h : (∃ t : HardTable π, AgreesWithTable history t.val) ∧ HasSlotOrigins π ρ history) :
    let next := history ++ [(cell, (onlineReply π ρ history cell).1)]
    (∃ t : HardTable π, AgreesWithTable next t.val) ∧ HasSlotOrigins π ρ next := by
  obtain ⟨⟨t, ht⟩, horigin⟩ := h
  cases hcache : cached history cell with
  | some slot =>
      simp only [onlineReply, hcache]
      have hrecord := cached_some_recorded hcache
      refine ⟨⟨t, ?_⟩, origin_append horigin (cell, slot) ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact ht e he
        · obtain rfl := List.mem_singleton.mp he
          exact ht _ hrecord
      · obtain ⟨k, hk, heq⟩ := horigin _ hrecord
        exact ⟨k, hk.trans_le (used_append_le π history (cell, slot) cell), heq⟩
  | none =>
      simp only [onlineReply, hcache]
      have hfresh := cached_none_fresh hcache
      have hcap := used_lt_capacity π history cell hfresh
      let k := used π history cell
      let slot := freshSlot ρ cell.1 (signOf π cell) k
      have hlegal : compare slot cell.1 = signOf π cell :=
        freshSlot_compare ρ cell.1 (signOf π cell) k hcap
      have hnew : ∀ e ∈ history, e.1 ≠ cell := by
        intro e he hec
        exact hfresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, hec⟩))
      have hunused : ∀ e ∈ history, e.1.1 = cell.1 → e.2 ≠ slot := by
        intro e he hi hslot
        have hsign : signOf π e.1 = signOf π cell := by
          calc
            signOf π e.1 = compare e.2 e.1.1 := by rw [← ht e he]; exact
              (t.property e.1.1 e.1.2).symm
            _ = signOf π cell := by rw [hi, hslot]; exact hlegal
        obtain ⟨j, hj, hval⟩ := horigin e he
        have hjk : j < k := by simpa only [used, hi, hsign, k] using hj
        have heq : freshSlot ρ cell.1 (signOf π cell) j = slot := by
          simpa only [hi, hsign, hslot] using hval.symm
        exact (ne_of_lt hjk) (freshSlot_index_injective ρ cell.1 (signOf π cell)
          (hjk.trans hcap) hcap heq)
      refine ⟨extend_agreeing_table t ht cell slot hlegal hnew hunused,
        origin_append horigin (cell, slot) ⟨k, ?_, rfl⟩⟩
      rw [used_append_self π history (cell, slot) hfresh]
      exact Nat.lt_succ_self k

private theorem onlineRun_agrees_and_origins (P : Protocol n) (π : Perm n) (ρ : Priority n)
    (fuel : ℕ) :
    let history := (onlineRun P π ρ fuel).history
    (∃ t : HardTable π, AgreesWithTable history t.val) ∧ HasSlotOrigins π ρ history := by
  induction fuel with
  | zero =>
      exact ⟨⟨⟨fun _ => π, fun _ _ => rfl⟩, by simp [AgreesWithTable, onlineRun, run]⟩,
        by simp [HasSlotOrigins, onlineRun, run]⟩
  | succ fuel ih =>
      simp only [onlineRun, run] at ih ⊢
      set s := run P (onlineReply π ρ) fuel
      cases hout : s.output with
      | some _ => exact ih
      | none =>
          cases hP : P s.history with
          | inr _ => exact ih
          | inl cell =>
              exact append_onlineReply_agrees_and_origins π ρ s.history cell ih

/-- Every reached online prefix extends to a static hard table for the same hidden order. -/
theorem onlineRun_exists_agreeing_table (P : Protocol n) (π : Perm n) (ρ : Priority n)
    (fuel : ℕ) : ∃ t : HardTable π, AgreesWithTable (onlineRun P π ρ fuel).history t.val :=
  (onlineRun_agrees_and_origins P π ρ fuel).1

private theorem completionStep_prefix (π : Perm n) (ρ : Priority n) (history : History n)
    (cell : Cell n) : history <+: completeStep π ρ history cell := by
  unfold completeStep
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

private theorem completionFold_prefix (π : Perm n) (ρ : Priority n) (cells : List (Cell n))
    (history : History n) : history <+: cells.foldl (completeStep π ρ) history := by
  induction cells generalizing history with
  | nil => exact List.prefix_rfl
  | cons cell cells ih => exact (completionStep_prefix π ρ history cell).trans (ih _)

private theorem completionFold_agrees_and_origins (π : Perm n) (ρ : Priority n)
    (cells : List (Cell n)) (history : History n)
    (h : (∃ t : HardTable π, AgreesWithTable history t.val) ∧ HasSlotOrigins π ρ history) :
    let done := cells.foldl (completeStep π ρ) history
    (∃ t : HardTable π, AgreesWithTable done t.val) ∧ HasSlotOrigins π ρ done := by
  induction cells generalizing history with
  | nil => exact h
  | cons cell cells ih =>
      apply ih
      unfold completeStep
      split
      · exact h
      · exact append_onlineReply_agrees_and_origins π ρ history cell h

private theorem completionFold_covers (π : Perm n) (ρ : Priority n) (cells : List (Cell n))
    (history : History n) (cell : Cell n) (h : cell ∈ cells) :
    ∃ slot, (cell, slot) ∈ cells.foldl (completeStep π ρ) history := by
  induction cells generalizing history with
  | nil => simp at h
  | cons c cells ih =>
      rcases List.mem_cons.mp h with rfl | hc
      · have hp := completionFold_prefix π ρ cells (completeStep π ρ history cell)
        suffices ∃ slot, (cell, slot) ∈ completeStep π ρ history cell by
          obtain ⟨slot, hslot⟩ := this
          exact ⟨slot, hp.subset hslot⟩
        unfold completeStep
        cases hcache : cached history cell with
        | none => exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
        | some slot => exact ⟨slot, cached_some_recorded hcache⟩
      · exact ih _ hc

private theorem completionHistory_covers (π : Perm n) (ρ : Priority n) (history : History n)
    (cell : Cell n) : ∃ slot, (cell, slot) ∈ completionHistory π ρ history := by
  apply completionFold_covers
  obtain ⟨i, p⟩ := cell
  exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨p, by simp, rfl⟩⟩

private theorem agrees_of_prefix {table : Fin n → Perm n} {xs ys : History n}
    (hp : xs <+: ys) (h : AgreesWithTable ys table) : AgreesWithTable xs table :=
  fun e he => h e (hp.subset he)

private theorem completion_agreeingTable_exists (P : Protocol n) (π : Perm n) (ρ : Priority n)
    (fuel : ℕ) : ∃ t : HardTable π,
    AgreesWithTable (completionHistory π ρ (onlineRun P π ρ fuel).history) t.val :=
  (completionFold_agrees_and_origins π ρ (completionCells n) _
    (onlineRun_agrees_and_origins P π ρ fuel)).1

/-- The hard table whose entries are the lookups in the canonical completed history. -/
def completionTable (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) : HardTable π :=
  (completion_agreeingTable_exists P π ρ fuel).choose

private theorem completionTable_agrees (P : Protocol n) (π : Perm n) (ρ : Priority n)
    (fuel : ℕ) : AgreesWithTable (completionHistory π ρ (onlineRun P π ρ fuel).history)
      (completionTable P π ρ fuel).val :=
  (completion_agreeingTable_exists P π ρ fuel).choose_spec

/-- The canonical completion preserves the online run; cache lookup gives each table entry. -/
theorem completionTable_spec (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) :
    let online := onlineRun P π ρ fuel
    let t := completionTable P π ρ fuel
    let static := staticRun P ⟨π, t⟩ fuel
    online.history = static.history ∧ online.output = static.output ∧
      ∀ cell : Cell n,
        cached (completionHistory π ρ online.history) cell = some (t.val cell.1 cell.2) := by
  have htable := completionTable_agrees P π ρ fuel
  obtain ⟨hh, ho⟩ := staticRun_eq_of_agree P π ρ fuel ⟨π, completionTable P π ρ fuel⟩
    (agrees_of_prefix (completionFold_prefix π ρ (completionCells n) _) htable)
  refine ⟨hh.symm, ho.symm, ?_⟩
  intro cell
  cases hcache : cached (completionHistory π ρ (onlineRun P π ρ fuel).history) cell with
  | some slot => exact congrArg some (htable _ (cached_some_recorded hcache)).symm
  | none =>
      obtain ⟨slot, hslot⟩ := completionHistory_covers π ρ _ cell
      exact False.elim (cached_none_fresh hcache
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(cell, slot), hslot, rfl⟩)))

private inductive Generated (π : Perm n) (ρ : Priority n) : History n → Prop
  | nil : Generated π ρ []
  | snoc {history : History n} (prior : Generated π ρ history) (cell : Cell n) :
      Generated π ρ (history ++ [(cell, (onlineReply π ρ history cell).1)])

private theorem onlineRun_generated (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) :
    Generated π ρ (onlineRun P π ρ fuel).history := by
  induction fuel with
  | zero => exact .nil
  | succ fuel ih =>
      simp only [onlineRun, run] at ih ⊢
      split
      · exact ih
      · split
        · exact ih
        · exact .snoc ih _

private theorem completionFold_generated (π : Perm n) (ρ : Priority n) (cells : List (Cell n))
    (history : History n) (h : Generated π ρ history) :
    Generated π ρ (cells.foldl (completeStep π ρ) history) := by
  induction cells generalizing history with
  | nil => exact h
  | cons c cs ih =>
      apply ih
      unfold completeStep
      split
      · exact h
      · exact .snoc h c

private theorem used_same_class (π : Perm n) (history : History n) {c d : Cell n}
    (hcol : c.1 = d.1) (hsign : signOf π c = signOf π d) :
    used π history c = used π history d := by
  simp only [used, hcol, hsign]

private theorem used_append_eq_of_mem_or_other (π : Perm n) (history : History n)
    (e : Cell n × Fin n) (c : Cell n)
    (h : e.1 ∈ (history.map Prod.fst).toFinset ∨
      ¬ (e.1.1 = c.1 ∧ signOf π e.1 = signOf π c)) :
    used π (history ++ [e]) c = used π history c := by
  unfold used
  rw [cells_append]
  rcases h with hm | hm
  · rw [Finset.insert_eq_of_mem hm]
  · rw [Finset.filter_insert, ite_eq_right hm]

private def rankLookupFrom (π : Perm n) (c : Cell n) (k : ℕ) (prior : History n) :
    History n → Option (Fin n)
  | [] => none
  | e :: rest =>
      if cached prior e.1 = none ∧ (e.1.1 = c.1 ∧ signOf π e.1 = signOf π c) ∧
          used π prior c = k then some e.2
      else rankLookupFrom π c k (prior ++ [e]) rest

private theorem rankLookupFrom_append (π : Perm n) (c : Cell n) (k : ℕ)
    (prior xs ys : History n) :
    rankLookupFrom π c k prior (xs ++ ys) =
      (rankLookupFrom π c k prior xs).or (rankLookupFrom π c k (prior ++ xs) ys) := by
  induction xs generalizing prior with
  | nil => simp [rankLookupFrom]
  | cons e xs ih =>
      simp only [List.cons_append, rankLookupFrom]
      split
      · rfl
      · rw [ih]
        simp only [List.append_assoc, List.singleton_append]

private theorem generated_rank_lookup (π : Perm n) (ρ : Priority n) {history : History n}
    (h : Generated π ρ history) (c : Cell n) (k : ℕ) :
    rankLookupFrom π c k [] history =
      if k < used π history c then some (freshSlot ρ c.1 (signOf π c) k) else none := by
  induction h with
  | nil => simp [rankLookupFrom, used]
  | @snoc history prior d ih =>
      rw [rankLookupFrom_append, ih]
      simp only [List.nil_append]
      let e := (d, (onlineReply π ρ history d).1)
      change Option.or (if k < used π history c then _ else _) (rankLookupFrom π c k history [e]) =
        (if k < used π (history ++ [e]) c then _ else _)
      by_cases hfresh : cached history d = none
      · by_cases hclass : d.1 = c.1 ∧ signOf π d = signOf π c
        · obtain ⟨hcol, hsign⟩ := hclass
          have hbefore := used_same_class π history hcol hsign
          have hafter := used_same_class π (history ++ [e]) hcol hsign
          have hused : used π (history ++ [e]) c = used π history c + 1 := by
            rw [← hafter, used_append_self π history e (cached_none_fresh hfresh), hbefore]
          have hslot : (onlineReply π ρ history d).1 =
              freshSlot ρ c.1 (signOf π c) (used π history c) := by
            simp only [onlineReply, hfresh, hcol, hsign, hbefore]
          rw [hused]
          by_cases hk : k < used π history c
          · have hk' : k < used π history c + 1 := by omega
            simp [hk, hk']
          · by_cases heq : used π history c = k
            · simp [rankLookupFrom, e, hfresh, hcol, hsign, heq,
                hslot.trans (congrArg (freshSlot ρ c.1 (signOf π c)) heq)]
            · have hk' : ¬ k < used π history c + 1 := by omega
              simp [hk, hk', rankLookupFrom, e, heq]
        · rw [used_append_eq_of_mem_or_other π history e c (Or.inr hclass)]
          by_cases hk : k < used π history c <;>
            simp [hk, rankLookupFrom, e, hclass]
      · have hm : d ∈ (history.map Prod.fst).toFinset := by
          cases hcache : cached history d with
          | none => exact (hfresh hcache).elim
          | some slot =>
              exact List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨(d, slot), cached_some_recorded hcache, rfl⟩)
        rw [used_append_eq_of_mem_or_other π history e c (Or.inl hm)]
        by_cases hk : k < used π history c <;> simp [hk, rankLookupFrom, e, hfresh]

private theorem generated_rank_agree (π : Perm n) (ρ σ : Priority n) {history : History n}
    (hρ : Generated π ρ history) (hσ : Generated π σ history) (c : Cell n) (k : ℕ)
    (hk : k < used π history c) :
    freshSlot ρ c.1 (signOf π c) k = freshSlot σ c.1 (signOf π c) k :=
  Option.some.inj ((ite_eq_left hk).symm.trans
    ((generated_rank_lookup π ρ hρ c k).symm.trans
      ((generated_rank_lookup π σ hσ c k).trans (ite_eq_left hk))))

private def completeTableStep (table : Fin n → Perm n) (history : History n) (c : Cell n) :
    History n :=
  match cached history c with
  | some _ => history
  | none => history ++ [(c, table c.1 c.2)]

private theorem completionFold_eq_table (π : Perm n) (ρ : Priority n)
    (cells : List (Cell n)) (history : History n) (table : Fin n → Perm n)
    (hρ : AgreesWithTable (cells.foldl (completeStep π ρ) history) table) :
    cells.foldl (completeStep π ρ) history = cells.foldl (completeTableStep table) history := by
  induction cells generalizing history with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.foldl_cons] at hρ ⊢
      have he : completeStep π ρ history c = completeTableStep table history c := by
        cases hcache : cached history c with
        | some _ => simp [completeStep, completeTableStep, hcache]
        | none =>
            have ha := agrees_of_prefix (completionFold_prefix π ρ cs _) hρ
            simp only [completeStep, completeTableStep, hcache] at ha ⊢
            have hs := ha _ (List.mem_append_right history (List.mem_singleton_self _))
            change table c.1 c.2 = (onlineReply π ρ history c).1 at hs
            rw [hs]
      rw [← he]
      exact ih _ hρ

private theorem completionFold_eq_of_agree (π : Perm n) (ρ σ : Priority n)
    (cells : List (Cell n)) (history : History n) (table : Fin n → Perm n)
    (hρ : AgreesWithTable (cells.foldl (completeStep π ρ) history) table)
    (hσ : AgreesWithTable (cells.foldl (completeStep π σ) history) table) :
    cells.foldl (completeStep π ρ) history = cells.foldl (completeStep π σ) history :=
  (completionFold_eq_table π ρ cells history table hρ).trans
    (completionFold_eq_table π σ cells history table hσ).symm

private theorem used_eq_capacity_of_covers (π : Perm n) (history : History n)
    (hcovers : ∀ cell : Cell n, ∃ slot, (cell, slot) ∈ history) (c : Cell n) :
    used π history c = signCapacity c.1 (signOf π c) := by
  let seen := (history.map Prod.fst).toFinset.filter fun d =>
    d.1 = c.1 ∧ signOf π d = signOf π c
  let slots := Finset.univ.filter fun j : Fin n => compare j c.1 = signOf π c
  have hcard : slots.card = signCapacity c.1 (signOf π c) := card_sign_slots _ _
  change seen.card = _
  rw [← hcard]
  apply Nat.le_antisymm
  · exact Finset.card_le_card_of_injOn (fun d : Cell n => π d.2)
      (fun d hd => by
        obtain ⟨hi, hs⟩ := (Finset.mem_filter.mp hd).2
        simpa [slots, ← hi, signOf] using hs)
      (fun a ha b hb hab => Prod.ext
        ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)
        (π.injective hab))
  · exact Finset.card_le_card_of_injOn (fun j : Fin n => (c.1, π.symm j))
      (fun j hj => by
        obtain ⟨slot, he⟩ := hcovers (c.1, π.symm j)
        exact Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, he, rfl⟩), rfl,
            by simpa [signOf] using (Finset.mem_filter.mp hj).2⟩)
      (fun a _ b _ hab => π.symm.injective (congrArg Prod.snd hab))

/-- Each priority is determined by its canonical completed table at fixed protocol and fuel. -/
theorem completionTable_injective (P : Protocol n) (π : Perm n) (fuel : ℕ) :
    Function.Injective (fun ρ : Priority n => completionTable P π ρ fuel) := by
  intro ρ σ heq
  let hρ := (onlineRun P π ρ fuel).history
  let hσ := (onlineRun P π σ fuel).history
  have hect : completionTable P π ρ fuel = completionTable P π σ fuel := heq
  have hh : hρ = hσ := calc
    hρ = (staticRun P ⟨π, completionTable P π ρ fuel⟩ fuel).history :=
      (completionTable_spec P π ρ fuel).1
    _ = (staticRun P ⟨π, completionTable P π σ fuel⟩ fuel).history := by rw [hect]
    _ = hσ := (completionTable_spec P π σ fuel).1.symm
  have ha := completionTable_agrees P π ρ fuel
  have hb := completionTable_agrees P π σ fuel
  change AgreesWithTable (completionHistory π σ hσ) (completionTable P π σ fuel).val at hb
  rw [← hh, ← hect] at hb
  have hdone : completionHistory π ρ hρ = completionHistory π σ hρ :=
    completionFold_eq_of_agree π ρ σ (completionCells n) hρ _ ha hb
  have hgenρ := completionFold_generated π ρ (completionCells n) hρ
    (onlineRun_generated P π ρ fuel)
  have hgenσ := completionFold_generated π σ (completionCells n) hσ
    (onlineRun_generated P π σ fuel)
  change Generated π σ (completionHistory π σ hσ) at hgenσ
  rw [← hh, ← hdone] at hgenσ
  have hrank (i : Fin n) (tag : Ordering) (k : ℕ) (hk : k < signCapacity i tag) :
      freshSlot ρ i tag k = freshSlot σ i tag k := by
    let c : Cell n := (i, π.symm (freshSlot ρ i tag k))
    have hs : signOf π c = tag := by simpa [c, signOf] using freshSlot_compare ρ i tag k hk
    have hcap := used_eq_capacity_of_covers π (completionHistory π ρ hρ)
      (completionHistory_covers π ρ hρ) c
    have hu : k < used π (completionHistory π ρ hρ) c := by
      rw [hcap, hs]
      exact hk
    simpa only [hs, c] using generated_rank_agree π ρ σ hgenρ hgenσ c k hu
  funext i
  apply Prod.ext
  · apply Equiv.ext
    intro j
    apply Fin.ext
    have h := congrArg Fin.val (hrank i .lt j.val j.isLt)
    simpa only [freshSlot, dite_eq_left j.isLt] using h
  · apply Equiv.ext
    intro j
    apply Fin.ext
    have hl : i.val + 1 + ((ρ i).2 j).val < n := by have := ((ρ i).2 j).isLt; omega
    have hr : i.val + 1 + ((σ i).2 j).val < n := by have := ((σ i).2 j).isLt; omega
    have h := congrArg Fin.val (hrank i .gt j.val j.isLt)
    have h' : i.val + 1 + ((ρ i).2 j).val = i.val + 1 + ((σ i).2 j).val := by
      simpa only [freshSlot, dite_eq_left j.isLt, dite_eq_left hl, dite_eq_left hr] using h
    omega

private def classIndexEquiv (i : Fin n) (tag : Ordering) :
    {slot : Fin n // compare slot i = tag} ≃ Fin (signCapacity i tag) :=
  Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (card_sign_slots i tag))

private def tableSlotPerm {π : Perm n} (t : HardTable π) (i : Fin n) : Perm n :=
  π.symm.trans (t.val i)

private theorem tableSlotPerm_compare {π : Perm n} (t : HardTable π) (i x : Fin n) :
    compare (tableSlotPerm t i x) i = compare x i := by
  simpa [tableSlotPerm] using t.property i (π.symm x)

private def tableClassPerm {π : Perm n} (t : HardTable π) (i : Fin n) (tag : Ordering) :
    Equiv.Perm (Fin (signCapacity i tag)) :=
  (classIndexEquiv i tag).permCongr ((tableSlotPerm t i).subtypePerm fun x => by
    rw [tableSlotPerm_compare])

private def tableAsPriorities {π : Perm n} (t : HardTable π) : Priority n :=
  fun i => (tableClassPerm t i .lt, tableClassPerm t i .gt)

private theorem tableAsPriorities_injective (π : Perm n) :
    Function.Injective (fun t : HardTable π => tableAsPriorities t) := by
  intro t u h
  apply Subtype.ext
  funext i
  apply Equiv.ext
  intro p
  let x := π p
  suffices tableSlotPerm t i x = tableSlotPerm u i x by simpa [tableSlotPerm, x] using this
  have hclass (tag : Ordering) (ht : compare x i = tag)
      (hc : tableClassPerm t i tag = tableClassPerm u i tag) :
      tableSlotPerm t i x = tableSlotPerm u i x := by
    have hsub := (classIndexEquiv i tag).permCongr.injective hc
    exact congrArg (fun q : Equiv.Perm {y : Fin n // compare y i = tag} => (q ⟨x, ht⟩).val) hsub
  have hi := congrFun h i
  cases hs : compare x i with
  | lt => exact hclass .lt hs (congrArg Prod.fst hi)
  | eq =>
      exact (compare_eq_iff_eq.mp ((tableSlotPerm_compare t i x).trans hs)).trans
        (compare_eq_iff_eq.mp ((tableSlotPerm_compare u i x).trans hs)).symm
  | gt => exact hclass .gt hs (congrArg Prod.snd hi)

/-- Canonical completion is bijective for every protocol and fixed fuel. -/
def completionEquiv (P : Protocol n) (π : Perm n) (fuel : ℕ) : Priority n ≃ HardTable π := by
  classical
  letI : Fintype (HardTable π) := Fintype.ofFinite _
  letI : Fintype (Priority n) := Fintype.ofFinite _
  refine Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨
    completionTable_injective P π fuel, ?_⟩)
  exact Nat.le_antisymm (Fintype.card_le_of_injective _ (completionTable_injective P π fuel))
    (Fintype.card_le_of_injective _ (tableAsPriorities_injective π))

/-- Public-order completion preserves the static transcript and output at the online fuel. -/
theorem completion_equiv (P : Protocol n) {fuel : ℕ} (_hstop : StopsAt P fuel) (π : Perm n) :
    ∃ e : Priority n ≃ HardTable π, ∀ ρ,
      let online := onlineRun P π ρ fuel
      let static := staticRun P ⟨π, e ρ⟩ fuel
      online.history = static.history ∧ online.output = static.output ∧
        ∀ cell : Cell n,
          cached (completionHistory π ρ online.history) cell = some ((e ρ).val cell.1 cell.2) :=
  ⟨completionEquiv P π fuel, fun ρ => completionTable_spec P π ρ fuel⟩

theorem completionEquiv_rawQueries (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) :
    rawQueries P fuel ⟨π, completionEquiv P π fuel ρ⟩ =
      (onlineRun P π ρ fuel).history.length :=
  congrArg List.length (completionTable_spec P π ρ fuel).1.symm

private def classRepresentative (π : Perm n) (i : Fin n) (tag : Ordering) (k : ℕ) : Cell n :=
  (i, π.symm (freshSlot (fun _ => (Equiv.refl _, Equiv.refl _)) i tag k))

/-- Read a priority rank from a static run followed by public-order completion.
Only first visits in the specified comparison class count toward the rank. -/
def completionInverseSlot (P : Protocol n) (π : Perm n) (fuel : ℕ) (t : HardTable π)
    (i : Fin n) (tag : Ordering) (k : ℕ) : Option (Fin n) :=
  let history := (staticRun P ⟨π, t⟩ fuel).history
  let done := (completionCells n).foldl (completeTableStep t.val) history
  rankLookupFrom π (classRepresentative π i tag k) k [] done

/-- The executable rank lookup recovers each slot of the inverse priority. -/
theorem completionInverseSlot_spec (P : Protocol n) (π : Perm n) (fuel : ℕ) (t : HardTable π)
    (i : Fin n) (tag : Ordering) (k : ℕ) (hk : k < signCapacity i tag) :
    completionInverseSlot P π fuel t i tag k =
      some (freshSlot ((completionEquiv P π fuel).symm t) i tag k) := by
  let ρ := (completionEquiv P π fuel).symm t
  let start := (onlineRun P π ρ fuel).history
  let done := completionHistory π ρ start
  let c := classRepresentative π i tag k
  have ht : completionTable P π ρ fuel = t := (completionEquiv P π fuel).apply_symm_apply t
  have htable := completionTable_agrees P π ρ fuel
  rw [ht] at htable
  have hs : start = (staticRun P ⟨π, t⟩ fuel).history := by
    simpa only [ht] using (completionTable_spec P π ρ fuel).1
  have hc : signOf π c = tag := by
    simpa [c, classRepresentative, signOf] using
      freshSlot_compare (fun _ => (Equiv.refl _, Equiv.refl _)) i tag k hk
  have hu := used_eq_capacity_of_covers π done (completionHistory_covers π ρ start) c
  have hlt : k < used π done c := by rw [hu, hc]; exact hk
  have hgen : Generated π ρ done := completionFold_generated π ρ (completionCells n) start
    (onlineRun_generated P π ρ fuel)
  have hd : done = (completionCells n).foldl (completeTableStep t.val) start :=
    completionFold_eq_table π ρ (completionCells n) start t.val htable
  unfold completionInverseSlot
  rw [← hs]
  change rankLookupFrom π c k [] ((completionCells n).foldl (completeTableStep t.val) start) =
    some (freshSlot ρ i tag k)
  rw [← hd]
  have hcol : c.1 = i := rfl
  simpa only [ite_eq_left hlt, hc, hcol] using generated_rank_lookup π ρ hgen c k

def informationBound (n : ℕ) : ℝ := Real.log (n.factorial : ℝ) / Real.log 3

/-- Each column's middle slot identifies the player at that position. -/
theorem hardInput_table_injective :
    Function.Injective (fun h : HardInput n => h.2.val) := by
  rintro ⟨π, t⟩ ⟨σ, u⟩ h
  have hπ : π = σ := by
    apply Equiv.ext
    intro p
    have hmid : compare (π p) (π p) = .eq := compare_eq_iff_eq.mpr rfl
    have hs : compare (σ p) (π p) = .eq := calc
      compare (σ p) (π p) = compare (u.val (π p) p) (π p) := (u.property (π p) p).symm
      _ = compare (t.val (π p) p) (π p) := by rw [show t.val = u.val from h]
      _ = compare (π p) (π p) := t.property (π p) p
      _ = .eq := hmid
    exact (compare_eq_iff_eq.mp hs).symm
  subst σ
  exact congrArg (Sigma.mk π) (Subtype.ext h)

private theorem run_code_prefix_succ (P : Protocol n) (reply : Reply n) (fuel : ℕ) :
    (run P reply fuel).code <+: (run P reply (fuel + 1)).code := by
  rw [run]
  split
  · exact List.prefix_rfl
  · split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

private theorem used_eq_of_agree {π σ : Perm n} {history : History n} {cell : Cell n}
    (h : ∀ e ∈ history, signOf π e.1 = signOf σ e.1)
    (hcell : signOf π cell = signOf σ cell) :
    used π history cell = used σ history cell := by
  unfold used
  congr 1
  apply Finset.filter_congr
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  rw [h e he, hcell]

private theorem symbol_injective : Function.Injective symbol := by
  intro a b
  cases a <;> cases b <;> decide

private theorem onlineRun_replay_of_common_prefix (P : Protocol n) (ρ : Priority n)
    (π σ : Perm n) (fuel : ℕ) (word : List Symbol)
    (hπ : (onlineRun P π ρ fuel).code <+: word)
    (hσ : (onlineRun P σ ρ fuel).code <+: word) :
    onlineRun P π ρ fuel = onlineRun P σ ρ fuel ∧
      ∀ e ∈ (onlineRun P π ρ fuel).history, signOf π e.1 = signOf σ e.1 := by
  induction fuel with
  | zero => simp [onlineRun, run]
  | succ fuel ih =>
      obtain ⟨hstate, hagree⟩ := ih
        ((run_code_prefix_succ P (onlineReply π ρ) fuel).trans hπ)
        ((run_code_prefix_succ P (onlineReply σ ρ) fuel).trans hσ)
      change run P (onlineReply π ρ) fuel = run P (onlineReply σ ρ) fuel at hstate
      simp only [onlineRun, run] at hπ hσ ⊢
      rw [← hstate] at hσ ⊢
      set s := run P (onlineReply π ρ) fuel
      change (∀ e ∈ s.history, signOf π e.1 = signOf σ e.1) at hagree
      cases hout : s.output with
      | some _ => exact ⟨rfl, hagree⟩
      | none =>
          cases hP : P s.history with
          | inr _ => exact ⟨rfl, hagree⟩
          | inl cell =>
              cases hcache : cached s.history cell with
              | some slot =>
                  have hmem : ∃ e ∈ s.history, e.1 = cell := by
                    unfold cached at hcache
                    cases hfind : s.history.find? (fun e => e.1 == cell) with
                    | none => simp [hfind] at hcache
                    | some e =>
                        refine ⟨e, List.mem_of_find?_eq_some hfind, ?_⟩
                        simpa using List.find?_some hfind
                  obtain ⟨e, he, hc⟩ := hmem
                  have hsign : signOf π cell = signOf σ cell := hc ▸ hagree e he
                  simp only [onlineReply, hcache, eq_self, List.mem_append, List.mem_singleton,
                    true_and]
                  rintro f (hf | rfl)
                  · exact hagree f hf
                  · exact hsign
              | none =>
                  simp only [hout, hP, onlineReply, hcache, Option.toList] at hπ hσ
                  obtain ⟨u, hu⟩ := hπ
                  obtain ⟨v, hv⟩ := hσ
                  have htags : symbol (signOf π cell) :: u = symbol (signOf σ cell) :: v :=
                    List.append_cancel_left (as := s.code)
                      (by simpa only [List.append_assoc, List.singleton_append]
                        using hu.trans hv.symm)
                  have hsign := symbol_injective (List.cons.inj htags).1
                  simp only [onlineReply, hcache, used_eq_of_agree hagree hsign, hsign, eq_self,
                    List.mem_append, List.mem_singleton, true_and]
                  rintro f (hf | rfl)
                  · exact hagree f hf
                  · exact hsign

/-- With fixed priorities, prefix-related codes replay to the same state at equal fuel. -/
theorem stopping_code_prefix_replay (P : Protocol n) {fuel : ℕ} (ρ : Priority n)
    (π σ : Perm n) (hprefix : (onlineRun P π ρ fuel).code <+: (onlineRun P σ ρ fuel).code) :
    onlineRun P π ρ fuel = onlineRun P σ ρ fuel :=
  (onlineRun_replay_of_common_prefix P ρ π σ fuel _ hprefix List.prefix_rfl).1

theorem stopping_code_prefixFree (P : Protocol n) {fuel : ℕ} (ρ : Priority n) :
    InformationTheory.IsPrefixFree (Set.range fun π : Perm n => (onlineRun P π ρ fuel).code) := by
  rintro _ ⟨π, rfl⟩ _ ⟨σ, rfl⟩ hprefix
  exact congrArg State.code (stopping_code_prefix_replay P ρ π σ hprefix)

/-- Static correctness must be transferred to the online runner before applying this lemma. -/
theorem stopping_code_injective (P : Protocol n) {fuel : ℕ} (ρ : Priority n)
    (hcorrect : ∀ π : Perm n, (onlineRun P π ρ fuel).output = some π.symm) :
    Function.Injective (fun π : Perm n => (onlineRun P π ρ fuel).code) := by
  intro π σ hcode
  change (onlineRun P π ρ fuel).code = (onlineRun P σ ρ fuel).code at hcode
  have hp : (onlineRun P π ρ fuel).code <+: (onlineRun P σ ρ fuel).code := by
    rw [hcode]
  have hout := congrArg State.output (stopping_code_prefix_replay P ρ π σ hp)
  rw [hcorrect π, hcorrect σ] at hout
  simpa using congrArg Equiv.symm (Option.some.inj hout)

private theorem run_code_length_le_history (P : Protocol n) (reply : Reply n) (fuel : ℕ) :
    (run P reply fuel).code.length ≤ (run P reply fuel).history.length := by
  induction fuel with
  | zero => simp [run]
  | succ fuel ih =>
      rw [run]
      split
      · exact ih
      · split
        · exact ih
        next cell _ =>
          simp only [List.length_append, List.length_cons, List.length_nil]
          have htag : (reply (run P reply fuel).history cell).2.toList.length ≤ 1 := by
            cases (reply (run P reply fuel).history cell).2 <;> simp
          omega

theorem code_length_le_queries (P : Protocol n) (π : Perm n) (ρ : Priority n) (fuel : ℕ) :
    (onlineRun P π ρ fuel).code.length ≤ (onlineRun P π ρ fuel).history.length :=
  run_code_length_le_history P (onlineReply π ρ) fuel

theorem hardTable_card (π : Perm n) :
    Nat.card (HardTable π) =
      ∏ i : Fin n, i.val.factorial * (n - (i.val + 1)).factorial := by
  calc
    Nat.card (HardTable π) = Nat.card (Priority n) :=
      Nat.card_congr (completionEquiv (fun _ => .inr (Equiv.refl _)) π 0).symm
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- Uniform priorities in each fiber and a uniform hidden order give uniform hard inputs. -/
theorem uniformMean_completion (e : (π : Perm n) → Priority n ≃ HardTable π)
    (f : HardInput n → ℝ) :
    uniformMean (fun π => uniformMean (fun ρ => f ⟨π, e π ρ⟩)) = uniformMean f := by
  have hsum (π : Perm n) :
      (∑ ρ : Priority n, f ⟨π, e π ρ⟩) = ∑ t : HardTable π, f ⟨π, t⟩ :=
    (e π).sum_comp (fun t => f ⟨π, t⟩)
  have hcard (π : Perm n) : Fintype.card (HardTable π) = Fintype.card (Priority n) :=
    Fintype.card_congr (e π).symm
  have htotal : Fintype.card (HardInput n) = Fintype.card (Perm n) * Fintype.card (Priority n) := by
    rw [Fintype.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  unfold uniformMean
  rw [Fintype.sum_sigma f, htotal, Nat.cast_mul]
  simp only [← Finset.sum_div, div_div, hsum,
    mul_comm (Fintype.card (Priority n) : ℝ) (Fintype.card (Perm n) : ℝ)]

private theorem uniformMean_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformMean (fun a => uniformMean (f a)) =
      uniformMean (fun b => uniformMean (fun a => f a b)) := by
  simp only [uniformMean, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm (Fintype.card β : ℝ) (Fintype.card α : ℝ)]

private theorem uniformMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private theorem uniformMean_const {α : Type*} [Fintype α] [Nonempty α] (b : ℝ) :
    uniformMean (fun _ : α => b) = b := by
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ b (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem uniformMean_completion_ge (e : (π : Perm n) → Priority n ≃ HardTable π)
    (f : HardInput n → ℝ) (b : ℝ)
    (h : ∀ ρ, b ≤ uniformMean (fun π => f ⟨π, e π ρ⟩)) : b ≤ uniformMean f := by
  rw [← uniformMean_completion e f, uniformMean_swap]
  exact (uniformMean_const (α := Priority n) b).ge.trans (uniformMean_mono h)

private theorem uniformMean_onlineQueries_ge (P : Protocol n) {fuel : ℕ} (ρ : Priority n)
    (hcorrect : ∀ π : Perm n, (onlineRun P π ρ fuel).output = some π.symm) :
    informationBound n ≤
      uniformMean (fun π : Perm n => ((onlineRun P π ρ fuel).history.length : ℝ)) := by
  have hlen := uniformMean_length_ge_log (fun π => (onlineRun P π ρ fuel).code)
    (stopping_code_injective P ρ hcorrect) (stopping_code_prefixFree P ρ)
  have hbound : informationBound n ≤
      uniformMean (fun π : Perm n => ((onlineRun P π ρ fuel).code.length : ℝ)) := by
    simpa only [informationBound, Fintype.card_perm, Fintype.card_fin] using hlen
  exact hbound.trans (uniformMean_mono fun π =>
    Nat.cast_le.mpr (code_length_le_queries P π ρ fuel))

/-- The uniform hard distribution costs at least `log₃(n!)` static queries on average. -/
theorem uniformMean_rawQueries_ge (P : Protocol n) {fuel : ℕ} (hcorrect : CorrectAt P fuel) :
    informationBound n ≤ uniformMean (fun h => (rawQueries P fuel h : ℝ)) := by
  have hstop : StopsAt P fuel := fun h => by simp [hcorrect h]
  choose e he using fun π : Perm n => completion_equiv P hstop π
  refine uniformMean_completion_ge e (fun h => (rawQueries P fuel h : ℝ)) _ fun ρ => ?_
  have hcorrectOnline (π : Perm n) : (onlineRun P π ρ fuel).output = some π.symm :=
    (he π ρ).2.1.trans (hcorrect ⟨π, e π ρ⟩)
  have hcost : (fun π : Perm n => ((onlineRun P π ρ fuel).history.length : ℝ)) =
      (fun π => (rawQueries P fuel ⟨π, e π ρ⟩ : ℝ)) := by
    funext π
    exact congrArg (fun h : History n => (h.length : ℝ)) (he π ρ).1
  exact (uniformMean_onlineQueries_ge P ρ hcorrectOnline).trans_eq (congrArg uniformMean hcost)

open MeasureTheory in
open scoped ENNReal in
/-- Integrate the measurable cost majorant, without requiring measurability of the
compiled protocol, its fuel, or its raw query count. -/
theorem exists_hardInput_seed_average {R : Type*} [MeasurableSpace R]
    (μ : Measure R) [IsProbabilityMeasure μ] (P : R → Protocol n)
    (scale overhead : ℕ) (q : HardInput n → R → ℝ≥0∞)
    (hq : ∀ h, AEMeasurable (q h) μ)
    (hseed : ∀ r, ∃ fuel, CorrectAt (P r) fuel ∧ ∀ h,
      (rawQueries (P r) fuel h : ℝ≥0∞) ≤
        (scale : ℝ≥0∞) * q h r + (overhead : ℝ≥0∞)) :
    ∃ h : HardInput n, ENNReal.ofReal (informationBound n) ≤
      (scale : ℝ≥0∞) * (∫⁻ r, q h r ∂μ) + (overhead : ℝ≥0∞) := by
  classical
  let π : Perm n := Equiv.refl _
  let : Nonempty (HardInput n) := ⟨⟨π, ⟨fun _ => π, fun _ _ => rfl⟩⟩⟩
  let N := Fintype.card (HardInput n)
  let B := ENNReal.ofReal (informationBound n)
  let cost (h : HardInput n) (r : R) := (scale : ℝ≥0∞) * q h r + (overhead : ℝ≥0∞)
  let expected (h : HardInput n) :=
    (scale : ℝ≥0∞) * (∫⁻ r, q h r ∂μ) + (overhead : ℝ≥0∞)
  have hN : 0 < N := Fintype.card_pos
  have hsum (r : R) : (N : ℝ≥0∞) * B ≤ ∑ h : HardInput n, cost h r := by
    obtain ⟨fuel, hcorrect, hsim⟩ := hseed r
    have hlower := uniformMean_rawQueries_ge (P r) hcorrect
    have hreal : (N : ℝ) * informationBound n ≤ ∑ h, (rawQueries (P r) fuel h : ℝ) := by
      rw [uniformMean] at hlower
      simpa only [mul_comm] using (le_div_iff₀ (Nat.cast_pos.mpr hN)).mp hlower
    have hcast := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_sum_of_nonneg
      (fun h _ => Nat.cast_nonneg (rawQueries (P r) fuel h))] at hcast
    simp only [ENNReal.ofReal_natCast] at hcast
    exact hcast.trans (Finset.sum_le_sum fun h _ => hsim h)
  have hcost (h : HardInput n) : AEMeasurable (cost h) μ :=
    ((hq h).const_mul (scale : ℝ≥0∞)).add_const (overhead : ℝ≥0∞)
  have hintegral (h : HardInput n) : (∫⁻ r, cost h r ∂μ) = expected h := by
    unfold cost expected
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul'' _ (hq h)]
    simp
  have hmajor : (N : ℝ≥0∞) * B ≤ ∑ h : HardInput n, expected h := calc
    _ = ∫⁻ _ : R, (N : ℝ≥0∞) * B ∂μ := by simp
    _ ≤ ∫⁻ r, ∑ h : HardInput n, cost h r ∂μ := lintegral_mono hsum
    _ = _ := by rw [lintegral_finsetSum' _ (fun h _ => hcost h)]; simp only [hintegral]
  obtain ⟨h, _, hmax⟩ := Finset.exists_max_image Finset.univ expected Finset.univ_nonempty
  have hNne : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨h, (ENNReal.mul_le_mul_iff_right hNne (ENNReal.natCast_ne_top N)).mp ?_⟩
  calc
    (N : ℝ≥0∞) * B ≤ ∑ t : HardInput n, expected t := hmajor
    _ ≤ ∑ _ : HardInput n, expected h := Finset.sum_le_sum hmax
    _ = (N : ℝ≥0∞) * expected h := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]

end RandomizedProportionalCake.Information
