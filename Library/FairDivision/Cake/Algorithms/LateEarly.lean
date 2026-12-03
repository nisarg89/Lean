import FairDivision.Cake.Protocol.IntervalProgram
import FairDivision.Cake.Algorithms.EvenPazController
import FairDivision.Cake.Geometry.LocalDivision
import FairDivision.Query.BooleanBisection
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Late–Early proportional cake cutting

This library formalizes the Late–Early method of Arndt, Im, Moseley, and Pruhs
(*No, Cake Cutting Really Is a Piece of Cake*, arXiv:2606.07238v3).
It supports batched splits of generalized instances and a completion
procedure with linearly many cuts and quadratically many evaluations.
-/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.LateEarly
open FairDivision.Cake
open Set MeasureTheory
open scoped ENNReal

/-- An interval, its separator, and its two parts of the roster. -/
structure Subsistence (n : ℕ) where
  interval : Interval
  separator : Point
  full : Finset (Agent n)
  remaining : Finset (Agent n)

def Subsistence.roster {n : ℕ} (S : Subsistence n) : Finset (Agent n) := S.full ∪ S.remaining

def Subsistence.Valid {n : ℕ} (S : Subsistence n) (profile : RobertsonWebb.Profile (Agent n))
    (share : ℝ) : Prop :=
  0 < share ∧ S.full.Nonempty ∧ Disjoint S.full S.remaining ∧
  S.separator ∈ Icc S.interval.1 S.interval.2.1 ∧
  (∀ i ∈ S.full, (S.roster.card : ℝ) * share ≤
    (profile i).value S.interval.1 S.interval.2.1 ∧
    share ≤ (profile i).value S.interval.1 S.separator) ∧
  ∀ i ∈ S.remaining, (S.roster.card - 1 : ℕ) * share ≤
    (profile i).value S.separator S.interval.2.1

def prefixShareMark {n : ℕ} (i : Agent n) (left fallback : Point) (share : ℝ) :
    IntervalProgram n Point :=
  (IntervalProgram.evalPrefix i left).bind fun value =>
    (IntervalProgram.cutPrefix i (value + share)).bind fun endpoint =>
      .done (endpoint.getD fallback)

private theorem prefixShareMark_spec {n : ℕ} (i : Agent n) (left right : Point) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n)) (hl : BoundaryKnown h left)
    (hs : 0 < share) (hshare : share ≤ (profile i).value left right) :
    let result := (prefixShareMark i left right share).run oracle h
    PrefixTrace profile h result.2 ∧ left ≤ result.1 ∧ (profile i).value left result.1 = share ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 = 1 ∧ AddedEvals h result.2 = 1 := by
  let eval : RobertsonWebb.Query (Agent n) := .eval i 0 left left.2.1
  let h' : RobertsonWebb.History (Agent n) := ⟨eval, (profile i).value 0 left⟩ :: h
  let amount := (profile i).value 0 left + share
  let cut : RobertsonWebb.Query (Agent n) := .cut i 0 amount
  have he : oracle h eval = (profile i).value 0 left := ho h eval
  have hleft : (0 : ℝ) ≤ left := left.2.1
  have havailable : amount ≤ (profile i).value (0 : Point) 1 := by
    change (profile i).value 0 left + share ≤ (profile i).value 0 1
    rw [← (profile i).value_add hleft left.2.2]
    exact add_le_add_right (hshare.trans ((profile i).value_mono le_rfl right.2.2)) _
  have hpositive : 0 < amount := add_pos_of_nonneg_of_pos ((profile i).value_nonneg _ _) hs
  obtain ⟨a, ha⟩ := (RobertsonWebb.Query.cut_feasible_iff profile i 0 amount).mpr
    ⟨hpositive.le, havailable⟩
  cases hc : oracle h' cut with
  | none =>
    have H := ho h' cut
    rw [hc] at H
    exact False.elim (H ⟨a, ha⟩)
  | some endpoint =>
    have heq := ho h' cut
    rw [hc] at heq
    change RobertsonWebb.IsCut profile i 0 amount endpoint at heq
    have hbefore : left ≤ endpoint := by
      by_contra! hlt
      have hmono := (profile i).value_mono (innerLeft := 0) le_rfl hlt.le
      have hv := heq.2
      change (profile i).value 0 endpoint ≤ (profile i).value 0 left at hmono
      change (profile i).value 0 endpoint = (profile i).value 0 left + share at hv
      linarith
    have hval : (profile i).value left endpoint = share := by
      have hsum := (profile i).value_add hleft hbefore
      have hv := heq.2
      change (profile i).value 0 endpoint = (profile i).value 0 left + share at hv
      linarith
    have hrun : (prefixShareMark i left right share).run oracle h =
        (endpoint, ⟨cut, some endpoint⟩ :: h') := by
      let f (value : ℝ) : Point × RobertsonWebb.History (Agent n) :=
        let g := ⟨eval, value⟩ :: h
        let request := RobertsonWebb.Query.cut i 0 (value + share)
        let answer := oracle g request
        (answer.getD right, ⟨request, answer⟩ :: g)
      simp only [prefixShareMark, IntervalProgram.run_bind, IntervalProgram.evalPrefix,
        IntervalProgram.cutPrefix, IntervalProgram.run]
      change f (oracle h eval) = _
      rw [he]
      change (Option.getD (oracle h' cut) right, ⟨cut, oracle h' cut⟩ :: h') = _
      rw [hc]
      rfl
    dsimp only
    rw [hrun]
    refine ⟨.eval i left left.2.1 hl (.cut i amount endpoint heq (.nil _)), hbefore, hval,
      Or.inr (Or.inr ⟨⟨cut, some endpoint⟩, by simp, rfl⟩), ?_, ?_⟩
    · change (h.filter isCutEvent).length + 1 - (h.filter isCutEvent).length = 1
      omega
    · change (h.filter isEvalEvent).length + 1 - (h.filter isEvalEvent).length = 1
      omega

def prefixSplit {n : ℕ} (S : Subsistence n) (hfull : S.full.Nonempty)
    (marks : Agent n → Point) : Agent n × Interval × Subsistence n := by
  classical
  let first := (insert S.separator (S.full.image marks)).min' ⟨S.separator, by simp⟩
  let winners := S.full.filter (fun i => marks i = first)
  let owner := if h : winners.Nonempty then winners.min' h else S.full.min' hfull
  let (left, right) := Fallback.splitInterval S.interval first
  exact (owner, left, ⟨right, S.interval.2.1, S.roster.erase owner, ∅⟩)

/-- The prefix singleton case, including a non-leftmost cut in a flat interval. -/
def allocatePrefix {n : ℕ} (S : Subsistence n) (share : ℝ) :
    IntervalProgram n (Option (Agent n × Interval × Subsistence n)) := by
  classical
  exact if hfull : S.full.Nonempty then
    (IntervalProgram.queryAgents (fun i => prefixShareMark i S.interval.1 S.separator share)
      (S.full.sort (· ≤ ·)) (fun _ => S.separator)).bind fun marks =>
        .done (some (prefixSplit S hfull marks))
  else .done none

theorem allocatePrefix_spec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (hk : 2 ≤ S.roster.card) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    let result := (allocatePrefix S share).run oracle h
    ∃ owner left rest, result.1 = some (owner, left, rest) ∧
      PrefixTrace profile h result.2 ∧ owner ∈ S.full ∧
      rest.roster = S.roster.erase owner ∧ rest.remaining = ∅ ∧
      Disjoint left.points rest.interval.points ∧
      left.points ∪ rest.interval.points = S.interval.points ∧
      share ≤ (profile owner).value left.1 left.2.1 ∧ rest.Valid profile share ∧
      BoundaryKnown result.2 left.1 ∧ BoundaryKnown result.2 left.2.1 ∧
      BoundaryKnown result.2 rest.interval.1 ∧ BoundaryKnown result.2 rest.interval.2.1 ∧
      BoundaryKnown result.2 rest.separator ∧
      AddedCuts h result.2 ≤ S.full.card ∧ AddedEvals h result.2 ≤ S.full.card := by
  classical
  obtain ⟨hs, hfull, _, ⟨hcl, hre⟩, hT, hU⟩ := hS
  let agents := S.full.sort (· ≤ ·)
  let check (i : Agent n) (x : Point) (g : RobertsonWebb.History (Agent n)) :=
    S.interval.1 ≤ x ∧ (profile i).value S.interval.1 x = share ∧ BoundaryKnown g x
  let q (i : Agent n) := prefixShareMark i S.interval.1 S.separator share
  have hQuery : ∀ i ∈ agents, ∀ g, BoundaryKnown g S.interval.1 →
      let result := (q i).run oracle g
      PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
        AddedCuts g result.2 ≤ 1 ∧ AddedEvals g result.2 ≤ 1 := by
    intro i hi g hg
    have hi' : i ∈ S.full := by simpa [agents] using hi
    obtain ⟨htrace, hbefore, hval, hmark, hcut, heval⟩ :=
      prefixShareMark_spec i S.interval.1 S.separator share profile oracle ho g hg hs (hT i hi').2
    exact ⟨htrace, ⟨hbefore, hval, hmark⟩, hcut.le, heval.le⟩
  let queried := (IntervalProgram.queryAgents q agents (fun _ => S.separator)).run oracle h
  obtain ⟨htrace, hmarks, _, hcuts, hevals⟩ :=
    IntervalProgram.queryAgents_spec oracle q check 1 1 agents
      (fun g => BoundaryKnown g S.interval.1) (fun _ _ ht => ht.preservesKnown)
      (fun _ _ _ _ ht h => ⟨h.1, h.2.1, ht.preservesKnown h.2.2⟩) hQuery
      (fun _ => S.separator) h hl
  have hmark (i : Agent n) (hi : i ∈ S.full) : check i (queried.1 i) queried.2 :=
    hmarks i (by simpa [agents] using hi)
  let points := insert S.separator (S.full.image queried.1)
  have hNonempty : points.Nonempty := ⟨S.separator, by simp [points]⟩
  let first := points.min' hNonempty
  have hfirst : first ∈ points := Finset.min'_mem _ _
  have hfirstCases : first = S.separator ∨ ∃ i ∈ S.full, queried.1 i = first := by
    simpa [points] using hfirst
  have hfirst_le (i : Agent n) (hi : i ∈ S.full) : first ≤ queried.1 i :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  have hseparator : first ≤ S.separator := Finset.min'_le _ _ (by simp [points])
  have hleft : S.interval.1 ≤ first := by
    rcases hfirstCases with h | ⟨i, hi, h⟩
    · exact h.symm ▸ hcl
    · exact h ▸ (hmark i hi).1
  have hfirstKnown : BoundaryKnown queried.2 first := by
    rcases hfirstCases with h | ⟨i, hi, h⟩
    · exact h.symm ▸ htrace.preservesKnown hw
    · exact h ▸ (hmark i hi).2.2
  let winners := S.full.filter (fun i => queried.1 i = first)
  let winner := if hd : winners.Nonempty then winners.min' hd else S.full.min' hfull
  have hwinner : winner ∈ S.full := by
    by_cases hp : winners.Nonempty
    · have := Finset.min'_mem winners hp
      exact (Finset.mem_filter.mp (show winners.min' hp ∈ winners from this)).1 |> fun h =>
        by simpa [winner, hp] using h
    · simpa [winner, hp] using Finset.min'_mem S.full hfull
  have hvalue : share ≤ (profile winner).value S.interval.1 first := by
    by_cases hp : winners.Nonempty
    · have he := (Finset.mem_filter.mp (Finset.min'_mem winners hp)).2
      have he' : queried.1 winner = first := by simpa [winner, hp] using he
      rw [← he', (hmark winner hwinner).2.1]
    · have he := hfirstCases.resolve_right (fun ⟨i, hi, he⟩ =>
        hp ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩)
      rw [he]
      exact (hT winner hwinner).2
  let parts := Fallback.splitInterval S.interval first
  let rest : Subsistence n := ⟨parts.2, S.interval.2.1, S.roster.erase winner, ∅⟩
  have hrsize : rest.roster.card = S.roster.card - 1 := by
    have howner : winner ∈ S.roster := Finset.mem_union_left _ hwinner
    simpa [rest, Subsistence.roster] using Finset.card_erase_of_mem howner
  have hrRoster : rest.roster = S.roster.erase winner := by simp [rest, Subsistence.roster]
  have hrNonempty : rest.full.Nonempty := Finset.card_pos.mp (by
    change 0 < (S.roster.erase winner).card
    rw [← hrRoster, hrsize]
    omega)
  have hright := hseparator.trans hre
  have hrVal (i : Agent n) (hi : i ∈ rest.full) :
      (rest.roster.card : ℝ) * share ≤ (profile i).value first S.interval.2.1 := by
    have hmem : i ∈ S.roster := Finset.mem_of_mem_erase hi
    rw [Subsistence.roster, Finset.mem_union] at hmem
    rcases hmem with hi | hi
    · have hm := (profile i).value_mono (innerLeft := (S.interval.1 : ℝ)) le_rfl (hfirst_le i hi)
      rw [(hmark i hi).2.1] at hm
      have hadd := (profile i).value_add hleft hright
      have ht := (hT i hi).1
      rw [hrsize, Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    · rw [hrsize]
      exact (hU i hi).trans ((profile i).value_mono hseparator le_rfl)
  have hvalid : rest.Valid profile share := by
    refine ⟨hs, hrNonempty, Finset.disjoint_empty_right _, ⟨hright, le_rfl⟩, ?_, ?_⟩
    · intro i hi
      refine ⟨hrVal i hi, ?_⟩
      have hcard : (1 : ℝ) ≤ rest.roster.card := by exact_mod_cast (by omega : 1 ≤ rest.roster.card)
      exact (by simpa using mul_le_mul_of_nonneg_right hcard hs.le :
        share ≤ (rest.roster.card : ℝ) * share).trans (hrVal i hi)
    · simp [rest]
  have hgeom := Fallback.splitInterval_spec S.interval first ⟨hleft, hright⟩
  have hres : (allocatePrefix S share).run oracle h =
      (some (winner, parts.1, rest), queried.2) := by
    unfold allocatePrefix
    rw [dite_eq_left hfull]
    simp only [IntervalProgram.run_bind]
    rfl
  dsimp only
  rw [hres]
  refine ⟨winner, parts.1, rest, rfl, htrace, hwinner, hrRoster, rfl,
    hgeom.1, hgeom.2.1, hvalue, hvalid, htrace.preservesKnown hl, hfirstKnown,
    hfirstKnown, htrace.preservesKnown hr, htrace.preservesKnown hr, ?_, ?_⟩
  · simpa [agents] using hcuts
  · simpa [agents] using hevals

/-- Batched rank split. Interior boundaries are the returned separator and
the pivot point at the next index. -/
def beforeMark {n : ℕ} (roster : Finset (Agent n)) (marks : Agent n → Point)
    (p : Agent n) : Finset (Agent n) :=
  roster.filter fun i => (toLex (marks i, i) : Point ×ₗ Agent n) < toLex (marks p, p)

private theorem beforeMark_sub {n : ℕ} (roster : Finset (Agent n)) (marks : Agent n → Point)
    (p : Agent n) : beforeMark roster marks p ⊆ roster := Finset.filter_subset _ _

private theorem notMem_beforeMark {n : ℕ} (r : Finset (Agent n)) (marks : Agent n → Point)
    (p : Agent n) : p ∉ beforeMark r marks p := by simp [beforeMark]

private theorem le_of_mem_beforeMark {n : ℕ} {r : Finset (Agent n)} {marks : Agent n → Point}
    {i p : Agent n} (h : i ∈ beforeMark r marks p) : marks i ≤ marks p := by
  exact Prod.Lex.monotone_fst _ _ (Finset.mem_filter.mp h).2.le

private theorem le_of_notMem_beforeMark {n : ℕ} {r : Finset (Agent n)} {marks : Agent n → Point}
    {i p : Agent n} (hi : i ∈ r) (h : i ∉ beforeMark r marks p) : marks p ≤ marks i := by
  exact Prod.Lex.monotone_fst _ _ (le_of_not_gt (fun hlt => h (Finset.mem_filter.mpr ⟨hi, hlt⟩)))

def chooseLeft {n : ℕ} (A B : Finset (Agent n)) (q : Agent n) (j : ℕ) :
    Finset (Agent n) :=
  let required := insert q (A ∩ B)
  let choices := A \ required
  let extra := (choices.sort (· ≤ ·)).take (j - required.card)
  required ∪ extra.toFinset

private theorem chooseLeft_spec {n : ℕ} (r : Finset (Agent n)) (early late : Agent n → Point)
    (p q : Agent n) (hp : p ∈ r) (j : ℕ)
    (hj : j ≤ (beforeMark r early p).card)
    (hq : q ∈ beforeMark r early p)
    (hp' : (beforeMark r late p).card ≤ j)
    (hq' : (beforeMark r late q).card ≤ j) :
    let left := chooseLeft (beforeMark r early p) (beforeMark r late p) q j
    left ⊆ beforeMark r early p ∧ left.card = j ∧
      q ∈ left ∧ beforeMark r early p ∩ beforeMark r late p ⊆ left := by
  classical
  let A := beforeMark r early p
  let B := beforeMark r late p
  let must := insert q (A ∩ B)
  have hmustA : must ⊆ A := Finset.insert_subset hq Finset.inter_subset_left
  have hun : (A ∩ B).card ≤ j := (Finset.card_le_card Finset.inter_subset_right).trans hp'
  have hmust : must.card ≤ j := by
    by_cases hqB : q ∈ B
    · have hin : q ∈ A ∩ B := Finset.mem_inter.mpr ⟨hq, hqB⟩
      change (insert q (A ∩ B)).card ≤ j
      rwa [Finset.insert_eq_of_mem hin]
    have hpq : p ≠ q := fun h => notMem_beforeMark r early p (h.symm ▸ hq)
    have hrq := beforeMark_sub r early p hq
    have hab : (toLex (late p, p) : Point ×ₗ Agent n) < toLex (late q, q) := by
      have hne : (toLex (late p, p) : Point ×ₗ Agent n) ≠ toLex (late q, q) := fun h =>
        hpq (congrArg (fun x => (ofLex x).2) h)
      exact lt_of_le_of_ne (le_of_not_gt (fun hh => hqB (Finset.mem_filter.mpr ⟨hrq, hh⟩))) hne
    have hincl : insert p B ⊆ beforeMark r late q := by
      apply Finset.insert_subset_iff.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hp, hab⟩, ?_⟩
      intro i hi
      obtain ⟨hir, hlt⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hir, hlt.trans hab⟩
    have hsmall := (Finset.card_le_card hincl).trans hq'
    rw [Finset.card_insert_of_notMem (notMem_beforeMark r late p)] at hsmall
    change B.card + 1 ≤ j at hsmall
    have hB : B.card < j := by omega
    have hL := Finset.card_le_card (Finset.inter_subset_right : A ∩ B ⊆ B)
    have hc := Finset.card_insert_le q (A ∩ B)
    change (insert q (A ∩ B)).card ≤ j
    omega
  have hspace : j - must.card ≤ (A \ must).card := by
    rw [Finset.card_sdiff_of_subset hmustA]
    exact Nat.sub_le_sub_right hj _
  let choices := A \ must
  let listed := choices.sort (· ≤ ·)
  let picked := listed.take (j - must.card)
  let extra := picked.toFinset
  have hextra : extra ⊆ choices := by
    intro i hi
    have hpicked : i ∈ picked := List.mem_toFinset.mp hi
    have hlisted : i ∈ listed := List.mem_of_mem_take hpicked
    simpa [listed] using hlisted
  have hs : extra.card = j - must.card := by
    have hnodup : listed.Nodup := Finset.sort_nodup _ _
    have hn : picked.Nodup := hnodup.take
    rw [List.toFinset_card_of_nodup hn]
    have hlen : listed.length = choices.card := by simp [listed]
    change (listed.take (j - must.card)).length = _
    rw [List.length_take, hlen, min_eq_left hspace]
  have hd : Disjoint must extra := Finset.disjoint_right.mpr fun i hi =>
    (Finset.mem_sdiff.mp (hextra hi)).2
  change must ∪ extra ⊆ A ∧ (must ∪ extra).card = j ∧ q ∈ must ∪ extra ∧ A ∩ B ⊆ must ∪ extra
  refine ⟨Finset.union_subset hmustA (hextra.trans Finset.sdiff_subset), ?_,
    Finset.mem_union_left _ (Finset.mem_insert_self _ _), ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hs]
    omega
  · exact (Finset.subset_insert _ _).trans Finset.subset_union_left

def childInstances {n : ℕ} (S : Subsistence n) (p q : Agent n) (j : ℕ)
    (a b : Point) (A B : Finset (Agent n)) : Subsistence n × Subsistence n :=
  let left := chooseLeft A B q j
  let right := S.roster \ left
  let rightFull := insert p (B \ A)
  let parts := Fallback.splitInterval S.interval a
  (⟨parts.1, min S.separator a, left ∩ S.full, left ∩ S.remaining⟩,
    ⟨parts.2, b, rightFull, right \ rightFull⟩)

private theorem adjacentMarks_split {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (early late : Agent n → Point) (p q : Agent n) (j : ℕ)
    (hp : p ∈ S.full) (hq : q ∈ S.full) (hj0 : 1 ≤ j) (hjk : j < S.roster.card)
    (hmarks : ∀ i ∈ S.roster,
      early i ∈ Icc S.interval.1 S.interval.2.1 ∧ late i ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value (early i) S.interval.2.1 = (S.roster.card - j : ℕ) * share ∧
      (profile i).value (late i) S.interval.2.1 = (S.roster.card - (j + 1) : ℕ) * share)
    (hA : j ≤ (beforeMark S.roster early p).card)
    (hqA : q ∈ beforeMark S.roster early p)
    (hB : (beforeMark S.roster late p).card ≤ j)
    (hqB : (beforeMark S.roster late q).card ≤ j) :
    let (L, R) := childInstances S p q j (early p) (late p)
      (beforeMark S.roster early p) (beforeMark S.roster late p)
    L.Valid profile share ∧ R.Valid profile share ∧
      Disjoint L.roster R.roster ∧ L.roster ∪ R.roster = S.roster ∧
      L.roster.card = j ∧ R.roster.card = S.roster.card - j ∧
      L.interval = (Fallback.splitInterval S.interval (early p)).1 ∧
      R.interval = (Fallback.splitInterval S.interval (early p)).2 ∧
      L.separator = min S.separator (early p) ∧ R.separator = late p := by
  classical
  obtain ⟨hs, _, hdS, hsep, hT, hU⟩ := hS
  let A := beforeMark S.roster early p
  let B := beforeMark S.roster late p
  have hpR : p ∈ S.roster := Finset.mem_union_left _ hp
  let left := chooseLeft A B q j
  obtain ⟨hLA, hsize, hql, hLB⟩ :=
    chooseLeft_spec S.roster early late p q hpR j hA hqA hB hqB
  have hLS : left ⊆ S.roster := hLA.trans (beforeMark_sub _ _ _)
  let right := S.roster \ left
  let rightT := insert p (B \ A)
  have hpA : p ∉ A := notMem_beforeMark _ _ _
  have hRT : rightT ⊆ right := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpR, fun hpL => hpA (hLA hpL)⟩, ?_⟩
    intro i hi
    obtain ⟨hiB, hiA⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨beforeMark_sub _ _ _ hiB, fun hiL => hiA (hLA hiL)⟩
  let intervals := Fallback.splitInterval S.interval (early p)
  let L : Subsistence n := ⟨intervals.1, min S.separator (early p), left ∩ S.full, left ∩ S.remaining⟩
  let R : Subsistence n := ⟨intervals.2, late p, rightT, right \ rightT⟩
  have hLroster : L.roster = left := by
    ext i
    change i ∈ (left ∩ S.full) ∪ (left ∩ S.remaining) ↔ i ∈ left
    rw [← Finset.inter_union_distrib_left]
    exact ⟨fun h => (Finset.mem_inter.mp h).1, fun h => Finset.mem_inter.mpr ⟨h, hLS h⟩⟩
  have hRroster : R.roster = right := Finset.union_sdiff_of_subset hRT
  have hRcard : right.card = S.roster.card - j := by
    rw [Finset.card_sdiff_of_subset hLS, hsize]
  have hearlyP := (hmarks p hpR).1
  have hlateP := (hmarks p hpR).2.1
  have hmarksOrder : early p < late p := by
    by_contra! hp'
    have hm := (profile p).value_mono (right := (S.interval.2.1 : ℝ)) hp' le_rfl
    rw [(hmarks p hpR).2.2.1, (hmarks p hpR).2.2.2,
      Nat.cast_sub hjk.le, Nat.cast_sub (by omega : j + 1 ≤ S.roster.card), Nat.cast_add, Nat.cast_one] at hm
    nlinarith
  have htotalL (i : Agent n) (hi : i ∈ left) :
      (profile i).value (early p) S.interval.2.1 ≤ (S.roster.card - j : ℕ) * share := by
    have hm := (profile i).value_mono (right := (S.interval.2.1 : ℝ)) (le_of_mem_beforeMark (hLA hi)) le_rfl
    rw [(hmarks i (hLS hi)).2.2.1] at hm
    exact hm
  have hvalidL : L.Valid profile share := by
    refine ⟨hs, ⟨q, Finset.mem_inter.mpr ⟨hql, hq⟩⟩, ?_,
      ⟨le_min hsep.1 hearlyP.1, min_le_right _ _⟩, ?_, ?_⟩
    · exact hdS.mono Finset.inter_subset_right Finset.inter_subset_right
    · intro i hi
      obtain ⟨hil, hiT⟩ := Finset.mem_inter.mp hi
      have hgt : (j : ℝ) * share ≤ (profile i).value S.interval.1 (early p) := by
        have hm := htotalL i hil
        have htotal := (hT i hiT).1
        have hadd := (profile i).value_add hearlyP.1 hearlyP.2
        rw [Nat.cast_sub hjk.le] at hm
        linarith
      refine ⟨by rw [hLroster, hsize]; exact hgt, ?_⟩
      by_cases hsep' : S.separator ≤ early p
      · change share ≤ (profile i).value S.interval.1 (min S.separator (early p))
        rw [min_eq_left (show (S.separator : ℝ) ≤ (early p : ℝ) from hsep')]
        exact (hT i hiT).2
      change share ≤ (profile i).value S.interval.1 (min S.separator (early p))
      rw [min_eq_right (show (early p : ℝ) ≤ S.separator from le_of_not_ge hsep')]
      exact (by simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ j by exact_mod_cast hj0) hs.le :
        share ≤ (j : ℝ) * share).trans hgt
    · intro i hi
      obtain ⟨hiL, hiU⟩ := Finset.mem_inter.mp hi
      have htotal := htotalL i hiL
      have huv := hU i hiU
      by_cases hsep' : S.separator ≤ early p
      · change (L.roster.card - 1 : ℕ) * share ≤
          (profile i).value (min S.separator (early p)) (early p)
        rw [hLroster, hsize, min_eq_left (show (S.separator : ℝ) ≤ (early p : ℝ) from hsep'),
          Nat.cast_sub hj0]
        rw [Nat.cast_sub hjk.le] at htotal
        rw [Nat.cast_sub (by omega : 1 ≤ S.roster.card)] at huv
        push_cast at *
        have hadd := (profile i).value_add hsep' hearlyP.2
        linarith
      · have hmono := (profile i).value_mono (right := (S.interval.2.1 : ℝ)) (le_of_not_ge hsep') le_rfl
        rw [Nat.cast_sub hjk.le] at htotal
        rw [Nat.cast_sub (by omega : 1 ≤ S.roster.card), Nat.cast_one] at huv
        have hle : j ≤ 1 := by
          by_contra! hlt
          have hlt' : (1 : ℝ) < j := by exact_mod_cast hlt
          nlinarith
        have heq : i = q := (Finset.card_le_one.mp (hsize.trans_le hle)) i hiL q hql
        exact (Finset.disjoint_left.mp hdS hq (heq ▸ hiU)).elim
  have hvalidR : R.Valid profile share := by
    refine ⟨hs, ⟨p, Finset.mem_insert_self _ _⟩, Finset.disjoint_sdiff, ⟨hmarksOrder.le, hlateP.2⟩, ?_, ?_⟩
    · intro i hi
      have hiR := hRT hi
      have hiS := (Finset.mem_sdiff.mp hiR).1
      obtain ⟨_, _, hmt, hmt'⟩ := hmarks i hiS
      have hmarksPair : early p ≤ early i ∧ late i ≤ late p := by
        rcases Finset.mem_insert.mp hi with h | h
        · subst i
          exact ⟨le_rfl, le_rfl⟩
        · exact ⟨le_of_notMem_beforeMark hiS (Finset.mem_sdiff.mp h).2,
            le_of_mem_beforeMark (Finset.mem_sdiff.mp h).1⟩
      have hge := (profile i).value_mono (right := (S.interval.2.1 : ℝ)) hmarksPair.1 le_rfl
      have hle := (profile i).value_mono (right := (S.interval.2.1 : ℝ)) hmarksPair.2 le_rfl
      rw [hmt] at hge
      rw [hmt'] at hle
      refine ⟨by rw [hRroster, hRcard]; exact hge, ?_⟩
      change share ≤ (profile i).value (early p) (late p)
      have hadd := (profile i).value_add hmarksOrder.le hlateP.2
      rw [Nat.cast_sub hjk.le] at hge
      rw [Nat.cast_sub (by omega : j + 1 ≤ S.roster.card), Nat.cast_add, Nat.cast_one] at hle
      linarith
    · intro i hi
      obtain ⟨hiright, hiT⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hiS, hiL⟩ := Finset.mem_sdiff.mp hiright
      have hiB : i ∉ B := fun hb => by
        by_cases ha : i ∈ A
        · exact hiL (hLB (Finset.mem_inter.mpr ⟨ha, hb⟩))
        · exact hiT (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hb, ha⟩))
      have hm := (profile i).value_mono (right := (S.interval.2.1 : ℝ)) (le_of_notMem_beforeMark hiS hiB) le_rfl
      rw [(hmarks i hiS).2.2.2] at hm
      change (R.roster.card - 1 : ℕ) * share ≤ (profile i).value (late p) S.interval.2.1
      rw [hRroster, hRcard, Nat.sub_sub]
      exact hm
  rw [show childInstances S p q j (early p) (late p)
    (beforeMark S.roster early p) (beforeMark S.roster late p) = (L, R) by rfl]
  dsimp only
  refine ⟨hvalidL, hvalidR, ?_, ?_, by rw [hLroster, hsize], by rw [hRroster, hRcard],
    rfl, rfl, rfl, rfl⟩
  · rw [hLroster, hRroster]
    exact Finset.disjoint_sdiff
  · rw [hLroster, hRroster]
    exact Finset.union_sdiff_of_subset hLS

/-- The query issues a global prefix target, then clips its answer to existing
endpoints. Clipping deals with a target attained along a zero-mass interval. -/
def suffixMark {n : ℕ} (i : Agent n) (I : Interval) (endValue amount : ℝ) :
    IntervalProgram n Point :=
  (IntervalProgram.cutPrefix i (endValue - amount)).bind fun answer =>
    .done (max I.1 (min I.2.1 (answer.getD I.1)))

private theorem suffixMark_spec {n : ℕ} (i : Agent n) (I : Interval) (amount : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h I.1) (hr : BoundaryKnown h I.2.1) (hab : I.1 ≤ I.2.1)
    (h0 : 0 ≤ amount) (ham : amount ≤ (profile i).value I.1 I.2.1) :
    let result := (suffixMark i I ((profile i).value 0 I.2.1) amount).run oracle h
    PrefixTrace profile h result.2 ∧ result.1 ∈ Icc I.1 I.2.1 ∧
      (profile i).value result.1 I.2.1 = amount ∧
      BoundaryKnown result.2 result.1 ∧ AddedCuts h result.2 = 1 ∧ AddedEvals h result.2 = 0 := by
  let F := (profile i).value 0
  let target := F I.2.1 - amount
  let request : RobertsonWebb.Query (Agent n) := .cut i 0 target
  have hsum := (profile i).value_add I.1.2.1 hab
  have hmin : F I.1 ≤ target := by dsimp [F, target]; linarith
  have hmax : target ≤ F I.2.1 := by dsimp [target]; linarith
  have htarget : 0 ≤ target ∧ target ≤ (profile i).value (0 : Point) 1 := by
    refine ⟨((profile i).value_nonneg 0 I.1).trans hmin, ?_⟩
    exact hmax.trans ((profile i).value_mono le_rfl I.2.1.2.2)
  obtain ⟨a, ha⟩ := (RobertsonWebb.Query.cut_feasible_iff profile i 0 target).mpr htarget
  cases he : oracle h request with
  | none =>
    have H := ho h request
    rw [he] at H
    exact False.elim (H ⟨a, ha⟩)
  | some b =>
    have hb := ho h request
    rw [he] at hb
    change RobertsonWebb.IsCut profile i 0 target b at hb
    let g : RobertsonWebb.History (Agent n) := ⟨request, some b⟩ :: h
    let x := max I.1 (min I.2.1 b)
    have hrun : (suffixMark i I ((profile i).value 0 I.2.1) amount).run oracle h = (x,g) := by
      simp only [suffixMark, IntervalProgram.run_bind, IntervalProgram.run, IntervalProgram.cutPrefix]
      change (max I.1 (min I.2.1 ((oracle h request).getD I.1)),
        ⟨request, oracle h request⟩ :: h) = _
      rw [he]
      rfl
    have hx : x ∈ Icc I.1 I.2.1 := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have ht : PrefixTrace profile h g := .cut i target b hb (.nil g)
    have hf : Monotone F := fun _ _ h => (profile i).value_mono le_rfl h
    have hbval : F b = target := hb.2
    have hclip : F x = target ∧ BoundaryKnown g x := by
      by_cases hbl : b < I.1
      · have hpos : x = I.1 := by
          simp [x, min_eq_right (hbl.le.trans hab), max_eq_left hbl.le]
        rw [hpos]
        exact ⟨le_antisymm hmin (hbval ▸ hf hbl.le), ht.preservesKnown hl⟩
      by_cases hbr : I.2.1 < b
      · have hpos : x = I.2.1 := by
          simp [x, min_eq_left hbr.le, max_eq_right hab]
        rw [hpos]
        exact ⟨le_antisymm (hbval ▸ hf hbr.le) hmax, ht.preservesKnown hr⟩
      · have hpos : x = b := by
          simp [x, min_eq_right (le_of_not_gt hbr), max_eq_right (le_of_not_gt hbl)]
        rw [hpos]
        exact ⟨hbval, Or.inr (Or.inr ⟨⟨request, some b⟩, by simp [g], rfl⟩)⟩
    have hmass : (profile i).value x I.2.1 = amount := by
      have h := (profile i).value_add x.2.1 hx.2
      have hv := hclip.1
      dsimp [target, F] at hv
      linarith
    dsimp only
    rw [hrun]
    refine ⟨ht, hx, hmass, hclip.2, ?_, by simp [AddedEvals, g, request, isEvalEvent]⟩
    change (h.filter isCutEvent).length + 1 - (h.filter isCutEvent).length = 1
    omega

def querySuffixMarks {n : ℕ} (I : Interval) (endValues : Agent n → ℝ)
    (amount : ℝ) (agents : Finset (Agent n)) : IntervalProgram n (Agent n → Point) :=
  IntervalProgram.queryAgents (fun i => suffixMark i I (endValues i) amount)
    (agents.sort (· ≤ ·)) (fun _ => I.1)

private theorem querySuffixMarks_spec {n : ℕ} (I : Interval) (endValues : Agent n → ℝ)
    (amount : ℝ) (agents : Finset (Agent n)) (profile : RobertsonWebb.Profile (Agent n))
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (hl : BoundaryKnown h I.1)
    (hr : BoundaryKnown h I.2.1) (hab : I.1 ≤ I.2.1) (h0 : 0 ≤ amount)
    (hend : ∀ i ∈ agents, endValues i = (profile i).value 0 I.2.1)
    (ham : ∀ i ∈ agents, amount ≤ (profile i).value I.1 I.2.1) :
    let result := (querySuffixMarks I endValues amount agents).run oracle h
    PrefixTrace profile h result.2 ∧
      (∀ i ∈ agents, result.1 i ∈ Icc I.1 I.2.1 ∧
        (profile i).value (result.1 i) I.2.1 = amount ∧ BoundaryKnown result.2 (result.1 i)) ∧
      AddedCuts h result.2 ≤ agents.card ∧ AddedEvals h result.2 = 0 := by
  let check (i : Agent n) (x : Point) (g : RobertsonWebb.History (Agent n)) :=
    x ∈ Icc I.1 I.2.1 ∧ (profile i).value x I.2.1 = amount ∧ BoundaryKnown g x
  let roster := agents.sort (· ≤ ·)
  let query (i : Agent n) := suffixMark i I (endValues i) amount
  have hQuery (i : Agent n) (hi : i ∈ roster) (g : RobertsonWebb.History (Agent n))
      (hg : BoundaryKnown g I.1 ∧ BoundaryKnown g I.2.1) :
      let result := (query i).run oracle g
      PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
        AddedCuts g result.2 ≤ 1 ∧ AddedEvals g result.2 ≤ 0 := by
    have hi' : i ∈ agents := by simpa [roster] using hi
    have spec := suffixMark_spec i I amount profile oracle ho g hg.1 hg.2 hab h0 (ham i hi')
    dsimp [query, check]
    rw [hend i hi']
    exact ⟨spec.1, ⟨spec.2.1, spec.2.2.1, spec.2.2.2.1⟩,
      spec.2.2.2.2.1.le, spec.2.2.2.2.2.le⟩
  obtain ⟨ht, hcheck, _, hc, he⟩ := IntervalProgram.queryAgents_spec oracle query check
    1 0 roster (fun g => BoundaryKnown g I.1 ∧ BoundaryKnown g I.2.1)
    (fun _ _ ht hs => ⟨ht.preservesKnown hs.1, ht.preservesKnown hs.2⟩)
    (fun _ _ _ _ ht hc => ⟨hc.1, hc.2.1, ht.preservesKnown hc.2.2⟩) hQuery
    (fun _ => I.1) h ⟨hl, hr⟩
  unfold querySuffixMarks
  exact ⟨ht, fun i hi => hcheck i (by simpa [roster] using hi),
    by simpa [roster, query] using hc, Nat.eq_zero_of_le_zero (by simpa [roster, query] using he)⟩

structure RankedRow (n : ℕ) where
  index : ℕ
  firstMark : Point
  secondMark : Point
  firstBefore : Finset (Agent n)
  secondBefore : Finset (Agent n)

def RankedRow.label {n : ℕ} (r : RankedRow n) : Bool :=
  decide (r.firstBefore.card < r.index ∧ r.secondBefore.card < r.index)

private def RankedRow.Valid {n : ℕ} (r : RankedRow n) (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (p q : Agent n)
    (h : RobertsonWebb.History (Agent n)) : Prop :=
  BoundaryKnown h r.firstMark ∧ BoundaryKnown h r.secondMark ∧
    ∃ marks : Agent n → Point,
      marks p = r.firstMark ∧ marks q = r.secondMark ∧
      beforeMark S.roster marks p = r.firstBefore ∧ beforeMark S.roster marks q = r.secondBefore ∧
      ∀ i ∈ S.roster, marks i ∈ Icc S.interval.1 S.interval.2.1 ∧
        (profile i).value (marks i) S.interval.2.1 = (S.roster.card - r.index : ℕ) * share

def markRank {n : ℕ} (i : Agent n) (x : ℝ) : ℝ ×ₗ Agent n := toLex (x, i)

def orderByMark {n : ℕ} (agents : Finset (Agent n)) (marks : Agent n → Point) :
    List (Agent n) :=
  ((agents.image (fun i => markRank i (marks i))).sort (· ≤ ·)).map fun key => (ofLex key).2

theorem orderByMark_spec {n : ℕ} (agents : Finset (Agent n)) (marks : Agent n → Point) :
    let order := orderByMark agents marks
    (∀ i, i ∈ order ↔ i ∈ agents) ∧ order.length = agents.card ∧ order.Nodup ∧
      order.Pairwise (fun i j => markRank i (marks i) < markRank j (marks j)) := by
  let key (i : Agent n) := markRank i (marks i)
  let keys := agents.image key
  let ordered := keys.sort (· ≤ ·)
  have hinj : Function.Injective key := fun i j he =>
    congrArg (fun z => (ofLex z).2) he
  have hkey (x : ℝ ×ₗ Agent n) (hx : x ∈ ordered) : key (ofLex x).2 = x := by
    have hx' : x ∈ keys := by simpa [ordered] using hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'
    rfl
  let order := orderByMark agents marks
  have hmem (i : Agent n) : i ∈ order ↔ i ∈ agents := by
    change i ∈ (ordered.map fun x => (ofLex x).2) ↔ _
    simp only [List.mem_map, ordered, Finset.mem_sort, keys, Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨j, hj, rfl⟩, rfl⟩
      exact hj
    · exact fun hi => ⟨key i, ⟨i, hi, rfl⟩, rfl⟩
  have hlen : order.length = agents.card := by
    change (ordered.map _).length = _
    simp [ordered, keys, Finset.card_image_of_injective _ hinj]
  have hsorted : order.Pairwise (fun i j => key i < key j) := by
    change (ordered.map (fun x => (ofLex x).2)).Pairwise (fun i j => key i < key j)
    rw [List.pairwise_map]
    have hLE : ordered.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hn : ordered.Nodup := Finset.sort_nodup _ _
    refine (hLE.and hn).imp_of_mem ?_
    intro x y hx hy h
    rw [hkey x hx, hkey y hy]
    exact lt_of_le_of_ne h.1 h.2
  exact ⟨hmem, hlen, hsorted.imp (fun h he => h.ne (congrArg key he)), hsorted⟩

private theorem takeFinset_card {α : Type*} [DecidableEq α] (xs : List α) (k : ℕ)
    (h : xs.Nodup) (hk : k ≤ xs.length) : (xs.take k).toFinset.card = k := by
  rw [List.toFinset_card_of_nodup h.take, List.length_take, min_eq_left hk]

private theorem dropFinset_card {α : Type*} [DecidableEq α] (xs : List α) (k : ℕ)
    (h : xs.Nodup) : (xs.drop k).toFinset.card = xs.length - k := by
  rw [List.toFinset_card_of_nodup h.drop, List.length_drop]

private theorem orderBeforeAfter {n : ℕ} {agents : Finset (Agent n)} {marks : Agent n → Point}
    (k : ℕ) {i j : Agent n}
    (hi : i ∈ ((orderByMark agents marks).take k).toFinset)
    (hj : j ∈ ((orderByMark agents marks).drop k).toFinset) :
    markRank i (marks i) < markRank j (marks j) := by
  let ordered := orderByMark agents marks
  have hs := (orderByMark_spec agents marks).2.2.2
  change List.Pairwise (fun i j => markRank i (marks i) < markRank j (marks j)) ordered at hs
  nth_rewrite 1 [← List.take_append_drop k ordered] at hs
  exact (List.pairwise_append.mp hs).2.2 _ (List.mem_toFinset.mp hi) _ (List.mem_toFinset.mp hj)

private theorem orderBeforeLast {n : ℕ} {agents : Finset (Agent n)} {marks : Agent n → Point}
    {p i : Agent n} (hp : (orderByMark agents marks).getLast? = some p)
    (hi : i ∈ agents.erase p) :
    markRank i (marks i) < markRank p (marks p) := by
  let ordered := orderByMark agents marks
  have get : p ∈ ordered.getLast? := by simp [ordered, hp]
  have hs := (orderByMark_spec agents marks).2.2.2
  change List.Pairwise (fun i j => markRank i (marks i) < markRank j (marks j)) ordered at hs
  rw [← List.dropLast_append_getLast? p get, List.pairwise_append] at hs
  obtain ⟨hine, him⟩ := Finset.mem_erase.mp hi
  have hil : i ∈ ordered := (orderByMark_spec agents marks).1 i |>.2 him
  have hid : i ∈ ordered.dropLast :=
    List.mem_dropLast_of_mem_of_ne_getLast? hil (by simp [ordered, hp, hine])
  exact hs.2.2 i hid p (by simp)

private theorem lastInOrder {n : ℕ} {agents : Finset (Agent n)} {marks : Agent n → Point}
    {p : Agent n} (hp : (orderByMark agents marks).getLast? = some p) : p ∈ agents := by
  have get : p ∈ (orderByMark agents marks).getLast? := by simp [hp]
  have heq := List.dropLast_append_getLast? p get
  have hin : p ∈ orderByMark agents marks := heq ▸ List.mem_append_right _ (List.mem_singleton_self _)
  exact (orderByMark_spec agents marks).1 p |>.1 hin

def observedScore (lo hi : Point) (target left right : ℝ) : ℝ :=
  if target < left then -1 else if target = left then lo else
  if target < right then ((lo : ℝ) + (hi : ℝ)) / 2 else if target = right then hi else 2

/-- No unqueried mark becomes a boundary. A score only determines order
relative to the two returned marks. The first equality handles plateaus. -/
def comparisonScore {n : ℕ} (i : Agent n) (lo hi : Point) (target : ℝ) :
    IntervalProgram n ℝ :=
  (IntervalProgram.evalPrefix i lo).bind fun x =>
    (IntervalProgram.evalPrefix i hi).bind fun y =>
      .done (observedScore lo hi target x y)

private def SameOrder (score : ℝ) (mark pivot : Point) : Prop :=
  (score < (pivot : ℝ) ↔ mark < pivot) ∧ (score = (pivot : ℝ) ↔ mark = pivot)

private theorem SameOrder.lex_lt {n : ℕ} {score : ℝ} {mark pivot : Point}
    (h : SameOrder score mark pivot) (i j : Agent n) :
    markRank i score < markRank j pivot ↔
      (toLex (mark, i) : Point ×ₗ Agent n) < toLex (pivot, j) := by
  simp only [markRank, Prod.Lex.lt_iff, ofLex_toLex, h.1, h.2]

private theorem localSuffixMark_exists (valuation : Valuation) (I : Interval) (amount : ℝ)
    (hab : I.1 ≤ I.2.1) (h0 : 0 ≤ amount) (ha : amount ≤ valuation.value I.1 I.2.1) :
    ∃ x : Point, x ∈ Icc I.1 I.2.1 ∧ valuation.value x I.2.1 = amount := by
  obtain ⟨x, hx, hval⟩ := valuation.reverse_cut_exists hab h0 ha
  exact ⟨⟨x, I.1.2.1.trans hx.1, hx.2.trans I.2.1.2.2⟩, hx, hval⟩

private theorem observedScore_spec (valuation : Valuation) (I : Interval) (amount : ℝ)
    (lo hi : Point) (hlo : lo ∈ Icc I.1 I.2.1) (hhi : hi ∈ Icc I.1 I.2.1) (horder : lo ≤ hi)
    (h0 : 0 ≤ amount) (ha : amount ≤ valuation.value I.1 I.2.1) :
    let F := valuation.value 0
    let score := observedScore lo hi (F I.2.1 - amount) (F lo) (F hi)
    ∃ x : Point, x ∈ Icc I.1 I.2.1 ∧ valuation.value x I.2.1 = amount ∧
      SameOrder score x lo ∧ SameOrder score x hi := by
  let F := valuation.value 0
  let target := F I.2.1 - amount
  have hmono : Monotone F := fun _ _ h => valuation.value_mono le_rfl h
  obtain ⟨x, hx, hv⟩ := localSuffixMark_exists valuation I amount
    (hlo.1.trans hlo.2) h0 ha
  have hx' : F x = target := by
    have hadd := valuation.value_add x.2.1 hx.2
    dsimp [F, target]
    linarith
  have hmass {y : Point} (hy : y ≤ I.2.1) (ht : F y = target) :
      valuation.value y I.2.1 = amount := by
    have hadd := valuation.value_add y.2.1 hy
    dsimp [F, target] at ht
    linarith
  dsimp only
  change ∃ x : Point, x ∈ Icc I.1 I.2.1 ∧ valuation.value x I.2.1 = amount ∧
    SameOrder (observedScore lo hi target (F lo) (F hi)) x lo ∧
      SameOrder (observedScore lo hi target (F lo) (F hi)) x hi
  rcases lt_trichotomy target (F lo) with hl | he | hg
  · have hxl : x < lo := by
      by_contra! hh
      exact (not_le_of_gt hl) (hx' ▸ hmono hh)
    have hxh := hxl.trans_le horder
    have hl' : (-1 : ℝ) < lo := by have := lo.2.1; linarith
    have hh' : (-1 : ℝ) < hi := hl'.trans_le horder
    exact ⟨x, hx, hv, by simp [observedScore, hl, SameOrder, hl', hxl, hl'.ne, hxl.ne],
      by simp [observedScore, hl, SameOrder, hh', hxh, hh'.ne, hxh.ne]⟩
  · refine ⟨lo, hlo, hmass hlo.2 he.symm, ?_, ?_⟩
    · simp [observedScore, he, SameOrder]
    · simp [observedScore, he, SameOrder, Subtype.ext_iff]
  · rcases lt_trichotomy target (F hi) with hh | he | hj
    · have hlx : lo < x := by
        by_contra! hh
        exact (not_le_of_gt hg) (hx' ▸ hmono hh)
      have hxh : x < hi := by
        by_contra! hj
        exact (not_le_of_gt hh) (hx' ▸ hmono hj)
      have hreal : (lo : ℝ) < hi := hlx.trans hxh
      have hl' : (lo : ℝ) < ((lo : ℝ) + (hi : ℝ)) / 2 := by linarith
      have hh' : ((lo : ℝ) + (hi : ℝ)) / 2 < hi := by linarith
      exact ⟨x, hx, hv, by simp [observedScore, hg.not_gt, hg.ne', hh, SameOrder,
        hl'.not_gt, hl'.ne', hlx.not_gt, hlx.ne'],
        by simp [observedScore, hg.not_gt, hg.ne', hh, SameOrder, hh', hh'.ne, hxh, hxh.ne]⟩
    · refine ⟨hi, hhi, hmass hhi.2 he.symm, ?_, ?_⟩
      · rw [observedScore, ite_eq_right hg.not_gt, ite_eq_right hg.ne',
          ite_eq_right (he ▸ lt_irrefl _), ite_eq_left he]
        simp [SameOrder, Subtype.ext_iff]
      · rw [observedScore, ite_eq_right hg.not_gt, ite_eq_right hg.ne',
          ite_eq_right (he ▸ lt_irrefl _), ite_eq_left he]
        simp [SameOrder]
    · have hhx : hi < x := by
        by_contra! hh
        exact (not_le_of_gt hj) (hx' ▸ hmono hh)
      have hlx := horder.trans_lt hhx
      have hh' : (hi : ℝ) < 2 := by have := hi.2.2; linarith
      have hl' : (lo : ℝ) < 2 := (show (lo : ℝ) ≤ (hi : ℝ) from horder).trans_lt hh'
      exact ⟨x, hx, hv,
        by simp [observedScore, hg.not_gt, hg.ne', hj.not_gt, hj.ne', SameOrder,
          hl'.not_gt, hl'.ne', hlx.not_gt, hlx.ne'],
        by simp [observedScore, hg.not_gt, hg.ne', hj.not_gt, hj.ne', SameOrder,
          hh'.not_gt, hh'.ne', hhx.not_gt, hhx.ne']⟩

private theorem comparisonScore_spec {n : ℕ} (i : Agent n) (lo hi : Point) (target : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hlo : BoundaryKnown h lo) (hhi : BoundaryKnown h hi) :
    let result := (comparisonScore i lo hi target).run oracle h
    PrefixTrace profile h result.2 ∧
      result.1 = observedScore lo hi target ((profile i).value 0 lo) ((profile i).value 0 hi) ∧
      AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 = 2 := by
  obtain ⟨ht1, hval1, hc1, he1⟩ := IntervalProgram.evalPrefix_spec profile oracle ho h i lo hlo
  let g := ((IntervalProgram.evalPrefix i lo).run oracle h).2
  obtain ⟨ht2, hval2, hc2, he2⟩ := IntervalProgram.evalPrefix_spec profile oracle ho g i hi
    (ht1.preservesKnown hhi)
  simp only [comparisonScore, IntervalProgram.run_bind, IntervalProgram.run]
  exact ⟨ht1.trans ht2, by rw [hval1, hval2],
    by rw [PrefixTrace.addedCuts_trans ht1 ht2, hc1, hc2],
    by rw [PrefixTrace.addedEvals_trans ht1 ht2, he1, he2]⟩

def rowFromKnownMarks {n : ℕ} (S : Subsistence n) (j : ℕ)
    (p q : Agent n) (known : Finset (Agent n)) (marks : Agent n → Point)
    (endValues : Agent n → ℝ) (amount : ℝ) : IntervalProgram n (RankedRow n) :=
  let low := min (marks p) (marks q)
  let high := max (marks p) (marks q)
  let other := S.roster \ known
  (IntervalProgram.queryAgents (fun i => comparisonScore i low high (endValues i - amount))
    (other.sort (· ≤ ·)) (fun i => (marks i : ℝ))).bind fun score =>
      .done ⟨j, marks p, marks q,
        S.roster.filter (fun i => markRank i (score i) < markRank p (marks p)),
        S.roster.filter (fun i => markRank i (score i) < markRank q (marks q))⟩

private theorem rowFromKnownMarks_spec {n : ℕ} (S : Subsistence n) (share : ℝ) (j : ℕ)
    (p q : Agent n) (known : Finset (Agent n)) (marks : Agent n → Point)
    (endValues : Agent n → ℝ) (amount : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hp : p ∈ known) (hq : q ∈ known) (hsub : known ⊆ S.roster)
    (ha : amount = (S.roster.card - j : ℕ) * share)
    (ha₀ : 0 ≤ amount) (havail : ∀ i ∈ S.roster, amount ≤ (profile i).value S.interval.1 S.interval.2.1)
    (hend : ∀ i ∈ S.roster, endValues i = (profile i).value 0 S.interval.2.1)
    (hmarks : ∀ i ∈ known, marks i ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value (marks i) S.interval.2.1 = amount ∧ BoundaryKnown h (marks i)) :
    let result := (rowFromKnownMarks S j p q known marks endValues amount).run oracle h
    PrefixTrace profile h result.2 ∧ result.1.index = j ∧
      result.1.Valid S share profile p q result.2 ∧
      AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 ≤ 2 * S.roster.card ∧
      ∀ i ∈ known,
        (i ∈ result.1.firstBefore ↔ markRank i (marks i) < markRank p (marks p)) ∧
        (i ∈ result.1.secondBefore ↔ markRank i (marks i) < markRank q (marks q)) := by
  classical
  let low := min (marks p) (marks q)
  let high := max (marks p) (marks q)
  let others := S.roster \ known
  let roster := others.sort (· ≤ ·)
  let query (i : Agent n) := comparisonScore i low high (endValues i - amount)
  have hlow : low ∈ Icc S.interval.1 S.interval.2.1 :=
    ⟨le_min (hmarks p hp).1.1 (hmarks q hq).1.1, (min_le_left _ _).trans (hmarks p hp).1.2⟩
  have hhigh : high ∈ Icc S.interval.1 S.interval.2.1 :=
    ⟨(hmarks p hp).1.1.trans (le_max_left _ _), max_le (hmarks p hp).1.2 (hmarks q hq).1.2⟩
  have horder : low ≤ high := (min_le_left _ _).trans (le_max_left _ _)
  have hknownExt (g : RobertsonWebb.History (Agent n)) (hP : BoundaryKnown g (marks p))
      (hQ : BoundaryKnown g (marks q)) : BoundaryKnown g low ∧ BoundaryKnown g high := by
    rcases le_total (marks p) (marks q) with hl | hr
    · simpa [low, high, min_eq_left hl, max_eq_right hl] using And.intro hP hQ
    · simpa [low, high, min_eq_right hr, max_eq_left hr] using And.intro hQ hP
  let check (i : Agent n) (score : ℝ) (_ : RobertsonWebb.History (Agent n)) :=
    ∃ x : Point, x ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value x S.interval.2.1 = amount ∧ SameOrder score x low ∧ SameOrder score x high
  have hQuery (i : Agent n) (hi : i ∈ roster) (g : RobertsonWebb.History (Agent n))
      (hg : BoundaryKnown g low ∧ BoundaryKnown g high) :
      let result := (query i).run oracle g
      PrefixTrace profile g result.2 ∧ check i result.1 result.2 ∧
        AddedCuts g result.2 ≤ 0 ∧ AddedEvals g result.2 ≤ 2 := by
    have hi' : i ∈ S.roster := (Finset.mem_sdiff.mp (by simpa [roster] using hi : i ∈ others)).1
    obtain ⟨ht, hvalue, hc, he⟩ :=
      comparisonScore_spec i low high (endValues i - amount) profile oracle ho g hg.1 hg.2
    refine ⟨ht, ?_, hc.le, he.le⟩
    change check i ((comparisonScore i low high (endValues i - amount)).run oracle g).1 g
    unfold check
    rw [hvalue, hend i hi']
    exact observedScore_spec (profile i) S.interval amount low high hlow hhigh horder ha₀ (havail i hi')
  let observed := (IntervalProgram.queryAgents query roster (fun i => (marks i : ℝ))).run oracle h
  obtain ⟨htrace, hobs, hnonobs, hc, he⟩ := IntervalProgram.queryAgents_spec oracle query check 0 2 roster
    (fun g => BoundaryKnown g low ∧ BoundaryKnown g high)
    (fun _ _ ht hs => ⟨ht.preservesKnown hs.1, ht.preservesKnown hs.2⟩)
    (fun _ _ _ _ _ hc => hc) hQuery (fun i => (marks i : ℝ)) h
    (hknownExt h (hmarks p hp).2.2 (hmarks q hq).2.2)
  let chooseMark (i : Agent n) : Point :=
    if hi : i ∈ roster then Classical.choose (hobs i hi) else marks i
  have certain (i : Agent n) (hi : i ∉ roster) : chooseMark i = marks i := by simp [chooseMark, hi]
  have hTrue (i : Agent n) (hi : i ∈ S.roster) :
      chooseMark i ∈ Icc S.interval.1 S.interval.2.1 ∧
        (profile i).value (chooseMark i) S.interval.2.1 = amount ∧
        SameOrder (observed.1 i) (chooseMark i) low ∧ SameOrder (observed.1 i) (chooseMark i) high := by
    by_cases hknown : i ∈ known
    · have hnob : i ∉ roster := by simp [roster, others, hknown]
      rw [certain i hnob]
      have heq : observed.1 i = (marks i : ℝ) := hnonobs i hnob
      exact ⟨(hmarks i hknown).1, (hmarks i hknown).2.1,
        by simp [SameOrder, heq, Subtype.ext_iff], by simp [SameOrder, heq, Subtype.ext_iff]⟩
    · have hob : i ∈ roster := by simp [roster, others, hi, hknown]
      simpa [check, chooseMark, hob, observed] using Classical.choose_spec (hobs i hob)
  have hp' : chooseMark p = marks p := certain p (by simp [roster, others, hp])
  have hq' : chooseMark q = marks q := certain q (by simp [roster, others, hq])
  have hcompare (i v : Agent n) (hi : i ∈ S.roster) (hv : marks v = low ∨ marks v = high) :
      markRank i (observed.1 i) < markRank v (marks v) ↔
        (toLex (chooseMark i, i) : Point ×ₗ Agent n) < toLex (marks v, v) := by
    rcases hv with heq | heq
    · rw [heq]
      exact (hTrue i hi).2.2.1.lex_lt i v
    · rw [heq]
      exact (hTrue i hi).2.2.2.lex_lt i v
  have hpivot (v : Agent n) (hv : marks v = low ∨ marks v = high) (heq : chooseMark v = marks v) :
      beforeMark S.roster chooseMark v =
        S.roster.filter fun i => markRank i (observed.1 i) < markRank v (marks v) := by
    ext i
    simp only [beforeMark, Finset.mem_filter, heq]
    exact and_congr_right (fun hi => (hcompare i v hi hv).symm)
  have hpl : marks p = low ∨ marks p = high := by
    rcases le_total (marks p) (marks q) with hpq | hqp
    · exact Or.inl (min_eq_left hpq).symm
    · exact Or.inr (max_eq_left hqp).symm
  have hql : marks q = low ∨ marks q = high := by
    rcases le_total (marks p) (marks q) with hpq | hqp
    · exact Or.inr (max_eq_right hpq).symm
    · exact Or.inl (min_eq_right hqp).symm
  simp only [rowFromKnownMarks, IntervalProgram.run_bind, IntervalProgram.run]
  refine ⟨htrace, trivial, ⟨htrace.preservesKnown (hmarks p hp).2.2, htrace.preservesKnown (hmarks q hq).2.2,
    chooseMark, hp', hq', hpivot p hpl hp', hpivot q hql hq', ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(hTrue i hi).1, (hTrue i hi).2.1.trans ha⟩
  · simpa using hc
  · have hroster : roster.length ≤ S.roster.card := by
      simpa [roster, others] using Finset.card_le_card (Finset.sdiff_subset : others ⊆ S.roster)
    exact he.trans (by omega)
  · intro i hi
    have heq : observed.1 i = (marks i : ℝ) :=
      hnonobs i (by simp [roster, others, hi])
    dsimp [observed, roster, others, query, low, high] at heq
    simp [Finset.mem_filter, hsub hi, heq]

def queryRankedRow {n : ℕ} (S : Subsistence n) (share : ℝ) (endValues : Agent n → ℝ)
    (p q : Agent n) (j : ℕ) : IntervalProgram n (RankedRow n) :=
  let amount := (S.roster.card - j : ℕ) * share
  let known : Finset (Agent n) := {p, q}
  (querySuffixMarks S.interval endValues amount known).bind fun marks =>
    rowFromKnownMarks S j p q known marks endValues amount

private theorem suffixAmount {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share) (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ (S.roster.card - j : ℕ) * share ∧
      ∀ i ∈ S.roster, (S.roster.card - j : ℕ) * share ≤ (profile i).value S.interval.1 S.interval.2.1 := by
  obtain ⟨hs, _, _, hsep, hT, hU⟩ := hS
  refine ⟨by positivity, ?_⟩
  intro i hi
  change i ∈ S.full ∪ S.remaining at hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le S.roster.card j) hs.le).trans
      (hT i hi).1
  · have hcard : ((S.roster.card - j : ℕ) : ℝ) ≤ ((S.roster.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_left hj S.roster.card
    exact ((mul_le_mul_of_nonneg_right hcard hs.le).trans (hU i hi)).trans
      ((profile i).value_mono hsep.1 le_rfl)

private theorem queryRankedRow_spec {n : ℕ} (S : Subsistence n) (share : ℝ) (endValues : Agent n → ℝ)
    (p q : Agent n) (j : ℕ) (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (hl : BoundaryKnown h S.interval.1)
    (hr : BoundaryKnown h S.interval.2.1) (hp : p ∈ S.roster) (hq : q ∈ S.roster) (hj : 1 ≤ j)
    (hend : ∀ i ∈ S.roster, endValues i = (profile i).value 0 S.interval.2.1) :
    let result := (queryRankedRow S share endValues p q j).run oracle h
    PrefixTrace profile h result.2 ∧ result.1.index = j ∧
      result.1.Valid S share profile p q result.2 ∧
      AddedCuts h result.2 ≤ 2 ∧ AddedEvals h result.2 ≤ 2 * S.roster.card := by
  classical
  let known : Finset (Agent n) := {p, q}
  let amount := (S.roster.card - j : ℕ) * share
  have hknown : known ⊆ S.roster := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have hpKnown : p ∈ known := by simp [known]
  have hqKnown : q ∈ known := by simp [known]
  have hab : S.interval.1 ≤ S.interval.2.1 := hS.2.2.2.1.1.trans hS.2.2.2.1.2
  obtain ⟨ha₀, ha⟩ := suffixAmount S share profile hS j hj
  let first := (querySuffixMarks S.interval endValues amount known).run oracle h
  obtain ⟨ht1, hmarks, hc1, he1⟩ := querySuffixMarks_spec S.interval endValues amount known profile oracle
    ho h hl hr hab ha₀ (fun i hi => hend i (hknown hi)) (fun i hi => ha i (hknown hi))
  obtain ⟨ht2, hidx, hvalid, hc2, he2, _⟩ := rowFromKnownMarks_spec S share j p q known first.1
    endValues amount profile oracle ho first.2 hpKnown hqKnown hknown rfl ha₀ ha hend hmarks
  simp only [queryRankedRow, IntervalProgram.run_bind]
  refine ⟨ht1.trans ht2, hidx, hvalid, ?_, ?_⟩
  · rw [PrefixTrace.addedCuts_trans ht1 ht2, hc2, Nat.add_zero]
    exact hc1.trans (by simpa [known] using Finset.card_insert_le p ({q} : Finset (Agent n)))
  · rw [PrefixTrace.addedEvals_trans ht1 ht2, he1, Nat.zero_add]
    exact he2

private theorem RankedRow.Valid.preserve {n : ℕ} {r : RankedRow n} {S : Subsistence n}
    {share : ℝ} {profile : RobertsonWebb.Profile (Agent n)} {p q : Agent n}
    {h g : RobertsonWebb.History (Agent n)} (hv : r.Valid S share profile p q h)
    (ht : PrefixTrace profile h g) : r.Valid S share profile p q g :=
  ⟨ht.preservesKnown hv.1, ht.preservesKnown hv.2.1, hv.2.2⟩

def bisectRows {n : ℕ} (query : ℕ → IntervalProgram n (RankedRow n)) :
    ℕ → RankedRow n → RankedRow n → IntervalProgram n (RankedRow n × RankedRow n)
  | 0, lo, hi => .done (lo, hi)
  | fuel + 1, lo, hi =>
    if hi.index ≤ lo.index + 1 then .done (lo, hi) else
    (query ((lo.index + hi.index) / 2)).bind fun mid =>
      if mid.label then bisectRows query fuel lo mid else bisectRows query fuel mid hi

private theorem bisectRows_spec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (p q : Agent n) (l u : ℕ)
    (query : ℕ → IntervalProgram n (RankedRow n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (hQuery : ∀ j, l ≤ j → j ≤ u → ∀ h, BoundaryKnown h S.interval.1 → BoundaryKnown h S.interval.2.1 →
      let result := (query j).run oracle h
      PrefixTrace profile h result.2 ∧ result.1.index = j ∧
        result.1.Valid S share profile p q result.2 ∧ AddedCuts h result.2 ≤ 2 ∧
        AddedEvals h result.2 ≤ 2 * S.roster.card)
    (fuel : ℕ) (lo hi : RankedRow n) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hlo : lo.Valid S share profile p q h) (hhi : hi.Valid S share profile p q h)
    (hloLabel : lo.label = false) (hhiLabel : hi.label = true)
    (hlow : l ≤ lo.index) (hhigh : hi.index ≤ u)
    (hord : lo.index < hi.index) (hwidth : hi.index - lo.index ≤ 2 ^ fuel) :
    let result := (bisectRows query fuel lo hi).run oracle h
    let left := result.1.1
    let right := result.1.2
    PrefixTrace profile h result.2 ∧ left.Valid S share profile p q result.2 ∧
      right.Valid S share profile p q result.2 ∧ left.label = false ∧ right.label = true ∧
      lo.index ≤ left.index ∧ right.index ≤ hi.index ∧ right.index = left.index + 1 ∧
      AddedCuts h result.2 ≤ 2 * fuel ∧ AddedEvals h result.2 ≤ 2 * S.roster.card * fuel := by
  induction fuel generalizing lo hi h with
  | zero =>
    have hadj : hi.index = lo.index + 1 := by norm_num at hwidth; omega
    simp [bisectRows, IntervalProgram.run, AddedCuts, AddedEvals, PrefixTrace.nil, hlo, hhi,
      hloLabel, hhiLabel, hadj]
  | succ f ih =>
    by_cases hstop : hi.index ≤ lo.index + 1
    · have hadj : hi.index = lo.index + 1 := by omega
      simp [bisectRows, hstop, IntervalProgram.run, AddedCuts, AddedEvals, PrefixTrace.nil, hlo, hhi,
        hloLabel, hhiLabel, hadj]
    · rw [pow_succ] at hwidth
      let mid := (lo.index + hi.index) / 2
      have hml : lo.index < mid := by dsimp [mid]; omega
      have hmh : mid < hi.index := by dsimp [mid]; omega
      have hmlen : mid - lo.index ≤ 2^f := by dsimp [mid]; omega
      have hmhlen : hi.index - mid ≤ 2^f := by dsimp [mid]; omega
      let observed := (query mid).run oracle h
      obtain ⟨ht, hidx, hv, hc, he⟩ :=
        hQuery mid (hlow.trans hml.le) (hmh.le.trans hhigh) h hl hr
      have hmIdx : observed.1.index = mid := hidx
      have hknownL := ht.preservesKnown hl
      have hknownR := ht.preservesKnown hr
      simp only [bisectRows, ite_eq_right hstop, IntervalProgram.run_bind]
      change let result := (if observed.1.label then bisectRows query f lo observed.1
        else bisectRows query f observed.1 hi).run oracle observed.2; _
      cases hmi : observed.1.label
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨ht', hvL, hvR, hneg, hpos, hleft, hright, hadj, hc', he'⟩ :=
          ih observed.1 hi observed.2 hknownL hknownR hv (hhi.preserve ht) hmi hhiLabel
            (by omega) hhigh (by omega) (by omega)
        refine ⟨ht.trans ht', hvL, hvR, hneg, hpos, ?_, hright, hadj, ?_, ?_⟩
        · exact (show lo.index ≤ observed.1.index by omega).trans hleft
        · rw [ht.addedCuts_trans ht', Nat.mul_succ]
          exact Nat.add_le_add hc hc' |>.trans_eq (Nat.add_comm _ _)
        · rw [ht.addedEvals_trans ht', Nat.mul_succ]
          exact Nat.add_le_add he he' |>.trans_eq (Nat.add_comm _ _)
      · simp only [ite_eq_left rfl, ite_true]
        obtain ⟨ht', hvL, hvR, hneg, hpos, hleft, hright, hadj, hc', he'⟩ :=
          ih lo observed.1 observed.2 hknownL hknownR (hlo.preserve ht) hv hloLabel hmi
            hlow (by omega) (by omega) (by omega)
        refine ⟨ht.trans ht', hvL, hvR, hneg, hpos, hleft, ?_, hadj, ?_, ?_⟩
        · exact hright.trans (show observed.1.index ≤ hi.index by omega)
        · rw [ht.addedCuts_trans ht', Nat.mul_succ]
          exact Nat.add_le_add hc hc' |>.trans_eq (Nat.add_comm _ _)
        · rw [ht.addedEvals_trans ht', Nat.mul_succ]
          exact Nat.add_le_add he he' |>.trans_eq (Nat.add_comm _ _)

def bracketRows {n : ℕ} (query : ℕ → IntervalProgram n (RankedRow n))
    (lo₀ hi₀ : ℕ) :
    ℕ → ℕ → RankedRow n → RankedRow n → IntervalProgram n (RankedRow n × RankedRow n)
  | 0, _, lo, hi => bisectRows query (Nat.clog 2 (hi.index - lo.index)) lo hi
  | fuel + 1, distance, lo, hi =>
    let nextLo := lo₀ + distance
    let nextHi := hi₀ - distance
    if hi.index ≤ lo.index + 1 then .done (lo, hi)
    else if nextHi ≤ nextLo then bisectRows query (Nat.clog 2 (hi.index - lo.index)) lo hi
    else (query nextLo).bind fun L =>
      if L.label then bisectRows query (Nat.clog 2 (L.index - lo.index)) lo L
      else (query nextHi).bind fun R =>
        if R.label then bracketRows query lo₀ hi₀ fuel (2 * distance) L R
        else bisectRows query (Nat.clog 2 (hi.index - R.index)) R hi

private theorem logRadius_of_offset {d s : ℕ} (h : 2^d / 2 ≤ s) :
    d ≤ Nat.clog 2 (s + 1) := by
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at h
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (s + 1)
    by_contra! hn
    have hpow : 2 ^ Nat.clog 2 (s + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

private def BracketSpec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (p q : Agent n)
    (before : RobertsonWebb.History (Agent n)) (lo hi : RankedRow n) (d : ℕ)
    (result : (RankedRow n × RankedRow n) × RobertsonWebb.History (Agent n)) : Prop :=
  let left := result.1.1
  let right := result.1.2
  let radius := Nat.clog 2 (min left.index (S.roster.card - left.index) + 1)
  PrefixTrace profile before result.2 ∧ left.Valid S share profile p q result.2 ∧
    right.Valid S share profile p q result.2 ∧ left.label = false ∧ right.label = true ∧
    lo.index ≤ left.index ∧ right.index ≤ hi.index ∧ right.index = left.index + 1 ∧
    AddedCuts before result.2 + 4*d ≤ 6*radius + 6 ∧
    AddedEvals before result.2 + 4*S.roster.card*d ≤ 2*S.roster.card*(3*radius + 3)

private theorem narrowedBracket_spec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (p q : Agent n) (d : ℕ) (l u : ℕ)
    (query : ℕ → IntervalProgram n (RankedRow n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (hQuery : ∀ j, l ≤ j → j ≤ u → ∀ h, BoundaryKnown h S.interval.1 → BoundaryKnown h S.interval.2.1 →
      let result := (query j).run oracle h
      PrefixTrace profile h result.2 ∧ result.1.index = j ∧
        result.1.Valid S share profile p q result.2 ∧ AddedCuts h result.2 ≤ 2 ∧
        AddedEvals h result.2 ≤ 2 * S.roster.card)
    (lo hi L R : RankedRow n) (h g : RobertsonWebb.History (Agent n))
    (htrace : PrefixTrace profile h g) (hcostC : AddedCuts h g ≤ 4)
    (hcostE : AddedEvals h g ≤ 4*S.roster.card)
    (hL : L.Valid S share profile p q g) (hR : R.Valid S share profile p q g)
    (hLneg : L.label = false) (hRpos : R.label = true)
    (hknownL : BoundaryKnown g S.interval.1) (hknownR : BoundaryKnown g S.interval.2.1)
    (hlo : l ≤ lo.index) (hhi : hi.index ≤ u)
    (hlo' : lo.index ≤ L.index) (hhi' : R.index ≤ hi.index) (hmiddle : L.index < R.index)
    (hofflo : 2^d/2 ≤ lo.index) (hoffhi : hi.index + 2^d/2 ≤ S.roster.card)
    (hwidth : R.index - L.index ≤ 2^(d+1)) :
    BracketSpec S share profile p q h lo hi d
      ((bisectRows query (Nat.clog 2 (R.index-L.index)) L R).run oracle g) := by
  let f := Nat.clog 2 (R.index - L.index)
  let result := (bisectRows query f L R).run oracle g
  let radius := Nat.clog 2 (min result.1.1.index (S.roster.card - result.1.1.index) + 1)
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (R.index - L.index)
  obtain ⟨ht, hvo, hvu, hneg, hpos, hstart, hend, hadj, hc, he⟩ :=
    bisectRows_spec S share profile p q l u query oracle hQuery f L R g hknownL hknownR hL hR
      hLneg hRpos (hlo.trans hlo') (hhi'.trans hhi) hmiddle hpow
  have hf : f ≤ d + 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hwidth
  have hloResult : lo.index ≤ result.1.1.index := hlo'.trans hstart
  have hhiResult : result.1.2.index ≤ hi.index := hend.trans hhi'
  have hRadius : d ≤ radius := by
    apply logRadius_of_offset
    apply Nat.le_min.mpr
    constructor
    · exact hofflo.trans hloResult
    · change result.1.2.index = result.1.1.index + 1 at hadj
      omega
  refine ⟨htrace.trans ht, hvo, hvu, hneg, hpos, hloResult, hhiResult, hadj, ?_, ?_⟩
  · rw [htrace.addedCuts_trans ht]
    change AddedCuts h g + AddedCuts g result.2 + 4*d ≤ 6*radius + 6
    change AddedCuts g result.2 ≤ 2 * f at hc
    omega
  · rw [htrace.addedEvals_trans ht]
    change AddedEvals h g + AddedEvals g result.2 + 4*S.roster.card*d ≤
      2*S.roster.card*(3*radius + 3)
    have H : 4 + 2*f + 4*d ≤ 2*(3*radius + 3) := by omega
    have hscaled := Nat.mul_le_mul_left S.roster.card H
    change AddedEvals g result.2 ≤ 2 * S.roster.card * f at he
    nlinarith

private theorem bracketRows_spec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (p q : Agent n) (b : ℕ)
    (query : ℕ → IntervalProgram n (RankedRow n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (hQuery : ∀ j, b ≤ j → j ≤ S.roster.card - b →
      ∀ h, BoundaryKnown h S.interval.1 → BoundaryKnown h S.interval.2.1 →
      let result := (query j).run oracle h
      PrefixTrace profile h result.2 ∧ result.1.index = j ∧
        result.1.Valid S share profile p q result.2 ∧ AddedCuts h result.2 ≤ 2 ∧
        AddedEvals h result.2 ≤ 2 * S.roster.card)
    (fuel d : ℕ) (lo hi : RankedRow n) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hlo : lo.Valid S share profile p q h) (hhi : hi.Valid S share profile p q h)
    (hloNeg : lo.label = false) (hhiPos : hi.label = true)
    (hlIdx : lo.index = b + 2^d/2) (hrIdx : hi.index = S.roster.card - b - 2^d/2)
    (horder : lo.index < hi.index) (hcap : S.roster.card ≤ 2^d * 2^fuel) :
    BracketSpec S share profile p q h lo hi d
      ((bracketRows query b (S.roster.card-b) fuel (2^d) lo hi).run oracle h) := by
  induction fuel generalizing d lo hi h with
  | zero =>
    simp only [bracketRows]
    refine narrowedBracket_spec S share profile p q d b (S.roster.card - b) query oracle hQuery
      lo hi lo hi h h (.nil h) (by simp [AddedCuts]) (by simp [AddedEvals])
      hlo hhi hloNeg hhiPos hl hr (by omega) (by omega) le_rfl le_rfl horder (by omega) (by omega) ?_
    rw [pow_zero, mul_one] at hcap
    rw [pow_succ]
    omega
  | succ f ih =>
    let distance := 2^d
    let L := b + distance
    let R := S.roster.card - b - distance
    have hdPos : 0 < distance := by positivity
    have hoffL : distance/2 ≤ lo.index := by omega
    have hoffR : hi.index + distance/2 ≤ S.roster.card := by
      have hfit : distance/2 ≤ S.roster.card - b := by omega
      omega
    have hbL : b ≤ lo.index := by omega
    have hbR : hi.index ≤ S.roster.card-b := by omega
    by_cases hstop : hi.index ≤ lo.index + 1
    · simp only [bracketRows, ite_eq_left hstop, IntervalProgram.run]
      have hadj : hi.index = lo.index + 1 := by omega
      have hrad : d ≤ Nat.clog 2 (min lo.index (S.roster.card - lo.index)+1) := by
        apply logRadius_of_offset
        exact Nat.le_min.mpr ⟨hoffL, by omega⟩
      refine ⟨.nil _, hlo, hhi, hloNeg, hhiPos, le_rfl, le_rfl, hadj, ?_, ?_⟩
      · simp only [AddedCuts, Nat.sub_self, Nat.zero_add]
        omega
      · simp only [AddedEvals, Nat.sub_self, Nat.zero_add]
        have H : 4*d ≤ 2*(3*Nat.clog 2 (min lo.index (S.roster.card - lo.index)+1)+3) := by omega
        nlinarith [Nat.mul_le_mul_left S.roster.card H]
    have hcode : (bracketRows query b (S.roster.card-b) (f+1) distance lo hi) =
        if R ≤ L then bisectRows query (Nat.clog 2 (hi.index - lo.index)) lo hi
        else (query L).bind fun left =>
          if left.label then bisectRows query (Nat.clog 2 (left.index - lo.index)) lo left
          else (query R).bind fun right =>
            if right.label then bracketRows query b (S.roster.card-b) f (2*distance) left right
            else bisectRows query (Nat.clog 2 (hi.index - right.index)) right hi := by
      simp only [bracketRows, ite_eq_right hstop]
      rfl
    rw [hcode]
    by_cases hcross : R ≤ L
    · rw [ite_eq_left hcross]
      refine narrowedBracket_spec S share profile p q d b (S.roster.card - b) query oracle hQuery
        lo hi lo hi h h (.nil h) (by simp [AddedCuts]) (by simp [AddedEvals])
        hlo hhi hloNeg hhiPos hl hr hbL hbR le_rfl le_rfl horder hoffL hoffR ?_
      rw [pow_succ]
      dsimp [L,R,distance] at hcross
      omega
    · rw [ite_eq_right hcross, IntervalProgram.run_bind]
      have hlL : lo.index < L := by dsimp [L, distance]; omega
      have hRh : R < hi.index := by dsimp [R, distance]; omega
      have hLR : L < R := by omega
      let v := (query L).run oracle h
      obtain ⟨htv, hiv, hv, hcv, hev⟩ := hQuery L (by dsimp [L]; omega)
        (by dsimp [R] at hLR; omega) h hl hr
      have hvIdx : v.1.index = L := hiv
      have hvlo := htv.preservesKnown hl
      have hvhi := htv.preservesKnown hr
      change BracketSpec S share profile p q h lo hi d
        ((if v.1.label then bisectRows query (Nat.clog 2 (v.1.index - lo.index)) lo v.1
          else (query R).bind fun right =>
            if right.label then bracketRows query b (S.roster.card-b) f (2*distance) v.1 right
            else bisectRows query (Nat.clog 2 (hi.index - right.index)) right hi).run oracle v.2)
      by_cases hvLabel : v.1.label = true
      · rw [ite_eq_left hvLabel]
        refine narrowedBracket_spec S share profile p q d b (S.roster.card - b) query oracle hQuery
          lo hi lo v.1 h v.2 htv (hcv.trans (by decide)) (hev.trans (by omega))
          (hlo.preserve htv) hv hloNeg hvLabel hvlo hvhi hbL hbR le_rfl
          (by omega) (by omega) hoffL hoffR ?_
        rw [pow_succ]
        dsimp [L,distance] at hvIdx
        omega
      · have hvNeg : v.1.label = false := Bool.eq_false_iff.mpr hvLabel
        rw [ite_eq_right hvLabel, IntervalProgram.run_bind]
        let w := (query R).run oracle v.2
        obtain ⟨htw, hiw, hw, hcw, hew⟩ :=
          hQuery R (by dsimp [L] at hLR; omega) (by dsimp [R]; omega) v.2 hvlo hvhi
        have hwIdx : w.1.index = R := hiw
        have htBoth := htv.trans htw
        have hlw := htw.preservesKnown hvlo
        have hrw := htw.preservesKnown hvhi
        have hcBoth : AddedCuts h w.2 ≤ 4 := by
          rw [htv.addedCuts_trans htw]
          exact (Nat.add_le_add hcv hcw).trans_eq (by decide)
        have heBoth : AddedEvals h w.2 ≤ 4*S.roster.card := by
          rw [htv.addedEvals_trans htw]
          exact (Nat.add_le_add hev hew).trans_eq (by omega)
        change BracketSpec S share profile p q h lo hi d
          ((if w.1.label then bracketRows query b (S.roster.card-b) f (2*distance) v.1 w.1
            else bisectRows query (Nat.clog 2 (hi.index - w.1.index)) w.1 hi).run oracle w.2)
        by_cases hwLabel : w.1.label = true
        · rw [ite_eq_left hwLabel]
          have hdist : 2 * distance = 2^(d+1) := by rw [pow_succ]; exact Nat.mul_comm _ _
          rw [hdist]
          have hhalf : 2^(d+1)/2 = distance := by
            rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
          have hcap' : S.roster.card ≤ 2^(d+1)*2^f := by
            rw [pow_succ, mul_assoc, mul_comm 2 (2^f), ← pow_succ]
            exact hcap
          let result := (bracketRows query b (S.roster.card-b) f (2^(d+1)) v.1 w.1).run oracle w.2
          obtain ⟨ht, hL, hR, hLneg, hRpos, hLidx, hRidx, hadj, hc, he⟩ :=
            ih (d+1) v.1 w.1 w.2 hlw hrw (hv.preserve htw) hw hvNeg hwLabel
              (by rw [hhalf, hvIdx]) (by rw [hhalf, hwIdx]) (by omega) hcap'
          refine ⟨htBoth.trans ht, hL, hR, hLneg, hRpos, (by omega : lo.index ≤ v.1.index).trans hLidx,
            hRidx.trans (by omega : w.1.index ≤ hi.index), hadj, ?_, ?_⟩
          · rw [htBoth.addedCuts_trans ht]
            have hC : AddedCuts w.2 result.2 + 4*(d+1) ≤
                6*Nat.clog 2 (min result.1.1.index (S.roster.card-result.1.1.index)+1)+6 := hc
            change AddedCuts h w.2 + AddedCuts w.2 result.2 + 4*d ≤
              6*Nat.clog 2 (min result.1.1.index (S.roster.card-result.1.1.index)+1)+6
            omega
          · rw [htBoth.addedEvals_trans ht]
            have hE : AddedEvals w.2 result.2 + 4*S.roster.card*(d+1) ≤
                2*S.roster.card*(3*Nat.clog 2 (min result.1.1.index (S.roster.card-result.1.1.index)+1)+3) := he
            change AddedEvals h w.2 + AddedEvals w.2 result.2 + 4*S.roster.card*d ≤
              2*S.roster.card*(3*Nat.clog 2 (min result.1.1.index (S.roster.card-result.1.1.index)+1)+3)
            nlinarith
        · have hwNeg : w.1.label = false := Bool.eq_false_iff.mpr hwLabel
          rw [ite_eq_right hwLabel]
          refine narrowedBracket_spec S share profile p q d b (S.roster.card - b) query oracle hQuery
            lo hi w.1 hi h w.2 htBoth hcBoth heBoth hw (hhi.preserve htBoth) hwNeg hhiPos
            hlw hrw hbL hbR (by omega) le_rfl (by omega) hoffL hoffR ?_
          rw [pow_succ]
          dsimp [R,distance] at hwIdx
          omega

def splitFromRows {n : ℕ} (S : Subsistence n) (p q : Agent n)
    (lo hi : RankedRow n) : Subsistence n × Subsistence n := by
  classical
  let pLater := markRank q (lo.secondMark : ℝ) < markRank p (lo.firstMark : ℝ)
  let (owner, helper, lowMark, highMark, beforeLow, beforeHigh) :=
    if pLater then (p, q, lo.firstMark, hi.firstMark, lo.firstBefore, hi.firstBefore)
    else (q, p, lo.secondMark, hi.secondMark, lo.secondBefore, hi.secondBefore)
  exact childInstances S owner helper lo.index lowMark highMark beforeLow beforeHigh

private def SplitCorrect {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (h : RobertsonWebb.History (Agent n))
    (j : ℕ) (pair : Subsistence n × Subsistence n) : Prop :=
  let (L, R) := pair
  L.Valid profile share ∧ R.Valid profile share ∧
    Disjoint L.roster R.roster ∧ L.roster ∪ R.roster = S.roster ∧
    L.roster.card = j ∧ R.roster.card = S.roster.card - j ∧
    Disjoint L.interval.points R.interval.points ∧
    L.interval.points ∪ R.interval.points = S.interval.points ∧
    BoundaryKnown h L.interval.1 ∧ BoundaryKnown h L.interval.2.1 ∧
    BoundaryKnown h R.interval.1 ∧ BoundaryKnown h R.interval.2.1 ∧
    BoundaryKnown h L.separator ∧ BoundaryKnown h R.separator

private theorem splitFromRows_spec {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (p q : Agent n) (hp : p ∈ S.full) (hq : q ∈ S.full) (hne : p ≠ q)
    (lo hi : RankedRow n) (h : RobertsonWebb.History (Agent n))
    (hLo : lo.Valid S share profile p q h) (hHi : hi.Valid S share profile p q h)
    (hLn : lo.label = false) (hHp : hi.label = true)
    (hj : 1 ≤ lo.index) (hjk : lo.index < S.roster.card) (hadj : hi.index = lo.index + 1)
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    SplitCorrect S share profile h lo.index (splitFromRows S p q lo hi) := by
  obtain ⟨hlp, hlq, early, hep, heq, hleP, hleQ, hearly⟩ := hLo
  obtain ⟨hhp, hhq, late, hlp', hlq', hllP, hllQ, hlate⟩ := hHi
  have hmarks (i : Agent n) (hmem : i ∈ S.roster) :
      early i ∈ Icc S.interval.1 S.interval.2.1 ∧ late i ∈ Icc S.interval.1 S.interval.2.1 ∧
        (profile i).value (early i) S.interval.2.1 = (S.roster.card - lo.index : ℕ) * share ∧
        (profile i).value (late i) S.interval.2.1 = (S.roster.card - (lo.index + 1) : ℕ) * share :=
    ⟨(hearly i hmem).1, (hlate i hmem).1, (hearly i hmem).2, hadj ▸ (hlate i hmem).2⟩
  have hneg : ¬(lo.firstBefore.card < lo.index ∧ lo.secondBefore.card < lo.index) := by
    simpa [RankedRow.label] using hLn
  have hpos : hi.firstBefore.card ≤ lo.index ∧ hi.secondBefore.card ≤ lo.index := by
    have H : hi.firstBefore.card < hi.index ∧ hi.secondBefore.card < hi.index := by
      simpa [RankedRow.label] using hHp
    omega
  have hkey (i j : Agent n) (a b : Point) :
      markRank i a < markRank j b ↔
        (toLex (a,i) : Point ×ₗ Agent n) < toLex (b,j) := by
    simp [Prod.Lex.lt_iff, markRank, Subtype.ext_iff]
  have caseProof (owner helper : Agent n) (how : owner ∈ S.full) (hhh : helper ∈ S.full)
      (hprev : markRank helper (early helper) < markRank owner (early owner))
      (hn : ¬((beforeMark S.roster early owner).card < lo.index ∧
        (beforeMark S.roster early helper).card < lo.index))
      (hband : (beforeMark S.roster late owner).card ≤ lo.index ∧
        (beforeMark S.roster late helper).card ≤ lo.index)
      (hboundaryE : BoundaryKnown h (early owner)) (hboundaryL : BoundaryKnown h (late owner)) :
      SplitCorrect S share profile h lo.index (childInstances S owner helper lo.index
        (early owner) (late owner) (beforeMark S.roster early owner) (beforeMark S.roster late owner)) := by
    have hi : helper ∈ beforeMark S.roster early owner :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hhh, (hkey _ _ _ _).1 hprev⟩
    have hsub : beforeMark S.roster early helper ⊆ beforeMark S.roster early owner := by
      intro i hi
      obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hm, hb.trans ((hkey _ _ _ _).1 hprev)⟩
    have hcard : lo.index ≤ (beforeMark S.roster early owner).card := by
      by_contra! h
      exact hn ⟨h, (Finset.card_le_card hsub).trans_lt h⟩
    obtain ⟨hL, hR, hd, hu, hcL, hcR, hiL, hiR, hsL, hsR⟩ :=
      adjacentMarks_split S share profile hS early late owner helper lo.index how hhh hj hjk
        hmarks hcard hi hband.1 hband.2
    have hmid := (hearly owner (Finset.mem_union_left _ how)).1
    obtain ⟨hdisjoint, hcover, _, _⟩ := Fallback.splitInterval_spec S.interval (early owner) hmid
    have hmin : BoundaryKnown h (min S.separator (early owner)) := by
      rcases le_total S.separator (early owner) with he | he
      · simpa [min_eq_left he] using hw
      · simpa [min_eq_right he] using hboundaryE
    refine ⟨hL, hR, hd, hu, hcL, hcR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hdisjoint
    · exact hcover
    · exact hl
    · exact hboundaryE
    · exact hboundaryE
    · exact hr
    · exact hmin
    · exact hboundaryL
  unfold splitFromRows
  by_cases hfirst : markRank q lo.secondMark < markRank p lo.firstMark
  · simp only [ite_eq_left hfirst]
    rw [← hep, ← hlp', ← hleP, ← hllP]
    apply caseProof p q hp hq
    · rwa [hep, heq]
    · rwa [hleP, hleQ]
    · rwa [hllP, hllQ]
    · rwa [hep]
    · rwa [hlp']
  · simp only [ite_eq_right hfirst]
    rw [← heq, ← hlq', ← hleQ, ← hllQ]
    apply caseProof q p hq hp
    · rw [hep, heq]
      exact lt_of_le_of_ne (le_of_not_gt hfirst)
        (fun he => hne (congrArg (fun x => (ofLex x).2) he))
    · rw [hleP, hleQ]
      exact fun h => hneg ⟨h.2, h.1⟩
    · simpa [hllP, hllQ] using And.intro hpos.2 hpos.1
    · rwa [heq]
    · rwa [hlq']

structure RankSetup (n : ℕ) where
  p : Agent n
  q : Agent n
  endValues : Agent n → ℝ
  low : RankedRow n
  high : RankedRow n

def readEndValues {n : ℕ} (S : Subsistence n) : IntervalProgram n (Agent n → ℝ) :=
  IntervalProgram.queryAgents (fun i => IntervalProgram.evalPrefix i S.interval.2.1)
    (S.roster.sort (· ≤ ·)) (fun _ => 0)

private theorem readEndValues_spec {n : ℕ} (S : Subsistence n)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n)) (hb : BoundaryKnown h S.interval.2.1) :
    let result := (readEndValues S).run oracle h
    PrefixTrace profile h result.2 ∧ (∀ i ∈ S.roster, result.1 i = (profile i).value 0 S.interval.2.1) ∧
      AddedCuts h result.2 = 0 ∧ AddedEvals h result.2 ≤ S.roster.card := by
  obtain ⟨ht, hv, _, hc, he⟩ := IntervalProgram.queryAgents_spec oracle
    (fun i => IntervalProgram.evalPrefix i S.interval.2.1)
    (fun i v _ => v = (profile i).value 0 S.interval.2.1) 0 1 (S.roster.sort (· ≤ ·))
    (fun g => BoundaryKnown g S.interval.2.1) (fun _ _ ht => ht.preservesKnown)
    (fun _ _ _ _ _ he => he) (fun i _ g hg => by
      obtain ⟨hT, hV, hC, hE⟩ := IntervalProgram.evalPrefix_spec profile oracle ho g i S.interval.2.1 hg
      exact ⟨hT, hV, hC.le, hE.le⟩) (fun _ => 0) h hb
  unfold readEndValues
  exact ⟨ht, fun i hi => hv i (by simpa using hi), by simpa using hc, by simpa using he⟩

def prepareRanks {n : ℕ} (S : Subsistence n) (share : ℝ) (batch : ℕ) :
    IntervalProgram n (Option (RankSetup n)) := by
  classical
  let shortlist := ((S.full.sort (· ≤ ·)).take (2 * batch + 1)).toFinset
  let low := batch
  let high := S.roster.card - batch
  let lowAmount := (S.roster.card - low : ℕ) * share
  let highAmount := (S.roster.card - high : ℕ) * share
  refine (readEndValues S).bind fun endValues =>
      (querySuffixMarks S.interval endValues highAmount shortlist).bind fun highMarks =>
        let order := orderByMark shortlist highMarks
        let retained := (order.take (batch + 1)).toFinset
        (querySuffixMarks S.interval endValues lowAmount retained).bind fun lowMarks =>
          let earlyOrder := orderByMark retained lowMarks
          match earlyOrder.getLast? with
          | none => .done none
          | some p =>
            let remaining := retained.erase p
            if h : remaining.Nonempty then
              let q := remaining.min' h
              (rowFromKnownMarks S low p q retained lowMarks endValues lowAmount).bind fun lo =>
                (rowFromKnownMarks S high p q shortlist highMarks endValues highAmount).bind fun hi =>
                  .done (some ⟨p, q, endValues, lo, hi⟩)
            else .done none

private theorem beforeCard_bound {n : ℕ} {S : Finset (Agent n)} {marks : Agent n → Point}
    {pivot : Agent n} {after : Finset (Agent n)} (hmem : pivot ∈ S)
    (hafter : after ⊆ S) (hp : pivot ∉ after)
    (hdis : Disjoint (beforeMark S marks pivot) after) :
    (beforeMark S marks pivot).card < S.card - after.card := by
  have hdis' : Disjoint (beforeMark S marks pivot) (insert pivot after) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst i
      exact notMem_beforeMark _ _ _ hi
    · exact Finset.disjoint_left.mp hdis hi h
  have hsub : beforeMark S marks pivot ∪ insert pivot after ⊆ S :=
    Finset.union_subset (beforeMark_sub _ _ _) (Finset.insert_subset hmem hafter)
  have hC := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis', Finset.card_insert_of_notMem hp] at hC
  omega

set_option maxHeartbeats 1000000 in
private theorem prepareRanks_spec {n : ℕ} (S : Subsistence n) (share : ℝ) (batch : ℕ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (hb : 1 ≤ batch) (hbatch : 2 * batch + 1 ≤ S.full.card)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n)) (hl : BoundaryKnown h S.interval.1)
    (hr : BoundaryKnown h S.interval.2.1) :
    let result := (prepareRanks S share batch).run oracle h
    ∃ setup : RankSetup n, result.1 = some setup ∧ PrefixTrace profile h result.2 ∧
      setup.p ∈ S.full ∧ setup.q ∈ S.full ∧ setup.p ≠ setup.q ∧
      (∀ i ∈ S.roster, setup.endValues i = (profile i).value 0 S.interval.2.1) ∧
      setup.low.Valid S share profile setup.p setup.q result.2 ∧
      setup.high.Valid S share profile setup.p setup.q result.2 ∧
      setup.low.index = batch ∧ setup.high.index = S.roster.card - batch ∧
      setup.low.label = false ∧ setup.high.label = true ∧
      AddedCuts h result.2 ≤ 3*batch+2 ∧ AddedEvals h result.2 ≤ 5*S.roster.card := by
  classical
  let ordered := S.full.sort (· ≤ ·)
  let shortlist := (ordered.take (2*batch+1)).toFinset
  have hshort : shortlist.card = 2*batch+1 :=
    takeFinset_card ordered _ (Finset.sort_nodup _ _) (by simpa [ordered] using hbatch)
  have hshortT : shortlist ⊆ S.full := by
    intro i hi
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hi)
    simpa [ordered] using hmem
  have hshortR : shortlist ⊆ S.roster := hshortT.trans Finset.subset_union_left
  have hk : 2*batch+1 ≤ S.roster.card :=
    hbatch.trans (Finset.card_le_card (Finset.subset_union_left : S.full ⊆ S.roster))
  let upper := S.roster.card - batch
  have hu : 1 ≤ upper := by dsimp [upper]; omega
  let lowAmount := (S.roster.card - batch : ℕ) * share
  let highAmount := (S.roster.card - upper : ℕ) * share
  have hab : S.interval.1 ≤ S.interval.2.1 := hS.2.2.2.1.1.trans hS.2.2.2.1.2
  obtain ⟨hLowPos, hLowAvail⟩ := suffixAmount S share profile hS batch hb
  obtain ⟨hHighPos, hHighAvail⟩ := suffixAmount S share profile hS upper hu
  let endRead := (readEndValues S).run oracle h
  let endValues := endRead.1
  obtain ⟨ht0, hend, hc0, he0⟩ := readEndValues_spec S profile oracle ho h hr
  let highCut := (querySuffixMarks S.interval endValues highAmount shortlist).run oracle endRead.2
  let highMarks := highCut.1
  obtain ⟨ht1, hHighMarks, hc1, he1⟩ := querySuffixMarks_spec S.interval endValues highAmount shortlist
    profile oracle ho endRead.2 (ht0.preservesKnown hl) (ht0.preservesKnown hr) hab hHighPos
    (fun i hi => hend i (hshortR hi)) (fun i hi => hHighAvail i (hshortR hi))
  have ht01 := ht0.trans ht1
  let highOrder := orderByMark shortlist highMarks
  let retained := (highOrder.take (batch+1)).toFinset
  let dropped := (highOrder.drop (batch+1)).toFinset
  have horder := orderByMark_spec shortlist highMarks
  have hOrderLen : highOrder.length = 2*batch+1 := horder.2.1.trans hshort
  have hretLen : retained.card = batch+1 := takeFinset_card highOrder _ horder.2.2.1 (by omega)
  have hdrLen : dropped.card = batch := by
    change (highOrder.drop (batch+1)).toFinset.card = batch
    rw [dropFinset_card highOrder _ horder.2.2.1, hOrderLen]
    omega
  have hretShort : retained ⊆ shortlist :=
    fun i hi => (horder.1 i).1 (List.mem_of_mem_take (List.mem_toFinset.mp hi))
  have hdrShort : dropped ⊆ shortlist :=
    fun i hi => (horder.1 i).1 (List.mem_of_mem_drop (List.mem_toFinset.mp hi))
  have hretR : retained ⊆ S.roster := hretShort.trans hshortR
  let lowCut := (querySuffixMarks S.interval endValues lowAmount retained).run oracle highCut.2
  let lowMarks := lowCut.1
  obtain ⟨ht2, hLowMarks, hc2, he2⟩ := querySuffixMarks_spec S.interval endValues lowAmount retained
    profile oracle ho highCut.2 (ht01.preservesKnown hl) (ht01.preservesKnown hr) hab hLowPos
    (fun i hi => hend i (hretR hi)) (fun i hi => hLowAvail i (hretR hi))
  have ht02 := ht01.trans ht2
  let lowOrder := orderByMark retained lowMarks
  have hlOrderLen : lowOrder.length = batch+1 :=
    (orderByMark_spec retained lowMarks).2.1.trans hretLen
  have hLast : ∃ p, lowOrder.getLast? = some p := by
    cases h : lowOrder.getLast? with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have hempty := List.getLast?_eq_none_iff.mp h
      simp [hempty] at hlOrderLen
  obtain ⟨p, hLast⟩ := hLast
  have hp : p ∈ retained := lastInOrder hLast
  let other := retained.erase p
  have hotherLen : other.card = batch := by
    change (retained.erase p).card = _
    rw [Finset.card_erase_of_mem hp, hretLen]
    omega
  have hother : other.Nonempty := Finset.card_pos.mp (by omega)
  let q := other.min' hother
  have hqother : q ∈ other := Finset.min'_mem _ _
  have hq : q ∈ retained := Finset.mem_of_mem_erase hqother
  have hne : p ≠ q := (Finset.mem_erase.mp hqother).1.symm
  let rLo := (rowFromKnownMarks S batch p q retained lowMarks endValues lowAmount).run oracle lowCut.2
  obtain ⟨ht3, hLoIdx, hLoValid, hc3, he3, hLoBefore⟩ :=
    rowFromKnownMarks_spec S share batch p q retained lowMarks endValues lowAmount profile oracle ho lowCut.2
      hp hq hretR rfl hLowPos hLowAvail hend hLowMarks
  let rHi := (rowFromKnownMarks S upper p q shortlist highMarks endValues highAmount).run oracle rLo.2
  obtain ⟨ht4, hHiIdx, hHiValid, hc4, he4, hHiBefore⟩ :=
    rowFromKnownMarks_spec S share upper p q shortlist highMarks endValues highAmount profile oracle ho rLo.2
      (hretShort hp) (hretShort hq) hshortR rfl hHighPos hHighAvail hend
      (fun i hi => ⟨(hHighMarks i hi).1, (hHighMarks i hi).2.1,
        (ht2.trans ht3).preservesKnown (hHighMarks i hi).2.2⟩)
  have hloNeg : rLo.1.label = false := by
    have hbBefore : other ⊆ rLo.1.firstBefore := fun i hi =>
      (hLoBefore i (Finset.mem_of_mem_erase hi)).1.mpr (orderBeforeLast hLast hi)
    have hc := Finset.card_le_card hbBefore
    unfold RankedRow.label
    simp only [decide_eq_false_iff_not]
    have hIdx : rLo.1.index = batch := hLoIdx
    omega
  have hhiPos : rHi.1.label = true := by
    obtain ⟨_, _, witness, _, _, hP, hQ, _⟩ := hHiValid
    have hAfter (i : Agent n) (hi : i ∈ retained) (A : Finset (Agent n))
        (hA : A = beforeMark S.roster witness i)
        (hCompare : ∀ j ∈ shortlist, j ∈ A ↔ markRank j (highMarks j) < markRank i (highMarks i)) :
        A.card < upper := by
      have hiDr : i ∉ dropped := fun hi' => (orderBeforeAfter (batch+1) hi hi').false
      have hd : Disjoint (beforeMark S.roster witness i) dropped := by
        apply Finset.disjoint_left.mpr
        intro j hja hjd
        have ha : j ∈ A := hA.symm ▸ hja
        have hp := (hCompare j (hdrShort hjd)).1 ha
        exact hp.asymm (orderBeforeAfter (batch+1) hi hjd)
      have H := beforeCard_bound (hretR hi) (hdrShort.trans hshortR) hiDr hd
      simpa [hA, hdrLen, upper] using H
    have hP' := hAfter p hp rHi.1.firstBefore hP.symm (fun j hj => (hHiBefore j hj).1)
    have hQ' := hAfter q hq rHi.1.secondBefore hQ.symm (fun j hj => (hHiBefore j hj).2)
    have hidx : rHi.1.index = upper := hHiIdx
    unfold RankedRow.label
    rw [hidx]
    exact decide_eq_true ⟨hP', hQ'⟩
  let setup : RankSetup n := ⟨p,q,endValues,rLo.1,rHi.1⟩
  have hresult : (prepareRanks S share batch).run oracle h = (some setup, rHi.2) := by
    simp only [prepareRanks, IntervalProgram.run_bind]
    change (match lowOrder.getLast? with
      | none => IntervalProgram.done none
      | some i =>
        let other := retained.erase i
        if h : other.Nonempty then
          let q := other.min' h
          (rowFromKnownMarks S batch i q retained lowMarks endValues lowAmount).bind fun lo =>
          (rowFromKnownMarks S upper i q shortlist highMarks endValues highAmount).bind fun hi =>
            IntervalProgram.done (some (⟨i,q,endValues,lo,hi⟩ : RankSetup n))
        else IntervalProgram.done none).run oracle lowCut.2 = _
    rw [hLast]
    dsimp only
    have hn : (retained.erase p).Nonempty := hother
    rw [dite_eq_left hn]
    simp only [IntervalProgram.run_bind, IntervalProgram.run]
    rfl
  dsimp only
  rw [hresult]
  have ht03 := ht02.trans ht3
  refine ⟨setup, rfl, ht03.trans ht4, hshortT (hretShort hp), hshortT (hretShort hq), hne, hend,
    hLoValid.preserve ht4, hHiValid, hLoIdx, hHiIdx, hloNeg, hhiPos, ?_, ?_⟩
  · rw [ht03.addedCuts_trans ht4, ht02.addedCuts_trans ht3, ht01.addedCuts_trans ht2,
      ht0.addedCuts_trans ht1]
    change AddedCuts h endRead.2 + AddedCuts endRead.2 highCut.2 + AddedCuts highCut.2 lowCut.2 +
      AddedCuts lowCut.2 rLo.2 + AddedCuts rLo.2 rHi.2 ≤ 3*batch+2
    change AddedCuts h endRead.2 = 0 at hc0
    change AddedCuts endRead.2 highCut.2 ≤ shortlist.card at hc1
    change AddedCuts highCut.2 lowCut.2 ≤ retained.card at hc2
    change AddedCuts lowCut.2 rLo.2 = 0 at hc3
    change AddedCuts rLo.2 rHi.2 = 0 at hc4
    omega
  · rw [ht03.addedEvals_trans ht4, ht02.addedEvals_trans ht3, ht01.addedEvals_trans ht2,
      ht0.addedEvals_trans ht1]
    change AddedEvals h endRead.2 + AddedEvals endRead.2 highCut.2 + AddedEvals highCut.2 lowCut.2 +
      AddedEvals lowCut.2 rLo.2 + AddedEvals rLo.2 rHi.2 ≤ 5*S.roster.card
    change AddedEvals h endRead.2 ≤ S.roster.card at he0
    change AddedEvals endRead.2 highCut.2 = 0 at he1
    change AddedEvals highCut.2 lowCut.2 = 0 at he2
    change AddedEvals lowCut.2 rLo.2 ≤ 2*S.roster.card at he3
    change AddedEvals rLo.2 rHi.2 ≤ 2*S.roster.card at he4
    omega

def splitSubsistence {n : ℕ} (S : Subsistence n) (share : ℝ) (batch : ℕ) :
    IntervalProgram n (Subsistence n × Subsistence n) :=
  (prepareRanks S share batch).bind fun
    | none => .done (S, S)
    | some setup =>
      (bracketRows (queryRankedRow S share setup.endValues setup.p setup.q)
        batch (S.roster.card - batch) (Nat.clog 2 S.roster.card + 1) 1 setup.low setup.high).bind
          fun (l,r) => .done (splitFromRows S setup.p setup.q l r)

theorem splitSubsistence_spec {n : ℕ} (S : Subsistence n) (share : ℝ) (batch : ℕ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (hb : 1 ≤ batch) (hbatch : 2 * batch + 1 ≤ S.full.card)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    let result := (splitSubsistence S share batch).run oracle h
    let left := result.1.1
    let right := result.1.2
    let s := min left.roster.card right.roster.card
    PrefixTrace profile h result.2 ∧ left.Valid profile share ∧ right.Valid profile share ∧
      Disjoint left.roster right.roster ∧ left.roster ∪ right.roster = S.roster ∧
      Disjoint left.interval.points right.interval.points ∧
      left.interval.points ∪ right.interval.points = S.interval.points ∧
      batch ≤ s ∧ AddedCuts h result.2 ≤ 3 * batch + 6 * Nat.clog 2 (s + 1) + 18 ∧
      AddedEvals h result.2 ≤ 50 * S.roster.card * (Nat.clog 2 (batch + 1) + Nat.clog 2 (s + 1)) ∧
      BoundaryKnown result.2 left.interval.1 ∧ BoundaryKnown result.2 left.interval.2.1 ∧
      BoundaryKnown result.2 right.interval.1 ∧ BoundaryKnown result.2 right.interval.2.1 ∧
      BoundaryKnown result.2 left.separator ∧ BoundaryKnown result.2 right.separator := by
  let prepared := (prepareRanks S share batch).run oracle h
  obtain ⟨setup, hprepare, ht0, hp, hq, hne, hend, hlo, hhi, hloIdx, hhiIdx,
    hneg, hpos, hc0, he0⟩ := prepareRanks_spec S share batch profile hS hb hbatch oracle ho h hl hr
  let k := S.roster.card
  have hsize : 2*batch+1 ≤ k := hbatch.trans
    (Finset.card_le_card (Finset.subset_union_left : S.full ⊆ S.roster))
  let query := queryRankedRow S share setup.endValues setup.p setup.q
  let result := (bracketRows query batch (k-batch) (Nat.clog 2 k+1) 1 setup.low setup.high).run
    oracle prepared.2
  have hQuery (j : ℕ) (hj : batch ≤ j) (_ : j ≤ k-batch)
      (g : RobertsonWebb.History (Agent n)) (hl' : BoundaryKnown g S.interval.1)
      (hr' : BoundaryKnown g S.interval.2.1) :
      let out := (query j).run oracle g
      PrefixTrace profile g out.2 ∧ out.1.index = j ∧
        out.1.Valid S share profile setup.p setup.q out.2 ∧ AddedCuts g out.2 ≤ 2 ∧
        AddedEvals g out.2 ≤ 2 * k :=
    queryRankedRow_spec S share setup.endValues setup.p setup.q j profile hS oracle ho g hl' hr'
      (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hq) (hb.trans hj) hend
  have horder : setup.low.index < setup.high.index := by change setup.high.index = k - batch at hhiIdx; omega
  have hfuel : k ≤ 2^0 * 2^(Nat.clog 2 k+1) := by
    simpa [pow_succ] using (Nat.le_pow_clog (by decide : 1 < 2) k).trans
      (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
  obtain ⟨ht1, hvLo, hvHi, hLoNeg, hHiPos, hLoBound, hHiBound, hAdj, hc1, he1⟩ :=
    bracketRows_spec S share profile setup.p setup.q batch query oracle hQuery (Nat.clog 2 k+1) 0
      setup.low setup.high prepared.2 (ht0.preservesKnown hl) (ht0.preservesKnown hr) hlo hhi hneg hpos
      (by simpa using hloIdx) (by simpa using hhiIdx) horder hfuel
  let j := result.1.1.index
  have hj : batch ≤ j := by change setup.low.index ≤ j at hLoBound; omega
  have hj' : j + 1 ≤ k - batch := by
    change result.1.2.index ≤ setup.high.index at hHiBound
    change result.1.2.index = j + 1 at hAdj
    omega
  have ht := ht0.trans ht1
  let pair := splitFromRows S setup.p setup.q result.1.1 result.1.2
  obtain ⟨hL, hR, hdis, hun, hLcard, hRcard, hsep, hcover, hlL, hrL, hlR, hrR, hSL, hSR⟩ :=
    splitFromRows_spec S share profile hS setup.p setup.q hp hq hne result.1.1 result.1.2 result.2
      hvLo hvHi hLoNeg hHiPos (hb.trans hj) (by omega) hAdj
      (ht.preservesKnown hl) (ht.preservesKnown hr) (ht.preservesKnown hw)
  let s := min j (k-j)
  have hs : batch ≤ s := Nat.le_min.mpr ⟨hj, by omega⟩
  have hrsize : min pair.1.roster.card pair.2.roster.card = s := by
    change pair.1.roster.card = j at hLcard
    change pair.2.roster.card = k - j at hRcard
    rw [hLcard, hRcard]
  have hresult : (splitSubsistence S share batch).run oracle h = (pair, result.2) := by
    simp only [splitSubsistence, IntervalProgram.run_bind, hprepare, IntervalProgram.run]
    rfl
  dsimp only
  rw [hresult]
  refine ⟨ht, hL, hR, hdis, hun, hsep, hcover, ?_, ?_, ?_, hlL, hrL, hlR, hrR, hSL, hSR⟩
  · simpa [hrsize] using hs
  · change AddedCuts h result.2 ≤ 3*batch + 6*Nat.clog 2 (min pair.1.roster.card pair.2.roster.card+1) + 18
    have hsum : AddedCuts h result.2 = AddedCuts h prepared.2 + AddedCuts prepared.2 result.2 :=
      ht0.addedCuts_trans ht1
    rw [hsum, hrsize]
    change AddedCuts prepared.2 result.2 + 4*0 ≤ 6*Nat.clog 2 (s+1)+6 at hc1
    change AddedCuts h prepared.2 ≤ 3*batch+2 at hc0
    change AddedCuts h prepared.2 + AddedCuts prepared.2 result.2 ≤ 3*batch+6*Nat.clog 2 (s+1)+18
    omega
  · change AddedEvals h result.2 ≤ 50*k*(Nat.clog 2 (batch+1)+
      Nat.clog 2 (min pair.1.roster.card pair.2.roster.card+1))
    have hsum : AddedEvals h result.2 = AddedEvals h prepared.2 + AddedEvals prepared.2 result.2 :=
      ht0.addedEvals_trans ht1
    rw [hsum, hrsize]
    change AddedEvals prepared.2 result.2 + 4*k*0 ≤ 2*k*(3*Nat.clog 2 (s+1)+3) at he1
    have hclog : 1 ≤ Nat.clog 2 (batch+1) := by
      have h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2) (x := batch+1) (y := 0))
      norm_num at h
      omega
    change AddedEvals h prepared.2 ≤ 5*k at he0
    change AddedEvals h prepared.2 + AddedEvals prepared.2 result.2 ≤
      50*k*(Nat.clog 2 (batch+1)+Nat.clog 2 (s+1))
    nlinarith [Nat.mul_le_mul_left k hclog]

def lateEarlyOn {n : ℕ} (share : ℝ) : ℕ → Subsistence n → IntervalProgram n (Division n)
  | 0, _ => .done ⟨0, Fin.elim0⟩
  | fuel + 1, S =>
    if h : S.roster.Nonempty then
      if S.roster.card = 1 then
        .done (LocalDivision.singleton (S.roster.min' h) S.interval)
      else if 3 ≤ S.full.card then
        (splitSubsistence S share 1).bind fun (left, right) =>
          (lateEarlyOn share fuel left).bind fun a =>
            (lateEarlyOn share fuel right).bind fun b =>
              .done (Concatenation.append a b)
      else
        (allocatePrefix S share).bind fun
          | none => .done ⟨0, Fin.elim0⟩
          | some (i, I, rest) => (lateEarlyOn share fuel rest).bind fun b =>
            .done (Concatenation.append (LocalDivision.singleton i I) b)
    else .done ⟨0, Fin.elim0⟩

def lateEarly {n : ℕ} (S : Subsistence n) (share : ℝ) : IntervalProgram n (Division n) :=
  lateEarlyOn share S.roster.card S

private theorem clog_add_le (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Nat.clog 2 (min p q + 1) + Nat.clog 2 (p + q) ≤
      Nat.clog 2 p + Nat.clog 2 q + 2 := by
  wlog hpq : p ≤ q generalizing p q
  · simpa [min_comm, add_comm, add_left_comm] using this q p hq hp (by omega)
  rw [min_eq_left hpq]
  have h₁ := Nat.le_pow_clog (by decide : 1 < 2) p
  have h₂ := Nat.le_pow_clog (by decide : 1 < 2) q
  have hp' : Nat.clog 2 (p + 1) ≤ Nat.clog 2 p + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [pow_succ]
    omega
  have hsum : Nat.clog 2 (p + q) ≤ Nat.clog 2 q + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [pow_succ]
    omega
  omega

private theorem clog_succ_le (s : ℕ) : Nat.clog 2 (s + 1) ≤ s := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

private theorem split_cost_combine (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (over left right : ℕ)
    (ho : over ≤ 21 + 6 * Nat.clog 2 (min p q + 1))
    (hl : left + 6 * Nat.clog 2 p ≤ 33 * (p - 1))
    (hr : right + 6 * Nat.clog 2 q ≤ 33 * (q - 1)) :
    over + left + right + 6 * Nat.clog 2 (p + q) ≤ 33 * (p + q - 1) := by
  have := clog_add_le p q hp hq
  omega

private theorem split_evals_combine (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (over left right : ℕ)
    (ho : over ≤ 50 * (p + q) * (1 + Nat.clog 2 (min p q + 1)))
    (hl : left ≤ 100 * p ^ 2) (hr : right ≤ 100 * q ^ 2) :
    over + left + right ≤ 100 * (p + q) ^ 2 := by
  have hlog : 1 + Nat.clog 2 (min p q + 1) ≤ 2 * min p q := by
    have := clog_succ_le (min p q)
    have := Nat.le_min.mpr ⟨hp, hq⟩
    omega
  have ht : over ≤ 100 * (p + q) * min p q := by
    refine ho.trans ((Nat.mul_le_mul_left (50 * (p + q)) hlog).trans_eq ?_)
    ring
  have hpq : (p + q) * min p q ≤ 2 * p * q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h]
      nlinarith [Nat.mul_le_mul_right p h]
    · rw [min_eq_right h]
      nlinarith [Nat.mul_le_mul_right q h]
  have htwo : over ≤ 200 * p * q := by
    calc
      over ≤ 100 * (p + q) * min p q := ht
      _ = 100 * ((p + q) * min p q) := by ring
      _ ≤ 100 * (2 * p * q) := Nat.mul_le_mul_left 100 hpq
      _ = 200 * p * q := by ring
  nlinarith

def DivisionKnown {n : ℕ} (D : Division n) (h : RobertsonWebb.History (Agent n)) : Prop :=
  ∀ j : Fin D.1, BoundaryKnown h (D.2 j).2.1 ∧ BoundaryKnown h (D.2 j).2.2.1

def MeetsShare {n : ℕ} (profile : RobertsonWebb.Profile (Agent n)) (share : ℝ)
    (r : Finset (Agent n)) (D : Division n) : Prop :=
  ∀ i ∈ r, share ≤ (profile i).toCakeMeasure.measure.real (D.piece i)

theorem singleton_meets {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {share : ℝ} {i : Agent n} {I : Interval}
    (hval : share ≤ (profile i).value I.1 I.2.1) :
    MeetsShare profile share {i} (LocalDivision.singleton i I) := by
  intro j hj
  have he : j = i := Finset.mem_singleton.mp hj
  subst j
  rw [LocalDivision.singleton_piece, ite_eq_left rfl]
  rw [Valuation.value_coe_eq_eval] at hval
  simpa only [← Fallback.spanMass_eq_eval] using hval

theorem append_meets {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {share : ℝ} {r s : Finset (Agent n)} {I J : Interval} {D E : Division n}
    (hd : Disjoint r s) (hD : LocalDivision r I D) (hE : LocalDivision s J E)
    (hmD : MeetsShare profile share r D) (hmE : MeetsShare profile share s E) :
    MeetsShare profile share (r ∪ s) (Concatenation.append D E) := by
  intro i hi
  rw [LocalDivision.append_piece]
  rcases Finset.mem_union.mp hi with hi | hi
  · rw [LocalDivision.piece_empty_off_roster hE (Finset.disjoint_left.mp hd hi), union_empty]
    exact hmD i hi
  · rw [LocalDivision.piece_empty_off_roster hD (Finset.disjoint_right.mp hd hi), empty_union]
    exact hmE i hi

theorem append_known {n : ℕ} {profile : RobertsonWebb.Profile (Agent n)}
    {g h : RobertsonWebb.History (Agent n)} {D E : Division n} (ht : PrefixTrace profile g h)
    (hl : DivisionKnown D g) (hr : DivisionKnown E h) : DivisionKnown (Concatenation.append D E) h := by
  intro j
  change Fin (D.1 + E.1) at j
  induction j using Fin.addCases with
  | left r =>
    exact ⟨by simpa [Concatenation.append] using ht.preservesKnown (hl r).1,
      by simpa [Concatenation.append] using ht.preservesKnown (hl r).2⟩
  | right r => simpa [Concatenation.append] using hr r

private theorem lateEarlyOn_spec {n : ℕ} (fuel : ℕ) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (S : Subsistence n) (hS : S.Valid profile share)
    (hdepth : S.roster.card ≤ fuel) (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    let result := (lateEarlyOn share fuel S).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision S.roster S.interval result.1 ∧
      MeetsShare profile share S.roster result.1 ∧ DivisionKnown result.1 result.2 ∧
      AddedCuts h result.2 + 6 * Nat.clog 2 S.roster.card ≤ 33 * (S.roster.card - 1) ∧
      AddedEvals h result.2 ≤ 100 * S.roster.card ^ 2 := by
  have hn (T : Subsistence n) (hT : T.Valid profile share) : T.roster.Nonempty :=
    hT.2.1.mono Finset.subset_union_left
  induction fuel generalizing S h with
  | zero => have := Finset.card_pos.mpr (hn S hS); omega
  | succ f ih =>
    have hnS := hn S hS
    simp only [lateEarlyOn, dite_eq_left hnS]
    by_cases hsolo : S.roster.card = 1
    · rw [ite_eq_left hsolo]
      dsimp only [IntervalProgram.run]
      let i := S.roster.min' hnS
      have hi : i ∈ S.roster := Finset.min'_mem _ _
      have he : S.roster = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, (fun j hj => Finset.card_le_one.mp hsolo.le j hj i hi)⟩
      have hiFull : i ∈ S.full := by
        obtain ⟨j, hj⟩ := hS.2.1
        have he' : j = i := Finset.card_le_one.mp hsolo.le j (Finset.mem_union_left _ hj) i hi
        rwa [← he']
      have hm := (hS.2.2.2.2.1 i hiFull).1
      rw [hsolo, Nat.cast_one, one_mul] at hm
      refine ⟨.nil _, ?_, ?_, fun _ => ⟨hl, hr⟩, ?_, ?_⟩
      · change LocalDivision S.roster S.interval (LocalDivision.singleton i S.interval)
        rw [he]
        exact LocalDivision.singleton_spec i S.interval
      · change MeetsShare profile share S.roster (LocalDivision.singleton i S.interval)
        rw [he]
        exact singleton_meets hm
      · simp [AddedCuts, hsolo]
      · simp [AddedEvals]
    · rw [ite_eq_right hsolo]
      have hk : 2 ≤ S.roster.card := by have := Finset.card_pos.mpr hnS; omega
      by_cases hb : 3 ≤ S.full.card
      · simp only [ite_eq_left hb, IntervalProgram.run_bind, IntervalProgram.run]
        let split := (splitSubsistence S share 1).run oracle h
        obtain ⟨htrace, hL, hR, hdis, hunion, hsep, hcover, hs, hc, he,
          hlL, hrL, hlR, hrR, hsL, hsR⟩ :=
          splitSubsistence_spec S share 1 profile hS (by decide) (by simpa using hb) oracle ho h hl hr hw
        let left := split.1.1
        let right := split.1.2
        have hls := Finset.card_pos.mpr (hn left hL)
        have hrs := Finset.card_pos.mpr (hn right hR)
        have hsum : left.roster.card + right.roster.card = S.roster.card := by
          change Disjoint left.roster right.roster at hdis
          rw [← Finset.card_union_of_disjoint hdis, hunion]
        let a := (lateEarlyOn share f left).run oracle split.2
        obtain ⟨htA, ha, hmA, hkA, hcA, heA⟩ := ih left hL (by omega) split.2 hlL hrL hsL
        let b := (lateEarlyOn share f right).run oracle a.2
        have ht := htrace.trans htA
        obtain ⟨htB, hb, hmB, hkB, hcB, heB⟩ := ih right hR (by omega) a.2
          (htA.preservesKnown hlR) (htA.preservesKnown hrR) (htA.preservesKnown hsR)
        change PrefixTrace profile h b.2 ∧ LocalDivision S.roster S.interval (Concatenation.append a.1 b.1) ∧
          MeetsShare profile share S.roster (Concatenation.append a.1 b.1) ∧
          DivisionKnown (Concatenation.append a.1 b.1) b.2 ∧
          AddedCuts h b.2 + 6 * Nat.clog 2 S.roster.card ≤ 33 * (S.roster.card - 1) ∧
          AddedEvals h b.2 ≤ 100 * S.roster.card ^ 2
        refine ⟨ht.trans htB, hunion ▸ ha.append hb hdis hsep hcover,
          hunion ▸ append_meets hdis ha hb hmA hmB, append_known htB hkA hkB, ?_, ?_⟩
        · rw [PrefixTrace.addedCuts_trans ht htB, PrefixTrace.addedCuts_trans htrace htA, ← hsum]
          apply split_cost_combine _ _ hls hrs _ _ _ _ hcA hcB
          change AddedCuts h split.2 ≤ 3 + 6 *
            Nat.clog 2 (min left.roster.card right.roster.card + 1) + 18 at hc
          change AddedCuts h split.2 ≤ 21 + 6 *
            Nat.clog 2 (min left.roster.card right.roster.card + 1)
          omega
        · rw [PrefixTrace.addedEvals_trans ht htB, PrefixTrace.addedEvals_trans htrace htA, ← hsum]
          apply split_evals_combine _ _ hls hrs _ _ _ _ heA heB
          change AddedEvals h split.2 ≤ 50 * S.roster.card * (Nat.clog 2 2 +
            Nat.clog 2 (min left.roster.card right.roster.card + 1)) at he
          rwa [hsum, ← show Nat.clog 2 2 = 1 by decide]
      · rw [ite_eq_right hb, IntervalProgram.run_bind]
        let allocated := (allocatePrefix S share).run oracle h
        obtain ⟨i, I, rest, hout, htrace, hi, hroster, hrestT, hsep, hcover,
          hval, hrest, hlI, hrI, hlR, hrR, hsR, hc, he⟩ :=
          allocatePrefix_spec S share profile hS hk oracle ho h hl hr hw
        have hiR : i ∈ S.roster := Finset.mem_union_left _ hi
        have hrest_card : rest.roster.card = S.roster.card - 1 := by
          rw [hroster, Finset.card_erase_of_mem hiR]
        have hdis : Disjoint ({i} : Finset (Agent n)) rest.roster := by
          rw [hroster]
          simp
        have hsum : ({i} : Finset (Agent n)) ∪ rest.roster = S.roster := by
          rw [hroster, Finset.singleton_union]
          exact Finset.insert_erase hiR
        let b := (lateEarlyOn share f rest).run oracle allocated.2
        obtain ⟨htB, hb', hmB, hkB, hcB, heB⟩ :=
          ih rest hrest (by omega) allocated.2 hlR hrR hsR
        have ha := LocalDivision.singleton_spec i I
        rw [hout]
        simp only [IntervalProgram.run_bind, IntervalProgram.run]
        refine ⟨htrace.trans htB, hsum ▸ ha.append hb' hdis hsep hcover,
          hsum ▸ append_meets hdis ha hb' (singleton_meets hval) hmB,
          append_known htB (fun _ => ⟨hlI, hrI⟩) hkB, ?_, ?_⟩
        · rw [PrefixTrace.addedCuts_trans htrace htB]
          change AddedCuts h allocated.2 + AddedCuts allocated.2 b.2 +
            6 * Nat.clog 2 S.roster.card ≤ 33 * (S.roster.card - 1)
          change AddedCuts h allocated.2 ≤ S.full.card at hc
          change AddedCuts allocated.2 b.2 + 6 * Nat.clog 2 rest.roster.card ≤ _ at hcB
          have hclog : Nat.clog 2 S.roster.card ≤ Nat.clog 2 rest.roster.card + 1 := by
            have := clog_add_le 1 rest.roster.card (by decide) (by omega)
            have heq : 1 + rest.roster.card = S.roster.card := by omega
            rw [heq] at this
            rw [show min 1 rest.roster.card = 1 by omega,
              show Nat.clog 2 (1 + 1) = 1 by decide, show Nat.clog 2 1 = 0 by decide] at this
            omega
          omega
        · rw [PrefixTrace.addedEvals_trans htrace htB]
          change AddedEvals h allocated.2 + AddedEvals allocated.2 b.2 ≤ 100 * S.roster.card ^ 2
          change AddedEvals h allocated.2 ≤ S.full.card at he
          change AddedEvals allocated.2 b.2 ≤ _ at heB
          have hle : S.full.card ≤ S.roster.card := Finset.card_le_card Finset.subset_union_left
          have heq : S.roster.card = rest.roster.card + 1 := by omega
          rw [heq] at hle ⊢
          nlinarith

/-- Correctness and separate query budgets, parameterized by absolute share. -/
theorem lateEarly_bound {n : ℕ} (S : Subsistence n) (share : ℝ)
    (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (h : RobertsonWebb.History (Agent n))
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
    (hw : BoundaryKnown h S.separator) :
    let result := (lateEarly S share).run oracle h
    PrefixTrace profile h result.2 ∧ LocalDivision S.roster S.interval result.1 ∧
      MeetsShare profile share S.roster result.1 ∧ DivisionKnown result.1 result.2 ∧
      AddedCuts h result.2 ≤ 33 * (S.roster.card - 1) ∧
      AddedEvals h result.2 ≤ 100 * S.roster.card ^ 2 := by
  obtain ⟨ht, hd, hm, hk, hc, he⟩ :=
    lateEarlyOn_spec S.roster.card share profile oracle ho S hS le_rfl h hl hr hw
  unfold lateEarly
  exact ⟨ht, hd, hm, hk, by omega, he⟩

theorem lateEarly_spec :
    ∃ E : ℕ, ∀ {n : ℕ} (S : Subsistence n) (share : ℝ)
      (profile : RobertsonWebb.Profile (Agent n)) (hS : S.Valid profile share)
      (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile) (h : RobertsonWebb.History (Agent n))
      (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1)
      (hw : BoundaryKnown h S.separator),
      let result := (lateEarly S share).run oracle h
      PrefixTrace profile h result.2 ∧ LocalDivision S.roster S.interval result.1 ∧
      (∀ i ∈ S.roster, share ≤ (profile i).toCakeMeasure.measure.real (result.1.piece i)) ∧
      (∀ j : Fin result.1.1, BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      AddedCuts h result.2 ≤ 33 * (S.roster.card - 1) ∧
      AddedEvals h result.2 ≤ E * S.roster.card ^ 2 := by
  refine ⟨100, ?_⟩
  intro n S share profile hS oracle ho h hl hr hw
  exact lateEarly_bound S share profile hS oracle ho h hl hr hw

end FairDivision.Cake.LateEarly
