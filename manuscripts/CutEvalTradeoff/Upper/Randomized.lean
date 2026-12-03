import CutEvalTradeoff.Statements
import FairDivision.Cake.Algorithms.LateEarlyMeasurable
import FairDivision.Cake.Probability.RandomizedSelection
import CutEvalTradeoff.Upper.MeasurableCopies
import CutEvalTradeoff.Upper.MeasurableIntervalProgram
import FairDivision.Cake.Algorithms.EvenPazInterval

/-! Capped per-node randomized selection and the full pathwise cut budget. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set
open FairDivision.Cake.LateEarly
open scoped ENNReal

/-- One balanced division node, with boundaries supplied by previous cuts. -/
structure SelectionNode (n : ℕ) where
  roster : Finset (Agent n)
  interval : Interval

def readPrefixValues {n : ℕ} (r : Finset (Agent n)) (x : Point) :
    IntervalProgram n (Agent n → ℝ) :=
  IntervalProgram.queryAgents (fun i => IntervalProgram.evalPrefix i x) r.sort (fun _ => 0)

/-- Whether the mark is strictly earlier in the order of marks, with agent
labels used as the deterministic tie rule. -/
def comesBefore {n : ℕ} (target observed : Agent n → ℝ) (pivot i : Agent n) : Prop :=
  target i < observed i ∨ target i = observed i ∧ i < pivot

instance {n : ℕ} (t v : Agent n → ℝ) (p i : Agent n) : Decidable (comesBefore t v p i) :=
  Classical.propDecidable _

def belowAt {n : ℕ} (r : Finset (Agent n)) (target observed : Agent n → ℝ)
    (pivot : Agent n) : Finset (Agent n) :=
  r.filter (fun i => comesBefore target observed pivot i)

/-- Select the target mark using at most the given number of pivot cuts. -/
def quickSelect {n : ℕ} (target : Agent n → ℝ) (drawAt : ℕ → Point) :
    ℕ → Finset (Agent n) → ℕ → ℕ → IntervalProgram n (Option (Agent n × Point))
  | 0, _, _, _ => .done none
  | fuel+1, pool, desired, trial =>
    if nonempty : pool.Nonempty then
      let pivot := UniformChoice.draw pool nonempty (drawAt trial)
      (IntervalProgram.cutPrefix pivot (target pivot)).bind fun
        | none => .done none
        | some x =>
          (readPrefixValues pool x).bind fun values =>
            let below := belowAt pool target values pivot
            let rank := below.card + 1
            if rank < desired then
              quickSelect target drawAt fuel ((pool.erase pivot) \ below) (desired-rank) (trial+1)
            else if desired < rank then
              quickSelect target drawAt fuel below desired (trial+1)
            else .done (some (pivot,x))
    else .done none

def nodeTargets {n : ℕ} (count : ℕ) (left right : Agent n → ℝ) : Agent n → ℝ :=
  fun i => left i + ((count / 2 : ℕ) : ℝ)/(count : ℝ) * (right i - left i)

def nodeFallback {n : ℕ} (node : SelectionNode n) : IntervalProgram n (Division n) :=
  lateEarly ⟨node.interval, node.interval.2.1, node.roster, ∅⟩ (1/(n : ℝ))

def drawIndex (_n _node trial : ℕ) : ℕ := trial

def terminalNode {n : ℕ} (node : SelectionNode n) : Division n :=
  if h : node.roster.Nonempty then LocalDivision.singleton (node.roster.min' h) node.interval
  else ⟨0, Fin.elim0⟩

/-- Recursively select one balanced split per group, switching the whole current
group to Late–Early if its local pivot allowance runs out. -/
def cappedAllocation {n : ℕ} (tape : Seed) :
    ℕ → ℕ → SelectionNode n → IntervalProgram n (Division n)
  | 0, _, S => .done (terminalNode S)
  | fuel+1, node, S =>
    if S.roster.card ≤ 1 then .done (terminalNode S)
    else
      (readPrefixValues S.roster S.interval.1).bind fun left =>
        (readPrefixValues S.roster S.interval.2.1).bind fun right =>
          let targets := nodeTargets S.roster.card left right
          (quickSelect targets (fun trial => tape (drawIndex n node trial))
                (selectionCap S.roster.card) S.roster (S.roster.card / 2) 0).bind fun
            | none => nodeFallback S
            | some (pivot,x) =>
              (readPrefixValues S.roster x).bind fun values =>
                let leftGroup := insert pivot (belowAt S.roster targets values pivot)
                let I := Fallback.splitInterval S.interval x
                (cappedAllocation tape fuel (2*node) ⟨leftGroup,I.1⟩).bind fun D =>
                  (cappedAllocation tape fuel (2*node+1) ⟨S.roster \ leftGroup,I.2⟩).bind fun E =>
                    .done (Concatenation.append D E)

/-- Each node uses the same fixed tape. Trials within a node are fresh and
all visited node costs are bounded by their unconditional fixed-tree charge. -/
def tapeSize (n : ℕ) : ℕ := selectionCap n

def cappedTree {n : ℕ} (tape : Fin (tapeSize n) → Point) : IntervalProgram n (Division n) :=
  cappedAllocation (fun j => if hj : j < tapeSize n then tape ⟨j,hj⟩ else 0)
    (Nat.clog 2 n) 1 ⟨Finset.univ,(0,1,true,true)⟩

/-- A helper for the summed, pathwise cap potential on a balanced recursion. -/
theorem childCap_balance (k : ℕ) (hk : 2 ≤ k) :
    2 * selectionCap k ≤ selectionCap (k/2) + selectionCap (k-k/2) + 48 := by
  let p := k/2
  let q := k-p
  have hp : k ≤ 4*p := by dsimp [p]; omega
  have hq : k ≤ 4*q := by dsimp [p,q]; omega
  have hlog (j : ℕ) (hj : k ≤ 4*j) : Nat.clog 2 k ≤ Nat.clog 2 j + 2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    calc
      k ≤ 4*j := hj
      _ ≤ 4 * 2 ^ Nat.clog 2 j := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
      _ = 2 ^ (Nat.clog 2 j + 2) := by rw [pow_add]; norm_num; omega
  have hpLog := hlog p hp
  have hqLog := hlog q hq
  change 2 * (12 * Nat.clog 2 k) ≤ 12 * Nat.clog 2 p + 12 * Nat.clog 2 q + 48
  omega

/-- The full-node fallback satisfies Late–Early's initial condition. -/
theorem nodeFallback_spec {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (hn : 0 < n) (hs : S.roster.Nonempty) (hinterval : S.interval.1 ≤ S.interval.2.1)
    (hshare : ∀ i ∈ S.roster, (S.roster.card : ℝ) * (1/(n : ℝ)) ≤
      (profile i).value S.interval.1 S.interval.2.1)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile) (h : DetHistory n)
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1) :
    let r := (nodeFallback S).run oracle h
    PrefixTrace profile h r.2 ∧ LocalDivision S.roster S.interval r.1 ∧
      MeetsShare profile (1/(n : ℝ)) S.roster r.1 ∧ DivisionKnown r.1 r.2 ∧
      AddedCuts h r.2 ≤ 33*(S.roster.card-1) ∧ AddedEvals h r.2 ≤ 100*S.roster.card^2 := by
  let entry : Subsistence n := ⟨S.interval, S.interval.2.1, S.roster, ∅⟩
  have he : entry.roster = S.roster := by simp [entry, Subsistence.roster]
  have hm : entry.Valid profile (1/(n : ℝ)) := by
    refine ⟨by positivity, hs, by simp [entry], ⟨hinterval,le_rfl⟩, ?_, by simp [entry]⟩
    intro i hi
    rw [he]
    refine ⟨hshare i hi, ?_⟩
    have hpos : (1:ℝ) ≤ S.roster.card := by exact_mod_cast Finset.card_pos.mpr hs
    exact (le_mul_of_one_le_left (by positivity) hpos).trans (hshare i hi)
  simpa [nodeFallback, entry, Subsistence.roster] using
    lateEarly_bound entry (1/(n : ℝ)) profile hm oracle ho h hl hr hr

theorem readPrefixValues_spec {n : ℕ} (r : Finset (Agent n)) (x : Point)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (h : DetHistory n) (hx : BoundaryKnown h x) :
    let result := (readPrefixValues r x).run oracle h
    PrefixTrace profile h result.2 ∧ AddedCuts h result.2 = 0 ∧
      AddedEvals h result.2 ≤ r.card ∧ ∀ i ∈ r, result.1 i = (profile i).value 0 x := by
  let query := fun i : Agent n => IntervalProgram.evalPrefix i x
  let check := fun (i : Agent n) (v : ℝ) (_ : DetHistory n) => v = (profile i).value 0 x
  obtain ⟨htrace, hvalue, _, hcuts, hevals⟩ :=
    IntervalProgram.queryAgents_spec oracle query check 0 1 r.sort (fun g => BoundaryKnown g x)
      (fun _ _ ht hk => ht.preservesKnown hk) (fun _ _ _ _ _ hv => hv)
      (fun i _ g hx' => by
        obtain ⟨hp,hv,hc,he⟩ := IntervalProgram.evalPrefix_spec profile oracle ho g i x hx'
        exact ⟨hp,hv,hc.le,he.le⟩) (fun _ => 0) h hx
  exact ⟨htrace, Nat.eq_zero_of_le_zero (by simpa [readPrefixValues, query] using hcuts),
    by simpa [readPrefixValues, query] using hevals,
    fun i hi => hvalue i (by simpa using hi)⟩

theorem hungry_strictPrefix {n : ℕ} (profile : NormalizedProfile n)
    (hungry : Hungry profile) (i : Agent n) :
    StrictMono (fun x : Point => (profile i).value 0 x) := by
  intro a b hab
  have halg := (profile i).value_add a.2.1 hab.le
  have hpos : 0 < (profile i).value a b := by
    rw [Valuation.value_coe_eq_eval]
    exact hungry i a b hab
  dsimp
  linarith

def orderedKey {n : ℕ} (marks : Agent n → Point) (i : Agent n) : Point ×ₗ Agent n :=
  toLex (marks i,i)

theorem orderedKey_injective {n : ℕ} (marks : Agent n → Point) :
    Function.Injective (orderedKey marks) := by
  intro a b h
  exact congrArg (fun p => (ofLex p).2) h

def strictLower {α κ : Type} [LinearOrder κ] (pool : Finset α) (key : α → κ) (pivot : α) :
    Finset α := pool.filter fun i => key i < key pivot

def relativeRank {α κ : Type} [LinearOrder κ] (pool : Finset α) (key : α → κ) (pivot : α) : ℕ :=
  (strictLower pool key pivot).card + 1

theorem belowAt_eq {n : ℕ} (pool : Finset (Agent n)) (target observed : Agent n → ℝ)
    (marks : Agent n → Point) (pivot : Agent n)
    (profile : NormalizedProfile n) (hungry : Hungry profile)
    (hmark : ∀ i ∈ pool, (profile i).value 0 (marks i) = target i)
    (hobs : ∀ i ∈ pool, observed i = (profile i).value 0 (marks pivot)) :
    belowAt pool target observed pivot = strictLower pool (orderedKey marks) pivot := by
  ext i
  simp only [belowAt, strictLower, Finset.mem_filter]
  refine and_congr_right fun hi => ?_
  rw [comesBefore, ← hmark i hi, hobs i hi]
  have hmono := hungry_strictPrefix profile hungry i
  rw [hmono.lt_iff_lt, hmono.injective.eq_iff]
  change _ ↔ Prod.Lex (· < ·) (· < ·) (marks i, i) (marks pivot, pivot)
  simp only [Prod.lex_iff]

theorem lower_subset {α κ : Type} [LinearOrder κ] (pool : Finset α)
    (key : α → κ) (pivot : α) : strictLower pool key pivot ⊆ pool :=
  Finset.filter_subset _ _

theorem relativeRank_lower {α κ : Type} [LinearOrder κ] {pool : Finset α}
    {key : α → κ} {pivot agent : α} (hi : agent ∈ strictLower pool key pivot) :
    relativeRank (strictLower pool key pivot) key agent = relativeRank pool key agent := by
  have hlt := (Finset.mem_filter.mp hi).2
  have heq : strictLower (strictLower pool key pivot) key agent = strictLower pool key agent := by
    ext i
    simp only [strictLower, Finset.mem_filter]
    exact ⟨fun ⟨⟨hp,_⟩, ha⟩ => ⟨hp,ha⟩, fun ⟨hp,ha⟩ => ⟨⟨hp,ha.trans hlt⟩,ha⟩⟩
  simp only [relativeRank, heq]

theorem relativeRank_upper {α κ : Type} [DecidableEq α] [LinearOrder κ] {pool : Finset α}
    {key : α → κ} (injective : Function.Injective key) {pivot agent : α} (hp : pivot ∈ pool)
    (hi : agent ∈ (pool.erase pivot) \ strictLower pool key pivot) :
    relativeRank pool key agent =
      relativeRank ((pool.erase pivot) \ strictLower pool key pivot) key agent +
        relativeRank pool key pivot := by
  have hpne := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1).1
  have hplt : key pivot < key agent := by
    have hnlt : ¬ key agent < key pivot := fun hh =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hi).1).2,hh⟩)
    exact lt_of_le_of_ne (le_of_not_gt hnlt) fun hh => hpne (injective hh.symm)
  let low := strictLower pool key pivot
  let high := strictLower ((pool.erase pivot) \ low) key agent
  have hd : Disjoint (insert pivot low) high := by
    refine Finset.disjoint_left.mpr fun i hiL hiR => ?_
    have hi' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hiR).1
    exact (Finset.mem_insert.mp hiL).elim
      (Finset.mem_erase.mp hi'.1).1 hi'.2
  have hunion : insert pivot low ∪ high = strictLower pool key agent := by
    ext i
    simp only [Finset.mem_union, Finset.mem_insert, high, low, strictLower,
      Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨hi, hlt⟩) | ⟨⟨⟨_,hi⟩,_⟩,hlt⟩)
      · exact ⟨hp,hplt⟩
      · exact ⟨hi,hlt.trans hplt⟩
      · exact ⟨hi,hlt⟩
    · rintro ⟨hi, hlt⟩
      by_cases he : i = pivot
      · exact Or.inl (Or.inl he)
      by_cases hb : key i < key pivot
      · exact Or.inl (Or.inr ⟨hi,hb⟩)
      · exact Or.inr ⟨⟨⟨he,hi⟩,fun h => hb h.2⟩,hlt⟩
  have hnot : pivot ∉ low := by simp [low, strictLower]
  have hcard := Finset.card_union_of_disjoint hd
  rw [hunion, Finset.card_insert_of_notMem hnot] at hcard
  change (strictLower pool key agent).card + 1 = high.card + 1 + (low.card+1)
  omega

theorem quickSelect_spec {n : ℕ} (target : Agent n → ℝ) (drawAt : ℕ → Point)
    (profile : NormalizedProfile n) (hungry : Hungry profile) (marks : Agent n → Point)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (fuel : ℕ) (pool : Finset (Agent n)) (desired trial : ℕ) (h : DetHistory n)
    (hmarks : ∀ i ∈ pool, (profile i).value 0 (marks i) = target i) :
    let result := (quickSelect target drawAt fuel pool desired trial).run oracle h
    let model := RandomizedSelection.trialCosts (orderedKey marks) id drawAt fuel pool desired trial
    PrefixTrace profile h result.2 ∧ AddedCuts h result.2 ≤ fuel ∧
      AddedEvals h result.2 ≤ model.1 ∧ result.1.map Prod.fst = model.2 ∧
      ∀ i x, result.1 = some (i,x) →
        i ∈ pool ∧ x = marks i ∧ BoundaryKnown result.2 x ∧
        relativeRank pool (orderedKey marks) i = desired := by
  induction fuel generalizing pool desired trial h with
  | zero =>
    simp [quickSelect, RandomizedSelection.trialCosts, IntervalProgram.run,
      PrefixTrace.nil, AddedCuts, AddedEvals]
  | succ fuel ih =>
    by_cases hp : pool.Nonempty
    · let pivot := UniformChoice.draw pool hp (drawAt trial)
      have hmem : pivot ∈ pool := UniformChoice.draw_mem pool hp (drawAt trial)
      let cut := (IntervalProgram.cutPrefix pivot (target pivot)).run oracle h
      obtain ⟨ht, hc, he, x, hx, hxKnown, hIsCut⟩ :=
        IntervalProgram.cutPrefix_spec profile oracle ho h pivot (target pivot)
          ⟨marks pivot, (marks pivot).2.1, hmarks pivot hmem⟩
      have hxmark : x = marks pivot :=
        (hungry_strictPrefix profile hungry pivot).injective
          (hIsCut.2.trans (hmarks pivot hmem).symm)
      subst x
      let read := (readPrefixValues pool (marks pivot)).run oracle cut.2
      obtain ⟨hr, hcr, her, hv⟩ :=
        readPrefixValues_spec pool (marks pivot) profile oracle ho cut.2 hxKnown
      have hb := belowAt_eq pool target read.1 marks pivot profile hungry hmarks hv
      let below := strictLower pool (orderedKey marks) pivot
      let above := (pool.erase pivot) \ below
      let rank := below.card + 1
      have hcutDef : (IntervalProgram.cutPrefix (UniformChoice.draw pool hp (drawAt trial))
          (target (UniformChoice.draw pool hp (drawAt trial)))).run oracle h = cut := rfl
      let next : IntervalProgram n (Option (Agent n × Point)) :=
        if rank < desired then quickSelect target drawAt fuel above (desired-rank) (trial+1)
        else if desired < rank then quickSelect target drawAt fuel below desired (trial+1)
        else .done (some (pivot,marks pivot))
      have heq : (quickSelect target drawAt (fuel+1) pool desired trial).run oracle h =
          next.run oracle read.2 := by
        rw [quickSelect, dite_eq_left hp, IntervalProgram.run_bind, hcutDef, hx,
          IntervalProgram.run_bind]
        change (if (belowAt pool target read.1 pivot).card+1 < desired then
          quickSelect target drawAt fuel ((pool.erase pivot) \ belowAt pool target read.1 pivot)
            (desired-((belowAt pool target read.1 pivot).card+1)) (trial+1)
          else if desired < (belowAt pool target read.1 pivot).card+1 then
            quickSelect target drawAt fuel (belowAt pool target read.1 pivot) desired (trial+1)
          else IntervalProgram.done (some (pivot,marks pivot))).run oracle read.2 =
            next.run oracle read.2
        rw [hb]
      dsimp only
      rw [heq]
      let modelStep :=
        if rank < desired then
          let rest := RandomizedSelection.trialCosts (orderedKey marks) id drawAt fuel above
            (desired-rank) (trial+1)
          (pool.card + rest.1, rest.2)
        else if desired < rank then
          let rest := RandomizedSelection.trialCosts (orderedKey marks) id drawAt fuel below
            desired (trial+1)
          (pool.card + rest.1, rest.2)
        else (pool.card,some pivot)
      have hmodel : RandomizedSelection.trialCosts (orderedKey marks) id drawAt (fuel+1)
          pool desired trial = modelStep := by
        rw [RandomizedSelection.trialCosts, dite_eq_left hp]
        rfl
      rw [hmodel]
      unfold next modelStep
      by_cases hbelow : rank < desired
      · simp only [ite_eq_left hbelow]
        have hs : above ⊆ pool := fun _ hi => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hi).1
        obtain ⟨hnext, hcut, heval, hmap, hres⟩ :=
          ih above (desired-rank) (trial+1) read.2 fun i hi => hmarks i (hs hi)
        refine ⟨ht.trans (hr.trans hnext), ?_, ?_, hmap, ?_⟩
        · rw [ht.addedCuts_trans (hr.trans hnext), hr.addedCuts_trans hnext, hc, hcr, zero_add]
          simpa [Nat.add_comm] using Nat.succ_le_succ hcut
        · rw [ht.addedEvals_trans (hr.trans hnext), hr.addedEvals_trans hnext, he, zero_add]
          exact Nat.add_le_add her heval
        · intro i pt hpt
          obtain ⟨hi, hpt', hknown, hiRank⟩ := hres i pt hpt
          refine ⟨hs hi, hpt', hknown, ?_⟩
          rw [relativeRank_upper (orderedKey_injective marks) hmem hi, hiRank]
          change desired-rank+rank = desired
          omega
      · simp only [ite_eq_right hbelow]
        by_cases habove : desired < rank
        · simp only [ite_eq_left habove]
          have hs : below ⊆ pool := lower_subset pool (orderedKey marks) pivot
          obtain ⟨hnext, hcut, heval, hmap, hres⟩ :=
            ih below desired (trial+1) read.2 fun i hi => hmarks i (hs hi)
          refine ⟨ht.trans (hr.trans hnext), ?_, ?_, hmap, ?_⟩
          · rw [ht.addedCuts_trans (hr.trans hnext), hr.addedCuts_trans hnext, hc, hcr, zero_add]
            simpa [Nat.add_comm] using Nat.succ_le_succ hcut
          · rw [ht.addedEvals_trans (hr.trans hnext), hr.addedEvals_trans hnext, he, zero_add]
            exact Nat.add_le_add her heval
          · intro i pt hpt
            obtain ⟨hi, hpt', hknown, hiRank⟩ := hres i pt hpt
            exact ⟨hs hi, hpt', hknown, (relativeRank_lower hi).symm.trans hiRank⟩
        · simp only [ite_eq_right habove, IntervalProgram.run]
          refine ⟨ht.trans hr, ?_, ?_, rfl, ?_⟩
          · rw [ht.addedCuts_trans hr, hc, hcr, add_zero]
            omega
          · rw [ht.addedEvals_trans hr, he, zero_add]
            exact her
          · intro i pt hp'
            rcases Prod.ext_iff.mp (Option.some.inj hp') with ⟨rfl,rfl⟩
            refine ⟨hmem, rfl, hr.preservesKnown hxKnown, ?_⟩
            change rank = desired
            omega
    · simp [quickSelect, RandomizedSelection.trialCosts, hp, IntervalProgram.run, PrefixTrace.nil,
        AddedCuts, AddedEvals]

def SelectionNode.Valid {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n) : Prop :=
  S.roster.Nonempty ∧ S.interval.1 ≤ S.interval.2.1 ∧
    ∀ i ∈ S.roster, (S.roster.card : ℝ) * (1/(n : ℝ)) ≤
      (profile i).value S.interval.1 S.interval.2.1

theorem nodeMarks_exists {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (hI : S.interval.1 ≤ S.interval.2.1) (hm : 2 ≤ S.roster.card) :
    ∃ marks : Agent n → Point, ∀ i,
      marks i ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value 0 (marks i) =
        nodeTargets S.roster.card (fun i => (profile i).value 0 S.interval.1)
          (fun i => (profile i).value 0 S.interval.2.1) i := by
  let lo := S.interval.1
  let hi := S.interval.2.1
  let k := S.roster.card
  let r := ((k / 2 : ℕ) : ℝ)/(k : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Nat.div_le_self k 2
  have H (i : Agent n) : ∃ x : Point,
      x ∈ Icc lo hi ∧ (profile i).value lo x = r * (profile i).value lo hi := by
    have hv := (profile i).value_nonneg lo hi
    obtain ⟨x, hx, he⟩ := (profile i).cut_exists hI
      (mul_nonneg hr0 hv) (mul_le_of_le_one_left hv hr1)
    exact ⟨⟨x, lo.2.1.trans hx.1, hx.2.trans hi.2.2⟩, hx, he⟩
  choose marks hmarks using H
  refine ⟨marks, fun i => ⟨(hmarks i).1, ?_⟩⟩
  obtain ⟨hx, hv⟩ := hmarks i
  have hleft := (profile i).value_add lo.2.1 hx.1
  have hfull := (profile i).value_add lo.2.1 hI
  change (profile i).value 0 (marks i) =
    (profile i).value 0 lo + r*((profile i).value 0 hi - (profile i).value 0 lo)
  rw [← hfull, add_sub_cancel_left, ← hv]
  exact hleft.symm

/-- Values observed at the selected pivot give the two proportional
subsistence inequalities, with the exact balanced group sizes. -/
theorem selectedChildren_spec {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (hungry : Hungry profile) (hS : S.Valid profile) (hm : 2 ≤ S.roster.card)
    (marks : Agent n → Point) (target values : Agent n → ℝ)
    (htarget : ∀ i ∈ S.roster, target i =
      nodeTargets S.roster.card (fun i => (profile i).value 0 S.interval.1)
        (fun i => (profile i).value 0 S.interval.2.1) i)
    (hmark : ∀ i ∈ S.roster, marks i ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value 0 (marks i) = target i)
    (pivot : Agent n) (hp : pivot ∈ S.roster)
    (hrank : relativeRank S.roster (orderedKey marks) pivot = S.roster.card/2)
    (hvalues : ∀ i ∈ S.roster, values i = (profile i).value 0 (marks pivot)) :
    let A := insert pivot (belowAt S.roster target values pivot)
    let B := S.roster \ A
    let I := Fallback.splitInterval S.interval (marks pivot)
    (SelectionNode.mk A I.1).Valid profile ∧ (SelectionNode.mk B I.2).Valid profile ∧
      A.card = S.roster.card/2 ∧ B.card = S.roster.card-S.roster.card/2 ∧
      Disjoint A B ∧ A ∪ B = S.roster ∧
      Disjoint I.1.points I.2.points ∧ I.1.points ∪ I.2.points = S.interval.points := by
  have hb := belowAt_eq S.roster target values marks pivot profile hungry
    (fun i hi => (hmark i hi).2) hvalues
  let x := marks pivot
  let lower := strictLower S.roster (orderedKey marks) pivot
  let A := insert pivot lower
  let B := S.roster \ A
  let I := Fallback.splitInterval S.interval x
  have hx : x ∈ Icc S.interval.1 S.interval.2.1 := (hmark pivot hp).1
  have hsub : A ⊆ S.roster := by
    intro i hi
    exact (Finset.mem_insert.mp hi).elim (fun he => by simpa [he] using hp)
      (fun h => lower_subset S.roster (orderedKey marks) pivot h)
  have hself : pivot ∉ lower := by simp [lower, strictLower]
  have hAc : A.card = S.roster.card/2 := by
    change (insert pivot lower).card = _
    rw [Finset.card_insert_of_notMem hself]
    exact hrank
  have hBc : B.card = S.roster.card-S.roster.card/2 := by
    rw [Finset.card_sdiff_of_subset hsub, hAc]
  have hAd : 0 < A.card := by rw [hAc]; omega
  have hBd : 0 < B.card := by rw [hBc]; omega
  have hpos : (0 : ℝ) < S.roster.card := by exact_mod_cast (show 0 < S.roster.card by omega)
  let p := S.roster.card/2
  let q := S.roster.card-p
  let f : ℝ := (p : ℝ)/(S.roster.card : ℝ)
  let g : ℝ := (q : ℝ)/(S.roster.card : ℝ)
  have hf : 0 ≤ f := by positivity
  have hg : 0 ≤ g := by positivity
  have hg' : g = 1-f := by
    change ((S.roster.card-p : ℕ) : ℝ)/(S.roster.card : ℝ) = _
    have hpc : p ≤ S.roster.card := Nat.div_le_self _ _
    rw [Nat.cast_sub hpc, sub_div, div_self hpos.ne']
  have hs₁ (i : Agent n) (hi : i ∈ S.roster) :
      (p : ℝ)*(1/(n : ℝ)) ≤ f * (profile i).value S.interval.1 S.interval.2.1 := by
    calc
      _ = f*((S.roster.card : ℝ)*(1/(n : ℝ))) := by
        dsimp [f]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS.2.2 i hi) hf
  have hs₂ (i : Agent n) (hi : i ∈ S.roster) :
      (q : ℝ)*(1/(n : ℝ)) ≤ g * (profile i).value S.interval.1 S.interval.2.1 := by
    calc
      _ = g*((S.roster.card : ℝ)*(1/(n : ℝ))) := by
        dsimp [g]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS.2.2 i hi) hg
  have hv (i : Agent n) (hi : i ∈ S.roster) :
      (profile i).value S.interval.1 (marks i) =
        f * (profile i).value S.interval.1 S.interval.2.1 := by
    have hmi := hmark i hi
    have hinit := (profile i).value_add S.interval.1.2.1 hmi.1.1
    have hall := (profile i).value_add S.interval.1.2.1 hS.2.1
    rw [hmi.2, htarget i hi] at hinit
    change (profile i).value 0 S.interval.1 + (profile i).value S.interval.1 (marks i) =
      (profile i).value 0 S.interval.1 +
        f * ((profile i).value 0 S.interval.2.1 - (profile i).value 0 S.interval.1) at hinit
    rw [← hall, add_sub_cancel_left] at hinit
    exact add_left_cancel hinit
  have hleft (i : Agent n) (hi : i ∈ A) : marks i ≤ x := by
    rcases Finset.mem_insert.mp hi with (rfl | hlt)
    · exact le_rfl
    · exact Prod.Lex.monotone_fst _ _ (Finset.mem_filter.mp hlt).2.le
  have hright (i : Agent n) (hi : i ∈ B) : x ≤ marks i := by
    rw [← not_lt]
    intro hlt
    have hkey : orderedKey marks i < orderedKey marks pivot := Prod.Lex.left _ _ hlt
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,hkey⟩))
  have hi₁ : (SelectionNode.mk A I.1).Valid profile := by
    refine ⟨Finset.card_pos.mp hAd, hx.1, ?_⟩
    intro i hi
    change (A.card : ℝ) * (1/(n : ℝ)) ≤ (profile i).value S.interval.1 x
    rw [hAc]
    exact (hs₁ i (hsub hi)).trans (by
      rw [← hv i (hsub hi)]
      exact (profile i).value_mono le_rfl (hleft i hi))
  have hi₂ : (SelectionNode.mk B I.2).Valid profile := by
    refine ⟨Finset.card_pos.mp hBd, hx.2, ?_⟩
    intro i hi
    have his := (Finset.mem_sdiff.mp hi).1
    change (B.card : ℝ) * (1/(n : ℝ)) ≤ (profile i).value x S.interval.2.1
    rw [hBc]
    apply (hs₂ i his).trans
    have hr := (profile i).value_mono (hright i hi) (le_refl (S.interval.2.1 : ℝ))
    have hd := (profile i).value_add (hmark i his).1.1 (hmark i his).1.2
    rw [hv i his] at hd
    rw [hg', sub_mul, one_mul]
    linarith
  dsimp only
  rw [hb]
  have hsep := Fallback.splitInterval_spec S.interval x hx
  exact ⟨hi₁, hi₂, hAc, hBc, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub,
    hsep.1, hsep.2.1⟩

/-- The hungry domain is preserved by the fixed repeated-copies profile. -/
theorem virtualProfile_hungry {n : ℕ} (hn : 2 ≤ n) (profile : NormalizedProfile n)
    (hp : Hungry profile) : Hungry (CopiesReplay.virtualProfile hn profile) := by
  have hr : 0 < n-1 := by omega
  have hrR : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast hr
  intro i a b hab
  let r : ℝ := (n-1 : ℕ)
  let left : ℝ := r*(a : ℝ)
  let right : ℝ := r*(b : ℝ)
  let x : Point := ⟨Int.fract left, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let y : Point := ⟨Int.fract right, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hxy : left < right := mul_lt_mul_of_pos_left hab hrR
  change 0 < ((CopiesReplay.virtualProfile hn profile i).toCakeMeasure).eval a b
  rw [← Valuation.value_coe_eq_eval]
  change 0 < (Copies.repeatedValuation (profile i) (n-1) hr).value a b
  rw [Copies.repeatedValuation_span (profile i) hr a b hab.le]
  apply div_pos _ hrR
  apply sub_pos.mpr
  change (⌊left⌋ : ℤ) + (profile i).value 0 x <
    (⌊right⌋ : ℤ) + (profile i).value 0 y
  have hmono := hungry_strictPrefix profile hp i
  rcases lt_or_eq_of_le (Int.floor_mono hxy.le) with hlt | heq
  · have hxlt : x < (1 : Point) := by
      change Int.fract left < 1
      exact Int.fract_lt_one _
    have hxv := hmono hxlt
    change (profile i).value 0 x < (profile i).value 0 1 at hxv
    rw [Valuation.value_cake] at hxv
    have hyv := (profile i).value_nonneg 0 y
    have hstep : (⌊left⌋ : ℤ)+1 ≤ (⌊right⌋ : ℤ) := by omega
    have hstepR : ((⌊left⌋ : ℤ) : ℝ)+1 ≤ ((⌊right⌋ : ℤ) : ℝ) := by exact_mod_cast hstep
    linarith
  · have hfrac : x < y := by
      change left-((⌊left⌋ : ℤ) : ℝ) < right-((⌊right⌋ : ℤ) : ℝ)
      rwa [heq, sub_lt_sub_iff_right]
    rw [heq]
    exact add_lt_add_right (hmono hfrac) ((⌊right⌋ : ℤ) : ℝ)

theorem relativeRank_unique {α κ : Type} [LinearOrder κ] {r : Finset α} {key : α → κ}
    (injective : Function.Injective key) {i j : α} (hi : i ∈ r) (hj : j ∈ r)
    (hr : relativeRank r key i = relativeRank r key j) : i = j := by
  have hstrict {a b : α} (ha : a ∈ r) (hab : key a < key b) :
      relativeRank r key a < relativeRank r key b := by
    unfold relativeRank
    apply Nat.succ_lt_succ
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hmem,hlt.trans hab⟩
    · intro he
      have h₁ : a ∈ strictLower r key b := Finset.mem_filter.mpr ⟨ha,hab⟩
      have h₂ : a ∉ strictLower r key a := by simp [strictLower]
      exact h₂ (he.symm ▸ h₁)
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · exact (False.elim ((hstrict hi h).ne hr))
  · exact injective h
  · exact (False.elim ((hstrict hj h).ne hr.symm))

def SelectionNode.marks {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n) :
    Agent n → Point :=
  if h : S.interval.1 ≤ S.interval.2.1 ∧ 2 ≤ S.roster.card then
    Classical.choose (nodeMarks_exists S profile h.1 h.2)
  else fun _ => 0

theorem SelectionNode.marks_spec {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (hI : S.interval.1 ≤ S.interval.2.1) (hm : 2 ≤ S.roster.card) (i : Agent n) :
    S.marks profile i ∈ Icc S.interval.1 S.interval.2.1 ∧
      (profile i).value 0 (S.marks profile i) =
        nodeTargets S.roster.card (fun i => (profile i).value 0 S.interval.1)
          (fun i => (profile i).value 0 S.interval.2.1) i := by
  rw [SelectionNode.marks, dite_eq_left ⟨hI,hm⟩]
  exact Classical.choose_spec (nodeMarks_exists S profile hI hm) i

def SelectionNode.fixedPivot {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n) :
    Option (Agent n) :=
  if h : ∃ i ∈ S.roster,
      relativeRank S.roster (orderedKey (S.marks profile)) i = S.roster.card/2 then
    some (Classical.choose h)
  else none

theorem SelectionNode.pivot_spec {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (i : Agent n) (hi : i ∈ S.roster)
    (rank : relativeRank S.roster (orderedKey (S.marks profile)) i = S.roster.card/2) :
    S.fixedPivot profile = some i := by
  have h : ∃ j ∈ S.roster,
      relativeRank S.roster (orderedKey (S.marks profile)) j = S.roster.card/2 := ⟨i,hi,rank⟩
  rw [SelectionNode.fixedPivot, dite_eq_left h]
  have hp := Classical.choose_spec h
  rw [relativeRank_unique (orderedKey_injective _) hp.1 hi (hp.2.trans rank.symm)]

def SelectionNode.fixedChildren {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (pivot : Agent n) : SelectionNode n × SelectionNode n :=
  let A := insert pivot (strictLower S.roster (orderedKey (S.marks profile)) pivot)
  let I := Fallback.splitInterval S.interval (S.marks profile pivot)
  (⟨A,I.1⟩, ⟨S.roster \ A,I.2⟩)

theorem SelectionNode.childSizes {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (pivot : Agent n) (hp : S.fixedPivot profile = some pivot) :
    (S.fixedChildren profile pivot).1.roster.card = S.roster.card/2 ∧
      (S.fixedChildren profile pivot).2.roster.card = S.roster.card-S.roster.card/2 := by
  unfold SelectionNode.fixedPivot at hp
  split_ifs at hp with he
  · have hh := Classical.choose_spec he
    have hpeq : Classical.choose he = pivot := Option.some.inj hp
    subst pivot
    let p := Classical.choose he
    let lower := strictLower S.roster (orderedKey (S.marks profile)) p
    have hsub : insert p lower ⊆ S.roster := by
      intro i hi
      exact (Finset.mem_insert.mp hi).elim (fun he => he.symm ▸ hh.1)
        (fun hi => lower_subset _ _ _ hi)
    have hAc : (insert p lower).card = S.roster.card/2 := by
      rw [Finset.card_insert_of_notMem (by simp [lower, strictLower])]
      exact hh.2
    exact ⟨hAc, (Finset.card_sdiff_of_subset hsub).trans (by rw [hAc])⟩

def SelectionNode.localEvalCharge {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (seed : Seed) : ℕ :=
  let k := S.roster.card
  let e := RandomizedSelection.trialCosts (orderedKey (S.marks profile)) id
    seed (selectionCap k) S.roster (k/2) 0
  3*k + e.1 + if e.2.isNone then 100*k^2 else 0

/-- Sum the unconditional query charge for each fixed balanced rank node.
For a hungry profile both children are determined before drawing the tape. -/
def evalCharge {n : ℕ} (profile : NormalizedProfile n) (seed : Seed) :
    ℕ → SelectionNode n → ℕ
  | 0, _ => 0
  | fuel+1, S =>
    if S.roster.card ≤ 1 then 0
    else S.localEvalCharge profile seed +
      match S.fixedPivot profile with
      | none => 0
      | some pivot =>
        let kids := S.fixedChildren profile pivot
        evalCharge profile seed fuel kids.1 + evalCharge profile seed fuel kids.2

theorem SelectionNode.terminal_spec {n : ℕ} (S : SelectionNode n) (profile : NormalizedProfile n)
    (hS : S.Valid profile) (hsolo : S.roster.card = 1) (h : DetHistory n)
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1) :
    LocalDivision S.roster S.interval (terminalNode S) ∧
      MeetsShare profile (1/(n : ℝ)) S.roster (terminalNode S) ∧ DivisionKnown (terminalNode S) h := by
  rw [terminalNode, dite_eq_left hS.1]
  let i := S.roster.min' hS.1
  have hi : i ∈ S.roster := Finset.min'_mem _ _
  have he : S.roster = {i} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hi, fun j hj => Finset.card_le_one.mp hsolo.le j hj i hi⟩
  have hm := hS.2.2 i hi
  rw [hsolo, Nat.cast_one, one_mul] at hm
  refine ⟨?_, ?_, fun _ => ⟨hl,hr⟩⟩
  · change LocalDivision S.roster S.interval (LocalDivision.singleton i S.interval)
    rw [he]
    exact LocalDivision.singleton_spec i S.interval
  · change MeetsShare profile (1/(n : ℝ)) S.roster (LocalDivision.singleton i S.interval)
    rw [he]
    exact singleton_meets hm

theorem selectionCap_le (k : ℕ) (hk : 1 ≤ k) : selectionCap k ≤ 12*(k-1) := by
  unfold selectionCap
  exact Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr <| by
    have hr : 1+(k-1) = k := by omega
    rw [← hr]
    simpa [Nat.add_comm] using Nat.succ_le_of_lt
      (Nat.lt_pow_self (n := k-1) (by decide : 1 < 2)))

-- Each node stores one more local cap in its cut potential. The balance
-- inequality for parent and child caps exactly pays for those reserves.
theorem cappedAllocation_spec {n : ℕ} (tape : Seed) (profile : NormalizedProfile n)
    (hungry : Hungry profile) (hn : 0 < n)
    (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile)
    (fuel node : ℕ) (S : SelectionNode n) (hS : S.Valid profile)
    (hdepth : S.roster.card ≤ 2^fuel) (h : DetHistory n)
    (hl : BoundaryKnown h S.interval.1) (hr : BoundaryKnown h S.interval.2.1) :
    let r := (cappedAllocation tape fuel node S).run oracle h
    PrefixTrace profile h r.2 ∧ LocalDivision S.roster S.interval r.1 ∧
      MeetsShare profile (1/(n : ℝ)) S.roster r.1 ∧ DivisionKnown r.1 r.2 ∧
      AddedCuts h r.2 + selectionCap S.roster.card ≤ 81*(S.roster.card-1) ∧
      AddedEvals h r.2 ≤ evalCharge profile tape fuel S := by
  have hsingle (T : SelectionNode n) (hT : T.Valid profile) (g : DetHistory n)
      (hL : BoundaryKnown g T.interval.1) (hR : BoundaryKnown g T.interval.2.1)
      (he : T.roster.card = 1) :
      let D := terminalNode T
      PrefixTrace profile g g ∧ LocalDivision T.roster T.interval D ∧
        MeetsShare profile (1/(n : ℝ)) T.roster D ∧ DivisionKnown D g ∧
        AddedCuts g g + selectionCap T.roster.card ≤ 81*(T.roster.card-1) ∧ AddedEvals g g = 0 := by
    obtain ⟨hD, hshare, hknown⟩ := T.terminal_spec profile hT he g hL hR
    exact ⟨.nil _, hD, hshare, hknown, by simp [AddedCuts, he, selectionCap], by simp [AddedEvals]⟩
  induction fuel generalizing S node h with
  | zero =>
    have hp := Finset.card_pos.mpr hS.1
    have he : S.roster.card = 1 := by simp only [pow_zero] at hdepth; omega
    simpa only [cappedAllocation, IntervalProgram.run, evalCharge, Nat.le_zero] using
      hsingle S hS h hl hr he
  | succ fuel ih =>
    by_cases hsolo : S.roster.card ≤ 1
    · have hp := Finset.card_pos.mpr hS.1
      have he : S.roster.card = 1 := by omega
      simpa only [cappedAllocation, ite_eq_left hsolo, IntervalProgram.run, evalCharge, Nat.le_zero] using
        hsingle S hS h hl hr he
    have hm : 2 ≤ S.roster.card := by omega
    let lo := S.interval.1
    let hi := S.interval.2.1
    let begin := (readPrefixValues S.roster lo).run oracle h
    obtain ⟨ht₁, hc₁, he₁, hv₁⟩ := readPrefixValues_spec S.roster lo profile oracle ho h hl
    let endpts := (readPrefixValues S.roster hi).run oracle begin.2
    obtain ⟨ht₂, hc₂, he₂, hv₂⟩ := readPrefixValues_spec S.roster hi profile oracle ho begin.2
      (ht₁.preservesKnown hr)
    let target := nodeTargets S.roster.card begin.1 endpts.1
    have htarg (i : Agent n) (hi : i ∈ S.roster) :
        target i = nodeTargets S.roster.card (fun j => (profile j).value 0 lo)
          (fun j => (profile j).value 0 S.interval.2.1) i := by
      have hu : begin.1 i = (profile i).value 0 lo := hv₁ i hi
      have hv : endpts.1 i = (profile i).value 0 S.interval.2.1 := hv₂ i hi
      simp only [target, nodeTargets, hu, hv]
    let marks := S.marks profile
    have hmarks := S.marks_spec profile hS.2.1 hm
    let choose := (quickSelect target (fun t => tape (drawIndex n node t))
      (selectionCap S.roster.card) S.roster (S.roster.card/2) 0).run oracle endpts.2
    have hmark (i : Agent n) (hi : i ∈ S.roster) :
        marks i ∈ Icc lo S.interval.2.1 ∧ (profile i).value 0 (marks i) = target i := by
      rw [htarg i hi]
      exact hmarks i
    obtain ⟨ht₃, hc₃, he₃, hmap, hq⟩ := quickSelect_spec target (fun t => tape (drawIndex n node t))
      profile hungry marks oracle ho (selectionCap S.roster.card) S.roster
      (S.roster.card/2) 0 endpts.2 (fun i hi => (hmark i hi).2)
    have ht := ht₁.trans (ht₂.trans ht₃)
    have hc : AddedCuts h choose.2 ≤ selectionCap S.roster.card := by
      rw [ht₁.addedCuts_trans (ht₂.trans ht₃), ht₂.addedCuts_trans ht₃, hc₁, hc₂, zero_add, zero_add]
      exact hc₃
    let model := RandomizedSelection.trialCosts (orderedKey marks) id tape
      (selectionCap S.roster.card) S.roster (S.roster.card/2) 0
    have hmodel : choose.1.map Prod.fst = model.2 := hmap
    have heChoose : AddedEvals h choose.2 ≤ 2*S.roster.card + model.1 := by
      rw [ht₁.addedEvals_trans (ht₂.trans ht₃), ht₂.addedEvals_trans ht₃]
      change _ + (_ + AddedEvals endpts.2 choose.2) ≤ _
      change AddedEvals endpts.2 choose.2 ≤ model.1 at he₃
      omega
    let nextStage : Option (Agent n × Point) → IntervalProgram n (Division n) :=
      fun a => match a with
      | none => nodeFallback S
      | some (pivot,x) =>
        (readPrefixValues S.roster x).bind fun values =>
          let leftGroup := insert pivot (belowAt S.roster target values pivot)
          let I := Fallback.splitInterval S.interval x
          (cappedAllocation tape fuel (2*node) ⟨leftGroup,I.1⟩).bind fun D =>
            (cappedAllocation tape fuel (2*node+1) ⟨S.roster \ leftGroup,I.2⟩).bind fun E =>
              .done (Concatenation.append D E)
    have hrw : (cappedAllocation tape (fuel+1) node S).run oracle h =
        (nextStage choose.1).run oracle choose.2 := by
      simp only [cappedAllocation, ite_eq_right hsolo, IntervalProgram.run_bind]
      rfl
    dsimp only
    rw [hrw]
    cases hchoice : choose.1 with
    | none =>
      dsimp only [nextStage]
      obtain ⟨hT,hD,hM,hK,hC,hE⟩ := nodeFallback_spec S profile hn hS.1 hS.2.1 hS.2.2 oracle ho
        choose.2 (ht.preservesKnown hl) (ht.preservesKnown hr)
      refine ⟨ht.trans hT, hD, hM, hK, ?_, ?_⟩
      · rw [ht.addedCuts_trans hT]
        have hcap := selectionCap_le S.roster.card (by omega)
        change AddedCuts h choose.2 + AddedCuts choose.2
          ((nodeFallback S).run oracle choose.2).2 + selectionCap S.roster.card ≤ _
        omega
      · rw [ht.addedEvals_trans hT, evalCharge, ite_eq_right hsolo]
        have hM : model.2 = none := by simpa [hchoice] using hmodel.symm
        have hLocal : S.localEvalCharge profile tape =
            3*S.roster.card + model.1 + 100*S.roster.card^2 := by
          unfold SelectionNode.localEvalCharge
          change _ + model.1 + (if model.2.isNone then _ else _) = _
          simp [hM]
        rw [hLocal]
        change AddedEvals h choose.2 + AddedEvals choose.2
          ((nodeFallback S).run oracle choose.2).2 ≤ _
        omega
    | some selected =>
      obtain ⟨pivot,x⟩ := selected
      obtain ⟨hp,hx,hkx,hRank⟩ := hq pivot x hchoice
      subst x
      let x := marks pivot
      let read := (readPrefixValues S.roster x).run oracle choose.2
      obtain ⟨ht₄,hc₄,he₄,hv₄⟩ :=
        readPrefixValues_spec S.roster x profile oracle ho choose.2 hkx
      let A := insert pivot (belowAt S.roster target read.1 pivot)
      let B := S.roster \ A
      let I := Fallback.splitInterval S.interval x
      let L := SelectionNode.mk A I.1
      let R := SelectionNode.mk B I.2
      obtain ⟨hL, hR, hAC, hBC, hdis, hcover, hiDis, hiCover⟩ :=
        selectedChildren_spec S profile hungry hS hm marks target read.1 htarg hmark pivot hp hRank hv₄
      have hbalance := Fallback.halfRosterFits hm hdepth
      have had : A.card ≤ 2^fuel := hAC ▸ hbalance.2.2.1
      have hbd : B.card ≤ 2^fuel := hBC ▸ hbalance.2.2.2
      have hl' : BoundaryKnown read.2 L.interval.1 := (ht.trans ht₄).preservesKnown hl
      have hx' : BoundaryKnown read.2 x := ht₄.preservesKnown hkx
      let l := (cappedAllocation tape fuel (2*node) L).run oracle read.2
      obtain ⟨htL,hDL,hML,hKL,hCL,hEL⟩ := ih (2*node) L hL had read.2 hl' hx'
      let r := (cappedAllocation tape fuel (2*node+1) R).run oracle l.2
      obtain ⟨htR,hDR,hMR,hKR,hCR,hER⟩ := ih (2*node+1) R hR hbd l.2
        (htL.preservesKnown hx') ((ht.trans (ht₄.trans htL)).preservesKnown hr)
      have hout : (nextStage (some (pivot, marks pivot))).run oracle choose.2 =
          (Concatenation.append l.1 r.1, r.2) := by simp only [nextStage, IntervalProgram.run_bind]; rfl
      rw [hout]
      refine ⟨ht.trans (ht₄.trans (htL.trans htR)), ?_, ?_, append_known htR hKL hKR, ?_, ?_⟩
      · exact hcover ▸ LocalDivision.append hDL hDR hdis hiDis hiCover
      · exact hcover ▸ append_meets hdis hDL hDR hML hMR
      · rw [ht.addedCuts_trans (ht₄.trans (htL.trans htR)),
          ht₄.addedCuts_trans (htL.trans htR), htL.addedCuts_trans htR]
        have hCap : 2 * selectionCap S.roster.card ≤
            selectionCap A.card + selectionCap B.card + 48 := by
          rw [show A.card = S.roster.card/2 from hAC, show B.card = _ from hBC]
          exact childCap_balance S.roster.card hm
        have hp : 0 < A.card := Finset.card_pos.mpr hL.1
        have hq : 0 < B.card := Finset.card_pos.mpr hR.1
        have hs : A.card+B.card = S.roster.card := by
          rw [show A.card = S.roster.card/2 from hAC, show B.card = _ from hBC]
          omega
        change AddedCuts read.2 l.2 + selectionCap A.card ≤ 81*(A.card-1) at hCL
        change AddedCuts l.2 r.2 + selectionCap B.card ≤ 81*(B.card-1) at hCR
        change AddedCuts h choose.2 + (AddedCuts choose.2 read.2 +
          (AddedCuts read.2 l.2 + AddedCuts l.2 r.2)) + selectionCap S.roster.card ≤ _
        change AddedCuts choose.2 read.2 = 0 at hc₄
        omega
      · rw [ht.addedEvals_trans (ht₄.trans (htL.trans htR)),
          ht₄.addedEvals_trans (htL.trans htR), htL.addedEvals_trans htR]
        have hPivot := S.pivot_spec profile pivot hp hRank
        rw [evalCharge, ite_eq_right hsolo, hPivot]
        have hBelow := belowAt_eq S.roster target read.1 marks pivot profile hungry
          (fun i hi => (hmark i hi).2) hv₄
        have hLfix : L = (S.fixedChildren profile pivot).1 := by
          dsimp only [L, A, I, x, SelectionNode.fixedChildren, marks]
          rw [hBelow]
        have hRfix : R = (S.fixedChildren profile pivot).2 := by
          dsimp only [R, B, A, I, x, SelectionNode.fixedChildren, marks]
          rw [hBelow]
        have hM : model.2 = some pivot := by simpa [hchoice] using hmodel.symm
        have hLocal : S.localEvalCharge profile tape = 3*S.roster.card + model.1 := by
          unfold SelectionNode.localEvalCharge
          change _ + model.1 + (if model.2.isNone then _ else _) = _
          simp [hM]
        dsimp only
        rw [hLocal, ← hLfix, ← hRfix]
        change AddedEvals h choose.2 + (AddedEvals choose.2 read.2 +
          (AddedEvals read.2 l.2 + AddedEvals l.2 r.2)) ≤ _
        change AddedEvals choose.2 read.2 ≤ S.roster.card at he₄
        change AddedEvals read.2 l.2 ≤ evalCharge profile tape fuel L at hEL
        change AddedEvals l.2 r.2 ≤ evalCharge profile tape fuel R at hER
        have hh : AddedEvals h choose.2 + AddedEvals choose.2 read.2 ≤ 3*S.roster.card + model.1 := by
          omega
        rw [← add_assoc]
        exact Nat.add_le_add hh (Nat.add_le_add hEL hER)

theorem trialCosts_prefix {n : ℕ} {κ : Type} [LinearOrder κ] (key : Agent n → κ)
    (seed other : Seed) (fuel : ℕ) (r : Finset (Agent n)) (desired trial : ℕ)
    (he : ∀ j, trial ≤ j → j < trial+fuel → seed j = other j) :
    RandomizedSelection.trialCosts key id seed fuel r desired trial =
      RandomizedSelection.trialCosts key id other fuel r desired trial := by
  induction fuel generalizing r desired trial with
  | zero => rfl
  | succ fuel ih =>
    by_cases hn : r.Nonempty
    · have hOne : seed trial = other trial := he trial (by omega) (by omega)
      simp only [RandomizedSelection.trialCosts, dite_eq_left hn, id_eq, hOne]
      split_ifs <;> first
        | rfl
        | congr 1 <;> exact ih _ _ _ (fun j h₁ h₂ => he j (by omega) (by omega))
        | rw [ih _ _ _ (fun j h₁ h₂ => he j (by omega) (by omega))]
    · simp only [RandomizedSelection.trialCosts, dite_eq_right hn]

theorem evalCharge_prefix {n : ℕ} (profile : NormalizedProfile n) (seed other : Seed)
    (agreement : ∀ j < tapeSize n, seed j = other j) (fuel : ℕ) (S : SelectionNode n) :
    evalCharge profile seed fuel S = evalCharge profile other fuel S := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    have hcap : selectionCap S.roster.card ≤ tapeSize n := by
      change 12*Nat.clog 2 S.roster.card ≤ 12*Nat.clog 2 n
      apply Nat.mul_le_mul_left
      apply Nat.clog_mono_right
      simpa using (Finset.card_le_univ S.roster)
    have h₁ : S.localEvalCharge profile seed = S.localEvalCharge profile other := by
      have hEq := trialCosts_prefix (orderedKey (S.marks profile)) seed other
        (selectionCap S.roster.card) S.roster (S.roster.card/2) 0
        (fun j _ hj => agreement j (by omega))
      simp only [SelectionNode.localEvalCharge, hEq]
    rw [evalCharge, evalCharge, h₁]
    by_cases h : S.roster.card ≤ 1
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right h]
      cases hP : S.fixedPivot profile with
      | none => rfl
      | some pivot => simp only [ih]

theorem clog_le_real_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 / Real.log 2 * Real.log n := by
  have hclog : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hpow : (2:ℝ) ^ (Nat.clog 2 n-1) < n := by
    exact_mod_cast Nat.pow_lt_of_lt_clog (show Nat.clog 2 n-1 < Nat.clog 2 n by omega)
  have hp : 0 < (2:ℝ)^(Nat.clog 2 n-1) := by positivity
  have hlog := Real.log_lt_log hp hpow
  rw [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one] at hlog
  have h2n : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  nlinarith

def canonicalRoot (n : ℕ) : SelectionNode n :=
  ⟨Finset.univ,(0,1,true,true)⟩

theorem cappedTree_pathwise {n : ℕ} (hn : 2 ≤ n) (profile : NormalizedProfile n)
    (hungry : Hungry profile) (oracle : RobertsonWebb.Oracle (Agent n))
    (ho : oracle.Valid profile) (seed : Seed) :
    let r := (cappedTree (fun i => seed i.val)).run oracle []
    PrefixTrace profile [] r.2 ∧ r.1.Complete ∧ ApproxProportional 0 r.1 .cake profile ∧
      r.1.Connected ∧ DivisionKnown r.1 r.2 ∧ AddedCuts [] r.2 ≤ 81*n ∧
      AddedEvals [] r.2 ≤ evalCharge profile seed (Nat.clog 2 n) (canonicalRoot n) := by
  let S := canonicalRoot n
  have hz : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hCard : S.roster.card = n := by simp [S, canonicalRoot]
  have hS : S.Valid profile := by
    refine ⟨?_, (show (0:Point) ≤ 1 from zero_le_one), ?_⟩
    · exact Finset.card_pos.mp (by rw [hCard]; omega)
    · intro i _
      change (S.roster.card : ℝ)*(1/(n : ℝ)) ≤ (profile i).value 0 1
      simp [hCard, hz.ne']
  let packed : Seed := fun j => if hj : j < tapeSize n then seed j else 0
  have he : ∀ j < tapeSize n, packed j = seed j := by intro j hj; simp [packed, hj]
  obtain ⟨ht,hD,hM,hK,hCuts,hEvals⟩ :=
    cappedAllocation_spec packed profile hungry (by omega) oracle ho (Nat.clog 2 n) 1 S hS
      (by rw [hCard]; exact Nat.le_pow_clog (by decide : 1 < 2) n) [] (Or.inl rfl) (Or.inr (Or.inl rfl))
  refine ⟨ht, ?_, ?_, hD.1, hK, ?_, ?_⟩
  · intro x
    exact hD.2.2 x (by change (0 : Point) ≤ x ∧ x ≤ 1; exact ⟨x.2.1, x.2.2⟩)
  · intro i
    change (1-0)/(n:ℝ) ≤ (cakeProfile profile i).measure.real
      (((cappedAllocation packed (Nat.clog 2 n) 1 S).run oracle []).1.piece i)
    simpa only [sub_zero, cakeProfile] using hM i (Finset.mem_univ i)
  · change AddedCuts [] _ ≤ 81*n
    rw [hCard] at hCuts
    apply (Nat.le_add_right _ _).trans (hCuts.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  · exact hEvals.trans (le_of_eq (evalCharge_prefix profile packed seed he _ S))

open FairDivision.Cake.MeasurableIntervalProgram CutEvalTradeoff.Upper.MeasurableIntervalProgram

private theorem measurable_failure {n : ℕ} :
    Measurable (fun b : Option (Agent n) => if b.isNone then (1:ℝ≥0∞) else 0) := by
  have hm : Measurable (fun p : Unit × Option (Agent n) => if p.2.isNone then (1:ℝ≥0∞) else 0) :=
    measurable_prod_option measurable_const measurable_const
  exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)

-- The two expectations are added without conditioning on the node being
-- visited. A quadratic deterministic fallback costs at most 100k on average.
private theorem localEvalCharge_integral_given {n : ℕ} (S : SelectionNode n)
    (profile : NormalizedProfile n) (hk : 2 ≤ S.roster.card)
    (meas :
      Measurable (fun tape : Seed => RandomizedSelection.trialCosts
        (orderedKey (S.marks profile)) id tape (selectionCap S.roster.card) S.roster
          (S.roster.card/2) 0))
    (hScan : (∫⁻ tape, ((RandomizedSelection.trialCosts (orderedKey (S.marks profile)) id
        tape (selectionCap S.roster.card) S.roster (S.roster.card/2) 0).1 : ℝ≥0∞) ∂seedLaw) ≤
      ENNReal.ofReal (cappedScanExpectation (selectionCap S.roster.card) S.roster.card (S.roster.card/2)))
    (hFail : (∫⁻ tape, if (RandomizedSelection.trialCosts (orderedKey (S.marks profile)) id tape
        (selectionCap S.roster.card) S.roster (S.roster.card/2) 0).2.isNone then 1 else 0 ∂seedLaw) ≤
      ENNReal.ofReal (cappedFailureProbability (selectionCap S.roster.card)
        S.roster.card (S.roster.card/2))) :
    (∫⁻ tape, (S.localEvalCharge profile tape : ℝ≥0∞) ∂seedLaw) ≤ (111*S.roster.card : ℕ) := by
  let _ : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance
  let k := S.roster.card
  let m := fun tape => RandomizedSelection.trialCosts (orderedKey (S.marks profile)) id
    tape (selectionCap k) S.roster (k/2) 0
  let s : Seed → ℝ≥0∞ := fun tape => (m tape).1
  let b : Seed → ℝ≥0∞ := fun tape => if (m tape).2.isNone then 1 else 0
  have hs : Measurable s := (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp meas.fst
  have hb : Measurable b := measurable_failure.comp meas.snd
  have hk' : 1 ≤ k/2 := by change 2 ≤ k at hk; omega
  have hd : k/2 ≤ k := Nat.div_le_self _ _
  have h₁ : (∫⁻ tape, s tape ∂seedLaw) ≤ (8*k : ℕ) := by
    calc
      _ ≤ ENNReal.ofReal (cappedScanExpectation (selectionCap k) k (k/2)) := hScan
      _ ≤ ENNReal.ofReal (8*(k:ℝ)) :=
        ENNReal.ofReal_le_ofReal (cappedScanExpectation_le _ _ _ (Or.inr ⟨hk',hd⟩))
      _ = _ := by rw [show (8:ℝ)*(k:ℝ) = ((8*k:ℕ):ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
  have h₂ : (∫⁻ tape, (100*k^2 : ℕ) * b tape ∂seedLaw) ≤ (100*k : ℕ) := by
    rw [lintegral_const_mul _ hb]
    calc
      _ ≤ (100*k^2 : ℕ) *
        ENNReal.ofReal (cappedFailureProbability (selectionCap k) k (k/2)) :=
          (by gcongr)
      _ = ENNReal.ofReal (100 *
          (cappedFailureProbability (selectionCap k) k (k/2)*(k:ℝ)^2)) := by
        rw [← ENNReal.ofReal_natCast (100*k^2), ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        congr 1
        ring
      _ ≤ ENNReal.ofReal (100*(k:ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (cappedFailureProbability_linearFallback k (k/2) hk' hd) (by positivity))
      _ = _ := by rw [show (100:ℝ)*(k:ℝ) = ((100*k:ℕ):ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
  have h₀ : (fun tape : Seed => (S.localEvalCharge profile tape : ℝ≥0∞)) =
      (fun tape => (3*k : ℕ) + (s tape + (100*k^2 : ℕ)*b tape)) := by
    funext tape
    unfold SelectionNode.localEvalCharge
    change ((3*k + (m tape).1 + (if (m tape).2.isNone then 100*k^2 else 0) : ℕ) : ℝ≥0∞) = _
    cases hz : (m tape).2 <;> simp [s,b,hz,add_assoc]
  rw [h₀, lintegral_add_left measurable_const, lintegral_add_left hs, lintegral_const,
    measure_univ, mul_one]
  exact (add_le_add le_rfl (add_le_add h₁ h₂)).trans_eq (by push_cast; ring)

private theorem evalCharge_measurable_given {n : ℕ} (profile : NormalizedProfile n)
    (meas : ∀ S : SelectionNode n,
      Measurable (fun seed : Seed => (S.localEvalCharge profile seed : ℝ≥0∞)))
    (fuel : ℕ) (S : SelectionNode n) :
    Measurable (fun seed : Seed => (evalCharge profile seed fuel S : ℝ≥0∞)) := by
  induction fuel generalizing S with
  | zero => simpa only [evalCharge, Nat.cast_zero] using
      (measurable_const : Measurable (fun _ : Seed => (0 : ℝ≥0∞)))
  | succ fuel ih =>
    by_cases hs : S.roster.card ≤ 1
    · simp only [evalCharge, ite_eq_left hs]
      exact measurable_const
    · simp only [evalCharge, ite_eq_right hs, Nat.cast_add]
      cases h : S.fixedPivot profile with
      | none =>
        simpa only [Nat.cast_zero, add_zero] using meas S
      | some pivot =>
        change Measurable (fun seed => (S.localEvalCharge profile seed : ℝ≥0∞) +
          ((evalCharge profile seed fuel (S.fixedChildren profile pivot).1 +
            evalCharge profile seed fuel (S.fixedChildren profile pivot).2 : ℕ) : ℝ≥0∞))
        simp only [Nat.cast_add]
        exact (meas S).add ((ih (S.fixedChildren profile pivot).1).add
          (ih (S.fixedChildren profile pivot).2))

private theorem evalCharge_integral_given {n : ℕ} (profile : NormalizedProfile n)
    (meas : ∀ S : SelectionNode n,
      Measurable (fun seed : Seed => (S.localEvalCharge profile seed : ℝ≥0∞)))
    (localBound : ∀ S : SelectionNode n, 2 ≤ S.roster.card →
      (∫⁻ seed, (S.localEvalCharge profile seed : ℝ≥0∞) ∂seedLaw) ≤ (111*S.roster.card : ℕ))
    (fuel : ℕ) (S : SelectionNode n) :
    (∫⁻ seed, (evalCharge profile seed fuel S : ℝ≥0∞) ∂seedLaw) ≤ (111*S.roster.card*fuel : ℕ) := by
  induction fuel generalizing S with
  | zero => simp [evalCharge]
  | succ f ih =>
    by_cases hsmall : S.roster.card ≤ 1
    · simp [evalCharge, hsmall]
    have hl := localBound S (by omega)
    simp only [evalCharge, ite_eq_right hsmall]
    cases h : S.fixedPivot profile with
    | none =>
      simp only [h, add_zero]
      exact hl.trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos f))
    | some pivot =>
      let L := (S.fixedChildren profile pivot).1
      let R := (S.fixedChildren profile pivot).2
      have hsum : L.roster.card+R.roster.card = S.roster.card := by
        obtain ⟨hL,hR⟩ := S.childSizes profile pivot h
        change _ = S.roster.card
        have heL : L.roster.card = S.roster.card/2 := hL
        have heR : R.roster.card = S.roster.card-S.roster.card/2 := hR
        omega
      change (∫⁻ seed, ((S.localEvalCharge profile seed +
        (evalCharge profile seed f L + evalCharge profile seed f R) : ℕ) : ℝ≥0∞) ∂seedLaw) ≤ _
      simp only [Nat.cast_add]
      rw [lintegral_add_left (meas S),
        lintegral_add_left (evalCharge_measurable_given profile meas f L)]
      exact (add_le_add hl (add_le_add (ih L) (ih R))).trans_eq (by
        have he : 111*S.roster.card + (111*L.roster.card*f + 111*R.roster.card*f) =
            111*S.roster.card*(f+1) := by
          rw [← hsum]
          ring
        exact_mod_cast he)

private theorem family_bind_context {n : ℕ} {X α β : Type}
    [MeasurableSpace X] [MeasurableSpace α] [MeasurableSpace β]
    {f : X → IntervalProgram n α} {g : X → α → IntervalProgram n β}
    (hf : Family f) (hg : Family (fun p : X × α => g p.1 p.2)) :
    Family (fun x => (f x).bind (g x)) := family_bind hf hg

instance selectionNodeMeasurableSpace {n : ℕ} : MeasurableSpace (SelectionNode n) :=
  MeasurableSpace.comap (fun S => (S.roster,S.interval)) inferInstance

@[fun_prop] theorem measurable_nodeRoster {n : ℕ} : Measurable (@SelectionNode.roster n) :=
  measurable_fst.comp (comap_measurable _)

@[fun_prop] theorem measurable_nodeInterval {n : ℕ} : Measurable (@SelectionNode.interval n) :=
  measurable_snd.comp (comap_measurable _)

@[fun_prop] theorem measurable_nodeMk {n : ℕ} :
    Measurable (fun p : Finset (Agent n) × Interval => SelectionNode.mk p.1 p.2) :=
  measurable_comap_iff.mpr measurable_id

private theorem measurable_lookup {K A : Type} [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [MeasurableSpace A] :
    Measurable (fun p : K × (K → A) => p.2 p.1) :=
  measurable_from_prod_countable_right measurable_pi_apply

private theorem measurable_belowAt {X : Type} [MeasurableSpace X] {n : ℕ}
    (roster : X → Finset (Agent n)) (target values : X → Agent n → ℝ) (pivot : X → Agent n)
    (hr : Measurable roster) (ht : Measurable target) (hv : Measurable values)
    (hp : Measurable pivot) : Measurable (fun x => belowAt (roster x) (target x) (values x) (pivot x)) := by
  apply measurable_to_countable'
  intro S
  have he : (fun x => belowAt (roster x) (target x) (values x) (pivot x)) ⁻¹' {S} =
      ⋂ i : Agent n, {x | (i ∈ roster x ∧ comesBefore (target x) (values x) (pivot x) i) ↔ i ∈ S} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    rw [Finset.ext_iff]
    simp only [belowAt, Finset.mem_filter]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hm : MeasurableSet {x | i ∈ roster x} :=
    (Set.to_countable {r : Finset (Agent n) | i ∈ r}).measurableSet.preimage hr
  have hl := (measurable_pi_apply i).comp ht
  have hu := (measurable_pi_apply i).comp hv
  have hpivot : MeasurableSet {x | i < pivot x} :=
    (Set.to_countable {j : Agent n | i < j}).measurableSet.preimage hp
  have hcb : MeasurableSet {x | comesBefore (target x) (values x) (pivot x) i} :=
    (measurableSet_lt hl hu).union ((measurableSet_eq_fun hl hu).inter hpivot)
  by_cases hmS : i ∈ S
  · simp only [hmS, iff_true]
    exact hm.inter hcb
  · simp only [hmS, iff_false]
    exact (hm.inter hcb).compl

private theorem readPrefixValues_family {n : ℕ} :
    Family (fun p : Finset (Agent n) × Point => readPrefixValues p.1 p.2) := by
  unfold readPrefixValues
  exact family_queryAgents_by (query := fun p : Finset (Agent n) × Point =>
    fun i => IntervalProgram.evalPrefix i p.2)
    (fun i => family_comp (f := fun p : Agent n × Point => IntervalProgram.evalPrefix p.1 p.2)
      (g := fun p : Finset (Agent n) × Point => (i,p.2)) family_eval
      (measurable_const.prodMk measurable_snd))
    measurable_fst (fun (r : Finset (Agent n)) => r.sort (· ≤ ·))
    (current := fun _ _ => 0) measurable_const

private theorem quickSelect_family {n : ℕ} (fuel : ℕ) :
    ∀ {X : Type} [MeasurableSpace X]
      (target : X → Agent n → ℝ) (tape : X → Seed) (pool : X → Finset (Agent n))
      (desired trial : X → ℕ),
      Measurable target → Measurable tape → Measurable pool → Measurable desired → Measurable trial →
      Family (fun x => quickSelect (target x) (tape x) fuel (pool x) (desired x) (trial x)) := by
  induction fuel with
  | zero => intro X _ target tape pool desired trial ht hT hp hd hj; exact family_done _ measurable_const
  | succ fuel ih =>
    intro X _ target tape pool desired trial ht hT hp hd hj
    refine family_countable (f := fun R x => quickSelect (target x) (tape x) (fuel+1) R (desired x) (trial x)) ?_ hp
    intro R
    by_cases hR : R.Nonempty
    · let pivot : X → Agent n := fun x => UniformChoice.draw R hR (tape x (trial x))
      have hP : Measurable pivot :=
        (UniformChoice.measurable_draw R hR).comp (measurable_lookup.comp (hj.prodMk hT))
      simp only [quickSelect, dite_eq_left hR]
      apply family_bind_context
      · exact family_comp (f := fun p : Agent n × ℝ => IntervalProgram.cutPrefix p.1 p.2)
          family_cut (hP.prodMk (measurable_lookup.comp (hP.prodMk ht)))
      · apply family_option
        · exact family_done _ measurable_const
        · apply family_bind_context
          · exact family_comp (f := fun p : Finset (Agent n) × Point => readPrefixValues p.1 p.2)
              readPrefixValues_family (measurable_const.prodMk measurable_snd)
          · let U := (X × Point) × (Agent n → ℝ)
            let b : U → Finset (Agent n) := fun p => belowAt R (target p.1.1) p.2 (pivot p.1.1)
            let rank : U → ℕ := fun p => (b p).card+1
            have hx : Measurable (fun p : U => p.1.1) := measurable_fst.fst
            have hb : Measurable b := measurable_belowAt _ _ _ _ measurable_const (ht.comp hx)
              measurable_snd (hP.comp hx)
            have hr : Measurable rank :=
              (measurable_of_countable (fun s : Finset (Agent n) => s.card+1)).comp hb
            have hd' := hd.comp hx
            have hNext : Measurable (fun p : U => trial p.1.1 + 1) :=
              (measurable_of_countable (fun j : ℕ => j+1)).comp (hj.comp hx)
            have hf : Measurable (fun p : U => (R.erase (pivot p.1.1)) \ b p) :=
              (measurable_of_countable (fun v : Agent n × Finset (Agent n) =>
                (R.erase v.1) \ v.2)).comp ((hP.comp hx).prodMk hb)
            have hdiff : Measurable (fun p : U => desired p.1.1 - rank p) :=
              (measurable_of_countable (fun v : ℕ × ℕ => v.1 - v.2)).comp (hd'.prodMk hr)
            apply family_ite (measurableSet_lt hr hd')
            · exact ih _ _ _ _ _ (ht.comp hx) (hT.comp hx) hf hdiff hNext
            · apply family_ite (measurableSet_lt hd' hr)
              · exact ih _ _ _ _ _ (ht.comp hx) (hT.comp hx) hb hd' hNext
              · exact family_done _ (measurable_some.comp ((hP.comp hx).prodMk measurable_fst.snd))
    · simp only [quickSelect, dite_eq_right hR]
      exact family_done _ measurable_const

private theorem nodeTargets_measurable {n : ℕ} {X : Type} [MeasurableSpace X]
    (k : X → ℕ) (left right : X → Agent n → ℝ)
    (hk : Measurable k) (hl : Measurable left) (hr : Measurable right) :
    Measurable (fun x => nodeTargets (k x) (left x) (right x)) := by
  apply Measurable.of_eval
  intro i
  have fraction : Measurable (fun x => ((k x / 2 : ℕ) : ℝ) / (k x : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => ((k / 2 : ℕ) : ℝ) / k)).comp hk
  have l := (measurable_pi_apply i).comp hl
  have r := (measurable_pi_apply i).comp hr
  exact l.add (fraction.mul (r.sub l))

private theorem terminalNode_measurable {n : ℕ} : Measurable (@terminalNode n) := by
  classical
  have m (group : Finset (Agent n)) : Measurable (fun I : Interval =>
      if h : group.Nonempty then LocalDivision.singleton (group.min' h) I else ⟨0, Fin.elim0⟩) := by
    by_cases h : group.Nonempty
    · have form : Measurable (fun I : Interval => (group.min' h, I)) :=
        measurable_const.prodMk measurable_id
      have hLocal := measurable_localSingleton.comp form
      change Measurable (fun I : Interval => LocalDivision.singleton (group.min' h) I) at hLocal
      simpa only [dite_eq_left h] using hLocal
    · simpa only [dite_eq_right h] using
        (measurable_const : Measurable (fun _ : Interval => (⟨0, Fin.elim0⟩ : Division n)))
  exact (measurable_from_prod_countable_right (f := fun p : Finset (Agent n) × Interval =>
    if h : p.1.Nonempty then LocalDivision.singleton (p.1.min' h) p.2 else ⟨0, Fin.elim0⟩) m).comp
    (measurable_nodeRoster.prodMk measurable_nodeInterval)

private theorem nodeFallback_family {n : ℕ} : Family (@nodeFallback n) := by
  have span : Measurable (fun S : SelectionNode n => S.interval) := measurable_nodeInterval
  have finish : Measurable (fun S : SelectionNode n => S.interval.2.1) := measurable_snd.fst.comp span
  have roster : Measurable (fun S : SelectionNode n => S.roster) := measurable_nodeRoster
  have entry : Measurable (fun S : SelectionNode n =>
      (⟨S.interval,S.interval.2.1,S.roster,∅⟩ : Subsistence n)) :=
    subs_mk.comp (span.prodMk (finish.prodMk (roster.prodMk measurable_const)))
  exact family_comp (f := fun p : Subsistence n × ℝ => lateEarly p.1 p.2)
    (g := fun S : SelectionNode n => (⟨S.interval,S.interval.2.1,S.roster,∅⟩, 1/(n : ℝ)))
    lateEarly_measurable (entry.prodMk measurable_const)

private theorem cappedAllocation_family {n : ℕ} (fuel : ℕ) :
    ∀ {X : Type} [MeasurableSpace X] (tape : X → Seed) (node : X → ℕ) (S : X → SelectionNode n),
      Measurable tape → Measurable node → Measurable S →
      Family (fun x => cappedAllocation (tape x) fuel (node x) (S x)) := by
  classical
  induction fuel with
  | zero =>
    intro X _ tape node S ht hn hS
    exact family_done _ (terminalNode_measurable.comp hS)
  | succ fuel ih =>
    intro X _ tape node S ht hn hS
    let roster (x : X) := (S x).roster
    let interval (x : X) := (S x).interval
    have hr : Measurable roster := measurable_nodeRoster.comp hS
    have hI : Measurable interval := measurable_nodeInterval.comp hS
    have small : MeasurableSet {x | (roster x).card ≤ 1} :=
      (Set.to_countable {r : Finset (Agent n) | r.card ≤ 1}).measurableSet.preimage hr
    simp only [cappedAllocation]
    apply family_ite small
    · exact family_done _ (terminalNode_measurable.comp hS)
    · apply family_bind_context (family_comp readPrefixValues_family (hr.prodMk (measurable_fst.comp hI)))
      let V := Agent n → ℝ
      let X₁ := X × V
      let X₂ := X₁ × V
      let X₃ := X₂ × (Agent n × Point)
      let X₄ := X₃ × V
      have h₁ : Measurable (fun p : X₁ => p.1) := measurable_fst
      have h₂ : Measurable (fun p : X₂ => p.1.1) := measurable_fst.fst
      have h₃ : Measurable (fun p : X₃ => p.1.1.1) := measurable_fst.fst.fst
      have h₄ : Measurable (fun p : X₄ => p.1.1.1.1) := measurable_fst.fst.fst.fst
      apply family_bind_context
      · exact family_comp readPrefixValues_family
          ((hr.comp h₁).prodMk ((measurable_snd.fst.comp hI).comp h₁))
      · let target (p : X₂) := nodeTargets (roster p.1.1).card p.1.2 p.2
        have card : Measurable (fun p : X₂ => (roster p.1.1).card) :=
          (measurable_of_countable (fun s : Finset (Agent n) => s.card)).comp (hr.comp h₂)
        have targetM : Measurable target :=
          nodeTargets_measurable _ _ _ card measurable_fst.snd measurable_snd
        have desiredM : Measurable (fun p : X₂ => (roster p.1.1).card / 2) :=
          (measurable_of_countable (fun k : ℕ => k / 2)).comp card
        apply family_bind_context
        · refine family_countable (f := fun cap (p : X₂) =>
              quickSelect (target p) (fun trial => tape p.1.1 (drawIndex n (node p.1.1) trial))
                cap (roster p.1.1) ((roster p.1.1).card / 2) 0)
              ?_ ((measurable_of_countable selectionCap).comp card)
          intro cap
          simpa only [drawIndex] using quickSelect_family cap target (fun p : X₂ => tape p.1.1)
            (fun p : X₂ => roster p.1.1) (fun p : X₂ => (roster p.1.1).card / 2) (fun _ => 0)
            targetM (ht.comp h₂) (hr.comp h₂) desiredM measurable_const
        · apply family_option
          · exact family_comp nodeFallback_family (hS.comp h₂)
          · apply family_bind_context
            · exact family_comp readPrefixValues_family ((hr.comp h₃).prodMk measurable_snd.snd)
            · let below (p : X₄) := belowAt (roster p.1.1.1.1) (target p.1.1) p.2 p.1.2.1
              have hb : Measurable below := measurable_belowAt _ _ _ _ (hr.comp h₄)
                (targetM.comp measurable_fst.fst) measurable_snd measurable_fst.snd.fst
              let left (p : X₄) := insert p.1.2.1 (below p)
              have hl : Measurable left :=
                (measurable_of_countable (fun p : Agent n × Finset (Agent n) => insert p.1 p.2)).comp
                  (measurable_fst.snd.fst.prodMk hb)
              let right (p : X₄) := roster p.1.1.1.1 \ left p
              have hright : Measurable right :=
                (measurable_of_countable (fun p : Finset (Agent n) × Finset (Agent n) => p.1 \ p.2)).comp
                  ((hr.comp h₄).prodMk hl)
              let spans (p : X₄) := Fallback.splitInterval (interval p.1.1.1.1) p.1.2.2
              have hspan : Measurable spans :=
                measurable_splitInterval.comp ((hI.comp h₄).prodMk measurable_fst.snd.snd)
              let nodeL (p : X₄) := 2 * node p.1.1.1.1
              let nodeR (p : X₄) := 2 * node p.1.1.1.1 + 1
              have hnL : Measurable nodeL := (measurable_of_countable (fun k : ℕ => 2*k)).comp (hn.comp h₄)
              have hnR : Measurable nodeR := (measurable_of_countable (fun k : ℕ => 2*k+1)).comp (hn.comp h₄)
              have hL : Measurable (fun p : X₄ => SelectionNode.mk (left p) (spans p).1) :=
                measurable_nodeMk.comp (hl.prodMk (measurable_fst.comp hspan))
              have hR : Measurable (fun p : X₄ => SelectionNode.mk (right p) (spans p).2) :=
                measurable_nodeMk.comp (hright.prodMk (measurable_snd.comp hspan))
              let goLeft (p : X₄) : IntervalProgram n (Division n) :=
                cappedAllocation (tape p.1.1.1.1) fuel (nodeL p) ⟨left p,(spans p).1⟩
              let goRight (p : X₄) : IntervalProgram n (Division n) :=
                cappedAllocation (tape p.1.1.1.1) fuel (nodeR p) ⟨right p,(spans p).2⟩
              have familyL : Family goLeft := ih _ _ _ (ht.comp h₄) hnL hL
              have familyR : Family goRight := ih _ _ _ (ht.comp h₄) hnR hR
              exact family_bind familyL (family_bind (family_comp familyR measurable_fst)
                (family_done _ (Concatenation.measurable_append.comp
                  (measurable_fst.snd.prodMk measurable_snd))))

theorem cappedTree_measurable {n : ℕ} : Family (@cappedTree n) := by
  have tapeM : Measurable (fun tape : Fin (tapeSize n) → Point =>
      fun j : ℕ => if h : j < tapeSize n then tape ⟨j,h⟩ else 0) := by
    apply Measurable.of_eval
    intro j
    by_cases h : j < tapeSize n
    · simpa only [dite_eq_left h] using measurable_pi_apply (⟨j,h⟩ : Fin (tapeSize n))
    · simpa only [dite_eq_right h] using
        (measurable_const : Measurable (fun _ : (Fin (tapeSize n) → Point) => (0 : Point)))
  exact cappedAllocation_family _ _ _ _ tapeM measurable_const measurable_const


private theorem localEvalCharge_measurable {n : ℕ} (S : SelectionNode n)
    (profile : NormalizedProfile n) :
    Measurable (fun tape : Seed => (S.localEvalCharge profile tape : ℝ≥0∞)) := by
  let k := S.roster.card
  let m := fun tape => RandomizedSelection.trialCosts (orderedKey (S.marks profile)) id
    tape (selectionCap k) S.roster (k/2) 0
  have hm : Measurable m := RandomizedSelection.trialCosts_measurable _ _ _ _ _ _
  have hscan : Measurable (fun tape => ((m tape).1 : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp hm.fst
  have hfail : Measurable (fun tape => if (m tape).2.isNone then (1 : ℝ≥0∞) else 0) :=
    measurable_failure.comp hm.snd
  have hMeas : Measurable (fun tape => ((3*k : ℕ) : ℝ≥0∞) +
      ((m tape).1 + ((100*k^2 : ℕ) : ℝ≥0∞) * (if (m tape).2.isNone then 1 else 0))) :=
    measurable_const.add (hscan.add (measurable_const.mul hfail))
  convert hMeas using 1
  funext tape
  unfold SelectionNode.localEvalCharge
  change ((3*k + (m tape).1 + (if (m tape).2.isNone then 100*k^2 else 0) : ℕ) : ℝ≥0∞) = _
  cases hz : (m tape).2.isNone <;> simp [hz, add_assoc]

private theorem localEvalCharge_integral {n : ℕ} (S : SelectionNode n)
    (profile : NormalizedProfile n) (hk : 2 ≤ S.roster.card) :
    (∫⁻ tape, (S.localEvalCharge profile tape : ℝ≥0∞) ∂seedLaw) ≤ (111*S.roster.card : ℕ) := by
  let key := orderedKey (S.marks profile)
  have hd : 1 ≤ S.roster.card/2 ∧ S.roster.card/2 ≤ S.roster.card := by omega
  obtain ⟨hscan,hfail⟩ := RandomizedSelection.trialCosts_expectation key
    (orderedKey_injective _) id Function.injective_id (selectionCap S.roster.card)
      S.roster (S.roster.card/2) hd
  exact localEvalCharge_integral_given S profile hk
    (RandomizedSelection.trialCosts_measurable _ _ _ _ _ _) hscan hfail

private def evaluationConstant : ℝ := 222 / Real.log 2

private theorem evaluationConstant_pos : 0 < evaluationConstant :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

private theorem cappedTree_eval_bound {n : ℕ} (hn : 2 ≤ n) (profile : NormalizedProfile n)
    (hungry : Hungry profile) (oracle : RobertsonWebb.Oracle (Agent n)) (ho : oracle.Valid profile) :
    (∫⁻ seed : Seed, (AddedEvals [] ((cappedTree (fun i => seed i.val)).run oracle []).2 :
      ℝ≥0∞) ∂seedLaw) ≤ ENNReal.ofReal (evaluationConstant * nLogN n) := by
  calc
    _ ≤ ∫⁻ seed : Seed, (evalCharge profile seed (Nat.clog 2 n) (canonicalRoot n) :
        ℝ≥0∞) ∂seedLaw := by
      apply lintegral_mono
      intro seed
      dsimp only
      exact_mod_cast (cappedTree_pathwise hn profile hungry oracle ho seed).2.2.2.2.2.2
    _ ≤ (111*n*Nat.clog 2 n : ℕ) := by
      simpa [canonicalRoot] using evalCharge_integral_given profile
        (fun S => localEvalCharge_measurable S profile) (fun S => localEvalCharge_integral S profile)
        (Nat.clog 2 n) (canonicalRoot n)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      unfold evaluationConstant nLogN
      have ht := mul_le_mul_of_nonneg_left (clog_le_real_log n hn)
        (by positivity : 0 ≤ 111*(n : ℝ))
      calc
        _ ≤ _ := ht
        _ = _ := by ring

theorem cappedTree_cake_tapeCorrect {n : ℕ} (hn : 2 ≤ n) :
    TapeCorrect (@cappedTree n) Hungry .cake (81*n) (evaluationConstant * nLogN n) := by
  intro profile hprofile policy hpolicy
  let oracle := detOracle profile policy
  have hOracle := detOracle_valid profile policy hpolicy
  refine ⟨?_, cappedTree_eval_bound hn profile hprofile oracle hOracle⟩
  intro seed
  obtain ⟨htrace,hcomplete,hfair,hconn,hknown,hcut,_⟩ :=
    cappedTree_pathwise hn profile hprofile oracle hOracle seed
  refine ⟨htrace,hcomplete,hfair,hconn,?_,by exact_mod_cast hcut⟩
  exact fun j => ⟨Or.inr (Or.inr (hknown j).1), Or.inr (Or.inr (hknown j).2)⟩

theorem cappedTree_tapeCorrect :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ n : ℕ, 2 ≤ n → TapeCorrect (@cappedTree n) Hungry .cake (C*n) (E*nLogN n) :=
  ⟨81,evaluationConstant,by norm_num,evaluationConstant_pos,fun _ => cappedTree_cake_tapeCorrect⟩

def cappedQuickSelectCake (n : ℕ) : Protocol n :=
  compile (tapeSize n) cappedTree cappedTree_measurable

theorem cappedQuickSelectCake_spec :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧
      ∀ n : ℕ, 2 ≤ n → let p := cappedQuickSelectCake n
        RandPrefix p Hungry ∧
        RandSolves p Hungry .cake 0 (fun h D => D.Connected ∧ EndpointsFromCuts h.HasCut D) ∧
        ∀ profile, Hungry profile → ∀ policy, policy.Legal (cakeProfile profile) →
          (∀ seed, p.cutCost (cakeProfile profile) policy seed ≤ ENNReal.ofReal (C * n)) ∧
          p.expectedEvals (cakeProfile profile) policy ≤ ENNReal.ofReal (E * nLogN n) :=
  ⟨81,evaluationConstant,by norm_num,evaluationConstant_pos,fun n hn =>
    compile_spec (tapeSize n) cappedTree cappedTree_measurable Hungry .cake _ _
      (cappedTree_cake_tapeCorrect hn)⟩

private theorem cappedTree_burnt_tapeCorrect {n : ℕ} (hn : 2 ≤ n) :
    TapeCorrect (fun tape : Fin (tapeSize n) → Point => MeasurableCopies.burntTree (cappedTree tape))
      Hungry .burntCake (81*n) (evaluationConstant * nLogN n) := by
  intro profile hprofile policy hpolicy
  let oracle := detOracle profile policy
  have hOracle := detOracle_valid profile policy hpolicy
  let virtual := CopiesReplay.virtualProfile hn profile
  let vOracle := CopiesReplay.virtualOracle hn profile oracle
  have hvHungry := virtualProfile_hungry hn profile hprofile
  have hvOracle := CopiesReplay.virtualOracle_valid hn profile oracle
  have hseed (seed : Seed) :=
    cappedTree_pathwise hn virtual hvHungry vOracle hvOracle seed
  have hburnt (seed : Seed) :=
    MeasurableCopies.burntTree_spec hn profile oracle hOracle
      (cappedTree (fun i => seed i.val))
      (hseed seed).1 (hseed seed).2.1 (hseed seed).2.2.1 (hseed seed).2.2.2.1
      (fun j => ⟨Or.inr (Or.inr ((hseed seed).2.2.2.2.1 j).1),
        Or.inr (Or.inr ((hseed seed).2.2.2.2.1 j).2)⟩)
  refine ⟨?_, ?_⟩
  · intro seed
    obtain ⟨ht,hc,hp,hd,hk,hC,_⟩ := hburnt seed
    refine ⟨ht,hc,hp,hd,hk,?_⟩
    rw [show AddedCuts [] ((MeasurableCopies.burntTree (cappedTree (fun i => seed i.val))).run oracle []).2 =
      AddedCuts [] ((cappedTree (fun i => seed i.val)).run vOracle []).2 from hC]
    exact_mod_cast (hseed seed).2.2.2.2.2.1
  · apply le_trans (lintegral_mono (fun seed => ?_))
      (cappedTree_eval_bound hn virtual hvHungry vOracle hvOracle)
    dsimp only
    exact_mod_cast (hburnt seed).2.2.2.2.2.2.le

theorem randomized_budget : RandomizedBudget := by
  intro kind
  refine ⟨81,evaluationConstant,by norm_num,evaluationConstant_pos,?_⟩
  intro n hn
  cases kind with
  | cake =>
    exact ⟨cappedQuickSelectCake n,
      compile_spec (tapeSize n) cappedTree cappedTree_measurable Hungry .cake _ _
        (cappedTree_cake_tapeCorrect hn)⟩
  | burntCake =>
    let f := fun tape : Fin (tapeSize n) → Point => MeasurableCopies.burntTree (cappedTree tape)
    have hf : Family f := MeasurableCopies.burntTree_family cappedTree_measurable
    exact ⟨compile (tapeSize n) f hf, compile_spec (tapeSize n) f hf Hungry .burntCake _ _
      (cappedTree_burnt_tapeCorrect hn)⟩

end CutEvalTradeoff.Upper
