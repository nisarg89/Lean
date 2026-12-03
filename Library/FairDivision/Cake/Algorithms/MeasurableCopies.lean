import FairDivision.Cake.Algorithms.CopiesReplay
import FairDivision.Cake.Protocol.MeasuredIntervalProgram
import FairDivision.Cake.Geometry.FiniteSorting

/-! Fixed-tape controller transport through the repeated-copies geometry. -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.MeasurableCopies

open FairDivision.Cake MeasureTheory Set

private def entryLeft {n : ℕ} (entry : Agent n × Interval) (i : Agent n) : Point :=
  if entry.1 = i ∧ (entry.2.1 < entry.2.2.1 ∨
      entry.2.1 = entry.2.2.1 ∧ entry.2.2.2.1 = true ∧ entry.2.2.2.2 = true) then entry.2.1
  else 1

private def measuredHull {n : ℕ} (D : Division n) (i : Agent n) : Point :=
  Finset.univ.inf (fun j : Fin D.1 => entryLeft (D.2 j) i)

private theorem points_nonempty_iff (I : Interval) :
    I.points.Nonempty ↔ I.1 < I.2.1 ∨ I.1 = I.2.1 ∧ I.2.2.1 = true ∧ I.2.2.2 = true := by
  rcases I with ⟨a, b, l, r⟩
  cases l <;> cases r
  · change (Ioo a b).Nonempty ↔ a < b ∨ a = b ∧ false = true ∧ false = true
    simp
  · change (Ioc a b).Nonempty ↔ a < b ∨ a = b ∧ false = true ∧ true = true
    simp
  · change (Ico a b).Nonempty ↔ a < b ∨ a = b ∧ true = true ∧ false = true
    simp
  · change (Icc a b).Nonempty ↔ a < b ∨ a = b ∧ true = true ∧ true = true
    simp [le_iff_lt_or_eq]

private theorem points_left (I : Interval) {x : Point} (hx : x ∈ I.points) : I.1 ≤ x := by
  rcases I with ⟨a,b,l,r⟩
  cases l <;> cases r <;>
    simp only [Interval.points, Set.mem_setOf_eq, Bool.false_eq_true, ite_false, ite_true] at hx <;>
    first | exact hx.1.le | exact hx.1

private theorem points_between (I : Interval) {x : Point} (hl : I.1 < x) (hr : x < I.2.1) :
    x ∈ I.points := by
  rcases I with ⟨a,b,l,r⟩
  cases l <;> cases r <;> simp [Interval.points, hl, hl.le, hr, hr.le]

private theorem sInf_points (I : Interval) (hn : I.points.Nonempty) : sInf I.points = I.1 := by
  apply le_antisymm ?_ (le_sInf fun _ hx => points_left I hx)
  by_contra! hh
  rcases (points_nonempty_iff I).mp hn with hlt | ⟨he,hl,hr⟩
  · obtain ⟨y, hly, hyr⟩ := exists_between (lt_min hh hlt)
    exact (not_lt_of_ge (sInf_le (points_between I hly (lt_min_iff.mp hyr).2))) (lt_min_iff.mp hyr).1
  · have hmem : I.1 ∈ I.points := by simp [Interval.points, he, hl, hr]
    exact (not_lt_of_ge (sInf_le hmem)) hh

private theorem measuredHull_eq {n : ℕ} (D : Division n) (i : Agent n) :
    measuredHull D i = ConnectedGeometry.hullLeft D i := by
  apply le_antisymm
  · refine le_sInf ?_
    intro x hx
    simp only [Division.piece, Set.mem_iUnion] at hx
    obtain ⟨j,hj⟩ := hx
    by_cases he : (D.2 j).1 = i
    · rw [ite_eq_left he] at hj
      have hn := (points_nonempty_iff _).mp ⟨x,hj⟩
      refine (Finset.inf_le (Finset.mem_univ j)).trans ?_
      simpa [entryLeft, he, hn] using points_left _ hj
    · simp [he] at hj
  · apply Finset.le_inf
    intro j _
    unfold entryLeft
    split_ifs with hh
    · rw [← sInf_points _ ((points_nonempty_iff _).mpr hh.2)]
      apply sInf_le_sInf
      intro x hx
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hh.1] using hx⟩
    · exact (ConnectedGeometry.hullLeft D i).2.2

private def outputOrder {n : ℕ} (D : Division n) : Equiv.Perm (Fin n) :=
  FiniteSorting.sortSlots (fun i => ((measuredHull D i : Point) : ℝ)) (Function.Embedding.refl _)

private def outputCut {n : ℕ} (D : Division n) (i : Fin (n+1)) : Point :=
  if hi : i.val < n then measuredHull D (outputOrder D ⟨i.val,hi⟩) else 1

private def outputBoundary {n : ℕ} (D : Division n) (j : ℕ) : Point :=
  clampPoint (1 - Copies.clippedBoundary
    (fun i => ((n-1 : ℕ) : ℝ) * (outputCut D i : ℝ)) j)

/-- An explicit finite computation of the physical output agrees with the
ordered-partition transfer on the certified virtual divisions. -/
def output {n : ℕ} (D : Division n) : Division n :=
  ⟨n, fun j => let lo := outputBoundary D (j.val+1)
                let hi := outputBoundary D j.val
                (outputOrder D j,lo,hi,decide (lo = 0 ∧ lo < hi),true)⟩

private theorem measurable_entryLeft {n : ℕ} (i : Agent n) :
    Measurable (fun a : Agent n × Interval => entryLeft a i) := by
  refine Measurable.ite ?_ measurable_snd.fst measurable_const
  exact (measurableSet_eq_fun measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_snd.fst measurable_snd.snd.fst).union
      ((measurableSet_eq_fun measurable_snd.fst measurable_snd.snd.fst).inter
        ((measurableSet_eq_fun measurable_snd.snd.snd.fst measurable_const).inter
          (measurableSet_eq_fun measurable_snd.snd.snd.snd measurable_const))))

private theorem measuredHull_fixed_measurable {n m : ℕ} (i : Agent n) :
    Measurable (fun a : Fin m → Agent n × Interval => measuredHull ⟨m,a⟩ i) := by
  change Measurable (fun a : Fin m → Agent n × Interval =>
    Finset.univ.inf (fun j : Fin m => entryLeft (a j) i))
  generalize (Finset.univ : Finset (Fin m)) = v
  induction v using Finset.induction_on with
  | empty => simpa using measurable_const
  | insert j v hj hv =>
    simp only [Finset.inf_insert]
    exact ((measurable_entryLeft i).comp (measurable_pi_apply j)).min hv

private theorem outputOrder_fixed_measurable {n m : ℕ} (j : Fin n) :
    Measurable (fun a : Fin m → Agent n × Interval => outputOrder ⟨m,a⟩ j) :=
  (FiniteSorting.measurable_probeSortSlot (Function.Embedding.refl (Fin n)) j).comp
    (Measurable.of_eval fun i => measurable_subtype_coe.comp (measuredHull_fixed_measurable i))

private theorem outputCut_fixed_measurable {n m : ℕ} (j : Fin (n+1)) :
    Measurable (fun a : Fin m → Agent n × Interval => outputCut ⟨m,a⟩ j) := by
  by_cases hj : j.val < n
  · simp only [outputCut, dite_eq_left hj]
    have hm : Measurable (fun p : Agent n × (Fin m → Agent n × Interval) =>
        measuredHull ⟨m,p.2⟩ p.1) :=
      measurable_from_prod_countable_right measuredHull_fixed_measurable
    exact hm.comp ((outputOrder_fixed_measurable ⟨j.val,hj⟩).prodMk measurable_id)
  · simp only [outputCut, dite_eq_right hj]
    exact measurable_const

private theorem measurable_clippedBoundary {n : ℕ} (j : ℕ) :
    Measurable (fun b : Fin (n+1) → ℝ => Copies.clippedBoundary b j) := by
  induction j with
  | zero => simpa [Copies.clippedBoundary] using measurable_const
  | succ j ih =>
    have hm : Measurable (fun b : Fin (n+1) → ℝ =>
        if hj : j+1 < n+1 then (j+1 : ℕ) - b ⟨j+1,hj⟩ else 0) := by
      split_ifs with hj
      · exact measurable_const.sub (measurable_pi_apply _)
      · exact measurable_const
    simp only [Copies.clippedBoundary]
    exact measurable_const.min (ih.max hm)

private theorem outputBoundary_fixed_measurable {n m : ℕ} (j : ℕ) :
    Measurable (fun a : Fin m → Agent n × Interval => outputBoundary ⟨m,a⟩ j) := by
  have hm : Measurable (fun (a : Fin m → Agent n × Interval) (i : Fin (n+1)) =>
      ((n-1 : ℕ) : ℝ) * (outputCut ⟨m,a⟩ i : ℝ)) :=
    Measurable.of_eval fun i => measurable_const.mul
      (measurable_subtype_coe.comp (outputCut_fixed_measurable i))
  have hclamp : Continuous clampPoint := continuous_projIcc
  exact hclamp.measurable.comp
    (measurable_const.sub ((measurable_clippedBoundary j).comp hm))

theorem output_measurable {n : ℕ} : Measurable (@output n) := by
  classical
  refine Measurable.of_comap_le (le_iInf fun m => MeasurableSpace.comap_le_iff_le_map.2 ?_)
  have hmk : Measurable (@Sigma.mk ℕ (fun j => Fin j → Agent n × Interval) n) :=
    Measurable.of_le_map (iInf_le
      (fun j : ℕ => (inferInstance : MeasurableSpace (Fin j → Agent n × Interval)).map (Sigma.mk j)) n)
  let fn (a : Fin m → Agent n × Interval) (j : Fin n) : Agent n × Interval :=
    let lo := outputBoundary ⟨m,a⟩ (j.val+1)
    let hi := outputBoundary ⟨m,a⟩ j.val
    (outputOrder ⟨m,a⟩ j,lo,hi,decide (lo = 0 ∧ lo < hi),true)
  change Measurable ((@Sigma.mk ℕ (fun j => Fin j → Agent n × Interval) n) ∘ fn)
  apply hmk.comp
  apply Measurable.of_eval
  intro j
  let lo := fun a : Fin m → Agent n × Interval => outputBoundary ⟨m,a⟩ (j.val+1)
  let hi := fun a : Fin m → Agent n × Interval => outputBoundary ⟨m,a⟩ j.val
  have hl : Measurable lo := outputBoundary_fixed_measurable _
  have hr : Measurable hi := outputBoundary_fixed_measurable _
  have hd : Measurable (fun a => decide (lo a = 0 ∧ lo a < hi a)) := by
    have hs : MeasurableSet {a | lo a = 0 ∧ lo a < hi a} :=
      (measurableSet_eq_fun hl (measurable_const (a := (0 : Point)))).inter
        (measurableSet_lt (measurable_subtype_coe.comp hl) (measurable_subtype_coe.comp hr))
    let choice := fun (a : Fin m → Agent n × Interval) =>
      if lo a = 0 ∧ lo a < hi a then true else false
    have hh : Measurable choice := Measurable.ite hs measurable_const measurable_const
    have he : (fun a => decide (lo a = 0 ∧ lo a < hi a)) = choice := by
      funext a
      change decide (lo a = 0 ∧ lo a < hi a) =
        (if lo a = 0 ∧ lo a < hi a then true else false)
      by_cases h : lo a = 0 ∧ lo a < hi a
      · exact (decide_eq_true h).trans (ite_eq_left h).symm
      · exact (decide_eq_false h).trans (ite_eq_right h).symm
    rwa [he]
  exact (outputOrder_fixed_measurable j).prodMk
    (hl.prodMk (hr.prodMk (hd.prodMk measurable_const)))

theorem output_eq {n : ℕ} (D : Division n) (complete : D.Complete) (connected : D.Connected)
    (positive : ConnectedGeometry.positiveCount D = n) :
    output D = Copies.transferDivision D := by
  rw [Copies.transferDivision, dite_eq_left ⟨complete,connected,positive⟩]
  let A := ConnectedGeometry.orderedPartition D complete connected positive
  let observed (i : Agent n) : ℝ := measuredHull D i
  have hA : StrictMono (observed ∘ A.order) := by
    intro a b hab
    simpa only [Function.comp_apply, observed, measuredHull_eq] using
      (show (ConnectedGeometry.hullLeft D (A.order a) : ℝ) <
        (ConnectedGeometry.hullLeft D (A.order b) : ℝ) from
      (ConnectedGeometry.orderedPartition_order_strictMono D complete connected positive) hab)
  have ho : Monotone (observed ∘ outputOrder D) :=
    FiniteSorting.sortSlots_cost_mono observed (Function.Embedding.refl (Fin n))
  have he₁ := (Tuple.comp_sort_eq_comp_iff_monotone (f := observed) (σ := outputOrder D)).2 ho
  have he₂ := (Tuple.comp_sort_eq_comp_iff_monotone (f := observed) (σ := A.order)).2 hA.monotone
  have hinj : Function.Injective observed := by
    intro i j he
    obtain ⟨ii, rfl⟩ := A.order.surjective i
    obtain ⟨jj, rfl⟩ := A.order.surjective j
    rw [hA.injective he]
  have horder : outputOrder D = A.order := by
    apply Equiv.ext
    intro j
    exact hinj (congrFun (he₁.trans he₂.symm) j)
  have hcut : outputCut D = A.boundary := by
    funext j
    by_cases hj : j.val < n
    · rw [outputCut, dite_eq_left hj, horder, measuredHull_eq]
      change ConnectedGeometry.hullLeft D (A.order ⟨j.val,hj⟩) =
        (ConnectedGeometry.positiveBoundary D complete connected)
          (Fin.cast (congrArg Nat.succ positive.symm) j)
      simp only [ConnectedGeometry.positiveBoundary]
      split_ifs with hh
      · rfl
      · exact (hh (by simpa [positive] using hj)).elim
    · rw [outputCut, dite_eq_right hj]
      rw [show j = Fin.last n from Fin.ext (by simp; omega)]
      exact A.last.symm
  have hboundary (j : ℕ) : outputBoundary D j = Copies.physicalBoundary A j := by
    unfold outputBoundary Copies.physicalBoundary
    rw [hcut]
    change clampPoint (1-Copies.clippedBoundary (Copies.boundaryCoordinate A) j) = _
    exact projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr (Copies.clippedBoundary_bounds _ _).2,
      sub_le_self _ (Copies.clippedBoundary_bounds _ _).1⟩
  simp only [output, Copies.physicalDivision, horder, hboundary]
  rfl

open MeasurableIntervalProgram

private def request {n : ℕ} (r : ℕ) : Query n → Query n
  | .inl (i, _, x) => .inl (i, 0, Copies.projectPoint r x)
  | .inr (i, _, a) => .inr (i, 0, Copies.fractionalPart ((r : ℝ)*a))

private def virtualAmount (r : ℕ) (x : Point) (v : ℝ) : ℝ :=
  (((⌊(r : ℝ)*(x : ℝ)⌋ : ℤ) : ℝ)+v)/(r : ℝ)

private def virtualMark (r : ℕ) (a : ℝ) (y : Point) : Point :=
  let t := (r : ℝ)*a
  if Copies.fractionalPart t = 0 then clampPoint a
  else clampPoint (((⌊t⌋ : ℤ)+(y : ℝ))/r)

private def response {n : ℕ} (r : ℕ) : Query n → Reply → Reply
  | .inl (_,_,x), some (.inl v) => some (.inl (virtualAmount r x v))
  | .inr (_,_,a), some (.inr y) => some (.inr (virtualMark r a y))
  | _, _ => none

private def toPhysical {n : ℕ} {α : Type} (r : ℕ) : Signal n α → Signal n α :=
  Sum.map (request r) id

private theorem measurable_projectPoint (r : ℕ) : Measurable (Copies.projectPoint r) := by
  exact (measurable_fract.comp (measurable_const.mul measurable_subtype_coe)).subtype_mk

private theorem measurable_request {n : ℕ} (r : ℕ) : Measurable (request (n := n) r) := by
  apply Measurable.sumElim
  · exact measurable_inl.comp (measurable_fst.prodMk
      (measurable_const.prodMk ((measurable_projectPoint r).comp measurable_snd.snd)))
  · exact measurable_inr.comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_fract.comp
        (measurable_const.mul measurable_snd.snd))))

private theorem measurable_virtualAmount (r : ℕ) :
    Measurable (fun p : Point × ℝ => virtualAmount r p.1 p.2) := by
  let mult : Point × ℝ → ℝ := fun p => (r : ℝ)*(p.1 : ℝ)
  have hm : Measurable mult := measurable_const.mul (measurable_subtype_coe.comp measurable_fst)
  have hInt : Measurable (fun j : ℤ => (j : ℝ)) := measurable_of_countable _
  exact ((hInt.comp (Int.measurable_floor.comp hm)).add measurable_snd).div_const _

private theorem measurable_virtualMark (r : ℕ) :
    Measurable (fun p : ℝ × Point => virtualMark r p.1 p.2) := by
  let t : ℝ × Point → ℝ := fun p => (r : ℝ)*p.1
  have ht : Measurable t := measurable_const.mul measurable_fst
  have hz := measurableSet_eq_fun (measurable_fract.comp ht) (measurable_const (a := 0))
  have hInt : Measurable (fun j : ℤ => (j : ℝ)) := measurable_of_countable _
  have hClamp : Continuous clampPoint := continuous_projIcc
  exact Measurable.ite hz (hClamp.measurable.comp measurable_fst)
    (hClamp.measurable.comp (((hInt.comp (Int.measurable_floor.comp ht)).add
      (measurable_subtype_coe.comp measurable_snd)).div_const _))

set_option maxHeartbeats 800000 in
private theorem measurable_response {n : ℕ} (r : ℕ) :
    Measurable (fun p : Query n × Reply => response r p.1 p.2) := by
  let left : ℝ × Query n → Reply := fun p => response r p.2 (some (.inl p.1))
  let right : Point × Query n → Reply := fun p => response r p.2 (some (.inr p.1))
  have hle : Measurable (fun p : ℝ × EvalQuery n => left (p.1,.inl p.2)) := by
    let pair : ℝ × EvalQuery n → Point × ℝ := fun p => (p.2.2.2,p.1)
    have hpair : Measurable pair := measurable_snd.snd.snd.prodMk measurable_fst
    have hl : Measurable (fun v : ℝ => (some (.inl v) : Reply)) :=
      measurable_some.comp measurable_inl
    change Measurable (fun p : ℝ × EvalQuery n => (some (.inl (virtualAmount r (pair p).1 (pair p).2)) : Reply))
    exact hl.comp ((measurable_virtualAmount r).comp hpair)
  have hlc : Measurable (fun p : ℝ × CutQuery n => left (p.1,.inr p.2)) :=
    (measurable_const (a := (none : Reply)))
  have hre : Measurable (fun p : Point × EvalQuery n => right (p.1,.inl p.2)) :=
    (measurable_const (a := (none : Reply)))
  have hrc : Measurable (fun p : Point × CutQuery n => right (p.1,.inr p.2)) := by
    let pair : Point × CutQuery n → ℝ × Point := fun p => (p.2.2.2,p.1)
    have hpair : Measurable pair := measurable_snd.snd.snd.prodMk measurable_fst
    have hr : Measurable (fun y : Point => (some (.inr y) : Reply)) :=
      measurable_some.comp measurable_inr
    change Measurable (fun p : Point × CutQuery n => (some (.inr (virtualMark r (pair p).1 (pair p).2)) : Reply))
    exact hr.comp ((measurable_virtualMark r).comp hpair)
  have hl : Measurable left := Replay.measurable_prod_sum (f := left) hle hlc
  have hr : Measurable right := Replay.measurable_prod_sum (f := right) hre hrc
  let tagged : Query n × (ℝ ⊕ Point) → Reply := fun p => response r p.1 (some p.2)
  have ht : Measurable tagged := Replay.measurable_prod_sum (f := tagged)
    (hl.comp measurable_swap) (hr.comp measurable_swap)
  have hn : Measurable (fun q : Query n => response r q none) := by
    have he : (fun q : Query n => response r q none) = fun _ => none := by
      funext q
      cases q <;> rfl
    rw [he]
    exact measurable_const
  exact measurable_prod_option hn ht

private theorem measurable_toPhysical {n : ℕ} {α : Type} [MeasurableSpace α] (r : ℕ) :
    Measurable (toPhysical (n := n) (α := α) r) :=
  (measurable_inl.comp (measurable_request r)).sumElim measurable_inr

private def asQuery {n : ℕ} : RobertsonWebb.Query (Agent n) → Query n
  | .eval i l x _ => .inl (i,l,x)
  | .cut i l v => .inr (i,l,v)

private def decode {n : ℕ} :
    (q : RobertsonWebb.Query (Agent n)) → Reply → Option q.Reply
  | .eval .., some (.inl v) => some v
  | .cut .., some (.inr x) => some (some x)
  | _, _ => none

private theorem parse_ask {n : ℕ} {α : Type} (q : RobertsonWebb.Query (Agent n))
    (next : q.Reply → IntervalProgram n α) (input : Input) (j : ℕ) :
    parse (.ask q next) input j =
      match decode q (input j) with
      | none => .inl (asQuery q)
      | some answer => parse (next answer) input (j+1) := by
  cases q <;> cases h : input j with
  | none => simp [parse, h, decode, asQuery]
  | some e => cases e <;> simp [parse, h, decode, asQuery]

private theorem decode_response {n : ℕ} (r : ℕ) (q : RobertsonWebb.Query (Agent n)) (a : Reply) :
    decode q (response r (asQuery q) a) =
      (decode (Copies.translateQuery r q) a).map (Copies.translateReply r q) := by
  cases q <;> cases a with
  | none => rfl
  | some e => cases e <;> rfl

private theorem asQuery_translate {n : ℕ} (r : ℕ) (q : RobertsonWebb.Query (Agent n)) :
    asQuery (Copies.translateQuery r q) = request r (asQuery q) := by
  cases q <;> rfl

/-- Construct the initial consecutive block of virtual replies. -/
private def rebuild {n : ℕ} {α : Type} (r : ℕ) (raw : Input) :
    ℕ → IntervalProgram n α → ℕ → Input
  | 0, _, _ => fun _ => none
  | fuel+1, .done _, _ => fun _ => none
  | fuel+1, .ask q next, j =>
    let v := response r (asQuery q) (raw j)
    match decode q v with
    | some a => Function.update (rebuild r raw fuel (next a) (j+1)) j v
    | none => fun _ => none

private def extendReplies {n : ℕ} {α : Type} (r : ℕ) (raw : Input)
    (t : IntervalProgram n α) (j fuel : ℕ) (previous : Input) : Input :=
  if fuel = 0 ∨ (previous (j+fuel-1)).isSome then
    match parse t previous j with
    | .inl q => Function.update previous (j+fuel) (response r q (raw (j+fuel)))
    | .inr _ => previous
  else previous

private theorem parse_update_left {n : ℕ} {α : Type} (t : IntervalProgram n α)
    (input : Input) (j : ℕ) (reply : Reply) :
    parse t (Function.update input j reply) (j+1) = parse t input (j+1) :=
  parse_congr_after _ _ (fun k h => Function.update_of_ne (by omega) _ _)

private theorem response_none_of_decode_none {n : ℕ} (r : ℕ)
    (q : RobertsonWebb.Query (Agent n)) (a : Reply)
    (h : decode q (response r (asQuery q) a) = none) : response r (asQuery q) a = none := by
  cases q <;> cases a with
  | none => rfl
  | some e => cases e <;> first | rfl | cases h

private theorem rebuild_succ {n : ℕ} {α : Type} (r : ℕ) (raw : Input)
    (t : IntervalProgram n α) (j fuel : ℕ) :
    rebuild r raw (fuel+1) t j = extendReplies r raw t j fuel (rebuild r raw fuel t j) := by
  induction fuel generalizing t j with
  | zero =>
    cases t with
    | done => simp [rebuild, extendReplies, parse]
    | ask q next =>
      have hn : decode q none = none := by cases q <;> rfl
      simp only [rebuild, extendReplies, true_or, ite_true, parse_ask, Nat.add_zero, hn]
      cases h : decode q (response r (asQuery q) (raw j)) with
      | some a => rfl
      | none =>
        have hn := response_none_of_decode_none r q (raw j) h
        simp only [h, hn]
        ext i
        by_cases hi : i = j
        · subst i
          simp
        · simp [Function.update_of_ne hi]
  | succ fuel ih =>
    cases t with
    | done => rfl
    | ask q next =>
      let v := response r (asQuery q) (raw j)
      change (match decode q v with
        | some a => Function.update (rebuild r raw (fuel+1) (next a) (j+1)) j v
        | none => fun _ => none) =
        extendReplies r raw (.ask q next) j (fuel+1)
          (match decode q v with
          | some a => Function.update (rebuild r raw fuel (next a) (j+1)) j v
          | none => fun _ => none)
      cases h : decode q v with
      | none => simp [extendReplies]
      | some a =>
        dsimp only
        rw [ih (next a) (j+1)]
        unfold extendReplies
        let u := rebuild r raw fuel (next a) (j+1)
        have hn : decode q none = none := by cases q <;> rfl
        have hv : v.isSome := by
          cases hv : v with
          | none => rw [hv, hn] at h; cases h
          | some a => rfl
        have hidx : j+(fuel+1) = (j+1)+fuel := by omega
        have htest :
            (fuel = 0 ∨ (u (j+1+fuel-1)).isSome) ↔
              ((Function.update u j v) (j+(fuel+1)-1)).isSome := by
          by_cases hf : fuel = 0
          · subst fuel; simp [hv]
          · have hne : j+(fuel+1)-1 ≠ j := by omega
            rw [Function.update_of_ne hne, hidx]
            simp [hf]
        simp only [parse_ask, Function.update_self, h, parse_update_left, Nat.succ_ne_zero, false_or]
        change Function.update
          (if fuel = 0 ∨ (u (j+1+fuel-1)).isSome then
            match parse (next a) u (j+1) with
            | .inl q => Function.update u (j+1+fuel) (response r q (raw (j+1+fuel)))
            | .inr _ => u
           else u) j v =
          if ((Function.update u j v) (j+(fuel+1)-1)).isSome then
            match parse (next a) u (j+1) with
            | .inl q => Function.update (Function.update u j v) (j+(fuel+1))
                (response r q (raw (j+(fuel+1))))
            | .inr _ => Function.update u j v
          else Function.update u j v
        by_cases hd : fuel = 0 ∨ (u (j+1+fuel-1)).isSome
        · have hR := htest.mp hd
          simp only [ite_eq_left hd, ite_eq_left hR]
          cases hp : parse (next a) u (j+1) with
          | inl qry =>
            rw [hidx]
            exact Function.update_comm (a := j+1+fuel) (b := j) (by omega) _ _ u
          | inr out => rfl
        · have hR := mt htest.mpr hd
          simp only [ite_eq_right hd, ite_eq_right hR]

private theorem parse_rebuild_eventually {n : ℕ} {α : Type} (r : ℕ) (raw : Input)
    (t : IntervalProgram n α) (j : ℕ) :
    ∃ m, ∀ fuel ≥ m, parse (CopiesReplay.transferTree r t) raw j =
      toPhysical r (parse t (rebuild r raw fuel t j) j) := by
  induction t generalizing j with
  | done a => exact ⟨0, fun fuel _ => rfl⟩
  | ask q next ih =>
    have hstep := decode_response r q (raw j)
    cases h : decode (Copies.translateQuery r q) (raw j) with
    | none =>
      have he : decode q (response r (asQuery q) (raw j)) = none := by simpa [h] using hstep
      refine ⟨1, fun fuel hf => ?_⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      simp only [CopiesReplay.transferTree, parse_ask, h, rebuild, he]
      have hn : decode q none = none := by cases q <;> rfl
      simp [hn, toPhysical, asQuery_translate]
    | some a =>
      have he : decode q (response r (asQuery q) (raw j)) = some (Copies.translateReply r q a) := by
        simpa [h] using hstep
      obtain ⟨m,hm⟩ := ih (Copies.translateReply r q a) (j+1)
      refine ⟨m+1, fun fuel hf => ?_⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      simp only [CopiesReplay.transferTree, parse_ask, h, rebuild, he, Function.update_self,
        parse_update_left]
      exact hm k (by omega)

private theorem measurable_read : Measurable (fun p : ℕ × Input => p.2 p.1) :=
  measurable_from_prod_countable_right measurable_pi_apply

private theorem measurable_haveReply : Measurable (fun a : Reply => a.isSome) := by
  have hm : Measurable (fun p : Unit × Reply => p.2.isSome) :=
    measurable_prod_option measurable_const measurable_const
  exact hm.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem measurable_update_input {X : Type} [MeasurableSpace X]
    {f : X → Input} {j : X → ℕ} {a : X → Reply}
    (hf : Measurable f) (hj : Measurable j) (ha : Measurable a) :
    Measurable (fun x => Function.update (f x) (j x) (a x)) := by
  apply Measurable.of_eval
  intro i
  have hgate := measurableSet_eq_fun (measurable_const (a := i)) hj
  have he :
      (fun x => Function.update (f x) (j x) (a x) i) =
        (fun x => if i = j x then a x else f x i) := by
    funext x
    by_cases h : i = j x
    · simp [h]
    · simp [h, Function.update_of_ne h]
  rw [he]
  exact Measurable.ite hgate ha ((measurable_pi_apply i).comp hf)

private theorem measurable_rebuild {n : ℕ} {X α : Type} [MeasurableSpace X]
    [MeasurableSpace α] (r : ℕ) {f : X → IntervalProgram n α} (hf : Family f) (fuel : ℕ) :
    Measurable (fun p : X × Input × ℕ => rebuild r p.2.1 fuel (f p.1) p.2.2) := by
  induction fuel with
  | zero => exact measurable_const
  | succ fuel ih =>
    let U := X × Input × ℕ
    let previous : U → Input := fun p => rebuild r p.2.1 fuel (f p.1) p.2.2
    have hp : Measurable previous := ih
    have ht := hf.comp (measurable_fst.prodMk (hp.prodMk measurable_snd.snd))
    have hscan (key : ℕ → ℕ) :
        Measurable (fun p : U => key p.2.2) :=
      (measurable_of_countable key).comp measurable_snd.snd
    have hcond : MeasurableSet {p : U | fuel = 0 ∨ (previous p (p.2.2+fuel-1)).isSome} := by
      by_cases h : fuel = 0
      · simp [h]
      · simp only [h, false_or]
        exact (measurable_haveReply.comp (measurable_read.comp
          ((hscan fun j => j+fuel-1).prodMk hp))) (measurableSet_singleton true)
    have hreply : Measurable (fun p : U => p.2.1 (p.2.2+fuel)) :=
      measurable_read.comp ((hscan fun j => j+fuel).prodMk measurable_snd.fst)
    have hc : Measurable (fun p : U × Signal n α => match p.2 with
      | .inl q => Function.update (previous p.1) (p.1.2.2+fuel)
          (response r q (p.1.2.1 (p.1.2.2+fuel)))
      | .inr _ => previous p.1) := by
      apply Replay.measurable_prod_sum
      · exact measurable_update_input (hp.comp measurable_fst)
          ((hscan fun j => j+fuel).comp measurable_fst)
          ((measurable_response r).comp (measurable_snd.prodMk (hreply.comp measurable_fst)))
      · exact hp.comp measurable_fst
    simp only [rebuild_succ]
    exact Measurable.ite hcond (hc.comp (measurable_id.prodMk ht)) hp

/-- One may test measurability of a map through a sequence of measurable
maps that is eventually pointwise equal to it. -/
private theorem measurable_of_eventually_eq {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} {g : ℕ → X → Y} (hm : ∀ k, Measurable (g k))
    (he : ∀ x, ∃ m, ∀ k ≥ m, f x = g k x) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ m : ℕ, ⋂ k : ℕ, ⋂ (_ : m ≤ k), g k ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_iInter]
    obtain ⟨m,hm⟩ := he x
    constructor
    · exact fun hx => ⟨m,fun k hk => (hm k hk) ▸ hx⟩
    · rintro ⟨j,hj⟩
      exact (hm (max m j) (le_max_left _ _)).symm ▸ hj _ (le_max_right _ _)
  rw [hpre]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => hm _ hs

/-- A parser with an abstract measurable input family stays measurable under
same-kind translation of all its requests and replies. -/
theorem transferTree_family {n : ℕ} {X α : Type} [MeasurableSpace X] [MeasurableSpace α]
    (copies : ℕ) {f : X → IntervalProgram n α} (hf : MeasurableIntervalProgram.Family f) :
    MeasurableIntervalProgram.Family (fun x => CopiesReplay.transferTree copies (f x)) := by
  apply measurable_of_eventually_eq
    (g := fun fuel (p : X × Input × ℕ) =>
      toPhysical copies (parse (f p.1) (rebuild copies p.2.1 fuel (f p.1) p.2.2) p.2.2))
  · intro fuel
    exact (measurable_toPhysical copies).comp
      (hf.comp (measurable_fst.prodMk
        ((measurable_rebuild copies hf fuel).prodMk measurable_snd.snd)))
  · intro p
    exact parse_rebuild_eventually copies p.2.1 (f p.1) p.2.2

def burntTree {n : ℕ} (tree : IntervalProgram n (Division n)) : IntervalProgram n (Division n) :=
  (CopiesReplay.transferTree (n-1) tree).bind fun D => .done (output D)

theorem burntTree_family {n : ℕ} {X : Type} [MeasurableSpace X]
    {f : X → IntervalProgram n (Division n)} (hf : MeasurableIntervalProgram.Family f) :
    MeasurableIntervalProgram.Family (fun x => burntTree (f x)) :=
  MeasurableIntervalProgram.family_bind (transferTree_family (n-1) hf)
    (MeasurableIntervalProgram.family_done _ (output_measurable.comp measurable_snd))

end FairDivision.Cake.MeasurableCopies
