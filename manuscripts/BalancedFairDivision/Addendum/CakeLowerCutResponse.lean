import BalancedFairDivision.Addendum.CakeLowerEvalPolicy
import BalancedFairDivision.Addendum.CakeLowerCutPolicy

/-! Physical Cut responses on the same hidden-state ledger as Eval. -/
set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeLowerCutResponse

open Set CakeQueryModel CakePerturbation CakeRigidMeasureLedger CakeRigidLedgerStep
open CakeLowerReplyBridge CakeLowerEvalPolicy
open FairDivision.Cake.CumulativeLimits (leftEndpoint rightEndpoint)
open CakeRigidBlocks (bandMass)

private abbrev inside (i : Fin 3) : Fin 5 := i.succ.castSucc

private theorem inside_ne (i : Fin 3) : inside i ≠ 0 ∧ inside i ≠ 4 := by
  fin_cases i <;> decide

private theorem end_or_inside (i : Fin 5) : i = 0 ∨ i = 4 ∨ ∃ j : Fin 3, inside j = i := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · exact Or.inr (Or.inr ⟨1, rfl⟩)
  · exact Or.inr (Or.inr ⟨2, rfl⟩)
  · exact Or.inr (Or.inl rfl)

private noncomputable def physicalPoint (b : HBlock) (copy : Fin 2) (p : Point) : Point :=
  ⟨physical copy b.left b.right p, by
    have hw := sub_nonneg.mpr b.ordered.le
    have h0 := mul_nonneg hw p.property.1
    have h1 := mul_le_mul_of_nonneg_left p.property.2 hw
    rw [mul_one] at h1
    unfold physical
    split <;> constructor <;> linarith [b.inside_left, b.inside_right]⟩

private theorem physicalPoint_eq {b : HBlock} {copy : Fin 2} {x p : Point}
    (h : b.coordinate copy x = p) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    physicalPoint b copy p = x := by
  have hw := sub_pos.mpr b.ordered
  have cancel (a : ℝ) (ha : max 0 (min 1 a) = (p : ℝ)) : a = (p : ℝ) := by
    have ha0 : 0 ≤ min 1 a := by
      by_contra hn
      rw [max_eq_left (le_of_lt (lt_of_not_ge hn))] at ha
      linarith
    rw [max_eq_right ha0] at ha
    have ha1 : a ≤ 1 := by
      by_contra hn
      rw [min_eq_left (le_of_lt (lt_of_not_ge hn))] at ha
      linarith
    rwa [min_eq_right ha1] at ha
  have hv := congrArg Subtype.val h
  apply Subtype.ext
  change physical copy b.left b.right p = (x : ℝ)
  unfold physical
  by_cases hc : copy = 0
  · rw [ite_eq_left hc]
    have hx : ((x : ℝ) - b.left) / (b.right - b.left) = (p : ℝ) := by
      rw [HBlock.coordinate, ite_eq_left hc] at hv
      change max 0 (min 1 (((x : ℝ) - b.left) / (b.right - b.left))) = (p : ℝ) at hv
      exact cancel _ hv
    have hx' := (div_eq_iff hw.ne').mp hx
    linarith only [hx', mul_comm (p : ℝ) (b.right - b.left)]
  · rw [ite_eq_right hc]
    have hx : (b.right - (x : ℝ)) / (b.right - b.left) = (p : ℝ) := by
      rw [HBlock.coordinate, ite_eq_right hc] at hv
      change max 0 (min 1 ((b.right - (x : ℝ)) / (b.right - b.left))) = (p : ℝ) at hv
      exact cancel _ hv
    have hx' := (div_eq_iff hw.ne').mp hx
    linarith only [hx', mul_comm (p : ℝ) (b.right - b.left)]

private noncomputable def weight (row : Fin 4) : ℝ :=
  if row = 1 then 3 * bandMass else 0

private theorem denom (row : Fin 4) : 1 + weight row ≠ 0 := by
  unfold weight
  split <;> norm_num [bandMass]

/-- The inverse target can depend on the candidate hidden knot when the fixed band
CDF is not constant across H, so the avoidance list is indexed by the knot. -/
private noncomputable def inverseTarget (fixed : FixedCopies) (copy : Fin 2) (row : Fin 4)
    (global : ℝ) (p : Point) : ℝ :=
  let adjusted := global * (1 + weight row) - weight row * fixed.band copy
    (physicalPoint (fixed.block copy) copy p)
  if copy = 0 then adjusted else 1 - adjusted

private theorem local_of_global {fixed : FixedCopies} {stage : Stage}
    {copy : Fin 2} {row : Fin 4} {p : Point} {global : ℝ}
    (h : (stage.profile fixed (copy, .inl row)).value 0
      (physicalPoint (fixed.block copy) copy p) = global) :
    stage.cdf (copy, row) p = inverseTarget fixed copy row global p := by
  rw [Stage.profile, fixed.profile_cumulative] at h
  change ((fixed.block copy).cdf copy (stage.cdf (copy, row))
      (physicalPoint (fixed.block copy) copy p) + weight row * fixed.band copy
      (physicalPoint (fixed.block copy) copy p)) / (1 + weight row) = global at h
  have h' := (div_eq_iff (denom row)).mp h
  have hcoord : (fixed.block copy).coordinate copy (physicalPoint (fixed.block copy) copy p) = p :=
    (fixed.block copy).coordinate_physical copy p
  rw [HBlock.cdf, hcoord] at h'
  unfold inverseTarget
  split_ifs at h' ⊢ <;> linarith only [h']

variable {fixed : FixedCopies} {lower upper : ℝ} {history : History (Fin 16)}

private structure Move {ledger : Ledger fixed lower upper history} (data : HiddenState ledger)
    (copy : Fin 2) (row : Fin 4) (global : ℝ) where
  f : Fin 4 → ℝ → ℝ
  fits : ∀ r, Continuous (f r) ∧ StrictMono (f r) ∧ f r 0 = 0 ∧ f r 1 = 1 ∧
    ∀ x y, x < y → StrictSegment lower upper x y (f r x) (f r y)
  favorites : FavoriteMasses bandMass (pieceMass fun r cut => f r (data.hidden copy cut))
  keeps : ∀ r p, ((copy, r), p) ∈ data.support → f r p = ledger.stage.cdf (copy, r) p
  avoids : ∀ i : Fin 3,
    f row (data.hidden copy (inside i)) ≠ inverseTarget fixed copy row global (data.hidden copy (inside i))

private theorem move {ledger : Ledger fixed lower upper history} (data : HiddenState ledger)
    (copy : Fin 2) (row : Fin 4) (global : ℝ) (hlo : 0 < lower) (hhi : lower < upper) :
    Nonempty (Move data copy row global) := by
  classical
  let Index := Fin 5 ⊕ ↥data.support
  have : Finite Index := by dsimp [Index]; infer_instance
  let p (r : Fin 4) : Index → Point
    | .inl cut => data.hidden copy cut
    | .inr e => if e.val.1 = (copy, r) then e.val.2 else data.hidden copy 0
  let x (cut : Fin 5) : ℝ := data.hidden copy cut
  let y (r : Fin 4) (cut : Fin 5) := ledger.stage.cdf (copy, r) (data.hidden copy cut)
  let knot (r : Fin 4) (point : Point) : Knot :=
    if h : ∃ cut, data.hidden copy cut = point then .hidden r (Classical.choose h)
    else .recorded point (ledger.stage.cdf (copy, r) point)
  let grid (r : Fin 4) (i : Index) := knot r (p r i)
  have hh (r : Fin 4) (i : Fin 5) : knot r (data.hidden copy i) = .hidden r i := by
    let h : ∃ cut, data.hidden copy cut = data.hidden copy i := ⟨i, rfl⟩
    dsimp only [knot]
    rw [dite_eq_left h]
    exact congrArg (Knot.hidden r) ((data.ordered copy).injective (Classical.choose_spec h))
  have pos (r : Fin 4) (i : Index) : (grid r i).position x y =
      ((p r i : ℝ), ledger.stage.cdf (copy, r) (p r i)) := by
    dsimp only [grid, knot]
    split
    · rename_i h
      simp only [Knot.position, x, y, Classical.choose_spec h]
    · rfl
  let v (r : Fin 4) : ℝ := if r = row then 1 else 0
  obtain ⟨t, _, _, hfav, haway, f, fits, hfit⟩ :=
    exists_displaced_realization (Index := Index) (Avoid := Fin 3) hlo hhi zero_lt_one
      x y (fun _ => 0) v grid Sum.inl (fun r i => hh r i)
      (congrArg Subtype.val (data.starts copy)) (congrArg Subtype.val (data.ends copy))
      (fun r => by simpa only [y, data.starts] using (ledger.stage.normalized (copy, r)).1)
      (fun r => by simpa only [y, data.ends] using (ledger.stage.normalized (copy, r)).2)
      (fun r i => by rw [pos]; exact (p r i).property)
      (fun r i j h => by
        rw [pos, pos] at h
        exact congrArg (knot r) (Subtype.ext h))
      (fun r i j h => by
        rw [pos, pos] at h ⊢
        exact ledger.strict (copy, r) (p r i) (p r j) h)
      (data.favorites copy) (fun i => .hidden row (inside i)) (fun _ => true)
      (fun i => inverseTarget fixed copy row global (data.hidden copy (inside i)))
      (fun i => by
        simpa [Knot.velocity, v] using
          ordinateDirection_spec.2.2 row (inside i) (inside_ne i).1 (inside_ne i).2)
  have hiddenFit (r : Fin 4) (cut : Fin 5) : f r (x cut) = moveOrdinates y v t r cut := by
    have hk := (hfit r (Sum.inl cut)).2
    simpa [grid, p, hh, Knot.move, Knot.position, Knot.velocity, moveOrdinates, mul_assoc] using hk
  refine ⟨⟨f, fits, ?_, ?_, ?_⟩⟩
  · rw [show (fun r cut => f r (data.hidden copy cut)) = moveOrdinates y v t from
          funext fun r => funext (hiddenFit r)]
    exact hfav
  · intro r q hq
    rcases eq_or_ne q leftEndpoint with rfl | hn0
    · exact (fits r).2.2.1.trans (ledger.stage.normalized (copy, r)).1.symm
    rcases eq_or_ne q rightEndpoint with rfl | hn4
    · exact (fits r).2.2.2.1.trans (ledger.stage.normalized (copy, r)).2.symm
    have hk : knot r q = .recorded q (ledger.stage.cdf (copy, r) q) := by
      dsimp only [knot]
      rw [dite_eq_right]
      rintro ⟨i, he⟩
      rcases end_or_inside i with rfl | rfl | ⟨j, rfl⟩
      · exact hn0 (he.symm.trans (data.starts copy))
      · exact hn4 (he.symm.trans (data.ends copy))
      · exact data.separate copy r q hq j he
    simpa [grid, p, hk, Knot.move, Knot.position, Knot.velocity] using
      (hfit r (Sum.inr ⟨((copy, r), q), hq⟩)).2
  · intro i
    change f row (x (inside i)) ≠ _
    rw [hiddenFit]
    simpa [Knot.move, Knot.position, Knot.velocity, moveOrdinates, mul_assoc] using haway i

/-- A feasible physical inverse in a moving row cannot be an interior hidden
knot. Infeasible replies and auxiliary rows introduce no such ordinate. -/
private theorem select {ledger : Ledger fixed lower upper history} (data : HiddenState ledger)
    (hlo : 0 < lower) (hhi : lower < upper) (agent : RigidAgent) (left : Point) (amount : ℝ)
    (startInSupport : ∀ copy r, agent = (copy, .inl r) →
      ((copy, r), (fixed.block copy).coordinate copy left) ∈ data.support) :
    ∃ stage : Stage, stage.strict lower upper ∧
      stage.agrees ledger.recorded ∧
      (∀ copy, FavoriteMasses bandMass
        (pieceMass fun r cut => stage.cdf (copy, r) (data.hidden copy cut))) ∧
      ∃ reply : (Query.cut agent left amount).Reply,
        (Query.cut agent left amount).Valid (stage.profile fixed) reply ∧
        ∀ copy r right, agent = (copy, .inl r) → reply = some right →
          ∀ i : Fin 3, data.hidden copy (inside i) ≠ (fixed.block copy).coordinate copy right := by
  classical
  rcases agent with ⟨copy, row | aux⟩
  · let global := (ledger.stage.profile fixed (copy, .inl row)).value 0 left + amount
    obtain ⟨m⟩ := move data copy row global hlo hhi
    let stage : Stage :=
      ⟨fun r p => if r.1 = copy then m.f r.2 p else ledger.stage.cdf r p,
        fun r => by
          by_cases h : r.1 = copy
          · have hm : Continuous (fun p : Point => m.f r.2 (p : ℝ)) :=
              (m.fits r.2).1.comp continuous_subtype_val
            simpa [h] using hm
          · simpa [h] using ledger.stage.continuous r,
        fun r => by
          by_cases h : r.1 = copy
          · intro a b hab
            simpa [h] using (m.fits r.2).2.1.monotone (show (a : ℝ) ≤ b from hab)
          · simpa [h] using ledger.stage.monotone r,
        fun r => by
          by_cases h : r.1 = copy
          · exact ⟨by simpa [h] using (show m.f r.2 (leftEndpoint : ℝ) = 0 from (m.fits r.2).2.2.1),
              by simpa [h] using (show m.f r.2 (rightEndpoint : ℝ) = 1 from (m.fits r.2).2.2.2.1)⟩
          · simpa [h] using ledger.stage.normalized r⟩
    have cdf_moved (r : Fin 4) (p : Point) : stage.cdf (copy, r) p = m.f r p := by
      simp [stage]
    have cdf_fixed (r : Row) (p : Point) (h : r.1 ≠ copy) :
        stage.cdf r p = ledger.stage.cdf r p := by simp [stage, h]
    have keeps : stage.agrees ledger.recorded := by
      rintro ⟨c, r⟩ p value h
      by_cases hc : c = copy
      · subst c
        exact (cdf_moved r p).trans ((m.keeps r p (data.covers _ _ _ h)).trans (ledger.agrees _ _ _ h))
      · exact (cdf_fixed (c, r) p hc).trans (ledger.agrees _ _ _ h)
    have strict : stage.strict lower upper := by
      rintro ⟨c, r⟩ a b hab
      by_cases hc : c = copy
      · subst c
        rw [cdf_moved, cdf_moved]
        exact (m.fits r).2.2.2.2 _ _ hab
      · rw [cdf_fixed _ _ hc, cdf_fixed _ _ hc]
        exact ledger.strict _ _ _ hab
    have fav : ∀ c, FavoriteMasses bandMass
        (pieceMass fun r cut => stage.cdf (c, r) (data.hidden c cut)) := by
      intro c
      by_cases hc : c = copy
      · subst c
        simpa only [cdf_moved] using m.favorites
      · have hcf (r : Fin 4) (p : Point) := cdf_fixed (c, r) p hc
        simpa only [hcf] using data.favorites c
    have sameStart : (stage.profile fixed (copy, .inl row)).value 0 left =
        (ledger.stage.profile fixed (copy, .inl row)).value 0 left := by
      have hkeep := (cdf_moved row _).trans (m.keeps row _ (startInSupport copy row rfl))
      simp only [Stage.profile, fixed.profile_cumulative, FixedCopies.cdf, HBlock.cdf, hkeep]
    obtain ⟨reply, valid⟩ := (Query.cut (copy, .inl row) left amount).exists_valid (stage.profile fixed)
    refine ⟨stage, strict, keeps, fav, reply, valid, ?_⟩
    intro c r right hc hr i hhidden
    have hcopy : copy = c := congrArg Prod.fst hc
    have hrow : row = r := Sum.inl.inj (congrArg Prod.snd hc)
    subst c
    subst r
    have hit : IsCut (stage.profile fixed) (copy, .inl row) left amount right := by
      rw [hr] at valid
      exact valid
    have hg : (stage.profile fixed (copy, .inl row)).value 0 right = global := by
      have hadd := (stage.profile fixed (copy, .inl row)).value_add left.property.1 hit.1
      rw [hit.2, sameStart] at hadd
      exact hadd.symm
    let h := data.hidden copy (inside i)
    have hp0 : (0 : ℝ) < (h : ℝ) := by
      have ho := data.ordered copy (show (0 : Fin 5) < inside i from
        lt_of_le_of_ne (Fin.zero_le _) (inside_ne i).1.symm)
      rw [data.starts] at ho
      exact ho
    have hp1 : (h : ℝ) < 1 := by
      have ho := data.ordered copy (show inside i < (4 : Fin 5) from by
        fin_cases i <;> decide)
      rw [data.ends] at ho
      exact ho
    have hx := physicalPoint_eq hhidden.symm hp0 hp1
    rw [← hx] at hg
    exact m.avoids i ((cdf_moved row h).symm.trans (local_of_global hg))
  · obtain ⟨reply, valid⟩ := (Query.cut (copy, .inr aux) left amount).exists_valid
      (ledger.stage.profile fixed)
    refine ⟨ledger.stage, ledger.strict, ledger.agrees, data.favorites, reply, valid, ?_⟩
    intro c r _ hc
    cases (Prod.mk.inj hc).2

private noncomputable def cutSupport (fixed : FixedCopies) (agent : RigidAgent)
    (left : Point) (reply : Option Point) : Finset (Row × Point) := by
  classical
  exact match agent with
  | (copy, .inl row) => ((left :: reply.toList).map fun (x : Point) =>
      ((copy, row), (fixed.block copy).coordinate copy x)).toFinset
  | (_, .inr _) => ∅

private theorem mem_cutSupport {agent : RigidAgent} {r : Row} {left x : Point} {reply : Option Point}
    (ha : (r.1, Sum.inl r.2) = agent) (hx : x ∈ left :: reply.toList) :
    (r, (fixed.block r.1).coordinate r.1 x) ∈ cutSupport fixed agent left reply := by
  classical
  subst agent
  rcases r with ⟨c, r⟩
  change ((c, r), (fixed.block c).coordinate c x) ∈ ((left :: reply.toList).map
    (fun (p : Point) => ((c, r), (fixed.block c).coordinate c p))).toFinset
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem cutSupport_cases {agent : RigidAgent} {r : Row} {left p : Point}
    {reply : Option Point} (h : (r, p) ∈ cutSupport fixed agent left reply) :
    (r.1, Sum.inl r.2) = agent ∧
      ∃ x ∈ left :: reply.toList, p = (fixed.block r.1).coordinate r.1 x := by
  classical
  rcases agent with ⟨copy, row | aux⟩
  · change (r, p) ∈ ((left :: reply.toList).map fun (x : Point) =>
        ((copy, row), (fixed.block copy).coordinate copy x)).toFinset at h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rcases Prod.mk.inj he with ⟨hr, hp⟩
    subst r
    exact ⟨rfl, x, hx, hp.symm⟩
  · simp [cutSupport] at h

/-- Choose a physical Cut reply and extend the original history, not the
internal Eval used to commit the start ordinate. -/
theorem exists_cut_response_mono (ledger : Ledger fixed lower upper history) (data : HiddenState ledger)
    (hlo : 0 < lower) (hhi : lower < upper) (agent : Fin 16) (left : Point) (amount : ℝ) :
    ∃ reply : (Query.cut agent left amount).Reply,
      ∃ next : Ledger fixed lower upper (⟨.cut agent left amount, reply⟩ :: history),
        ∃ nextData : HiddenState next,
          data.support ⊆ nextData.support ∧
          (∀ row point value, ledger.recorded row point value → next.recorded row point value) ∧
          ∀ profile, next.realizes profile →
            ledger.realizes profile ∧ (Query.cut agent left amount).Valid profile reply := by
  classical
  obtain ⟨prepared, prepared_mono⟩ := exists_eval_response_mono ledger data hlo hhi agent left left le_rfl
  let a := agentEquiv.symm agent
  have start (copy : Fin 2) (r : Fin 4) (ha : a = (copy, .inl r)) :
      ((copy, r), (fixed.block copy).coordinate copy left) ∈ prepared.hiddenState.support := by
    apply prepared.hiddenState.covers _ _ (prepared.next.stage.cdf (copy, r)
      ((fixed.block copy).coordinate copy left))
    rw [prepared.recorded_eq]
    refine Or.inr ⟨left, ?_, rfl, rfl⟩
    change ((copy, .inl r), left) ∈ [(a, left), (a, left)]
    simp [ha]
  obtain ⟨stage, strict, agrees, fav, reply, valid, avoids⟩ :=
    select prepared.hiddenState hlo hhi a left amount start
  let query := Query.cut agent left amount
  let reply16 : query.Reply := reply
  have oldRecorded (r : Row) (p : Point) (v : ℝ) (h : ledger.recorded r p v) :
      prepared.next.recorded r p v := by
    rw [prepared.recorded_eq]
    exact Or.inl h
  have keeps : stage.agrees ledger.recorded :=
    fun r p v h => agrees r p v (oldRecorded r p v h)
  have legal := fixed.legal_of_tracked ledger.stage.continuous ledger.stage.monotone
    ledger.stage.normalized stage.continuous stage.monotone stage.normalized
    (fun r p v h => ⟨ledger.agrees r p v h, keeps r p v h⟩) ledger.tracked ledger.legal
  let recorded := fixed.recordedAfterReply ledger.recorded stage.cdf
    (rigidQuery query) (rigidReply reply16)
  have step := fixed_copy_reply_transition fixed stage.continuous stage.monotone stage.normalized
    stage.continuous stage.monotone stage.normalized ledger.recorded ledger.tracked legal
    (fun r p v h => ⟨keeps r p v h, keeps r p v h⟩)
    (rigidQuery query) (rigidReply reply16) valid (fun _ _ _ => rfl) strict
  let next : Ledger fixed lower upper (⟨query, reply16⟩ :: history) :=
    ⟨stage, recorded, fixed.recordedAfterReply_value _ _ _ _ keeps, strict, step.1, step.2.1⟩
  let support := prepared.hiddenState.support ∪ cutSupport fixed a left reply
  have cover : ∀ r p v, next.recorded r p v → (r, p) ∈ support := by
    intro r p v h
    apply Finset.mem_union.mpr
    change recorded r p v at h
    rcases h with old | ⟨x, hx, rfl, _⟩
    · exact Or.inl (prepared.hiddenState.covers _ _ _ (oldRecorded r p v old))
    · right
      change ((r.1, Sum.inl r.2), x) ∈ (a, left) :: (reply.map fun x => (a, x)).toList at hx
      rcases List.mem_cons.mp hx with he | he
      · exact mem_cutSupport (congrArg Prod.fst he) (List.mem_cons.mpr (Or.inl (congrArg Prod.snd he)))
      · cases reply with
        | none => simp at he
        | some right =>
          have he' : ((r.1, Sum.inl r.2), x) = (a, right) := by simpa using he
          exact mem_cutSupport (congrArg Prod.fst he')
            (List.mem_cons.mpr (Or.inr (by simpa using congrArg Prod.snd he')))
  let nextData : HiddenState next := by
    refine ⟨support, cover, prepared.hiddenState.hidden, prepared.hiddenState.starts,
      prepared.hiddenState.ends, prepared.hiddenState.ordered, fav, ?_⟩
    intro c r p hp i
    rcases Finset.mem_union.mp hp with old | fresh
    · exact prepared.hiddenState.separate c r p old i
    · obtain ⟨ha, x, hx, rfl⟩ := cutSupport_cases fresh
      rcases List.mem_cons.mp hx with rfl | hx
      · exact prepared.hiddenState.separate c r _ (start c r ha.symm) i
      · have he : reply = some x := by
          cases reply with
          | none => simp at hx
          | some y =>
            have hxy : x = y := by simpa using hx
            exact congrArg some hxy.symm
        exact avoids c r x ha.symm he i
  have support_mono : data.support ⊆ nextData.support :=
    fun _ hp => Finset.mem_union.mpr (Or.inl (prepared_mono hp))
  refine ⟨reply16, next, nextData, support_mono, fun _ _ _ h => Or.inl h, ?_⟩
  rintro profile ⟨other, hother, rfl⟩
  have after := fixed.legal_of_tracked stage.continuous stage.monotone stage.normalized
    other.continuous other.monotone other.normalized
    (fun r p v h => ⟨next.agrees r p v h, hother r p v h⟩) next.tracked next.legal
  refine ⟨⟨other, fun r p v h => hother r p v (Or.inl h), rfl⟩,
    (valid_rigid_iff _ _ _).1 ?_⟩
  exact after (rigidEntry ⟨query, reply16⟩) List.mem_cons_self

theorem exists_cut_response (ledger : Ledger fixed lower upper history) (data : HiddenState ledger)
    (hlo : 0 < lower) (hhi : lower < upper) (agent : Fin 16) (left : Point) (amount : ℝ) :
    ∃ reply : (Query.cut agent left amount).Reply,
      ∃ next : Ledger fixed lower upper (⟨.cut agent left amount, reply⟩ :: history),
        Nonempty (HiddenState next) ∧ ∀ profile, next.realizes profile →
          ledger.realizes profile ∧ (Query.cut agent left amount).Valid profile reply := by
  obtain ⟨reply, next, nextData, _, _, preserves⟩ :=
    exists_cut_response_mono ledger data hlo hhi agent left amount
  exact ⟨reply, next, ⟨nextData⟩, preserves⟩


end FairDivision.BF.Addendum.CakeLowerCutResponse
