import CutEvalTradeoff.Upper.ApproximateBurnt

/-! The bounded-depth reservation and routing phase for burnt cake. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper

open FairDivision.Cake MeasureTheory Set

structure BurntCell (n : ℕ) where
  interval : Interval
  roster : Finset (Agent n)
  allowance : ℝ

def BurntCell.Valid {n : ℕ} (profile : NormalizedProfile n) (h : DetHistory n)
    (c : BurntCell n) : Prop :=
  c.interval.1 ≤ c.interval.2.1 ∧ c.roster.Nonempty ∧ 0 < c.allowance ∧
    BoundaryKnown h c.interval.1 ∧ BoundaryKnown h c.interval.2.1 ∧
    TargetFeasible .burntCake profile c.roster c.interval c.allowance

inductive BurntLayout (n : ℕ) where
  | kept (cell : BurntCell n)
  | setAside (cell : BurntCell n)
  | branch (cell : BurntCell n) (cut : Point) (left right : BurntLayout n)

namespace BurntLayout

def cell {n : ℕ} : BurntLayout n → BurntCell n
  | .kept c | .setAside c | .branch c .. => c

def asideCount {n : ℕ} : BurntLayout n → ℕ
  | .kept _ => 0
  | .setAside _ => 1
  | .branch _ _ left right => left.asideCount + right.asideCount

def Valid {n : ℕ} (profile : NormalizedProfile n) (h : DetHistory n)
    (reserved : Finset (Agent n)) (threshold : ℕ) (asideCap keepCap : ℝ) :
    BurntLayout n → Prop
  | .kept c => c.Valid profile h ∧ c.roster.card ≤ threshold ∧ c.allowance ≤ keepCap
  | .setAside c =>
    c.Valid profile h ∧ threshold < c.roster.card ∧ reserveCost profile reserved c.interval ≤ asideCap
  | .branch c x left right =>
    c.Valid profile h ∧ x ∈ Icc c.interval.1 c.interval.2.1 ∧ BoundaryKnown h x ∧
    left.cell.interval = (Fallback.splitInterval c.interval x).1 ∧
    right.cell.interval = (Fallback.splitInterval c.interval x).2 ∧
    Disjoint left.cell.roster right.cell.roster ∧
    left.cell.roster ∪ right.cell.roster = c.roster ∧
    Valid profile h reserved threshold asideCap keepCap left ∧
    Valid profile h reserved threshold asideCap keepCap right

end BurntLayout

theorem BurntCell.Valid.preserves {n : ℕ} {profile : NormalizedProfile n}
    {h g : DetHistory n} {c : BurntCell n} (valid : c.Valid profile h) (trace : PrefixTrace profile h g) :
    c.Valid profile g :=
  ⟨valid.1, valid.2.1, valid.2.2.1, trace.preservesKnown valid.2.2.2.1,
    trace.preservesKnown valid.2.2.2.2.1, valid.2.2.2.2.2⟩

theorem BurntLayout.Valid.preserves {n : ℕ} {profile : NormalizedProfile n}
    {h g : DetHistory n} {reserved : Finset (Agent n)} {threshold : ℕ} {asideCap keepCap : ℝ}
    {tree : BurntLayout n} (valid : tree.Valid profile h reserved threshold asideCap keepCap)
    (trace : PrefixTrace profile h g) : tree.Valid profile g reserved threshold asideCap keepCap := by
  induction tree with
  | kept c => exact ⟨valid.1.preserves trace, valid.2⟩
  | setAside c => exact ⟨valid.1.preserves trace, valid.2⟩
  | branch c x L R ihL ihR =>
    obtain ⟨hc, hx, hKnown, hL, hR, hd, hu, hl, hr⟩ := valid
    exact ⟨hc.preserves trace, hx, trace.preservesKnown hKnown, hL, hR, hd, hu, ihL hl, ihR hr⟩

private def routeChildren {n : ℕ} (job : BurntCell n) (out : HalfSplit n) :
    BurntCell n × BurntCell n :=
  let I := Fallback.splitInterval job.interval out.atPoint
  let next := (job.roster.card : ℝ) * job.allowance / (job.roster.card - 1 : ℕ)
  (⟨I.1, out.left, next⟩, ⟨I.2, out.right, next⟩)

def routeCells {n : ℕ} (reserved : Finset (Agent n)) (threshold : ℕ) :
    ℕ → BurntCell n → IntervalProgram n (BurntLayout n)
  | 0, job => .done (if job.roster.card ≤ threshold then .kept job else .setAside job)
  | fuel + 1, job =>
    if job.roster.card ≤ threshold then .done (.kept job)
    else if enough : 2 ≤ job.roster.card then
      (routeAtMedian reserved job.roster job.interval job.allowance enough).bind fun outcome =>
        match outcome with
        | none => .done (.setAside job)
        | some out =>
          let cells := routeChildren job out
          (routeCells reserved threshold fuel cells.1).bind fun left =>
            (routeCells reserved threshold fuel cells.2).bind fun right =>
              .done (.branch job out.atPoint left right)
    else .done (.setAside job)

private theorem allowance_growth {threshold k : ℕ} (hThreshold : 0 < threshold)
    (hk : threshold < k) (s : ℝ) (hs : 0 < s) :
    (k : ℝ) * s / (k - 1 : ℕ) ≤ (1 + 1 / (threshold : ℝ)) * s := by
  have hk₁ : 1 ≤ k := by omega
  have hKR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hH : 0 < (threshold : ℝ) := by exact_mod_cast hThreshold
  have hDen : (threshold : ℝ) ≤ (k - 1 : ℕ) := by
    exact_mod_cast (show threshold ≤ k - 1 by omega)
  have hDenPos : (0 : ℝ) < (k - 1 : ℕ) := hH.trans_le hDen
  have hEq : (k : ℝ) / (k - 1 : ℕ) = 1 + 1 / (k - 1 : ℕ) := by
    apply (div_eq_iff hDenPos.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hDenPos.ne', Nat.cast_sub hk₁, Nat.cast_one]
    ring
  calc
    _ = ((k : ℝ) / (k - 1 : ℕ)) * s := by ring
    _ = (1 + 1 / (k - 1 : ℕ)) * s := by rw [hEq]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le hH hDen) 1) hs.le

private theorem divided_card_add (L R H : ℕ) (hH : 0 < H) : L / H + R / H ≤ (L + R) / H := by
  apply (Nat.le_div_iff_mul_le hH).mpr
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self L H) (Nat.div_mul_le_self R H)

private theorem route_cut_bound (d r h l m H : ℕ) (hH : 0 < H) (hActive : H ≤ h)
    (hCards : l + m = h) :
    r + d * r * (l / H) + d * r * (m / H) ≤ (d + 1) * r * (h / H) := by
  have hOne : 1 ≤ h / H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using hActive)
  have hDiv : l / H + m / H ≤ h / H := by rw [← hCards]; exact divided_card_add l m H hH
  calc
    _ = r * 1 + d * r * (l / H + m / H) := by ring
    _ ≤ r * (h / H) + d * r * (h / H) :=
      Nat.add_le_add (Nat.mul_le_mul_left r hOne) (Nat.mul_le_mul_left _ hDiv)
    _ = _ := by ring

private theorem route_eval_bound (d r h l m H : ℕ) (hH : 0 < H) (hActive : H ≤ h)
    (hCards : l + m = h) :
    (6 * r + 4 * h) +
      d * (6 * r * (l / H) + 4 * l) + d * (6 * r * (m / H) + 4 * m) ≤
      (d + 1) * (6 * r * (h / H) + 4 * h) := by
  have hOne : 1 ≤ h / H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using hActive)
  have hDiv : l / H + m / H ≤ h / H := by rw [← hCards]; exact divided_card_add l m H hH
  have hFirst : 6 * r + 4 * h ≤ 6 * r * (h / H) + 4 * h :=
    Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left (6 * r) hOne) _
  have hRest : 6 * r * (l / H + m / H) + 4 * (l + m) ≤ 6 * r * (h / H) + 4 * h := by
    rw [hCards]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hDiv) _
  calc
    _ = (6 * r + 4 * h) + d * (6 * r * (l / H + m / H) + 4 * (l + m)) := by ring
    _ ≤ (6 * r * (h / H) + 4 * h) + d * (6 * r * (h / H) + 4 * h) :=
      Nat.add_le_add hFirst (Nat.mul_le_mul_left d hRest)
    _ = _ := by ring

theorem routeCells_spec {n : ℕ} (reserved : Finset (Agent n)) (threshold : ℕ)
    (hThreshold : 0 < threshold) (fuel : ℕ) (job : BurntCell n)
    (asideCap keepCap : ℝ) (hAside : 0 ≤ asideCap)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (legal : oracle.Valid profile) (h : DetHistory n) (valid : job.Valid profile h)
    (hWeight : (3 / 4 : ℝ) ^ fuel * reserveCost profile reserved job.interval ≤ asideCap)
    (hBudget : (1 + 1 / (threshold : ℝ)) ^ fuel * job.allowance ≤ keepCap) :
    let result := (routeCells reserved threshold fuel job).run oracle h
    PrefixTrace profile h result.2 ∧ result.1.cell = job ∧
      result.1.Valid profile result.2 reserved threshold asideCap keepCap ∧
      (threshold + 1) * result.1.asideCount ≤ job.roster.card ∧
      AddedCuts h result.2 ≤ fuel * reserved.card * (job.roster.card / threshold) ∧
      AddedEvals h result.2 ≤ fuel *
        (6 * reserved.card * (job.roster.card / threshold) + 4 * job.roster.card) := by
  classical
  let β := 1 + 1 / (threshold : ℝ)
  have hβ : 1 ≤ β := by
    have hT : (0 : ℝ) < threshold := by exact_mod_cast hThreshold
    dsimp [β]
    linarith only [one_div_nonneg.mpr hT.le]
  have hOrdered := valid.1
  have hNonempty := valid.2.1
  have hAllow := valid.2.2.1
  have hKnownL := valid.2.2.2.1
  have hKnownR := valid.2.2.2.2.1
  induction fuel generalizing job h with
  | zero =>
    have hKeep : job.allowance ≤ keepCap := by simpa using hBudget
    have hStore : reserveCost profile reserved job.interval ≤ asideCap := by simpa using hWeight
    by_cases hSize : job.roster.card ≤ threshold
    · simp only [routeCells, ite_eq_left hSize, IntervalProgram.run, BurntLayout.cell,
        BurntLayout.Valid, BurntLayout.asideCount, AddedCuts, AddedEvals, Nat.sub_self, zero_mul, mul_zero]
      exact ⟨.nil _, trivial, ⟨valid, hSize, hKeep⟩, Nat.zero_le _, le_rfl, le_rfl⟩
    · simp only [routeCells, ite_eq_right hSize, IntervalProgram.run, BurntLayout.cell,
        BurntLayout.Valid, BurntLayout.asideCount, AddedCuts, AddedEvals, Nat.sub_self, zero_mul, mul_one]
      exact ⟨.nil _, trivial, ⟨valid, not_le.mp hSize, hStore⟩, by omega, le_rfl, le_rfl⟩
  | succ fuel ih =>
    by_cases hSize : job.roster.card ≤ threshold
    · have hP : 1 ≤ β ^ (fuel + 1) := one_le_pow₀ hβ
      have hKeep := (le_mul_of_one_le_left hAllow.le hP).trans hBudget
      simp only [routeCells, ite_eq_left hSize, IntervalProgram.run, BurntLayout.cell,
        BurntLayout.Valid, BurntLayout.asideCount, AddedCuts, AddedEvals, Nat.sub_self, mul_zero]
      exact ⟨.nil _, trivial, ⟨valid, hSize, hKeep⟩, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    · have hActive := not_le.mp hSize
      have enough : 2 ≤ job.roster.card := by omega
      have hQ : 1 ≤ job.roster.card / threshold :=
        (Nat.le_div_iff_mul_le hThreshold).mpr (by simpa using hActive.le)
      let A := (routeAtMedian reserved job.roster job.interval job.allowance enough).run oracle h
      obtain ⟨hTrace, hCuts, hEvals, hRoute⟩ := routeAtMedian_spec reserved job.roster job.interval
        job.allowance enough profile oracle legal h hOrdered hKnownL hKnownR valid.2.2.2.2.2
      change PrefixTrace profile h A.2 at hTrace
      change AddedCuts h A.2 ≤ reserved.card at hCuts
      change AddedEvals h A.2 ≤ 6 * reserved.card + 4 * job.roster.card at hEvals
      dsimp only
      rw [routeCells, ite_eq_right hSize, dite_eq_left enough, IntervalProgram.run_bind]
      cases hOutcome : A.1 with
      | none =>
        have hW : reserveCost profile reserved job.interval = 0 := by
          change (match A.1 with | none => _ | some _ => _) at hRoute
          simpa only [hOutcome] using hRoute
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        simp only [hOutcome, IntervalProgram.run, BurntLayout.cell, BurntLayout.Valid,
          BurntLayout.asideCount, mul_one]
        refine ⟨hTrace, trivial, ⟨valid.preserves hTrace, hActive, by rw [hW]; exact hAside⟩,
          by omega, ?_, ?_⟩
        · calc
            _ ≤ reserved.card := hCuts
            _ ≤ (fuel + 1) * reserved.card := Nat.le_mul_of_pos_left _ (by omega)
            _ ≤ (fuel + 1) * reserved.card * (job.roster.card / threshold) := by
              simpa using Nat.mul_le_mul_left ((fuel + 1) * reserved.card) hQ
        · have hq : 6 * reserved.card ≤ 6 * reserved.card * (job.roster.card / threshold) := by
            simpa using Nat.mul_le_mul_left (6 * reserved.card) hQ
          exact hEvals.trans ((Nat.add_le_add_right hq _).trans
            (Nat.le_mul_of_pos_left _ (by omega)))
      | some out =>
        change (match A.1 with | none => _ | some _ => _) at hRoute
        rw [hOutcome] at hRoute
        obtain ⟨hx, hxKnown, hd, hu, hnl, hnr, hsL, hsR, hWl, hWr⟩ := hRoute
        let L := (routeChildren job out).1
        let R := (routeChildren job out).2
        have hNext : 0 < L.allowance := by
          dsimp [L, routeChildren]
          have hCard : (0 : ℝ) < job.roster.card := by exact_mod_cast (show 0 < job.roster.card by omega)
          have hDen : (0 : ℝ) < (job.roster.card - 1 : ℕ) := by
            exact_mod_cast (show 0 < job.roster.card - 1 by omega)
          exact div_pos (mul_pos hCard hAllow) hDen
        have hGrow : L.allowance ≤ β * job.allowance :=
          allowance_growth hThreshold hActive job.allowance hAllow
        have vL : L.Valid profile A.2 :=
          ⟨hx.1, hnl, hNext, hTrace.preservesKnown hKnownL, hxKnown, hsL⟩
        have vR : R.Valid profile A.2 :=
          ⟨hx.2, hnr, hNext, hxKnown, hTrace.preservesKnown hKnownR, hsR⟩
        have lowerWeight (c : BurntCell n)
            (hw : reserveCost profile reserved c.interval ≤ (3 / 4 : ℝ) *
              reserveCost profile reserved job.interval) :
            (3 / 4 : ℝ) ^ fuel * reserveCost profile reserved c.interval ≤ asideCap := by
          calc
            _ ≤ (3 / 4 : ℝ) ^ fuel * ((3 / 4 : ℝ) * reserveCost profile reserved job.interval) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
            _ = (3 / 4 : ℝ) ^ (fuel + 1) * reserveCost profile reserved job.interval := by rw [pow_succ, mul_assoc]
            _ ≤ _ := hWeight
        have hBudget' : β ^ fuel * L.allowance ≤ keepCap := by
          calc
            _ ≤ β ^ fuel * (β * job.allowance) :=
              mul_le_mul_of_nonneg_left hGrow (pow_nonneg (by linarith only [hβ]) _)
            _ = β ^ (fuel + 1) * job.allowance := by rw [pow_succ, mul_assoc]
            _ ≤ _ := hBudget
        let B := (routeCells reserved threshold fuel L).run oracle A.2
        obtain ⟨hTraceB, hCellB, hValidB, nB, hCutsB, hEvalsB⟩ :=
          ih L A.2 vL (lowerWeight L hWl) hBudget' vL.1 vL.2.1 vL.2.2.1 vL.2.2.2.1 vL.2.2.2.2.1
        change PrefixTrace profile A.2 B.2 at hTraceB
        let F := (routeCells reserved threshold fuel R).run oracle B.2
        have vR' := vR.preserves hTraceB
        obtain ⟨hTraceF, hCellF, hValidF, nF, hCutsF, hEvalsF⟩ :=
          ih R B.2 vR' (lowerWeight R hWr) hBudget' vR'.1 vR'.2.1 vR'.2.2.1 vR'.2.2.2.1 vR'.2.2.2.2.1
        change PrefixTrace profile B.2 F.2 at hTraceF
        change (threshold + 1) * B.1.asideCount ≤ L.roster.card at nB
        change (threshold + 1) * F.1.asideCount ≤ R.roster.card at nF
        have hCards : L.roster.card + R.roster.card = job.roster.card := by
          change out.left.card + out.right.card = _
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hAll := hTrace.trans (hTraceB.trans hTraceF)
        let layout := BurntLayout.branch job out.atPoint B.1 F.1
        simp only [hOutcome, IntervalProgram.run_bind, IntervalProgram.run]
        change PrefixTrace profile h F.2 ∧ layout.cell = job ∧
          layout.Valid profile F.2 reserved threshold asideCap keepCap ∧
          (threshold + 1) * layout.asideCount ≤ job.roster.card ∧ _ ∧ _
        change B.1.cell = L at hCellB
        change F.1.cell = R at hCellF
        refine ⟨hAll, rfl, ?_, ?_, ?_, ?_⟩
        · refine ⟨valid.preserves hAll, hx, (hTraceB.trans hTraceF).preservesKnown hxKnown, ?_, ?_,
            ?_, ?_, hValidB.preserves hTraceF, hValidF⟩
          · rw [hCellB]
            rfl
          · rw [hCellF]
            rfl
          · rw [hCellB, hCellF]
            exact hd
          · rw [hCellB, hCellF]
            exact hu
        · change (threshold + 1) * (B.1.asideCount + F.1.asideCount) ≤ job.roster.card
          rw [Nat.mul_add, ← hCards]
          exact Nat.add_le_add nB nF
        · change AddedCuts h F.2 ≤ _
          rw [hTrace.addedCuts_trans (hTraceB.trans hTraceF), hTraceB.addedCuts_trans hTraceF]
          exact (Nat.add_le_add hCuts (Nat.add_le_add hCutsB hCutsF)).trans
            (by
              rw [← Nat.add_assoc]
              exact route_cut_bound fuel reserved.card job.roster.card L.roster.card R.roster.card
                threshold hThreshold hActive.le hCards)
        · change AddedEvals h F.2 ≤ _
          rw [hTrace.addedEvals_trans (hTraceB.trans hTraceF), hTraceB.addedEvals_trans hTraceF]
          exact (Nat.add_le_add hEvals (Nat.add_le_add hEvalsB hEvalsF)).trans
            (by
              rw [← Nat.add_assoc]
              exact route_eval_bound fuel reserved.card job.roster.card L.roster.card R.roster.card
                threshold hThreshold hActive.le hCards)


end CutEvalTradeoff.Upper
