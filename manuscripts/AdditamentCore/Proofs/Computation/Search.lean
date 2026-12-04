import AdditamentCore.Proofs.Computation.Contract
import Algorithms.BudgetThreshold
import Cslib.Algorithms.Lean.MergeSort.MergeSort

/-! Rational search states and executable clipping solvers for Appendix D. -/

set_option autoImplicit false
open scoped BigOperators
open OAI.Optimization.LinearProgramming

namespace AdditamentPB

variable {n m : ℕ}

namespace RationalElection

def phantom (E : RationalElection n m) : ℚ :=
  ((List.finRange n).foldl (fun t i =>
    (List.finRange m).foldl (fun s c =>
      if 0 < E.utility i c then min s (E.utility i c) else s) t) 1) / 2

def reserveSize (E : RationalElection n m) (W : Finset (Fin m)) (i : Fin n) : ℚ :=
  (List.finRange m).foldl (fun t c => if c ∈ W then t else max t (E.utility i c)) E.phantom

end RationalElection

/-- The pair stored between search moves. The unspent amount is one minus the row sum. -/
structure RationalSearchState (n m : ℕ) where
  selected : Finset (Fin m)
  amount : Fin n → Fin m → ℚ

def rationalUnspent (S : RationalSearchState n m) (i : Fin n) : ℚ :=
  1 - (∑ c ∈ S.selected, S.amount i c)

def rationalOffer (E : RationalElection n m) (S : RationalSearchState n m)
    (i : Fin n) (c : Fin m) : ℚ :=
  E.utility i c * rationalUnspent S i / E.reserveSize S.selected i

/-- An input row to the clipping solver, restricted to candidates of positive utility. -/
def clippingRow (W : Finset (Fin m)) (u p : Fin m → ℚ) : List (ℚ × ℚ) :=
  ((List.finRange m).filter fun c => decide (c ∈ W ∧ 0 < u c)).map fun c => (u c, p c)

private def clipScan : List (ℚ × ℚ) → ℚ → ℚ → ℚ
  | [], remaining, slope => remaining / slope
  | (u, p) :: rest, remaining, slope =>
    if remaining / slope ≤ p / u then remaining / slope
    else clipScan rest (remaining - p) (slope - u)

def rationalClipRate (W : Finset (Fin m)) (u p : Fin m → ℚ) (t : ℚ) : ℚ :=
  let entries := clippingRow W u p
  let byRatio := entries.mergeSort (fun a b => decide (a.2 / a.1 ≤ b.2 / b.1))
  clipScan byRatio 1 (t + (entries.map Prod.fst).sum)

/-- The clipping equation's left-hand side, evaluated at a specified ratio. -/
def rationalClipMass (W : Finset (Fin m)) (u p : Fin m → ℚ) (t v : ℚ) : ℚ :=
  t * v + ∑ c ∈ W, min (p c) (u c * v)

private def rationalBreakpoints (W : Finset (Fin m)) (u p : Fin m → ℚ) (t : ℚ) :
    Finset (Fin m) :=
  W.filter fun c => 0 < u c ∧ rationalClipMass W u p t (p c / u c) ≤ 1

/-- A two-scan clipping solver. The outer scan classifies each positive-utility
breakpoint by evaluating the clipping mass with an inner scan. The final
division solves the linear equation for that classification. -/
def rationalClipScanRate (W : Finset (Fin m)) (u p : Fin m → ℚ) (t : ℚ) : ℚ :=
  let A := rationalBreakpoints W u p t
  (1 - ∑ c ∈ A, p c) / (t + ∑ c ∈ W \ A, u c)

def rationalClip (E : RationalElection n m) (S : RationalSearchState n m) :
    RationalSearchState n m :=
  { S with
    amount := fun i c =>
      let rate := rationalClipScanRate S.selected (E.utility i) (S.amount i) (E.reserveSize S.selected i)
      if c ∈ S.selected then min (S.amount i c) (E.utility i c * rate) else 0 }

def initialSearchState (E : RationalElection n m) (q : ℚ) : RationalSearchState n m :=
  ⟨Finset.univ.filter (fun c => q * (E.cost c : ℚ) ≤ n), fun _ _ => 0⟩

def rationalAdd (E : RationalElection n m) (S : RationalSearchState n m) (c : Fin m) :
    RationalSearchState n m :=
  rationalClip E ⟨insert c S.selected,
    fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩

/-- Target of a preparation pass. Ties use the earliest candidate index. -/
def mostUnderfunded (E : RationalElection n m) (q : ℚ) (S : RationalSearchState n m) :
    Option (Fin m) :=
  let deficit := fun c : Fin m => q * E.cost c - ∑ i, S.amount i c
  (List.finRange m).foldl (fun best c =>
    if c ∈ S.selected then
      match best with
      | none => some c
      | some d => if deficit d < deficit c then some c else best
    else best) none

/-- Solve the row's target amount before moving any money into the candidate column. -/
def rationalTargetRate (E : RationalElection n m) (S : RationalSearchState n m)
    (d : Fin m) (i : Fin n) : ℚ :=
  if 0 < E.utility i d then
    rationalClipScanRate (S.selected.erase d) (E.utility i) (S.amount i) (E.utility i d)
  else 0

/-- Transfer the reserve first and then consume each candidate source in index order. -/
def rationalVoterTransfer (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (targetRate : ℚ) (S : RationalSearchState n m) (i : Fin n) : RationalSearchState n m :=
  let row := S.amount i
  let paid := ∑ j, S.amount j d
  let raise := min (max 0 (q * E.cost d - paid)) (max 0 (E.utility i d * targetRate - row d))
  let left := max 0 (raise - rationalUnspent S i)
  let source := fun c => if c ∈ S.selected.erase d then
    max 0 (row c - E.utility i c * targetRate) else 0
  let take := fun c => min (source c)
    (max 0 (left - ∑ e ∈ Finset.univ.filter (fun e : Fin m => e < c), source e))
  if 0 < E.utility i d then
    { S with
      amount := Function.update S.amount i (fun c =>
        if c = d then row d + raise else row c - take c) }
  else S

/-- The complete pass prepares the target for removal if the final deficit is at least δ/2.
Otherwise it raises the target column by at least δ/2 while preserving the amount invariants. -/
def rationalPreparationPass (E : RationalElection n m) (q δ : ℚ)
    (d : Fin m) (S : RationalSearchState n m) :
    RationalSearchState n m × Bool :=
  let rate := rationalTargetRate E S d
  let y := fun i => E.utility i d * rate i
  let complete := decide ((∑ i, y i) ≤ q * E.cost d - δ / 2)
  ((List.finRange n).foldl (fun current i =>
    rationalVoterTransfer E q d (rate i) current i) S, complete)

/-- Execute a sequence of preparation passes with a proved bound supplied as fuel. -/
def rationalPrepare (E : RationalElection n m) (q δ : ℚ) :
    ℕ → RationalSearchState n m → Option (Fin m × RationalSearchState n m)
  | 0, _ => none
  | fuel + 1, S => do
    let d ← mostUnderfunded E q S
    let (S', finished) := rationalPreparationPass E q δ d S
    if finished then some (d, S') else rationalPrepare E q δ fuel S'

/-- Offers during a removal use the candidate d as the removable reserve term. -/
def rationalMovingOffer (E : RationalElection n m) (d : Fin m) (time : ℚ)
    (S : RationalSearchState n m) (i : Fin n) (c : Fin m) : ℚ :=
  let utilityRemoved := E.utility i d
  let remainingFavorite := E.reserveSize (insert d S.selected) i
  let movingReserve := max 0 (remainingFavorite - time * utilityRemoved) + utilityRemoved
  E.utility i c * rationalClipScanRate S.selected (E.utility i) (S.amount i) movingReserve

def rationalMovingAdds (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (time nextTime : ℚ) : ℕ → RationalSearchState n m → RationalSearchState n m
  | 0, S => S
  | fuel + 1, S =>
    let excessive := (List.finRange m).find? fun c =>
      decide (c ≠ d ∧ c ∉ S.selected ∧
        q * E.cost c < ∑ i, rationalMovingOffer E d nextTime S i c)
    match excessive with
    | none => S
    | some c =>
      let added := ⟨insert c S.selected, fun i x =>
        if x = c then rationalMovingOffer E d time S i c else S.amount i x⟩
      rationalMovingAdds E q d time nextTime fuel added

def rationalRemoveOnGrid (E : RationalElection n m) (q : ℚ) (d : Fin m)
    (J : ℕ) (S : RationalSearchState n m) : RationalSearchState n m :=
  let remaining : RationalSearchState n m :=
    ⟨S.selected.erase d, fun i c => if c = d then 0 else S.amount i c⟩
  let moved := (List.range J).foldl (fun current (j : ℕ) =>
    rationalMovingAdds E q d ((j : ℚ) / J) ((Nat.succ j : ℚ) / J) m current) remaining
  rationalClip E moved

def rationalSearchLoop (E : RationalElection n m) (q δ : ℚ) (passFuel grid : ℕ) :
    ℕ → RationalSearchState n m → Option (RationalSearchState n m)
  | 0, _ => none
  | fuel + 1, S => do
    let c := (List.finRange m).find? fun c =>
      decide (c ∉ S.selected ∧ (∑ i, rationalOffer E S i c) = q * E.cost c)
    match c with
    | some c => rationalSearchLoop E q δ passFuel grid fuel (rationalAdd E S c)
    | none =>
      if (∑ c ∈ S.selected, q * E.cost c) ≤ n then some S
      else
        let (d, prepared) ← rationalPrepare E q δ passFuel S
        rationalSearchLoop E q δ passFuel grid fuel (rationalRemoveOnGrid E q d grid prepared)

/-- Executable high-level search with separate fuels for outer moves, transfer passes,
and insertion attempts. A full committee bypasses the numerical-budget loop altogether. -/
def rationalSearch (E : RationalElection n m) : Option (Finset (Fin m)) :=
  if E.costList.sum ≤ E.budget then some Finset.univ
  else do
    let threshold ← (BudgetThreshold.compute E.budget E.costList).ret
    let δ : ℚ := 1 / ((E.budget : ℚ) * m)
    let q : ℚ := (n : ℚ) / threshold + 1 / ((E.budget : ℚ) * threshold)
    let M := 4 * n * E.budget * m
    let J := 8 * n * m * E.budget * m
    let passFuel := 1 + 4 * n * m * M * E.budget * m
    let stepFuel := 1 + 8 * n * (2 * m + 1) * E.budget * m + m
    let S ← rationalSearchLoop E q δ passFuel J stepFuel (initialSearchState E q)
    return S.selected

private theorem clipScan_spec (entries : List (ℚ × ℚ)) {t rest lower : ℚ}
    (ht : 0 < t) (hentries : ∀ a ∈ entries, 0 < a.1 ∧ 0 ≤ a.2)
    (hsort : entries.Pairwise (fun a b => a.2 / a.1 ≤ b.2 / b.1))
    (hlower : 0 ≤ lower) (hrest : lower * (t + (entries.map Prod.fst).sum) ≤ rest) :
    let s := clipScan entries rest (t + (entries.map Prod.fst).sum)
    lower ≤ s ∧ t * s + (entries.map (fun a => min a.2 (a.1 * s))).sum = rest := by
  induction entries generalizing rest lower with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero, clipScan] at hrest ⊢
    refine ⟨(le_div_iff₀ ht).2 hrest, ?_⟩
    field_simp
  | cons a entries ih =>
    obtain ⟨ha, ha'⟩ := hentries a List.mem_cons_self
    have hentries' : ∀ b ∈ entries, 0 < b.1 ∧ 0 ≤ b.2 :=
      fun b hb => hentries b (List.mem_cons_of_mem _ hb)
    let sumU := (entries.map Prod.fst).sum
    have hsumU : 0 ≤ sumU := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact (hentries' b hb).1.le
    let slope := t + (a.1 + sumU)
    have hslope : 0 < slope := by dsimp [slope]; positivity
    change lower * slope ≤ rest at hrest
    by_cases hstop : rest / slope ≤ a.2 / a.1
    · let s := rest / slope
      have hval (b : ℚ × ℚ) (hb : b ∈ a :: entries) : min b.2 (b.1 * s) = b.1 * s := by
        have hb' := (hentries b hb).1
        have hle : s ≤ b.2 / b.1 := by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hstop
          · exact hstop.trans ((List.pairwise_cons.mp hsort).1 b hb)
        apply min_eq_right
        rw [mul_comm]
        exact (le_div_iff₀ hb').mp hle
      change lower ≤ clipScan (a :: entries) rest slope ∧
        t * clipScan (a :: entries) rest slope +
          ((a :: entries).map (fun b => min b.2
            (b.1 * clipScan (a :: entries) rest slope))).sum = rest
      rw [clipScan, if_pos hstop]
      refine ⟨(le_div_iff₀ hslope).2 hrest, ?_⟩
      rw [List.map_congr_left hval, List.sum_map_mul_right]
      change t * s + (a.1 + sumU) * s = rest
      rw [← add_mul]
      exact mul_div_cancel₀ rest hslope.ne'
    · have hnextScale : slope - a.1 = t + sumU := by dsimp [slope]; ring
      have hmul := (lt_div_iff₀ hslope).mp (lt_of_not_ge hstop)
      have hr : a.2 / a.1 * a.1 = a.2 := div_mul_cancel₀ _ ha.ne'
      have hnext : a.2 / a.1 * (t + sumU) ≤ rest - a.2 := by
        dsimp [slope] at hmul
        rw [show a.2 / a.1 * (t + (a.1 + sumU)) =
          a.2 / a.1 * (t + sumU) + (a.2 / a.1 * a.1) by ring, hr] at hmul
        linarith
      have hlow : 0 ≤ a.2 / a.1 := div_nonneg ha' ha.le
      have hi := ih hentries' (List.pairwise_cons.mp hsort).2 hlow hnext
      dsimp only at hi
      change lower ≤ clipScan (a :: entries) rest slope ∧
        t * clipScan (a :: entries) rest slope +
          ((a :: entries).map (fun b => min b.2
            (b.1 * clipScan (a :: entries) rest slope))).sum = rest
      rw [clipScan, if_neg hstop, hnextScale]
      let s := clipScan entries (rest - a.2) (t + sumU)
      change a.2 / a.1 ≤ s ∧ t * s +
        (entries.map (fun b => min b.2 (b.1 * s))).sum = rest - a.2 at hi
      have hmin : a.2 ≤ a.1 * s := by
        rw [mul_comm]
        exact (div_le_iff₀ ha).mp hi.1
      constructor
      · by_contra! hs
        change s < lower at hs
        have hmul' := mul_lt_mul_of_pos_right hs hslope
        have hcontr : rest ≤ s * slope := calc
          rest = (rest - a.2) + a.2 := by ring
          _ = (t * s + (entries.map (fun b => min b.2 (b.1 * s))).sum) + a.2 := by
            rw [hi.2]
          _ ≤ s * slope := by
            have hrow : (entries.map (fun b => min b.2 (b.1 * s))).sum ≤ sumU * s := by
              rw [← List.sum_map_mul_right]
              exact List.sum_le_sum fun b _ => min_le_right b.2 (b.1 * s)
            dsimp [slope] at *
            linarith
        exact (not_lt_of_ge hrest) (hcontr.trans_lt hmul')
      · change t * s + (min a.2 (a.1 * s) +
            (entries.map (fun b => min b.2 (b.1 * s))).sum) = rest
        rw [min_eq_left hmin]
        linarith only [hi.2]

theorem rationalClipRate_spec (W : Finset (Fin m)) (u p : Fin m → ℚ) {t : ℚ}
    (ht : 0 < t) (hu : ∀ c, 0 ≤ u c) (hp : ∀ c, 0 ≤ p c) :
    let s := rationalClipRate W u p t
    0 ≤ s ∧ t * s + (∑ c ∈ W, min (p c) (u c * s)) = 1 := by
  classical
  let l := (List.finRange m).filter fun c => decide (c ∈ W ∧ 0 < u c)
  let entries := l.map fun c => (u c, p c)
  let ordered := entries.mergeSort fun a b => decide (a.2 / a.1 ≤ b.2 / b.1)
  have hperm : ordered.Perm entries := List.mergeSort_perm entries _
  have hsorted : ordered.Pairwise (fun a b => a.2 / a.1 ≤ b.2 / b.1) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (a b : ℚ × ℚ) => decide (a.2 / a.1 ≤ b.2 / b.1))
        (by simpa only [decide_eq_true_eq] using
          (fun a b c (hab : a.2 / a.1 ≤ b.2 / b.1) (hbc : b.2 / b.1 ≤ c.2 / c.1) =>
            hab.trans hbc : ∀ a b c : ℚ × ℚ, _)) 
        (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using
          (fun a b : ℚ × ℚ => le_total (a.2 / a.1) (b.2 / b.1))) entries)
  have hpos : ∀ a ∈ ordered, 0 < a.1 ∧ 0 ≤ a.2 := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp ha)
    have hmem : c ∈ W ∧ 0 < u c := by simpa [l] using hc
    exact ⟨hmem.2, hp c⟩
  have hsum := (hperm.map Prod.fst).sum_eq
  have hs := clipScan_spec ordered (rest := 1) (lower := 0) ht hpos hsorted le_rfl (by simp)
  let s := rationalClipRate W u p t
  have hss : s = clipScan ordered 1 (t + (ordered.map Prod.fst).sum) := by
    change clipScan ordered 1 (t + (entries.map Prod.fst).sum) = _
    rw [hsum]
  change 0 ≤ s ∧ t * s + (∑ c ∈ W, min (p c) (u c * s)) = 1
  rw [← hss] at hs
  refine ⟨hs.1, ?_⟩
  convert hs.2 using 2
  calc
    (∑ c ∈ W, min (p c) (u c * s)) =
      ∑ c ∈ W.filter (fun c => 0 < u c), min (p c) (u c * s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases h : 0 < u c
      · simp [h]
      · have he : u c = 0 := le_antisymm (le_of_not_gt h) (hu c)
        simp [h, he, min_eq_right (hp c)]
    _ = (l.map (fun c => min (p c) (u c * s))).sum := by
      have hl : l.toFinset = W.filter (fun c => 0 < u c) := by
        ext c
        simp [l]
      rw [← hl, List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
    _ = (ordered.map (fun a => min a.2 (a.1 * s))).sum := by
      rw [(hperm.map (fun a => min a.2 (a.1 * s))).sum_eq]
      simp [entries, List.map_map, Function.comp_def]

theorem rationalClipMass_strictMono (W : Finset (Fin m)) (u p : Fin m → ℚ) {t : ℚ}
    (ht : 0 < t) (hu : ∀ c, 0 ≤ u c) :
    StrictMono (rationalClipMass W u p t) := by
  intro a b hab
  unfold rationalClipMass
  apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab ht)
  exact Finset.sum_le_sum (fun c _ => min_le_min_left _ (mul_le_mul_of_nonneg_left hab.le (hu c)))

theorem rationalClipScanRate_eq (W : Finset (Fin m)) (u p : Fin m → ℚ) {t : ℚ}
    (ht : 0 < t) (hu : ∀ c, 0 ≤ u c) (hp : ∀ c, 0 ≤ p c) :
    rationalClipScanRate W u p t = rationalClipRate W u p t := by
  let A := rationalBreakpoints W u p t
  let s := rationalClipRate W u p t
  have hroot : rationalClipMass W u p t s = 1 := (rationalClipRate_spec W u p ht hu hp).2
  have hmon := rationalClipMass_strictMono W u p ht hu
  have hA (c : Fin m) : c ∈ A ↔ c ∈ W ∧ 0 < u c ∧ p c ≤ u c * s := by
    change c ∈ W.filter (fun c => 0 < u c ∧ rationalClipMass W u p t (p c / u c) ≤ 1) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hc, huc, hmass⟩
      rw [← hroot] at hmass
      have h := hmon.le_iff_le.mp hmass
      exact ⟨hc, huc, by simpa only [mul_comm] using (div_le_iff₀ huc).1 h⟩
    · rintro ⟨hc, huc, hle⟩
      refine ⟨hc, huc, ?_⟩
      rw [← hroot]
      exact hmon.monotone ((div_le_iff₀ huc).2 (by simpa only [mul_comm] using hle))
  have hsub : A ⊆ W := Finset.filter_subset _ _
  have hs (c : Fin m) (hc : c ∈ A) : min (p c) (u c * s) = p c :=
    min_eq_left ((hA c).1 hc).2.2
  have hns (c : Fin m) (hc : c ∈ W \ A) : min (p c) (u c * s) = u c * s := by
    obtain ⟨hW, hnot⟩ := Finset.mem_sdiff.mp hc
    by_cases huc : 0 < u c
    · apply min_eq_right
      exact le_of_lt (lt_of_not_ge (fun h => hnot ((hA c).2 ⟨hW, huc, h⟩)))
    · have hz : u c = 0 := le_antisymm (le_of_not_gt huc) (hu c)
      simp [hz, min_eq_right (hp c)]
  have hm : (∑ c ∈ W, min (p c) (u c * s)) =
      (∑ c ∈ A, p c) + (∑ c ∈ W \ A, u c) * s := by
    rw [Finset.sum_mul, ← Finset.sum_sdiff hsub (f := fun c => min (p c) (u c * s)),
      Finset.sum_congr rfl (fun c hc => hs c hc), Finset.sum_congr rfl (fun c hc => hns c hc),
      add_comm]
  have hpos : 0 < t + ∑ c ∈ W \ A, u c :=
    add_pos_of_pos_of_nonneg ht (Finset.sum_nonneg fun c _ => hu c)
  change (1 - ∑ c ∈ A, p c) / (t + ∑ c ∈ W \ A, u c) = s
  apply (div_eq_iff hpos.ne').2
  unfold rationalClipMass at hroot
  rw [hm] at hroot
  nlinarith only [hroot]

end AdditamentPB
