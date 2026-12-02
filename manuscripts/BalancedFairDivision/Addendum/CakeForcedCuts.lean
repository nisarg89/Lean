import Mathlib.Tactic

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeForcedCuts

/-- Zero-based indices for the four pieces and agents. -/
def Favorite (agent piece : Fin 4) : Prop := piece = agent ∨ piece = agent + 1

instance (agent piece : Fin 4) : Decidable (Favorite agent piece) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Step (dest : Fin 4 → Fin 4) (source target : Fin 4) : Prop :=
  source = target ∨ ∃ agent, Favorite agent source ∧ dest agent = target

instance (dest : Fin 4 → Fin 4) (source target : Fin 4) :
    Decidable (Step dest source target) :=
  inferInstanceAs (Decidable (_ ∨ ∃ agent : Fin 4, Favorite agent source ∧ dest agent = target))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
set_option maxSynthPendingDepth 32 in
private theorem table_paths :
    ∀ (first second third fourth source target : Fin 4),
      first ≠ second → first ≠ third → first ≠ fourth →
      second ≠ third → second ≠ fourth → third ≠ fourth →
      ∃ middle₁ middle₂, Step ![first, second, third, fourth] source middle₁ ∧
        Step ![first, second, third, fourth] middle₁ middle₂ ∧
        Step ![first, second, third, fourth] middle₂ target := by
  intro first
  fin_cases first <;> decide

/-- Every ordered pair is connected by at most three arrows; equality pads short paths. -/
theorem favorite_paths (dest : Equiv.Perm (Fin 4)) (source target : Fin 4) :
    ∃ middle₁ middle₂, Step dest source middle₁ ∧ Step dest middle₁ middle₂ ∧
      Step dest middle₂ target := by
  have htable : (![dest 0, dest 1, dest 2, dest 3] : Fin 4 → Fin 4) = dest := by
    funext agent
    fin_cases agent <;> rfl
  rw [← htable]
  exact table_paths _ _ _ _ _ _ (fun h => by simpa using dest.injective h)
    (fun h => by simpa using dest.injective h) (fun h => by simpa using dest.injective h)
    (fun h => by simpa using dest.injective h) (fun h => by simpa using dest.injective h)
    (fun h => by simpa using dest.injective h)

def increment (discrepancy : Fin 5 → ℝ) (piece : Fin 4) : ℝ :=
  discrepancy piece.succ - discrepancy piece.castSucc

/-- The piece error follows from the signed cumulative errors at its two endpoints. -/
theorem piece_error_of_cumulative
    (cumulative : ℝ → ℝ) (hidden output : Fin 5 → ℝ) {eta D : ℝ}
    (heta : 0 ≤ eta) (hD : ∀ cut, |output cut - hidden cut| ≤ D)
    (hcum : ∀ cut, |cumulative (output cut) - cumulative (hidden cut) -
      (output cut - hidden cut)| ≤ eta * |output cut - hidden cut|) (piece : Fin 4) :
    |(cumulative (output piece.succ) - cumulative (output piece.castSucc)) -
      (cumulative (hidden piece.succ) - cumulative (hidden piece.castSucc)) -
      increment (fun cut => output cut - hidden cut) piece| ≤ 2 * eta * D := by
  have hright := abs_le.mp ((hcum piece.succ).trans
    (mul_le_mul_of_nonneg_left (hD piece.succ) heta))
  have hleft := abs_le.mp ((hcum piece.castSucc).trans
    (mul_le_mul_of_nonneg_left (hD piece.castSucc) heta))
  unfold increment
  exact abs_le.mpr ⟨by linarith [hright.1, hleft.2], by linarith [hright.2, hleft.1]⟩

private theorem comparison {base actual : Fin 4 → Fin 4 → ℝ}
    {delta : Fin 4 → ℝ} {error : ℝ} {agent source target : Fin 4}
    (herr : ∀ row piece, |actual row piece - base row piece - delta piece| ≤ 2 * error)
    (hbase : base agent target ≤ base agent source)
    (hactual : actual agent source ≤ actual agent target) :
    delta source ≤ delta target + 4 * error := by
  linarith [(abs_le.mp (herr agent source)).1, (abs_le.mp (herr agent target)).2]

private theorem partial_sums_lower {d : Fin 5 → ℝ} {error : ℝ}
    (herror : 0 ≤ error) (hzero : d 0 = 0) (hend : d 4 ≤ 0)
    (hdelta : ∀ piece, -(14 * error) ≤ increment d piece) :
    ∀ cut, |d cut| ≤ 56 * error := by
  have hfirst := hdelta 0
  have hsecond := hdelta 1
  have hthird := hdelta 2
  have hfourth := hdelta 3
  change -(14 * error) ≤ d 1 - d 0 at hfirst
  change -(14 * error) ≤ d 2 - d 1 at hsecond
  change -(14 * error) ≤ d 3 - d 2 at hthird
  change -(14 * error) ≤ d 4 - d 3 at hfourth
  intro cut
  fin_cases cut <;>
    first
    | change |d 0| ≤ 56 * error
    | change |d 1| ≤ 56 * error
    | change |d 2| ≤ 56 * error
    | change |d 3| ≤ 56 * error
    | change |d 4| ≤ 56 * error
  all_goals exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem eq_zero_of_contraction {d : Fin 5 → ℝ} {eta D : ℝ}
    (heta : 56 * eta < 1) (hmax : ∃ cut, |d cut| = D)
    (hbound : ∀ cut, |d cut| ≤ 56 * (eta * D)) : d = 0 := by
  obtain ⟨maxCut, hmaxCut⟩ := hmax
  have hD : 0 ≤ D := hmaxCut ▸ abs_nonneg _
  have hcontract := hbound maxCut
  rw [hmaxCut] at hcontract
  have hDzero : D = 0 := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right heta (lt_of_le_of_ne hD (Ne.symm hne))
    linarith only [hcontract, hlt]
  funext cut
  have hcut := hbound cut
  rw [hDzero, mul_zero, mul_zero] at hcut
  exact abs_eq_zero.mp (le_antisymm hcut (abs_nonneg _))

/-- When agent 2 receives a piece in H, every increment has a lower bound. -/
theorem forced_cuts_in_H (dest : Equiv.Perm (Fin 4)) (d : Fin 5 → ℝ)
    (base actual : Fin 4 → Fin 4 → ℝ) {eta D t : ℝ}
    (heta : 0 ≤ eta) (hsmall : 56 * eta < 1) (hmax : ∃ cut, |d cut| = D)
    (hzero : d 0 = 0) (hend : d 4 ≤ 0)
    (herr : ∀ agent piece, |actual agent piece - base agent piece - increment d piece| ≤
      2 * (eta * D))
    (hfav : ∀ agent piece, Favorite agent piece → base agent (dest agent) ≤ base agent piece)
    (hcompare : ∀ agent piece, Favorite agent piece →
      actual agent piece ≤ actual agent (dest agent))
    (hbase : base 1 (dest 1) ≤ t) (hactual : t ≤ actual 1 (dest 1)) : d = 0 := by
  obtain ⟨maxCut, hmaxCut⟩ := hmax
  have herror : 0 ≤ eta * D := mul_nonneg heta (hmaxCut ▸ abs_nonneg _)
  have hseed : -(2 * (eta * D)) ≤ increment d (dest 1) := by
    linarith [(abs_le.mp (herr 1 (dest 1))).2]
  have hstep {source target : Fin 4} (h : Step dest source target) :
      increment d source ≤ increment d target + 4 * (eta * D) := by
    rcases h with rfl | ⟨agent, hfavorite, rfl⟩
    · linarith
    · exact comparison herr (hfav _ _ hfavorite) (hcompare _ _ hfavorite)
  apply eq_zero_of_contraction hsmall ⟨maxCut, hmaxCut⟩
  apply partial_sums_lower herror hzero hend
  intro piece
  obtain ⟨middle₁, middle₂, h₁, h₂, h₃⟩ := favorite_paths dest (dest 1) piece
  linarith only [hseed, hstep h₁, hstep h₂, hstep h₃]

/-- When agent 2 receives cake in B, stop each path when it first hits her favorites. -/
theorem forced_cuts_in_B (dest : Equiv.Perm (Fin 4)) (d : Fin 5 → ℝ)
    (base actual : Fin 4 → Fin 4 → ℝ) {eta D t : ℝ}
    (heta : 0 ≤ eta) (hsmall : 56 * eta < 1) (hmax : ∃ cut, |d cut| = D)
    (hzero : d 0 = 0) (hend : d 4 = 0)
    (herr : ∀ agent piece, |actual agent piece - base agent piece - increment d piece| ≤
      2 * (eta * D))
    (hfav : ∀ agent, agent ≠ 1 → ∀ piece, Favorite agent piece →
      base agent (dest agent) ≤ base agent piece)
    (hcompare : ∀ agent, agent ≠ 1 → ∀ piece, Favorite agent piece →
      actual agent piece ≤ actual agent (dest agent))
    (hbase : ∀ piece, Favorite 1 piece → base 1 piece = t)
    (hactual : ∀ piece, Favorite 1 piece → actual 1 piece ≤ t) : d = 0 := by
  obtain ⟨maxCut, hmaxCut⟩ := hmax
  have herror : 0 ≤ eta * D := mul_nonneg heta (hmaxCut ▸ abs_nonneg _)
  have hseed {piece : Fin 4} (h : Favorite 1 piece) :
      increment d piece ≤ 2 * (eta * D) := by
    linarith [hbase piece h, hactual piece h, (abs_le.mp (herr 1 piece)).1]
  have hstep {source target : Fin 4} (h : Step dest source target) :
      increment d source ≤ max (2 * (eta * D)) (increment d target) + 4 * (eta * D) := by
    by_cases hsource : Favorite 1 source
    · linarith [hseed hsource, le_max_left (2 * (eta * D)) (increment d target)]
    rcases h with rfl | ⟨agent, hfavorite, rfl⟩
    · linarith [le_max_right (2 * (eta * D)) (increment d source)]
    · have hag : agent ≠ 1 := fun heq => hsource (heq ▸ hfavorite)
      have hcmp := comparison herr (hfav agent hag _ hfavorite) (hcompare agent hag _ hfavorite)
      linarith [hcmp, le_max_right (2 * (eta * D)) (increment d (dest agent))]
  have hdelta (piece : Fin 4) : increment d piece ≤ 14 * (eta * D) := by
    obtain ⟨middle₁, middle₂, h₁, h₂, h₃⟩ := favorite_paths dest piece 1
    have htarget := hseed (Or.inl (rfl : (1 : Fin 4) = 1))
    have hlast : increment d middle₂ ≤ 6 * (eta * D) := by
      linarith [hstep h₃, max_le le_rfl htarget]
    have hmiddle : increment d middle₁ ≤ 10 * (eta * D) := by
      linarith [hstep h₂, max_le (by linarith : 2 * (eta * D) ≤ 6 * (eta * D)) hlast]
    linarith [hstep h₁, max_le (by linarith : 2 * (eta * D) ≤ 10 * (eta * D)) hmiddle]
  apply eq_zero_of_contraction hsmall ⟨maxCut, hmaxCut⟩
  have hbound := partial_sums_lower (d := fun cut => -d cut) herror
    (by linarith) (by linarith) (fun piece => by
      have hp := hdelta piece
      unfold increment at *
      linarith)
  simpa only [abs_neg] using hbound


end FairDivision.BF.Addendum.CakeForcedCuts
