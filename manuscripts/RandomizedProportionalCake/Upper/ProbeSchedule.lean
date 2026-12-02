import FairDivision.Cake.Probability.ProbeTail
import RandomizedProportionalCake.Upper.ProbeMoments

/-!
# Bounded burnt probe schedule

A complete cell trace records the trial's actual spend before the cell and
its terminal level. All smaller dyadic levels executed and failed. Success
spends its terminal batch; blocking charges the whole batch but spends none
of it and stops the trial. The manuscript uses `cap = ⌊δ * k / 4⌋₊`.
-/

set_option autoImplicit false
noncomputable section

namespace RandomizedProportionalCake.Upper.ProbeSchedule

open FairDivision.Cake

open MeasureTheory Set
open scoped ENNReal

def chargeBefore (i : ℕ) : ℕ := 4 * (2^i - 1)

inductive BatchStatus where
  | unreached | failed | accepted | blocked
  deriving DecidableEq

inductive Trace (cap : ℕ) where
  | unreached (prior : ℕ) (fits : prior ≤ cap)
  | accepted (prior i : ℕ) (fits : prior + chargeBefore (i+1) ≤ cap)
  | blocked (prior i : ℕ) (fits : prior + chargeBefore i ≤ cap)
      (over : cap < prior + chargeBefore (i+1))

def Trace.actualAfter {cap : ℕ} : Trace cap → ℕ
  | .unreached prior _ => prior
  | .accepted prior i _ => prior + chargeBefore (i+1)
  | .blocked prior i _ _ => prior + chargeBefore i

def Trace.charged {cap : ℕ} : Trace cap → ℕ
  | .unreached _ _ => 0
  | .accepted _ i _ | .blocked _ i _ _ => chargeBefore (i+1)

def Trace.largest {cap : ℕ} : Trace cap → ℕ
  | .unreached _ _ => 0
  | .accepted _ i _ | .blocked _ i _ _ => 2^i

def statusUntil (i : ℕ) (endStatus : BatchStatus) (h : ℕ) : BatchStatus := by
  classical
  exact if ∃ j < i, h = 2^j then .failed else if h = 2^i then endStatus else .unreached

def Trace.status {cap : ℕ} (t : Trace cap) (h : ℕ) : BatchStatus :=
  match t with
  | .unreached _ _ => .unreached
  | .accepted _ i _ => statusUntil i .accepted h
  | .blocked _ i _ _ => statusUntil i .blocked h

def Trace.Executed {cap : ℕ} (t : Trace cap) (h : ℕ) : Prop :=
  t.status h = .failed ∨ t.status h = .accepted

def badCount {Ω : Type*} (bad : ℕ → Set Ω) (h : ℕ) (ω : Ω) : ℕ := by
  classical
  exact ((Finset.range (4*h)).filter fun j => ω ∈ bad j).card

def Trace.prior {cap : ℕ} : Trace cap → ℕ
  | .unreached p _ | .accepted p _ _ | .blocked p _ _ _ => p

private theorem chargeBefore_succ (i : ℕ) : chargeBefore (i+1) = chargeBefore i + 4*2^i := by
  have hp : 0 < (2:ℕ)^i := by positivity
  unfold chargeBefore
  rw [pow_succ]
  omega

theorem chargeBefore_eq_sum (i : ℕ) : chargeBefore i = ∑ j ∈ Finset.range i, 4 * 2^j := by
  induction i with
  | zero => simp [chargeBefore]
  | succ i ih => rw [chargeBefore_succ, Finset.sum_range_succ, ih]

private theorem chargeBefore_mono : Monotone chargeBefore := by
  intro i j hij
  have hp : (2:ℕ)^i ≤ 2^j := pow_right_mono₀ (by decide : (1:ℕ) ≤ 2) hij
  unfold chargeBefore
  omega

theorem actual_le_cap {cap : ℕ} (t : Trace cap) : t.actualAfter ≤ cap := by
  cases t with
  | unreached _ fits | accepted _ _ fits | blocked _ _ fits _ => exact fits

private theorem chargeBefore_lt (i : ℕ) : chargeBefore (i+1) < 8*2^i := by
  have hp : 0 < (2:ℕ)^i := by positivity
  unfold chargeBefore
  rw [pow_succ]
  omega

theorem charged_trace {cap : ℕ} (t : Trace cap) :
    (t.largest = 0 ∧ t.charged = 0) ∨ (∃ i, t.largest = 2^i) ∧ t.charged < 8*t.largest := by
  cases t with
  | unreached => exact Or.inl ⟨rfl, rfl⟩
  | accepted _ i _ | blocked _ i _ _ => exact Or.inr ⟨⟨i, rfl⟩, chargeBefore_lt i⟩

private theorem statusUntil_index {i h : ℕ} {term : BatchStatus}
    (hr : statusUntil i term h ≠ .unreached) : ∃ j ≤ i, h = 2^j := by
  unfold statusUntil at hr
  split at hr
  next h =>
    obtain ⟨j, hj, he⟩ := h
    exact ⟨j, hj.le, he⟩
  next =>
    split at hr
    next he => exact ⟨i, le_rfl, he⟩
    next => exact (hr rfl).elim

private theorem statusUntil_terminal (i : ℕ) (term : BatchStatus) :
    statusUntil i term (2^i) = term := by
  simp [statusUntil]

/-- Every executed batch fits the cap at its own prefix, not only in total. -/
theorem executed_prefix_fits {cap : ℕ} (t : Trace cap) {h : ℕ} (he : t.Executed h) :
    ∃ i, h = 2^i ∧ t.prior + chargeBefore (i+1) ≤ cap := by
  have hr : t.status h ≠ .unreached := by
    rcases he with he | he <;> simp [he]
  cases t with
  | unreached => exact (hr rfl).elim
  | accepted prior last fits =>
    obtain ⟨i, hi, rfl⟩ := statusUntil_index hr
    exact ⟨i, rfl,
      (Nat.add_le_add_left (chargeBefore_mono (by omega : i+1 ≤ last+1)) prior).trans fits⟩
  | blocked prior last fits _ =>
    obtain ⟨i, hi, rfl⟩ := statusUntil_index hr
    have hne : i ≠ last := by
      intro hEq
      subst i
      simp [Trace.Executed, Trace.status, statusUntil_terminal] at he
    exact ⟨i, rfl,
      (Nat.add_le_add_left (chargeBefore_mono (by omega : i+1 ≤ last)) prior).trans fits⟩

private theorem statusUntil_predecessor {i h : ℕ} {term : BatchStatus}
    (hr : statusUntil i term (2*h) ≠ .unreached) : statusUntil i term h = .failed := by
  obtain ⟨j, hj, he⟩ := statusUntil_index hr
  cases j with
  | zero => simp at he
  | succ j =>
    have hEq : h = 2^j := by rw [pow_succ] at he; omega
    unfold statusUntil
    rw [ite_eq_left (show ∃ u < i, h = 2^u from ⟨j, by omega, hEq⟩)]

theorem predecessor_failure {cap : ℕ} (t : Trace cap) (h : ℕ)
    (hr : t.status (2*h) ≠ .unreached) : t.status h = .failed := by
  cases t with
  | unreached => exact (hr rfl).elim
  | accepted | blocked => exact statusUntil_predecessor hr

theorem reached_above_base {cap : ℕ} (t : Trace cap) (B h : ℕ) (hB : 1 ≤ B) (hh : 2*B < h)
    (hr : t.status h ≠ .unreached) :
    ∃ p, h = 2*p ∧ B ≤ p ∧ t.status p = .failed := by
  have hs : ∃ i, h = 2^i := by
    cases t with
    | unreached => exact (hr rfl).elim
    | accepted | blocked =>
      obtain ⟨i, _, hi⟩ := statusUntil_index hr
      exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hs
  cases i with
  | zero => simp at hi; omega
  | succ i =>
    have he : h = 2*2^i := by rw [hi, pow_succ, mul_comm]
    exact ⟨2^i, he, by omega, predecessor_failure t _ (he ▸ hr)⟩

private theorem largest_reached {cap : ℕ} (t : Trace cap) (h : t.largest ≠ 0) :
    t.status t.largest ≠ .unreached := by
  cases t with
  | unreached => exact (h rfl).elim
  | accepted | blocked => simp [Trace.largest, Trace.status, statusUntil_terminal]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem largest_tail {cap : ℕ} (t : Ω → Trace cap) (B : ℕ) (hB : 1 ≤ B)
    (bad : ℕ → ℕ → Set Ω)
    (hlaw : ∀ h, B ≤ h → ProbeTail.QuarterLaw μ {ω | (t ω).Executed h} (bad h) (4*h))
    (hbad : ∀ h, B ≤ h → ∀ ω, (t ω).status h = .failed → 3*h ≤ badCount (bad h) h ω)
    (h : ℕ) (hh : 2*B < h) :
    μ {ω | (t ω).largest = h} ≤ (2 : ℝ≥0∞)⁻¹ ^ h := by
  refine ProbeTail.dyadic_max_tail μ B (fun ω => (t ω).largest)
    (fun p => {ω | (t ω).Executed p}) bad ?_ hlaw ?_ hB h hh
  · intro ω
    rcases charged_trace (t ω) with hl | hl
    · exact Or.inl hl.1
    · exact Or.inr hl.1
  · intro p hp ω hw
    have he : (t ω).largest = 2*p := hw
    have hn : (t ω).largest ≠ 0 := by rw [he]; omega
    have hf := predecessor_failure (t ω) p (he ▸ largest_reached (t ω) hn)
    exact ⟨Or.inl hf, hbad p hp ω hf⟩

theorem burnt_probe_moments {k cap : ℕ} (w : Fin k → ℝ) (a γ m C₁ C₃ : ℝ)
    (ha : 0 < a) (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hsum : (∑ i, w i) = 1)
    (hw : ∀ i, a ≤ w i ∧ w i ≤ 2*a)
    (hC₁ : ProbeMoments.probeConstant 1 ≤ C₁) (hC₃ : ProbeMoments.probeConstant 3 ≤ C₃)
    (t : Ω → Trace cap) (hH : Measurable fun ω => (t ω).largest)
    (hN : Measurable fun ω => (t ω).charged) (bad : ℕ → ℕ → Set Ω)
    (hlaw : ∀ h, ProbeMoments.baseSize γ a m ≤ h →
      ProbeTail.QuarterLaw μ {ω | (t ω).Executed h} (bad h) (4*h))
    (hbad : ∀ h, ProbeMoments.baseSize γ a m ≤ h → ∀ ω,
      (t ω).status h = .failed → 3*h ≤ badCount (bad h) h ω) :
    (∫⁻ ω, ((t ω).charged : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (C₁*(1+γ*k*m)) ∧
    (∫⁻ ω, ((t ω).charged : ℝ≥0∞)^3 ∂μ) ≤ ENNReal.ofReal (C₃*(1+γ*k*m)^3) := by
  exact ProbeMoments.burnt_probe_moments μ w a γ m C₁ C₃ ha hγ hm hsum hw hC₁ hC₃
    _ _ hH hN (fun ω => charged_trace (t ω))
    (largest_tail μ t _ (le_max_left _ _) bad hlaw hbad)

end RandomizedProportionalCake.Upper.ProbeSchedule
