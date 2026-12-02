import FairDivision.Cake.Algorithms.EvenPazStage
import Mathlib.Data.Nat.Log

/-! # Bounded depth-first execution of deterministic Even–Paz -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Fallback.EvenPaz

open MeasureTheory Set

abbrev Allocation (n : ℕ) := Agent n → Interval

def AllocationSpec {n : ℕ} (kind : Kind) (profile : Profile n) (roster : Finset (Agent n))
    (I : Interval) (a : Allocation n) : Prop :=
  (∀ i ∈ roster, (a i).1 ≤ (a i).2.1 ∧ (a i).points ⊆ I.points) ∧
  (∀ x ∈ I.points, ∃! i, i ∈ roster ∧ x ∈ (a i).points) ∧
  ∀ i ∈ roster, Meets kind ((profile i).measure.real I.points / roster.card)
    ((profile i).measure.real (a i).points)

def budget (m : ℕ) : ℕ := 2 * m * Nat.clog 2 m

/-- One paid action, with the same answer and history update as `Protocol.advance`. -/
def issue {n : ℕ} (profile : Profile n) (policy : CutPolicy n) (f : Stage.Frame n) :
    Query n → Stage.Frame n
  | .inl q =>
    let y := (profile q.1).eval q.2.1 q.2.2
    (f.1, f.2.1.push (.inl (q, y)), f.2.2.push (.inl (q, y)))
  | .inr q =>
    let y := policy.reply (f.2.2, q)
    (f.1, f.2.1.push (.inr (.inl (q, y))), f.2.2.push (.inr (q, y)))

theorem advance_of_issue {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n)
    (seed : Seed) (draws : ℕ) (f : Stage.Frame n) (q : Query n) (h : p.next f.2.1 = .inl q) :
    p.advance profile policy seed (.running f.2.1 f.2.2 draws) =
      .running (issue profile policy f q).2.1 (issue profile policy f q).2.2 draws := by
  cases q <;> simp [Protocol.advance, h, issue]

inductive Trace {n : ℕ} (profile : Profile n) (policy : CutPolicy n) :
    ℕ → Stage.Frame n → Stage.Frame n → Prop
  | nil (f : Stage.Frame n) : Trace profile policy 0 f f
  | step {f g : Stage.Frame n} {q : Query n} {t : ℕ}
      (legal : Stage.LegalQuery profile q)
      (tail : Trace profile policy t (issue profile policy f q) g) :
      Trace profile policy (t + 1) f g

theorem Trace.append {n : ℕ} {profile : Profile n} {policy : CutPolicy n}
    {p q : ℕ} {f g h : Stage.Frame n} (fl : Trace profile policy p f g)
    (fr : Trace profile policy q g h) : Trace profile policy (p + q) f h := by
  induction fl with
  | nil => simpa using fr
  | @step f g a t hlegal _ ih =>
    rw [show t + 1 + q = t + q + 1 by omega]
    exact .step hlegal (ih fr)

theorem Trace.frame {n : ℕ} {profile : Profile n} {policy : CutPolicy n}
    {p : ℕ} {f g : Stage.Frame n} (h : Trace profile policy p f g) :
    g.1 = f.1 ∧ g.2.1.1 = f.2.1.1 + p ∧ g.2.2.1 = f.2.2.1 + p := by
  induction h with
  | nil => simp
  | @step f g q t _ _ ih =>
    cases q <;> simp only [issue, History.push, QueryHistory.push] at ih <;>
      exact ⟨ih.1, by omega, by omega⟩

theorem trace_of_stage {n : ℕ} {kind : Kind} {roster : Finset (Agent n)} {I : Interval}
    {profile : Profile n} {policy : CutPolicy n} {p : ℕ} {s t : Stage.Machine n}
    (h : Stage.Trace kind roster I profile policy p s t) : Trace profile policy p s.2 t.2 := by
  induction h with
  | nil => exact .nil _
  | @step s t p q hc hl _ ih =>
    refine .step hl ?_
    have he : (Stage.advance kind roster I profile policy s).2 = issue profile policy s.2 q := by
      cases q <;> rw [Stage.advance, hc] <;> rfl
    rwa [← he]

private def merge {n : ℕ} (left : Finset (Agent n)) (a b : Allocation n) : Allocation n :=
  fun i ↦ if i ∈ left then a i else b i

/-- Invalid inputs may fail. Valid depth-bounded subproblems always succeed. -/
def execute {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n) :
    ℕ → Finset (Agent n) → Interval → Stage.Frame n → Option (Allocation n × Stage.Frame n)
  | d, roster, I, f =>
    if roster.card = 1 then some ((fun _ ↦ I), f)
    else match d with
    | 0 => none
    | d + 1 =>
      let split := Stage.run kind roster I profile policy f
      match Stage.command kind roster I split.1 with
      | .inr (.inr (left, right, _, L, R)) => do
          let (a, f₁) ← execute kind profile policy d left L split.2
          let (b, f₂) ← execute kind profile policy d right R f₁
          pure (merge left a b, f₂)
      | _ => none

private theorem meets_refl (kind : Kind) (x : ℝ) : Meets kind x x := by
  cases kind <;> exact le_rfl

private theorem singleton_spec {n : ℕ} (kind : Kind) (profile : Profile n)
    (roster : Finset (Agent n)) (I : Interval) (hab : I.1 ≤ I.2.1) (hc : roster.card = 1) :
    AllocationSpec kind profile roster I (fun _ ↦ I) := by
  refine ⟨fun _ _ ↦ ⟨hab, Subset.rfl⟩, ?_, ?_⟩
  · obtain ⟨i, h⟩ := Finset.card_eq_one.mp hc
    subst roster
    intro x hx
    exact ⟨i, ⟨Finset.mem_singleton_self i, hx⟩, fun _ h ↦ Finset.mem_singleton.mp h.1⟩
  · intro i _
    simpa [hc] using meets_refl kind ((profile i).measure.real I.points)

private theorem meets_child (kind : Kind) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {parent child leaf : ℝ} (hchild : Meets kind ((k : ℝ) / m * parent) child)
    (hleaf : Meets kind (child / k) leaf) : Meets kind (parent / m) leaf := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : ((k : ℝ) / m * parent) / k = parent / m := by
    field_simp
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  cases kind with
  | cake =>
    have h := div_le_div_of_nonneg_right (show (k : ℝ) / m * parent ≤ child from hchild) hk₀
    rw [he] at h
    exact h.trans hleaf
  | burntCake =>
    have h := div_le_div_of_nonneg_right (show child ≤ (k : ℝ) / m * parent from hchild) hk₀
    rw [he] at h
    exact (show leaf ≤ child / k from hleaf).trans h

private theorem merge_spec {n : ℕ} (kind : Kind) (profile : Profile n)
    (roster left right : Finset (Agent n)) (I L R : Interval) (a b : Allocation n)
    (hd : Disjoint left right) (hu : left ∪ right = roster)
    (hn : roster.Nonempty) (hnl : left.Nonempty) (hnr : right.Nonempty)
    (hs : Disjoint L.points R.points) (hsu : L.points ∪ R.points = I.points)
    (hlm : ∀ i ∈ left, Meets kind ((left.card : ℝ) / roster.card * (profile i).measure.real I.points)
      ((profile i).measure.real L.points))
    (hrm : ∀ i ∈ right, Meets kind ((right.card : ℝ) / roster.card * (profile i).measure.real I.points)
      ((profile i).measure.real R.points))
    (ha : AllocationSpec kind profile left L a) (hb : AllocationSpec kind profile right R b) :
    AllocationSpec kind profile roster I (merge left a b) := by
  have hl : left ⊆ roster := hu ▸ Finset.subset_union_left
  have hr : right ⊆ roster := hu ▸ Finset.subset_union_right
  have hLs : L.points ⊆ I.points := hsu ▸ subset_union_left
  have hRs : R.points ⊆ I.points := hsu ▸ subset_union_right
  have roster_cases (i : Agent n) (hi : i ∈ roster) : i ∈ left ∨ i ∈ right :=
    Finset.mem_union.mp (hu.symm ▸ hi)
  have hnrL (i : Agent n) (hi : i ∈ right) : i ∉ left :=
    fun hj ↦ Finset.disjoint_left.mp hd hj hi
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases roster_cases i hi with h | h
    · rw [merge, ite_eq_left h]
      exact ⟨(ha.1 i h).1, (ha.1 i h).2.trans hLs⟩
    · rw [merge, ite_eq_right (hnrL i h)]
      exact ⟨(hb.1 i h).1, (hb.1 i h).2.trans hRs⟩
  · intro x hx
    have hxu : x ∈ L.points ∪ R.points := hsu.symm ▸ hx
    rcases hxu with hxL | hxR
    · obtain ⟨i, ⟨hi, hxi⟩, hiu⟩ := ha.2.1 x hxL
      refine ⟨i, ⟨hl hi, by simpa [merge, hi] using hxi⟩, ?_⟩
      rintro j ⟨hj, hxj⟩
      rcases roster_cases j hj with hjL | hjR
      · exact hiu j ⟨hjL, by simpa [merge, hjL] using hxj⟩
      · have h : x ∈ R.points := (hb.1 j hjR).2 (by simpa [merge, hnrL j hjR] using hxj)
        exact (Set.disjoint_left.mp hs hxL h).elim
    · obtain ⟨i, ⟨hi, hxi⟩, hiu⟩ := hb.2.1 x hxR
      refine ⟨i, ⟨hr hi, by simpa [merge, hnrL i hi] using hxi⟩, ?_⟩
      rintro j ⟨hj, hxj⟩
      rcases roster_cases j hj with hjL | hjR
      · have h : x ∈ L.points := (ha.1 j hjL).2 (by simpa [merge, hjL] using hxj)
        exact (Set.disjoint_left.mp hs h hxR).elim
      · exact hiu j ⟨hjR, by simpa [merge, hnrL j hjR] using hxj⟩
  · intro i hi
    have hm := Finset.card_pos.mpr hn
    rcases roster_cases i hi with hl' | hr'
    · simpa [merge, hl'] using
        meets_child kind hm (Finset.card_pos.mpr hnl) (hlm i hl') (ha.2.2 i hl')
    · simpa [merge, hnrL i hr'] using
        meets_child kind hm (Finset.card_pos.mpr hnr) (hrm i hr') (hb.2.2 i hr')

/-- Every leaf inherits its proportional share, and each level costs at most twice the roster size. -/
theorem execute_depth_spec {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (d : ℕ) (roster : Finset (Agent n)) (I : Interval)
    (f : Stage.Frame n) (hn : roster.Nonempty) (hab : I.1 ≤ I.2.1) (hd : roster.card ≤ 2 ^ d) :
    ∃ a g paid, execute kind profile policy d roster I f = some (a, g) ∧
      Trace profile policy paid f g ∧ paid ≤ 2 * roster.card * d ∧
      AllocationSpec kind profile roster I a := by
  induction d generalizing roster I f with
  | zero =>
    have hc : roster.card = 1 := by
      have hp := Finset.card_pos.mpr hn
      simp only [pow_zero] at hd
      omega
    exact ⟨fun _ ↦ I, f, 0, by simp [execute, hc], .nil _, Nat.zero_le _,
      singleton_spec kind profile roster I hab hc⟩
  | succ d ih =>
    by_cases hc : roster.card = 1
    · exact ⟨fun _ ↦ I, f, 0, by simp [execute, hc], .nil _, Nat.zero_le _,
        singleton_spec kind profile roster I hab hc⟩
    have hm : 2 ≤ roster.card := by have hp := Finset.card_pos.mpr hn; omega
    obtain ⟨p, s, out, htrace, hrun, hcmd, hframe, hsplit⟩ :=
      Stage.stage_spec kind profile policy hlegal roster I hab hm f
    rcases out with ⟨left, right, x, L, R⟩
    obtain ⟨hdis, hun, hcl, hcr, hx, hsp, hsdis, hsun, _, _, hml, hmr⟩ := hsplit
    have hsize := halfRosterFits hm hd
    have hnl : left.Nonempty := Finset.card_pos.mp (hcl ▸ hsize.1)
    have hnr : right.Nonempty := Finset.card_pos.mp (hcr ▸ hsize.2.1)
    have hLd : left.card ≤ 2 ^ d := hcl ▸ hsize.2.2.1
    have hRd : right.card ≤ 2 ^ d := hcr ▸ hsize.2.2.2
    have hLo : L.1 ≤ L.2.1 := by rw [show L = (splitInterval I x).1 from congrArg Prod.fst hsp]; exact hx.1
    have hRo : R.1 ≤ R.2.1 := by rw [show R = (splitInterval I x).2 from congrArg Prod.snd hsp]; exact hx.2
    obtain ⟨a, f₁, p₁, h₁, ht₁, hb₁, ha⟩ := ih left L s.2 hnl hLo hLd
    obtain ⟨b, f₂, p₂, h₂, ht₂, hb₂, hb⟩ := ih right R f₁ hnr hRo hRd
    have hsum : left.card + right.card = roster.card := by
      rw [← Finset.card_union_of_disjoint hdis, hun]
    have hp : p ≤ 2 * roster.card := hframe.2.2.2.2
    refine ⟨merge left a b, f₂, p + p₁ + p₂, ?_,
      ((trace_of_stage htrace).append ht₁).append ht₂, ?_, ?_⟩
    · simp [execute, hc, hrun, hcmd, h₁, h₂]
    · calc
        p + p₁ + p₂ ≤ 2 * roster.card + 2 * left.card * d + 2 * right.card * d :=
          Nat.add_le_add (Nat.add_le_add hp hb₁) hb₂
        _ = 2 * roster.card * (d + 1) := by rw [← hsum]; ring
    · apply merge_spec kind profile roster left right I L R a b hdis hun hn hnl hnr hsdis hsun
      · rwa [hcl]
      · rwa [hcr]
      · exact ha
      · exact hb

def run {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (roster : Finset (Agent n)) (I : Interval) (f : Stage.Frame n) :
    Option (Allocation n × Stage.Frame n) :=
  execute kind profile policy (Nat.clog 2 roster.card) roster I f

theorem run_spec {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (roster : Finset (Agent n)) (I : Interval)
    (f : Stage.Frame n) (hn : roster.Nonempty) (hab : I.1 ≤ I.2.1) :
    ∃ a g paid, run kind profile policy roster I f = some (a, g) ∧
      Trace profile policy paid f g ∧ paid ≤ budget roster.card ∧ AllocationSpec kind profile roster I a :=
  execute_depth_spec kind profile policy hlegal _ roster I f hn hab (Nat.le_pow_clog (by decide) _)


private def label {n : ℕ} (roster : Finset (Agent n)) : Fin roster.card ↪o Agent n :=
  roster.orderEmbOfFin rfl

private theorem label_mem {n : ℕ} (roster : Finset (Agent n)) (j : Fin roster.card) :
    label roster j ∈ roster := roster.orderEmbOfFin_mem rfl j

private theorem label_surj {n : ℕ} (roster : Finset (Agent n)) {i : Agent n}
    (hi : i ∈ roster) : ∃ j, label roster j = i := by
  change i ∈ Set.range (roster.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact hi

/-- One interval entry per roster member, including empty owned intervals. -/
def toDivision {n : ℕ} (roster : Finset (Agent n)) (a : Allocation n) : Division n :=
  ⟨roster.card, fun j ↦ (label roster j, a (label roster j))⟩

theorem toDivision_piece {n : ℕ} (roster : Finset (Agent n)) (a : Allocation n) (i : Agent n) :
    (toDivision roster a).piece i = if i ∈ roster then (a i).points else ∅ := by
  ext x
  simp only [Division.piece, Set.mem_iUnion]
  by_cases hi : i ∈ roster
  · rw [ite_eq_left hi]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : label roster j = i
      · simpa only [toDivision, h, ite_true] using hj
      · change x ∈ (if label roster j = i then (a (label roster j)).points else ∅) at hj
        rw [ite_eq_right h] at hj
        simp at hj
    · intro hx
      obtain ⟨j, hj⟩ := label_surj roster hi
      exact ⟨j, by simpa only [toDivision, hj, ite_true] using hx⟩
  · rw [ite_eq_right hi]
    constructor
    · rintro ⟨j, hj⟩
      have hn : label roster j ≠ i := fun he ↦ hi (he ▸ label_mem roster j)
      change x ∈ (if label roster j = i then (a (label roster j)).points else ∅) at hj
      rwa [ite_eq_right hn] at hj
    · exact False.elim

def DivisionSpec {n : ℕ} (kind : Kind) (profile : Profile n) (roster : Finset (Agent n))
    (I : Interval) (D : Division n) : Prop :=
  D.1 = roster.card ∧ D.Connected ∧
  (∀ j : Fin D.1, (D.2 j).1 ∈ roster ∧ (D.2 j).2.points ⊆ I.points) ∧
  (∀ x ∈ I.points, ∃! j : Fin D.1, x ∈ (D.2 j).2.points) ∧
  ∀ i ∈ roster, Meets kind ((profile i).measure.real I.points / roster.card)
    ((profile i).measure.real (D.piece i))

theorem toDivision_spec {n : ℕ} (kind : Kind) (profile : Profile n) (roster : Finset (Agent n))
    (I : Interval) (a : Allocation n) (h : AllocationSpec kind profile roster I a) :
    DivisionSpec kind profile roster I (toDivision roster a) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [toDivision_piece]
    split
    · exact Or.inr ⟨a i, rfl⟩
    · exact Or.inl rfl
  · intro j
    exact ⟨label_mem roster j, (h.1 _ (label_mem roster j)).2⟩
  · intro x hx
    obtain ⟨i, ⟨hi, hxi⟩, hu⟩ := h.2.1 x hx
    obtain ⟨j, hj⟩ := label_surj roster hi
    refine ⟨j, ?_, ?_⟩
    · change x ∈ (a (label roster j)).points
      rwa [hj]
    · intro l hl
      apply (label roster).injective
      rw [hj]
      exact hu _ ⟨label_mem roster l, hl⟩
  · intro i hi
    rw [toDivision_piece, ite_eq_left hi]
    exact h.2.2 i hi

def runOn {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (roster : Finset (Agent n)) (I : Interval) (f : Stage.Frame n) :
    Option (Division n × Stage.Frame n) :=
  (run kind profile policy roster I f).map fun (a, g) ↦ (toDivision roster a, g)

/-- The local Even–Paz contract for the explicit query execution from any starting frame. -/
theorem evenPazOn_spec {n : ℕ} (kind : Kind) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (roster : Finset (Agent n)) (I : Interval)
    (f : Stage.Frame n) (hn : roster.Nonempty) (hab : I.1 ≤ I.2.1) :
    ∃ D g paid, runOn kind profile policy roster I f = some (D, g) ∧ Trace profile policy paid f g ∧
      paid ≤ budget roster.card ∧ DivisionSpec kind profile roster I D := by
  obtain ⟨a, g, paid, hr, ht, hp, ha⟩ := run_spec kind profile policy hlegal roster I f hn hab
  exact ⟨toDivision roster a, g, paid, by simp [runOn, hr], ht, hp,
    toDivision_spec kind profile roster I a ha⟩

def whole : Interval := (0, 1, true, true)

theorem whole_points : whole.points = univ := by
  ext x
  change ((0 : Point) ≤ x ∧ x ≤ (1 : Point)) ↔ x ∈ univ
  exact iff_of_true ⟨bot_le, le_top⟩ (mem_univ x)

/-- Specialization to the whole cake, still using the explicit execution rather than a controller. -/
theorem evenPaz_spec {n : ℕ} (kind : Kind) (hn : 0 < n) (profile : Profile n) (policy : CutPolicy n)
    (hlegal : policy.Legal profile) (f : Stage.Frame n) :
    ∃ D g paid, runOn kind profile policy Finset.univ whole f = some (D, g) ∧
      Trace profile policy paid f g ∧ paid ≤ budget n ∧ D.1 = n ∧ D.Complete ∧ D.Connected ∧
      D.Proportional kind profile := by
  have hne : (Finset.univ : Finset (Agent n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hordered : whole.1 ≤ whole.2.1 := show (0 : Point) ≤ (1 : Point) from bot_le
  obtain ⟨D, g, paid, hrun, htrace, hpaid, hcard, hconnected, _, hcover, hprop⟩ :=
    evenPazOn_spec kind profile policy hlegal Finset.univ whole f hne hordered
  rw [Finset.card_univ, Fintype.card_fin] at hpaid hcard
  refine ⟨D, g, paid, hrun, htrace, hpaid, hcard, ?_, hconnected, ?_⟩
  · exact fun x ↦ hcover x (by rw [whole_points]; exact mem_univ x)
  · intro i
    have hp := hprop i (Finset.mem_univ _)
    rw [whole_points, Finset.card_univ, Fintype.card_fin] at hp
    cases kind <;> exact hp


/-! A controller can replay this execution once it is shown to issue exactly
these queries from the frozen history and live replies. No controller is
synthesized here. -/

inductive ControlledTrace {n : ℕ} (p : Protocol n) (profile : Profile n) (policy : CutPolicy n) :
    ℕ → Stage.Frame n → Stage.Frame n → Prop
  | nil (f : Stage.Frame n) : ControlledTrace p profile policy 0 f f
  | step {f g : Stage.Frame n} {q : Query n} {t : ℕ}
      (query : p.next f.2.1 = .inl q) (legal : Stage.LegalQuery profile q)
      (tail : ControlledTrace p profile policy t (issue profile policy f q) g) :
      ControlledTrace p profile policy (t + 1) f g

private theorem runFrom_shift {n : ℕ} (p : Protocol n) (profile : Profile n)
    (policy : CutPolicy n) (seed : Seed) (s : RunState n) (t : ℕ) :
    p.runFrom profile policy seed s (t + 1) =
      p.runFrom profile policy seed (p.advance profile policy seed s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change p.advance profile policy seed (p.runFrom profile policy seed s (t + 1)) =
      p.advance profile policy seed (p.runFrom profile policy seed (p.advance profile policy seed s) t)
    rw [ih]

theorem ControlledTrace.replay {n : ℕ} {p : Protocol n} {profile : Profile n} {policy : CutPolicy n}
    {paid : ℕ} {f g : Stage.Frame n} (h : ControlledTrace p profile policy paid f g)
    (seed : Seed) (draws : ℕ) :
    p.runFrom profile policy seed (.running f.2.1 f.2.2 draws) paid =
      .running g.2.1 g.2.2 draws := by
  induction h with
  | nil => rfl
  | step hq _ _ ih => rw [runFrom_shift, advance_of_issue p profile policy seed draws _ _ hq, ih]

theorem ControlledTrace.returned {n : ℕ} {p : Protocol n} {profile : Profile n} {policy : CutPolicy n}
    {paid : ℕ} {f g : Stage.Frame n} (h : ControlledTrace p profile policy paid f g)
    (seed : Seed) (draws : ℕ) (D : Division n) (hD : p.next g.2.1 = .inr (.inr D)) :
    p.runFrom profile policy seed (.running f.2.1 f.2.2 draws) (paid + 1) =
      .returned g.2.1 D g.2.2.1 := by
  rw [Protocol.runFrom, h.replay seed draws]
  simp [Protocol.advance, hD]

end FairDivision.Cake.Fallback.EvenPaz
