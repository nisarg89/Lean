import EF1FPO.StronglyPolynomial.SignSearch

open scoped Topology
open EF1FPO.V5SignSearch

namespace EF1FPO.V5ExactSearch

abbrev Normal (D : ℕ) := Fin D → ℤ

def centerWidth (D M : ℕ) : ℕ := 60 + 6 * queryBudget D M + 14 * D

def ShortCenter {D : ℕ} (M : ℕ) (q : Fin D → ℚ) : Prop :=
  ∀ i, Lax759944.BinaryWordEncoding.bitSize
    (Lax109476.RationalEncoding.encodeRational (q i)) ≤ centerWidth D M

instance {D M : ℕ} {q : Fin D → ℚ} : Decidable (ShortCenter M q) := by
  unfold ShortCenter
  infer_instance

structure Trial (ι : Type*) (D K M C : ℕ) where
  values : ι → ℚ
  paths : ι → List (Fin D)
  comparisons : List (Normal D)
  pathLength : ∀ i, (paths i).length ≤ K
  comparisonCount : comparisons.length ≤ C
  bounded : ∀ a ∈ comparisons, Bounded M a

def Trial.Formulas {ι : Type*} {D K M C : ℕ} (t : Trial ι D K M C) (q : Fin D → ℚ) : Prop :=
  ∀ i, t.values i = ((t.paths i).map q).sum

abbrev Source (ι : Type*) (D K M C : ℕ) :=
  ∀ q : Fin D → ℚ, ShortCenter M q → {t : Trial ι D K M C // t.Formulas q}

def emptyTrial (ι : Type*) (D K M C : ℕ) : Trial ι D K M C where
  values := fun _ => 0
  paths := fun _ => []
  comparisons := []
  pathLength := by simp
  comparisonCount := by simp
  bounded := by simp

def atCenter {ι : Type*} {D K M C : ℕ} (trial : Source ι D K M C) (q : Fin D → ℚ) : Trial ι D K M C :=
  if h : ShortCenter M q then (trial q h).1 else emptyTrial ι D K M C

def Pass {D : ℕ} (r q : Fin D → ℚ) (rows : List (Normal D)) : Prop :=
  ∀ a ∈ rows, sign r a = compare 0 (rationalDot a q)

def firstCut {D : ℕ} (r q : Fin D → ℚ) : List (Normal D) → Option (Normal D)
  | [] => none
  | a :: rest => match comparisonCut r q a with
    | some b => some b
    | none => firstCut r q rest

def query {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (trial : Source ι D K M C)
    (q : Fin D → ℚ) : Sum (Trial ι D K M C) (Normal D) :=
  let t := atCenter trial q
  match firstCut r q t.comparisons with
  | none => .inl t
  | some a => .inr a

def solve {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (trial : Source ι D K M C) :
    Option (Trial ι D K M C) := runSearch (query r trial) M

theorem firstCut_none {D : ℕ} (r q : Fin D → ℚ) (rows : List (Normal D)) :
    firstCut r q rows = none ↔ Pass r q rows := by
  induction rows with
  | nil => simp [firstCut, Pass]
  | cons a rest ih =>
    by_cases h : sign r a = compare 0 (rationalDot a q)
    · simp [firstCut, comparisonCut, h, ih, Pass]
    · simp [firstCut, comparisonCut, h, Pass]

theorem firstCut_sound {D M : ℕ} (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (rows : List (Normal D)) (hrows : ∀ a ∈ rows, Bounded M a) (a : Normal D)
    (ha : firstCut r q rows = some a) : Failed r M q a := by
  induction rows with
  | nil => simp [firstCut] at ha
  | cons b rest ih =>
    cases hc : comparisonCut r q b with
    | none =>
      apply ih (fun i hi => hrows i (List.mem_cons_of_mem _ hi))
      simpa [firstCut, hc] using ha
    | some c =>
      have he : c = a := by simpa [firstCut, hc] using ha
      exact comparisonCut_sound r q hr b a (hrows b (by simp)) (by simpa [he] using hc)

theorem query_sound {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (trial : Source ι D K M C) (q : Fin D → ℚ) (a : Normal D)
    (h : query r trial q = .inr a) : Failed r M q a := by
  cases hc : firstCut r q (atCenter trial q).comparisons with
  | none => simp [query, hc] at h
  | some b =>
    have he : b = a := by simpa [query, hc] using h
    exact firstCut_sound r q hr _ (atCenter trial q).bounded a (by simpa [he] using hc)

theorem trajectory_short {ι : Type*} {D K M C : ℕ} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (hr : ∀ i, 0 < r i) (trial : Source ι D K M C) (k : ℕ) (hk : k ≤ queryBudget D M) :
    ShortCenter M (searchState (query r trial) k).2 := by
  obtain ⟨_, hc⟩ := searchState_encoding_size hD r (query r trial) (query_sound r hr trial) k
  intro i
  exact (hc i).trans (by unfold centerWidth; omega)

theorem solve_hit {ι : Type*} {D K M C : ℕ} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (hr : ∀ i, 0 < r i) (trial : Source ι D K M C) (out : Trial ι D K M C)
    (ho : solve r trial = some out) :
    ∃ k < queryBudget D M,
      let q := (searchState (query r trial) k).2
      ∃ hq : ShortCenter M q, out = (trial q hq).1 ∧ out.Formulas q ∧ Pass r q out.comparisons := by
  obtain ⟨k, hk, hh⟩ := runSearch_success_hit (query r trial) ho
  let q := (searchState (query r trial) k).2
  have hq : ShortCenter M q := trajectory_short hD r hr trial k hk.le
  have horig : atCenter trial q = (trial q hq).1 := by simp [atCenter, hq]
  have hh' : query r trial q = .inl out := hh
  cases hc : firstCut r q (atCenter trial q).comparisons with
  | some a => simp [query, hc] at hh'
  | none =>
    have he : atCenter trial q = out := by simpa [query, hc] using hh'
    have hey : out = (trial q hq).1 := he.symm.trans horig
    refine ⟨k, hk, hq, hey, ?_, ?_⟩
    · rw [hey]
      exact (trial q hq).2
    · simpa only [he] using (firstCut_none r q (atCenter trial q).comparisons).mp hc

theorem solve_succeeds {ι : Type*} {D K M C : ℕ} (hD : 2 ≤ D) (hM : 1 ≤ M)
    (r : Fin D → ℚ) (hr : ∀ i, 0 < r i) (trial : Source ι D K M C) :
    ∃ out, solve r trial = some out ∧ ∃ k < queryBudget D M,
      let q := (searchState (query r trial) k).2
      ∃ hq : ShortCenter M q, out = (trial q hq).1 ∧ out.Formulas q ∧ Pass r q out.comparisons := by
  obtain ⟨out, ho⟩ := runSearch_succeeds hD hM r hr (query r trial) (query_sound r hr trial)
  exact ⟨out, ho, solve_hit hD r hr trial out ho⟩

private theorem compare_dot_cast {D : ℕ} (a : Normal D) (q : Fin D → ℚ) :
    compare 0 (rationalDot a q) = compare 0 (dot a (fun i => (q i : ℝ))) := by
  rw [← rationalDot_cast]
  rcases lt_trichotomy (0 : ℚ) (rationalDot a q) with h | h | h
  · have h' : (0 : ℝ) < (rationalDot a q : ℝ) := by exact_mod_cast h
    rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr h']
  · have h' : (0 : ℝ) = (rationalDot a q : ℝ) := by exact_mod_cast h
    rw [compare_eq_iff_eq.mpr h, compare_eq_iff_eq.mpr h']
  · have h' : (rationalDot a q : ℝ) < (0 : ℝ) := by exact_mod_cast h
    rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr h']

theorem pass_eventual {D M : ℕ} (r q : Fin D → ℚ) (hr : ∀ i, 0 < r i)
    (rows : List (Normal D)) (hb : ∀ a ∈ rows, Bounded M a) (hp : Pass r q rows) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ rows,
      compare 0 (dot a (fun i => (q i : ℝ))) = compare 0 (dot a (perturb M r ε)) :=
  (eventual_all_signs (M := M) r hr).mono fun ε he a ha =>
    (compare_dot_cast a q).symm.trans ((hp a ha).symm.trans (he a (hb a ha)))

end EF1FPO.V5ExactSearch
