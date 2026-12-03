import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith

/-! Adaptive comparison replay for finding the endpoints that localize the ceiling weights. -/

set_option autoImplicit false

namespace EF1FPO.V5Parametric

inductive Tree where
  | leaf (answer : Bool)
  | fixed (branch : Bool) (yes no : Tree)
  | root (r : ℚ) (positive : 0 < r) (yes no : Tree)

def Tree.height : Tree → ℕ
  | .leaf _ => 0
  | .fixed _ yes no | .root _ _ yes no => max yes.height no.height + 1

def Tree.evalWith (test : ℚ → Bool) : Tree → Bool
  | .leaf b => b
  | .fixed b yes no => if b then yes.evalWith test else no.evalWith test
  | .root r _ yes no => if test r then yes.evalWith test else no.evalWith test

def Tree.eval (tree : Tree) (t : ℚ) : Bool := tree.evalWith fun r => decide (r < t)

noncomputable def Tree.evalReal (tree : Tree) (t : ℝ) : Bool :=
  tree.evalWith fun r => decide ((r : ℝ) < t)

structure Run where
  answer : Bool
  probes : List (ℚ × Bool)
  steps : ℕ

def Run.tick (out : Run) : Run := { out with steps := out.steps + 1 }

def Run.record (out : Run) (r : ℚ) (b : Bool) : Run :=
  { out.tick with probes := (r, b) :: out.probes }

/-- Replay the realized path only; fixed nodes do not call the ordinary decider. -/
def Tree.run (query : ℚ → Bool) : Tree → Run
  | .leaf b => ⟨b, [], 0⟩
  | .fixed b yes no => (if b then yes.run query else no.run query).tick
  | .root r _ yes no =>
      let b := query r
      (if b then yes.run query else no.run query).record r b

def Run.accepted (out : Run) : List ℚ :=
  out.probes.filterMap fun (r, b) => if b then some r else none

def Run.best (out : Run) : Option ℚ := out.accepted.max?

/-- Charge each probe an ordinary decision and each visited internal node enough
for local control, root bookkeeping, and its share of the final linear scan. -/
def Run.cost (out : Run) (ordinary overhead : ℕ) : ℕ :=
  out.probes.length * ordinary + out.steps * overhead

def Tree.search (tree : Tree) : Option ℚ := (tree.run tree.eval).best

def positiveSumRoot (scale total : ℚ) : ℚ := (scale * total)⁻¹


theorem strictPositiveSum (scale total t : ℚ) (hs : 0 < scale) (hv : 0 < total) :
    0 < positiveSumRoot scale total ∧
      (positiveSumRoot scale total < t ↔ 1 < scale * t * total) := by
  have hp := mul_pos hs hv
  refine ⟨inv_pos.mpr hp, ?_⟩
  unfold positiveSumRoot
  rw [inv_lt_iff_one_lt_mul₀' hp, mul_right_comm scale total t]

theorem Tree.evalReal_cast (tree : Tree) (t : ℚ) : tree.evalReal t = tree.eval t := by
  unfold evalReal eval
  congr 1
  funext r
  simp

/-- A strict comparison tree is constant on some left neighborhood of each point,
including at a root where the strict test still returns false. -/
theorem Tree.evalReal_left (tree : Tree) (t : ℝ) :
    ∃ b < t, ∀ q : ℝ, b < q → q ≤ t → tree.evalReal q = tree.evalReal t := by
  induction tree with
  | leaf v => exact ⟨t - 1, by linarith, fun _ _ _ => rfl⟩
  | fixed k y n hy hn =>
    cases k
    · obtain ⟨b, hb, H⟩ := hn
      exact ⟨b, hb, fun q hq hqt => H q hq hqt⟩
    · obtain ⟨b, hb, H⟩ := hy
      exact ⟨b, hb, fun q hq hqt => H q hq hqt⟩
  | root r _ y n hy hn =>
    by_cases h : (r : ℝ) < t
    · obtain ⟨b, hb, H⟩ := hy
      refine ⟨max b (r : ℝ), max_lt hb h, fun q hq hqt => ?_⟩
      have hqr := (le_max_right b (r : ℝ)).trans_lt hq
      simpa [Tree.evalReal, Tree.evalWith, h, hqr] using
        H q ((le_max_left b (r : ℝ)).trans_lt hq) hqt
    · obtain ⟨b, hb, H⟩ := hn
      refine ⟨b, hb, fun q hq hqt => ?_⟩
      have hqr : ¬ (r : ℝ) < q := fun hh => h (hh.trans_le hqt)
      simpa [Tree.evalReal, Tree.evalWith, h, hqr] using H q hq hqt

private theorem probe_answers (tree : Tree) (query : ℚ → Bool) {r : ℚ} {b : Bool}
    (h : (r, b) ∈ (tree.run query).probes) : 0 < r ∧ query r = b := by
  induction tree with
  | leaf _ => simp [Tree.run] at h
  | fixed branch yes no hy hn =>
    cases branch with
    | false => exact hn (by simpa [Tree.run, Run.tick] using h)
    | true => exact hy (by simpa [Tree.run, Run.tick] using h)
  | root s hs yes no hy hn =>
    simp only [Tree.run] at h
    split at h <;> simp only [Run.record, List.mem_cons] at h
    · rcases h with h | h
      · cases h
        exact ⟨hs, rfl⟩
      · exact hy h
    · rcases h with h | h
      · cases h
        exact ⟨hs, rfl⟩
      · exact hn h

private theorem eval_agrees (tree : Tree) (query test : ℚ → Bool)
    (h : ∀ r b, (r, b) ∈ (tree.run query).probes → test r = b) :
    (tree.run query).answer = tree.evalWith test := by
  induction tree with
  | leaf _ => rfl
  | fixed branch yes no hy hn =>
    cases branch <;> simp only [Tree.run, Tree.evalWith, Bool.false_eq_true,
      ite_false, ite_true, Run.tick] at h ⊢
    · exact hn h
    · exact hy h
  | root r hr yes no hy hn =>
    have hb : test r = query r := h r (query r) (by simp [Tree.run, Run.record])
    simp only [Tree.run, Tree.evalWith, hb] at h ⊢
    split <;> rename_i hq <;> simp only [hq, ite_true, Run.record, Run.tick] at h ⊢
    · exact hy (fun s b hs => h s b (List.mem_cons_of_mem _ hs))
    · exact hn (fun s b hs => h s b (List.mem_cons_of_mem _ hs))

private theorem probe_le_endpoint (tree : Tree) (T : ℝ)
    (closed : ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ t ≤ T))
    {r : ℚ} {b : Bool} (h : (r, b) ∈ (tree.run tree.eval).probes) :
    b = true ↔ (r : ℝ) ≤ T := by
  obtain ⟨hr, hb⟩ := probe_answers tree tree.eval h
  rw [← hb, ← tree.evalReal_cast]
  exact closed _ (by exact_mod_cast hr)

private theorem right_uniform (T : ℝ) (ps : List (ℚ × Bool))
    (h : ∀ r b, (r, b) ∈ ps → (b = true ↔ (r : ℝ) ≤ T)) :
    ∃ U : ℝ, T < U ∧ ∀ t : ℝ, T < t → t < U →
      ∀ r b, (r, b) ∈ ps → decide ((r : ℝ) < t) = b := by
  induction ps with
  | nil => exact ⟨T + 1, by linarith, by simp⟩
  | cons p ps ih =>
    obtain ⟨r, b⟩ := p
    obtain ⟨V, hV, htail⟩ := ih (fun s d hd => h s d (List.mem_cons_of_mem _ hd))
    have hb := h r b (List.mem_cons_self)
    cases b with
    | true =>
      refine ⟨V, hV, fun t ht htv s d hd => ?_⟩
      rcases List.mem_cons.mp hd with hp | hd
      · cases hp
        exact decide_eq_true (lt_of_le_of_lt (hb.mp rfl) ht)
      · exact htail t ht htv s d hd
    | false =>
      have hr : T < (r : ℝ) := lt_of_not_ge (fun hle => Bool.false_ne_true (hb.mpr hle))
      refine ⟨min V (r : ℝ), lt_min hV hr, fun t ht htv s d hd => ?_⟩
      rcases List.mem_cons.mp hd with hp | hd
      · cases hp
        exact decide_eq_false (not_lt_of_ge (lt_of_lt_of_le htv (min_le_right _ _)).le)
      · exact htail t ht (lt_of_lt_of_le htv (min_le_left _ _)) s d hd

theorem realizedRight (tree : Tree) (T : ℝ) (_hT : 0 < T)
    (closed : ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ t ≤ T)) :
    ∃ U : ℝ, T < U ∧ ∀ t : ℝ, T < t → t < U →
      (tree.run tree.eval).answer = tree.evalReal t := by
  obtain ⟨U, hU, hright⟩ := right_uniform T (tree.run tree.eval).probes
    (fun _ _ h => probe_le_endpoint tree T closed h)
  exact ⟨U, hU, fun t ht htu => eval_agrees tree tree.eval _ (hright t ht htu)⟩

private theorem endpoint_probe (tree : Tree) (T : ℝ) (hT : 0 < T)
    (closed : ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ t ≤ T)) :
    ∃ r : ℚ, (r, true) ∈ (tree.run tree.eval).probes ∧ (r : ℝ) = T := by
  by_contra noProbe
  have accept : (tree.run tree.eval).answer = tree.evalReal T := by
    apply eval_agrees
    intro r b hm
    have hb := probe_le_endpoint tree T closed hm
    cases b with
    | true =>
      exact decide_eq_true (lt_of_le_of_ne (hb.mp rfl) (fun he => noProbe ⟨r, hm, he⟩))
    | false =>
      exact decide_eq_false (fun hlt => Bool.false_ne_true (hb.mpr hlt.le))
  obtain ⟨U, hU, hright⟩ := realizedRight tree T hT closed
  let t := (T + U) / 2
  have ht : T < t := by dsimp [t]; linarith
  have htu : t < U := by dsimp [t]; linarith
  have htrue := (closed T hT).mpr le_rfl
  exact (not_le_of_gt ht) ((closed t (hT.trans ht)).mp ((hright t ht htu).symm.trans
    (accept.trans htrue)))

private theorem mem_accepted (out : Run) (r : ℚ) : r ∈ out.accepted ↔ (r, true) ∈ out.probes := by
  simp only [Run.accepted, List.mem_filterMap]
  constructor
  · rintro ⟨⟨s, b⟩, hm, he⟩
    cases b <;> simp at he
    simpa [he] using hm
  · intro h
    exact ⟨(r, true), h, rfl⟩

theorem exactEndpoint (tree : Tree) (T : ℝ) (hT : 0 < T)
    (closed : ∀ t : ℝ, 0 < t → (tree.evalReal t = true ↔ t ≤ T)) :
    ∃ r : ℚ, tree.search = some r ∧ (r : ℝ) = T ∧
      (r, true) ∈ (tree.run tree.eval).probes ∧
      ∀ s : ℚ, (s, true) ∈ (tree.run tree.eval).probes → s ≤ r := by
  obtain ⟨r, hr, he⟩ := endpoint_probe tree T hT closed
  have upper : ∀ s : ℚ, (s, true) ∈ (tree.run tree.eval).probes → s ≤ r := by
    intro s hs
    have hle := (probe_le_endpoint tree T closed hs).mp rfl
    rw [← he] at hle
    exact_mod_cast hle
  refine ⟨r, ?_, he, hr, upper⟩
  exact List.max?_eq_some_iff.mpr ⟨(mem_accepted _ _).mpr hr,
    fun s hs => upper s ((mem_accepted _ _).mp hs)⟩

theorem pathBound (tree : Tree) (query : ℚ → Bool) :
    (tree.run query).probes.length ≤ (tree.run query).steps ∧
      (tree.run query).steps ≤ tree.height := by
  induction tree with
  | leaf _ => exact ⟨le_rfl, le_rfl⟩
  | fixed b yes no hy hn =>
    simp only [Tree.run, Tree.height]
    split <;> simp only [Run.tick]
    · exact ⟨hy.1.trans (Nat.le_succ _), Nat.succ_le_succ (hy.2.trans (le_max_left _ _))⟩
    · exact ⟨hn.1.trans (Nat.le_succ _), Nat.succ_le_succ (hn.2.trans (le_max_right _ _))⟩
  | root r hr yes no hy hn =>
    simp only [Tree.run, Tree.height]
    split <;> simp only [Run.record, Run.tick, List.length_cons]
    · exact ⟨Nat.succ_le_succ hy.1, Nat.succ_le_succ (hy.2.trans (le_max_left _ _))⟩
    · exact ⟨Nat.succ_le_succ hn.1, Nat.succ_le_succ (hn.2.trans (le_max_right _ _))⟩

theorem costBound (tree : Tree) (query : ℚ → Bool) (D K : ℕ) :
    (tree.run query).cost D K ≤ tree.height * (D + K) := by
  obtain ⟨hp, hh⟩ := pathBound tree query
  rw [Run.cost, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right D (hp.trans hh)) (Nat.mul_le_mul_right K hh)

theorem quadraticCost (tree : Tree) (D K : ℕ) (h : tree.height ≤ D) :
    (tree.run tree.eval).cost D K ≤ D * (D + K) :=
  (costBound tree tree.eval D K).trans (Nat.mul_le_mul_right (D + K) h)

end EF1FPO.V5Parametric
