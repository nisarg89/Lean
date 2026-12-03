import EF1FPO.StronglyPolynomial.ExactReplay
import EF1FPO.StronglyPolynomial.ExactSearch
import Mathlib.Data.List.ProdSigma

/-! Mathematical composition of exact search and replay. Native queries are separate. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace EF1FPO.V5Exact

open V5SignSearch (dot logs queryBudget searchState)
open V5SolverLimit (pathSums)

variable {n D C : ℕ}

abbrev Paths (n D : ℕ) := Fin n → List (Fin D)
abbrev Trial (n D C : ℕ) := V5ExactSearch.Trial (Fin n) D n (2 * n + 2) C
abbrev TrialSource (n D C : ℕ) := V5ExactSearch.Source (Fin n) D n (2 * n + 2) C
abbrev CandidateSource (n D : ℕ) :=
  ∀ q : Fin D → ℚ, V5ExactSearch.ShortCenter (2 * n + 2) q →
    {p : Paths n D // ∀ i, (p i).length ≤ n}

/-- Only tested rows must agree; the packet is required to cover replay of its own paths. -/
def ReplayCorrect (G : V5Trial.System (Fin n) (Fin D)) (q : Fin D → ℚ)
    (t : Trial n D C) : Prop :=
  ∀ d : Fin D → ℝ,
    (∀ a ∈ t.comparisons, compare 0 (dot a (fun e => (q e : ℝ))) = compare 0 (dot a d)) →
      (V5Replay.Pass G (fun e => (q e : ℝ)) (pathSums t.paths (fun e => (q e : ℝ))) ↔
        V5Replay.Pass G d (pathSums t.paths d))

structure TrialSpec (G : V5Trial.System (Fin n) (Fin D)) (trial : TrialSource n D C) : Prop where
  greatest : ∀ q hq, G.Greatest (fun e => (q e : ℝ)) (pathSums (trial q hq).1.paths (fun e => (q e : ℝ)))
  replay : ∀ q hq, ReplayCorrect G q (trial q hq).1

/-- Terminal forms, each translated coordinate form, and each coordinate output. -/
def forms (p : Paths n D) : List (List (Fin D)) :=
  (List.finRange D).map (fun e => [e]) ++
    ((List.finRange n) ×ˢ (List.finRange D)).map (fun je => je.2 :: p je.1) ++
    (List.finRange n).map p

def recordCap (n D : ℕ) : ℕ := (D + n * D + n) * (D + n * D + n)

/-- Compare the ordered pairs of the explicit roster, not the space of bounded forms. -/
def record (p : Paths n D) : List (V5ExactSearch.Normal D) :=
  ((forms p) ×ˢ (forms p)).map (fun uv => V5Replay.comparison uv.1 uv.2)

theorem record_length (p : Paths n D) : (record p).length = recordCap n D := by
  simp [record, forms, recordCap, List.length_product, Nat.add_assoc]

private theorem form_length (p : Paths n D) (hp : ∀ i, (p i).length ≤ n)
    {f : List (Fin D)} (hf : f ∈ forms p) : f.length ≤ n + 1 := by
  simp only [forms, List.mem_append, List.mem_map] at hf
  rcases hf with (⟨e, _, rfl⟩ | ⟨⟨j, e⟩, _, rfl⟩) | ⟨i, _, rfl⟩
  · simp
  · exact Nat.succ_le_succ (hp j)
  · exact (hp i).trans (Nat.le_succ n)

theorem record_bounded (p : Paths n D) (hp : ∀ i, (p i).length ≤ n) :
    ∀ a ∈ record p, V5SignSearch.Bounded (2 * n + 2) a := by
  intro a ha
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hu, hv⟩ := List.mem_product.mp huv
  exact (V5Replay.comparison_spec (fun _ => 0) u v n (form_length p hp hu) (form_length p hp hv)).2

/-- Turn a short-center path oracle into a packet source with a concrete recorder. -/
def recordedTrial (candidate : CandidateSource n D) : TrialSource n D (recordCap n D) :=
  fun q hq =>
    let p := (candidate q hq).1
    ⟨{ values := fun i => ((p i).map q).sum
       paths := p
       comparisons := record p
       pathLength := (candidate q hq).2
       comparisonCount := (record_length p).le
       bounded := record_bounded p (candidate q hq).2 }, fun _ => rfl⟩

structure Output (n D : ℕ) where
  paths : Paths n D
  products : Fin n → ℚ

def readout (r : Fin D → ℚ) (t : Trial n D C) : Output n D :=
  ⟨t.paths, fun i => ((t.paths i).map r).prod⟩

structure Correct (G : V5Trial.System (Fin n) (Fin D)) (r : Fin D → ℚ)
    (out : Output n D) : Prop where
  pathLength : ∀ i, (out.paths i).length ≤ n
  greatest : G.Greatest (logs r) (pathSums out.paths (logs r))
  product_eq : ∀ i, out.products i = ((out.paths i).map r).prod
  exp_eq : ∀ i, Real.exp (pathSums out.paths (logs r) i) = (out.products i : ℝ)

def solve (r : Fin D → ℚ) (trial : TrialSource n D C) : Option (Output n D) :=
  (V5ExactSearch.solve r trial).map (readout r)

/-- A zero-based successful query index; the packet came from the short-center oracle. -/
def Hit (r : Fin D → ℚ) (trial : TrialSource n D C) (out : Output n D) (j : ℕ) : Prop :=
  let q := (searchState (V5ExactSearch.query r trial) j).2
  ∃ hq : V5ExactSearch.ShortCenter (2 * n + 2) q,
    V5ExactSearch.query r trial q = .inl (trial q hq).1 ∧ readout r (trial q hq).1 = out

private theorem leaf_mem_forms (p : Paths n D) (l : V5Trial.Leaf (Fin n) (Fin D)) :
    V5Replay.leafForm p l ∈ forms p := by
  simp only [forms, List.mem_append, List.mem_map]
  cases h : l.target with
  | none => exact Or.inl (Or.inl ⟨l.cost, List.mem_finRange _, by simp [V5Replay.leafForm, h]⟩)
  | some j =>
    exact Or.inl (Or.inr ⟨(j, l.cost), List.mem_product.mpr
      ⟨List.mem_finRange _, List.mem_finRange _⟩, by simp [V5Replay.leafForm, h]⟩)

private theorem path_mem_forms (p : Paths n D) (i : Fin n) : p i ∈ forms p := by
  simp only [forms, List.mem_append, List.mem_map]
  exact Or.inr ⟨i, List.mem_finRange _, rfl⟩

/-- No order tests outside the concrete comparison list are used in replay. -/
theorem recorded_replay (G : V5Trial.System (Fin n) (Fin D)) (p : Paths n D)
    (hp : ∀ i, (p i).length ≤ n) (c d : Fin D → ℝ)
    (h : ∀ a ∈ record p, compare 0 (dot a c) = compare 0 (dot a d)) :
    V5Replay.Pass G c (pathSums p c) ↔ V5Replay.Pass G d (pathSums p d) := by
  refine V5Replay.path_replay_on G c d p (· ∈ forms p) (leaf_mem_forms p) (path_mem_forms p) ?_
  intro u v hu hv
  let a := V5Replay.comparison u v
  have ha : a ∈ record p := List.mem_map.mpr ⟨(u, v), List.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  have hc := h a ha
  have hle : dot a c ≤ 0 ↔ dot a d ≤ 0 := by
    simp only [← not_lt, ← compare_lt_iff_lt, hc]
  have huc := (V5Replay.comparison_spec c u v n (form_length p hp hu) (form_length p hp hv)).1
  have hud := (V5Replay.comparison_spec d u v n (form_length p hp hu) (form_length p hp hv)).1
  simpa only [dot, a, huc, hud, sub_nonpos] using hle

theorem recordedTrial_spec (G : V5Trial.System (Fin n) (Fin D)) (candidate : CandidateSource n D)
    (hg : ∀ q hq, G.Greatest (fun e => (q e : ℝ))
      (pathSums (candidate q hq).1 (fun e => (q e : ℝ)))) :
    TrialSpec G (recordedTrial candidate) := by
  refine ⟨hg, ?_⟩
  intro q hq d h
  exact recorded_replay G (candidate q hq).1 (candidate q hq).2 (fun e => (q e : ℝ)) d h

private theorem packet_correct (G : V5Trial.System (Fin n) (Fin D)) (r q : Fin D → ℚ)
    (hr : ∀ e, 0 < r e) (t : Trial n D C)
    (hg : G.Greatest (fun e => (q e : ℝ)) (pathSums t.paths (fun e => (q e : ℝ))))
    (hreplay : ReplayCorrect G q t) (hs : V5ExactSearch.Pass r q t.comparisons) :
    Correct G r (readout r t) := by
  let v : Fin D → ℝ := V5SignSearch.direction (2 * n + 2)
  have hv : ∀ e, 0 ≤ v e := by
    intro e
    dsimp [v, V5SignSearch.direction]
    positivity
  have hc := (V5Replay.pass_iff_greatest G _ _).mpr hg
  have hpass := V5ExactSearch.pass_eventual r q hr t.comparisons t.bounded hs
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let d := V5SolverLimit.perturb (logs r) v ε
      V5Replay.Pass G d (pathSums t.paths d) := by
    filter_upwards [hpass] with ε he
    exact (hreplay (V5SignSearch.perturb (2 * n + 2) r ε) he).mp hc
  obtain ⟨hg', hprod⟩ := V5ExactReplay.exact_of_eventual_replay G t.paths r hr v hv hev
  exact ⟨t.pathLength, hg', fun _ => rfl, hprod⟩

theorem packet_correct_at (G : V5Trial.System (Fin n) (Fin D)) (r q : Fin D → ℚ)
    (hr : ∀ e, 0 < r e) (trial : TrialSource n D C) (ht : TrialSpec G trial)
    (t : Trial n D C) (hq : V5ExactSearch.ShortCenter (2 * n + 2) q)
    (hsource : t = (trial q hq).1) (hs : V5ExactSearch.Pass r q t.comparisons) :
    Correct G r (readout r t) := by
  subst t
  exact packet_correct G r q hr _ (ht.greatest q hq) (ht.replay q hq) hs

theorem solve_sound (hD : 2 ≤ D) (G : V5Trial.System (Fin n) (Fin D)) (r : Fin D → ℚ)
    (hr : ∀ e, 0 < r e) (trial : TrialSource n D C) (ht : TrialSpec G trial)
    (out : Output n D) (ho : solve r trial = some out) : Correct G r out := by
  cases hs : V5ExactSearch.solve r trial with
  | none => simp [solve, hs] at ho
  | some t =>
    have he : readout r t = out := by simpa [solve, hs] using ho
    obtain ⟨j, _, hq, hsource, _, hpass⟩ := V5ExactSearch.solve_hit hD r hr trial t hs
    rw [← he]
    exact packet_correct_at G r _ hr trial ht t hq hsource hpass

/-- The successful query uses a genuine short-center source packet. Its index
is zero-based, so j+1 queries are within queryBudget. -/
theorem solve_exact (hD : 2 ≤ D) (G : V5Trial.System (Fin n) (Fin D)) (r : Fin D → ℚ)
    (hr : ∀ e, 0 < r e) (trial : TrialSource n D C) (ht : TrialSpec G trial) :
    ∃ out, solve r trial = some out ∧ Correct G r out ∧
      ∃ j < queryBudget D (2 * n + 2), Hit r trial out j := by
  obtain ⟨t, ht', j, hj, hq, hsource, _, hpass⟩ :=
    V5ExactSearch.solve_succeeds hD (by omega) r hr trial
  let q := (searchState (V5ExactSearch.query r trial) j).2
  change V5ExactSearch.ShortCenter (2 * n + 2) q at hq
  have hat : V5ExactSearch.atCenter trial q = t := by
    rw [V5ExactSearch.atCenter, dite_eq_left hq]
    exact hsource.symm
  have hcut : V5ExactSearch.firstCut r q t.comparisons = none :=
    (V5ExactSearch.firstCut_none r q t.comparisons).mpr hpass
  refine ⟨readout r t, by simp [solve, ht'], packet_correct_at G r q hr trial ht t hq hsource hpass,
    j, hj, hq, ?_, congrArg (readout r) hsource.symm⟩
  change V5ExactSearch.query r trial q = .inl (trial q hq).1
  simpa only [V5ExactSearch.query, hat, hcut, Sum.inl.injEq] using hsource

theorem output_bounds (G : V5Trial.System (Fin n) (Fin D)) (r : Fin D → ℚ) (B : ℕ) (hB : 1 ≤ B)
    (hr : ∀ e, 0 < r e ∧ (r e).num.natAbs ≤ B ∧ (r e).den ≤ B)
    (out : Output n D) (ho : Correct G r out) (i : Fin n) :
    0 < out.products i ∧ (out.products i).num.natAbs ≤ B ^ n ∧ (out.products i).den ≤ B ^ n := by
  rw [ho.product_eq i]
  obtain ⟨hpos, hnum, hden⟩ := V5SolverLimit.rat_path_product_bounds out.paths r B hr i
  have hpow := Nat.pow_le_pow_right hB (ho.pathLength i)
  exact ⟨hpos, hnum.trans hpow, hden.trans hpow⟩

end EF1FPO.V5Exact
