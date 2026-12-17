import SantaClaus.Algorithm.Submodular.Relaxation
import SantaClaus.Algorithm.Submodular.Forest
import SantaClaus.Algorithm.RouteWords

/-! Normalized paths that preserve first flows and endpoint amounts. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular
open FairDivision.LinearAlgebra.CountedBirkhoff

private def graphFlow {s : SMExchangeInput} (f : ExchangeTree.Flow s.projection) :
    ExchangeTree.Flow s.projection :=
  { f with mass := f.value }

private theorem graphLocal {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    {u : FlowHistory s} (hu : u.length ≤ s.projection.h) :
    ExchangeTree.Local u (graphFlow (t.flow u)) := by
  obtain ⟨_, hstart, hmore, hempty, hstop, hbalance, hsource, hbottom⟩ := he.localFlow u hu
  have hv : 0 ≤ (t.flow u).value :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun g _ =>
      mul_nonneg (s.projection.I.nonneg i g) (hstart i g).1))
  refine ⟨hv,hstart,hmore,hempty,hstop,hbalance,hsource,?_,hbottom⟩
  intro _
  change (t.flow u).value / 2 ≤ (t.flow u).value ∧ (t.flow u).value ≤ (t.flow u).value
  exact ⟨by linarith,le_rfl⟩

-- uses: ExchangeTree.RouteWords.decompose ExchangeTree.PathSplit.ds Explicit.load_le Explicit.mass_le_one
theorem graphDecompose :
    ∃ writer ∈ Complexity.FP, ∀ (s : SMExchangeInput) (t : SMFlow s) (u : FlowHistory s),
      Explicit t → u.length ≤ s.projection.h → u ≠ [] →
      ∃ l : ExchangeTree.PathSplit.Tape s.projection,
        GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l ∧
        l.length ≤ (s.projection.I.m + 1)^2 ∧
        writer (PermutationLoop.input (ExchangeTree.RouteWords.square (t.flow u))) =
          ExchangeTree.RouteWords.code l := by
  obtain ⟨writer,hfp,hw⟩ := ExchangeTree.RouteWords.decompose
  refine ⟨writer,hfp,fun s t u he hu hne => ?_⟩
  have hl : ∀ g, (graphFlow (t.flow u)).load g ≤ 1 :=
    fun g => (he.load_le u hu g).trans (he.mass_le_one u hu)
  have hd := ExchangeTree.PathSplit.ds (graphLocal he hu) hne hl
  exact hw s.projection (graphFlow (t.flow u)) hd

structure LocalPath (s : SMExchangeInput) where
  trail : Trail s
  first : Good s
  first_eq : trail.2.head? = some first
  mass : ℚ
  budget : ℚ

def LocalPath.child {s : SMExchangeInput} (u : FlowHistory s) (p : LocalPath s) :
    Option (FlowHistory s) :=
  (trailEndpoint p.trail).map (fun i => i :: u)

def LocalPath.freeEnd {s : SMExchangeInput} (p : LocalPath s) (g : Good s) : Prop :=
  p.trail.2.getLast? = some g ∧ s.projection.M g = none

private theorem walk_last {s : ExchangeInput} {sigma : ExchangeTree.PathSplit.Cycle s}
    {x : ExchangeTree.PathSplit.Vertex s} {xs : List (ExchangeTree.Good s)}
    (h : ExchangeTree.PathSplit.walk sigma x xs) :
    sigma.symm none = (match xs.getLast? with | none => x | some g => some g) := by
  induction xs generalizing x with
  | nil =>
    change sigma x = none at h
    simpa using congrArg sigma.symm h.symm
  | cons g gs ih =>
    have he := ih h.2
    cases gs with
    | nil => simpa using he
    | cons k ks =>
      simpa [List.getLast?_cons_cons, List.getLast?_cons] using he

private theorem path_last {s : ExchangeInput} (sigma : ExchangeTree.PathSplit.Cycle s) :
    sigma.symm none = (ExchangeTree.PathSplit.path sigma).getLast? := by
  have h := walk_last (ExchangeTree.PathSplit.walk_path sigma)
  cases he : (ExchangeTree.PathSplit.path sigma).getLast? <;> simpa [he] using h

private theorem path_terminal {s : SMExchangeInput} (i : Agent s)
    (sigma : ExchangeTree.PathSplit.Cycle s.projection) (h : sigma none ≠ none) :
    trailEndpoint (s := s) (i, ExchangeTree.PathSplit.path sigma) =
      ExchangeTree.PathSplit.terminal sigma := by
  unfold ExchangeTree.PathSplit.terminal
  rw [path_last]
  cases he : (ExchangeTree.PathSplit.path sigma).getLast? with
  | none =>
    have hz : ExchangeTree.PathSplit.path sigma = [] := List.getLast?_eq_none_iff.mp he
    exact (h (by rw [← ExchangeTree.PathSplit.first_path, hz]; rfl)).elim
  | some g => simp [trailEndpoint, he]

def localPathFrom {s : SMExchangeInput} (t : SMFlow s)
    (u : FlowHistory s) (i : Agent s) (e : ℚ × ExchangeTree.PathSplit.Cycle s.projection) :
    Option (LocalPath s) :=
  match h : e.2 none with
  | none => none
  | some g => some {
      trail := (i, ExchangeTree.PathSplit.path e.2)
      first := g
      first_eq := (ExchangeTree.PathSplit.first_path e.2).trans h
      mass := ExchangeTree.PathSplit.scale s.projection * e.1 / (t.flow u).mass
      budget := t.budget u g / firstFlow t u g }

def pathsFromTape {s : SMExchangeInput} (t : SMFlow s)
    (u : FlowHistory s) (i : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection) :
    List (LocalPath s) := l.filterMap (localPathFrom t u i)

private theorem localPathFrom_mass {s : SMExchangeInput} (t : SMFlow s) (u : FlowHistory s)
    (i : Agent s) (e : ℚ × ExchangeTree.PathSplit.Cycle s.projection) {p : LocalPath s}
    (h : localPathFrom t u i e = some p) :
    p.mass = ExchangeTree.PathSplit.scale s.projection * e.1 / (t.flow u).mass := by
  unfold localPathFrom at h
  split at h
  · contradiction
  · cases h
    rfl

private theorem localPathFrom_fields {s : SMExchangeInput} (t : SMFlow s)
    (u : FlowHistory s) (i : Agent s) (e : ℚ × ExchangeTree.PathSplit.Cycle s.projection)
    {p : LocalPath s} (h : localPathFrom t u i e = some p) :
    e.2 none = some p.first ∧ p.trail = (i,ExchangeTree.PathSplit.path e.2) ∧
      p.budget = t.budget u p.first / firstFlow t u p.first := by
  unfold localPathFrom at h
  split at h
  · contradiction
  · cases h
    exact ⟨‹_›,rfl,rfl⟩

private theorem pathsFromTape_member {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (i : Agent s) (u : FlowHistory s) (hu : (i :: u).length ≤ s.projection.h)
    (hx : 0 < (t.flow (i :: u)).mass) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow (i :: u))) l)
    {p : LocalPath s} (hp : p ∈ pathsFromTape t (i :: u) i l) :
    p.trail.1 = i ∧ smallTrail s.projection Finset.univ p.trail ∧
      0 < p.mass ∧ 0 < firstFlow t (i :: u) p.first ∧
      p.budget = t.budget (i :: u) p.first / firstFlow t (i :: u) p.first ∧
      0 ≤ p.budget ∧ p.budget ≤ s.delta := by
  obtain ⟨e,he',hp'⟩ := List.mem_filterMap.mp hp
  obtain ⟨hfirst,htrail,hbudget⟩ := localPathFrom_fields t (i :: u) i e hp'
  have hs : ExchangeTree.PathSplit.Supported l e.2 := ⟨e.1,he'⟩
  have hn : e.2 none ≠ none := by simp [hfirst]
  have hweight := ExchangeTree.PathSplit.uses_arc ht e.2 hs none hn
  rw [hfirst] at hweight
  have hy : 0 < firstFlow t (i :: u) p.first := hweight
  have hl : smallTrail s.projection Finset.univ p.trail := by
    rw [htrail]
    exact (ExchangeTree.PathSplit.path_valid (graphLocal he hu) ht e.2 hs hn
      Finset.univ (Finset.mem_univ i) (fun _ _ => Finset.mem_univ _)).1
  refine ⟨congrArg Prod.fst htrail,hl,?_,hy,hbudget,?_,?_⟩
  · rw [localPathFrom_mass t (i :: u) i e hp']
    exact div_pos (mul_pos (ExchangeTree.PathSplit.scale_pos _) (ht.coefficients_pos e he')) hx
  · rw [hbudget]
    exact div_nonneg (he.budget_le _ hu _).1 hy.le
  · rw [hbudget]
    exact (div_le_iff₀ hy).mpr (he.budget_le _ hu _).2

private theorem pathsFromTape_sum {s : SMExchangeInput} (t : SMFlow s) (u : FlowHistory s)
    (i : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection)
    (G : LocalPath s → ℚ) (A : ExchangeTree.PathSplit.Cycle s.projection → ℚ)
    (hA : ∀ e ∈ l, (localPathFrom t u i e).elim 0 G = A e.2) :
    ((pathsFromTape t u i l).map (fun p => p.mass * G p)).sum =
      ExchangeTree.PathSplit.integrate l A / (t.flow u).mass := by
  have hsum : ((pathsFromTape t u i l).map (fun p => p.mass * G p)).sum =
      (l.map (fun e => (localPathFrom t u i e).elim 0 (fun p => p.mass * G p))).sum := by
    clear hA
    induction l with
    | nil => rfl
    | cons e l ih =>
      unfold pathsFromTape at ih
      cases he : localPathFrom t u i e <;> simp [pathsFromTape, he, ih]
  rw [hsum, ExchangeTree.PathSplit.integrate, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro e he
  have h := hA e he
  cases hp : localPathFrom t u i e with
  | none =>
    rw [hp] at h
    change 0 = A e.2 at h
    simp [← h]
  | some p =>
    rw [hp] at h
    change G p = A e.2 at h
    simp only [Option.elim_some, localPathFrom_mass t u i e hp, h, div_eq_mul_inv]
    ring

private theorem tape_first {s : SMExchangeInput} (t : SMFlow s) (u : FlowHistory s)
    (i : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l) (g : Good s) :
    ((pathsFromTape t u i l).map fun p => if p.first = g then p.mass else 0).sum =
      firstFlow t u g / (t.flow u).mass := by
  let G := fun p : LocalPath s => ExchangeTree.mark (p.first = g)
  let A := fun c : ExchangeTree.PathSplit.Cycle s.projection => ExchangeTree.mark (c none = some g)
  have he (p : LocalPath s) : (if p.first = g then p.mass else 0) = p.mass * G p := by
    by_cases h : p.first = g <;> simp [G, ExchangeTree.mark, h]
  simp only [he]
  rw [pathsFromTape_sum t u i l G A, ExchangeTree.PathSplit.marginal ht]
  · simp only [reduceCtorEq, ite_false, add_zero]
    rfl
  · intro e _
    unfold localPathFrom
    split
    · simp [A, ExchangeTree.mark, ‹_ = none›]
    · simp [A, G, ExchangeTree.mark, ‹_ = some _›]

private theorem localPathFrom_none {s : SMExchangeInput} (t : SMFlow s) (u : FlowHistory s)
    (i : Agent s) (e : ℚ × ExchangeTree.PathSplit.Cycle s.projection)
    (h : localPathFrom t u i e = none) : e.2 none = none := by
  unfold localPathFrom at h
  split at h
  · assumption
  · contradiction

private theorem tape_terminal {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (hn : u ≠ [])
    (i j : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l) :
    ((pathsFromTape t u i l).map fun p => if trailEndpoint p.trail = some j then p.mass else 0).sum =
      (t.flow u).stop j / (t.flow u).mass := by
  let G := fun p : LocalPath s => ExchangeTree.mark (trailEndpoint p.trail = some j)
  let A := fun c : ExchangeTree.PathSplit.Cycle s.projection =>
    ExchangeTree.mark (ExchangeTree.PathSplit.terminal c = some j)
  have hr (p : LocalPath s) :
      (if trailEndpoint p.trail = some j then p.mass else 0) = p.mass * G p := by
    by_cases h : trailEndpoint p.trail = some j <;> simp [G, ExchangeTree.mark, h]
  simp only [hr]
  rw [pathsFromTape_sum t u i l G A]
  · exact congrArg (fun z => z / (t.flow u).mass)
      (ExchangeTree.PathSplit.target (graphLocal he hu) hn ht j)
  · intro e _
    cases h : localPathFrom t u i e with
    | none =>
      have hnone := localPathFrom_none t u i e h
      have hf : e.2.symm none = none := by simpa using congrArg e.2.symm hnone.symm
      simp [A, ExchangeTree.PathSplit.terminal, hf, ExchangeTree.mark]
    | some p =>
      obtain ⟨hf,htrail,_⟩ := localPathFrom_fields t u i e h
      have hne : e.2 none ≠ none := by simp [hf]
      simp [G, A, htrail, path_terminal i e.2 hne]

private theorem tape_load {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (hn : u ≠ [])
    (hx : 0 < (t.flow u).mass) (i : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l) (g : Good s) :
    ((pathsFromTape t u i l).map fun p => if g ∈ p.trail.2 then p.mass else 0).sum ≤
      (t.flow u).load g / (t.flow u).mass := by
  let G := fun p : LocalPath s => ExchangeTree.mark (g ∈ p.trail.2)
  let A := fun c : ExchangeTree.PathSplit.Cycle s.projection =>
    ExchangeTree.mark (g ∈ ExchangeTree.PathSplit.path c)
  have hr (p : LocalPath s) : (if g ∈ p.trail.2 then p.mass else 0) = p.mass * G p := by
    by_cases h : g ∈ p.trail.2 <;> simp [G, ExchangeTree.mark, h]
  simp only [hr]
  rw [pathsFromTape_sum t u i l G A]
  · exact div_le_div_of_nonneg_right
      (ExchangeTree.PathSplit.moved (graphLocal he hu) hn ht g) hx.le
  · intro e _
    cases h : localPathFrom t u i e with
    | none =>
      have hnone := localPathFrom_none t u i e h
      have hf := (ExchangeTree.PathSplit.first_path e.2).trans hnone
      rw [List.head?_eq_none_iff] at hf
      simp [A, hf, ExchangeTree.mark]
    | some p =>
      obtain ⟨_,htrail,_⟩ := localPathFrom_fields t u i e h
      simp [G, A, htrail]

theorem sumByFirst {s : SMExchangeInput} (ps : List (LocalPath s)) (w : Good s → ℚ) :
    ((ps.map fun p => p.mass * w p.first).sum) =
      ∑ g, ((ps.map fun p => if p.first = g then p.mass else 0).sum) * w g := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem p.first (Finset.mem_univ _)]
    · simp
    · intro g _ hg
      simp [hg.symm]

theorem firstFlow_le_load {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (g : Good s) :
    firstFlow t u g ≤ (t.flow u).load g :=
  Finset.sum_le_sum fun i _ => le_add_of_nonneg_right ((he.localFlow u hu).2.2.1 i g).1

private theorem tape_mass {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (hx : 0 < (t.flow u).mass)
    (i : Agent s) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l) :
    ((pathsFromTape t u i l).map (fun p => p.mass)).sum ≤ (s.projection.I.m : ℚ) := by
  have h := sumByFirst (pathsFromTape t u i l) (fun _ => 1)
  simp only [mul_one, tape_first t u i l ht] at h
  rw [h]
  calc
    (∑ g, firstFlow t u g / (t.flow u).mass) ≤ ∑ _g : Good s, (1 : ℚ) :=
      Finset.sum_le_sum fun g _ => (div_le_one₀ hx).mpr
        ((firstFlow_le_load he u hu g).trans (he.load_le u hu g))
    _ = _ := by simp

private theorem tape_budget {s : SMExchangeInput} {t : SMFlow s} (he : Explicit t)
    (i : Agent s) (u : FlowHistory s) (hu : (i :: u).length ≤ s.projection.h)
    (hx : 0 < (t.flow (i :: u)).mass) (l : ExchangeTree.PathSplit.Tape s.projection)
    (ht : GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow (i :: u))) l) :
    ((pathsFromTape t (i :: u) i l).map fun p => p.mass * p.budget).sum ≤ 1 := by
  let ps := pathsFromTape t (i :: u) i l
  let x := (t.flow (i :: u)).mass
  let y := firstFlow t (i :: u)
  let a := t.budget (i :: u)
  have hb : (ps.map fun p => p.mass * p.budget).sum =
      (ps.map fun p => p.mass * (a p.first / y p.first)).sum := by
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [(pathsFromTape_member he i u hu hx l ht hp).2.2.2.2.1]
  rw [hb, sumByFirst ps (fun g => a g / y g)]
  have hterm (g : Good s) :
      ((ps.map fun p => if p.first = g then p.mass else 0).sum) * (a g / y g) = a g / x := by
    change ((pathsFromTape t (i :: u) i l).map fun p =>
      if p.first = g then p.mass else 0).sum * (a g / y g) = a g / x
    rw [tape_first t (i :: u) i l ht]
    change y g / x * (a g / y g) = a g / x
    by_cases hg : y g = 0
    · have hz := he.budget_le (i :: u) hu g
      change 0 ≤ a g ∧ a g ≤ s.delta * y g at hz
      rw [hg, mul_zero] at hz
      simp [hg, le_antisymm hz.2 hz.1]
    · field_simp
  simp only [hterm, ← Finset.sum_div]
  exact (div_le_one₀ hx).mpr (he.budget_sum _ hu)

structure PathData {s : SMExchangeInput} (t : SMFlow s) where
  paths : FlowHistory s → List (LocalPath s)
  outside : ∀ u, (u = [] ∨ s.projection.h < u.length ∨ (t.flow u).mass ≤ 0) → paths u = []
  bounded : ∀ u, (paths u).length ≤ (s.projection.I.m + 1)^2
  labels : ∀ u p, p ∈ paths u → u.head? = some p.trail.1
  legal : ∀ u p, p ∈ paths u → smallTrail s.projection Finset.univ p.trail
  positive : ∀ u p, p ∈ paths u → 0 < p.mass ∧ 0 < firstFlow t u p.first
  budget_eq : ∀ u p, p ∈ paths u → p.budget = t.budget u p.first / firstFlow t u p.first
  budget_bound : ∀ u p, p ∈ paths u → 0 ≤ p.budget ∧ p.budget ≤ s.delta
  first_exact : ∀ u, u ≠ [] → u.length ≤ s.projection.h → 0 < (t.flow u).mass → ∀ g,
    ((paths u).map fun p => if p.first = g then p.mass else 0).sum =
      firstFlow t u g / (t.flow u).mass
  terminal_exact : ∀ u, u ≠ [] → u.length ≤ s.projection.h → 0 < (t.flow u).mass → ∀ i,
    ((paths u).map fun p => if trailEndpoint p.trail = some i then p.mass else 0).sum =
      (t.flow u).stop i / (t.flow u).mass
  load_le : ∀ u, u ≠ [] → u.length ≤ s.projection.h → 0 < (t.flow u).mass → ∀ g,
    ((paths u).map fun p => if g ∈ p.trail.2 then p.mass else 0).sum ≤
      (t.flow u).load g / (t.flow u).mass
  mass_total : ∀ u, ((paths u).map (fun p => p.mass)).sum ≤ (s.projection.I.m : ℚ)
  budget_total : ∀ u, ((paths u).map (fun p => p.mass * p.budget)).sum ≤ 1

/-- Use the same checked decomposition writer at each live node, retaining
the tape equation used by the serialized path table. -/
theorem normalizedPathsFromWriter {s : SMExchangeInput} {t : SMFlow s} (ht : Explicit t)
    (writer : Word → Word)
    (hw : ∀ u : FlowHistory s, u.length ≤ s.projection.h → u ≠ [] →
      ∃ l : ExchangeTree.PathSplit.Tape s.projection,
        GreedyTrace (ExchangeTree.PathSplit.matrix (t.flow u)) l ∧
        l.length ≤ (s.projection.I.m + 1)^2 ∧
        writer (PermutationLoop.input (ExchangeTree.RouteWords.square (t.flow u))) =
          ExchangeTree.RouteWords.code l) :
    ∃ D : PathData t, ∀ (i : Agent s) (u : FlowHistory s)
      (hu : (i :: u).length ≤ s.projection.h), 0 < (t.flow (i :: u)).mass →
      ∃ l : ExchangeTree.PathSplit.Tape s.projection,
        D.paths (i :: u) = pathsFromTape t (i :: u) i l ∧
        writer (PermutationLoop.input (ExchangeTree.RouteWords.square (t.flow (i :: u)))) =
          ExchangeTree.RouteWords.code l := by
  let tape (i : Agent s) (u : FlowHistory s) (hu : (i :: u).length ≤ s.projection.h) :=
    (hw (i :: u) hu (List.cons_ne_nil _ _)).choose
  have htape (i : Agent s) (u : FlowHistory s) (hu : (i :: u).length ≤ s.projection.h) :=
    (hw (i :: u) hu (List.cons_ne_nil _ _)).choose_spec
  let paths : FlowHistory s → List (LocalPath s)
    | [] => []
    | i :: u =>
      if h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass then
        pathsFromTape t (i :: u) i (tape i u h.1)
      else []
  have hpaths (i : Agent s) (u : FlowHistory s) (hu : (i :: u).length ≤ s.projection.h)
      (hx : 0 < (t.flow (i :: u)).mass) :
      paths (i :: u) = pathsFromTape t (i :: u) i (tape i u hu) := by
    have h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass := ⟨hu,hx⟩
    simp only [paths, dite_eq_left h]
  have hnil (i : Agent s) (u : FlowHistory s)
      (h : ¬ ((i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass)) :
      paths (i :: u) = [] := by
    simp only [paths, dite_eq_right h]
  have hout (u : FlowHistory s) :
      (u = [] ∨ s.projection.h < u.length ∨ (t.flow u).mass ≤ 0) → paths u = [] := by
    cases u with
    | nil => exact fun _ => rfl
    | cons i u =>
      intro h
      have he : ¬ ((i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass) := by
        rintro ⟨hu,hx⟩
        rcases h with h | h | h
        · cases h
        · exact (not_lt_of_ge hu) h
        · exact (not_le_of_gt hx) h
      exact hnil i u he
  have hin (u : FlowHistory s) (p : LocalPath s) (hp : p ∈ paths u) :
      u.head? = some p.trail.1 ∧ smallTrail s.projection Finset.univ p.trail ∧
      (0 < p.mass ∧ 0 < firstFlow t u p.first) ∧
      p.budget = t.budget u p.first / firstFlow t u p.first ∧
      0 ≤ p.budget ∧ p.budget ≤ s.delta := by
    cases u with
    | nil => simp [paths] at hp
    | cons i u =>
      by_cases h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass
      · rw [hpaths i u h.1 h.2] at hp
        obtain ⟨hi,hl,hm,hf,hb,hbn,hbu⟩ :=
          pathsFromTape_member ht i u h.1 h.2 (tape i u h.1) (htape i u h.1).1 hp
        exact ⟨by simp [hi],hl,⟨hm,hf⟩,hb,hbn,hbu⟩
      · simp only [hnil i u h, List.not_mem_nil] at hp
  refine ⟨{
    paths := paths
    outside := hout
    bounded := ?_
    labels := fun u p hp => (hin u p hp).1
    legal := fun u p hp => (hin u p hp).2.1
    positive := fun u p hp => (hin u p hp).2.2.1
    budget_eq := fun u p hp => (hin u p hp).2.2.2.1
    budget_bound := fun u p hp => (hin u p hp).2.2.2.2
    first_exact := ?_
    terminal_exact := ?_
    load_le := ?_
    mass_total := ?_
    budget_total := ?_ }, ?_⟩
  · rintro (_ | ⟨i,u⟩)
    · simp [paths]
    · by_cases h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass
      · rw [hpaths i u h.1 h.2]
        exact (List.length_filterMap_le _ _).trans (htape i u h.1).2.1
      · simp [hnil i u h]
  · rintro (_ | ⟨i,u⟩) hn hu hx g
    · exact (hn rfl).elim
    · rw [hpaths i u hu hx]
      exact tape_first t (i :: u) i (tape i u hu) (htape i u hu).1 g
  · rintro (_ | ⟨i,u⟩) hn hu hx j
    · exact (hn rfl).elim
    · rw [hpaths i u hu hx]
      exact tape_terminal ht (i :: u) hu hn i j (tape i u hu) (htape i u hu).1
  · rintro (_ | ⟨i,u⟩) hn hu hx g
    · exact (hn rfl).elim
    · rw [hpaths i u hu hx]
      exact tape_load ht (i :: u) hu hn hx i (tape i u hu) (htape i u hu).1 g
  · rintro (_ | ⟨i,u⟩)
    · simp [paths]
    · by_cases h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass
      · rw [hpaths i u h.1 h.2]
        exact tape_mass ht (i :: u) h.1 h.2 i (tape i u h.1) (htape i u h.1).1
      · simp [hnil i u h]
  · rintro (_ | ⟨i,u⟩)
    · simp [paths]
    · by_cases h : (i :: u).length ≤ s.projection.h ∧ 0 < (t.flow (i :: u)).mass
      · rw [hpaths i u h.1 h.2]
        exact tape_budget ht i u h.1 h.2 (tape i u h.1) (htape i u h.1).1
      · simp [hnil i u h]

  · intro i u hu hx
    exact ⟨tape i u hu, hpaths i u hu hx, (htape i u hu).2.2⟩

theorem normalizedPaths {s : SMExchangeInput} {t : SMFlow s} (ht : Explicit t) :
    Nonempty (PathData t) := by
  obtain ⟨writer,_,hw⟩ := graphDecompose
  obtain ⟨D,_⟩ := normalizedPathsFromWriter ht writer (fun u hu hne => hw s t u ht hu hne)
  exact ⟨D⟩

end SantaClaus.Submodular
