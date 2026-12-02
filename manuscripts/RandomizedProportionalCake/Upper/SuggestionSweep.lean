import FairDivision.Cake.Algorithms.SuggestionStage
import FairDivision.Cake.Protocol.FreshTape

/-!
# Fixed-block sweep of unlisted agents

Each agent receives four ranks: participation, smoothing, a selector, and a
value rank. The selector chooses either a uniform cell or (in the burnt cut
branch) a uniform agent; these alternatives never use it together. All four
ranks are recorded even when the agent does not participate.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.SuggestionSweep

open FairDivision.Cake

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
open SuggestionStage (Cell)

abbrev FourRanks := Point × (Point × GridStage.Ranks)
abbrev fourLaw : Measure FourRanks :=
  (volume : Measure Point).prod ((volume : Measure Point).prod GridStage.pairLaw)

def rankBlock (tape : Seed) (start n : ℕ) (a : Fin n) : FourRanks :=
  let d := start + 4 * a.val
  (tape d, tape (d + 1), tape (d + 2), tape (d + 3))

/-- Copy the selector into two mutually exclusive positions of the one-agent interface. -/
def inflate (r : FourRanks) : SuggestionStage.RawRanks := (r.1, r.2.1, r.2.2, r.2.2.1)

structure Config (k m : ℕ) where
  positive : 0 < k
  kind : Kind
  grid : Fin m → Point
  policy : CutPolicy k
  eval : EvalQuery k → ℝ
  p : Point
  s : ℝ
  s_nonneg : 0 ≤ s

def choices {k m : ℕ} (cfg : Config k m) (r : FourRanks) : SuggestionStage.Choices m :=
  SuggestionStage.decode m cfg.p cfg.s cfg.s_nonneg (inflate r)

def recordFour {k : ℕ} (h : History k) (r : FourRanks) : History k :=
  [r.1, r.2.1, r.2.2.1, r.2.2.2].foldl (fun h' u => h'.push (.inr (.inr u))) h

def one {k m : ℕ} (cfg : Config k m) (i : Agent k) (h : History k) (qh : QueryHistory k)
    (r : FourRanks) : SuggestionStage.Trace k m :=
  SuggestionStage.execute cfg.positive cfg.kind i cfg.grid cfg.policy cfg.eval
    (recordFour h r) qh (choices cfg r)

def reduced {k m : ℕ} (cfg : Config k m) (i : Agent k) (qh : QueryHistory k)
    (r : FourRanks) : Option (Cell m) :=
  SuggestionStage.offer cfg.positive cfg.kind i cfg.grid cfg.policy qh (choices cfg r)

theorem one_reduced {k m : ℕ} (cfg : Config k m) (i : Agent k) (h : History k)
    (qh : QueryHistory k) (r : FourRanks) :
    (one cfg i h qh r).observation.map Prod.fst = reduced cfg i qh r :=
  SuggestionStage.execute_offer _ _ _ _ _ _ _ _ _

structure Trace (k m n : ℕ) where
  history : History k
  transcript : QueryHistory k
  observed : Fin n → Option (Cell m × ℝ)

def trace {k m : ℕ} (cfg : Config k m) (h : History k) (qh : QueryHistory k) :
    (n : ℕ) → (Fin n → Agent k) → (Fin n → FourRanks) → Trace k m n
  | 0, _, _ => ⟨h, qh, Fin.elim0⟩
  | n + 1, roster, ranks =>
    let pre := trace cfg h qh n (Fin.init roster) (Fin.init ranks)
    let s := one cfg (roster (Fin.last n)) pre.history pre.transcript (ranks (Fin.last n))
    ⟨s.history, s.transcript, Fin.snoc pre.observed s.observation⟩

private theorem one_counts {k m : ℕ} (cfg : Config k m) (i : Agent k)
    (h : History k) (qh : QueryHistory k) (r : FourRanks) :
    let s := one cfg i h qh r
    s.transcript.1 ≤ qh.1 + 2 ∧ s.history.1 + qh.1 = h.1 + 4 + s.transcript.1 := by
  let c := choices cfg r
  change let s := (SuggestionStage.execute cfg.positive cfg.kind i cfg.grid cfg.policy cfg.eval
      (recordFour h r) qh c)
    s.transcript.1 ≤ qh.1 + 2 ∧ s.history.1 + qh.1 = h.1 + 4 + s.transcript.1
  by_cases ha : c.1
  · by_cases hb : c.2.1
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_left hb]
      change qh.1 + 2 ≤ qh.1 + 2 ∧ h.1 + 4 + 2 + qh.1 = h.1 + 4 + (qh.1 + 2)
      omega
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_right hb]
      change qh.1 + 1 ≤ qh.1 + 2 ∧ h.1 + 4 + 1 + qh.1 = h.1 + 4 + (qh.1 + 1)
      omega
  · simp only [SuggestionStage.execute, ite_eq_right ha]
    change qh.1 ≤ qh.1 + 2 ∧ h.1 + 4 + qh.1 = h.1 + 4 + qh.1
    omega

/-- Four draws per roster entry; no more than two RW calls per entry. -/
theorem trace_counts {k m n : ℕ} (cfg : Config k m) (h : History k) (qh : QueryHistory k)
    (roster : Fin n → Agent k) (ranks : Fin n → FourRanks) :
    let s := trace cfg h qh n roster ranks
    s.transcript.1 ≤ qh.1 + 2 * n ∧ s.history.1 + qh.1 = h.1 + 4 * n + s.transcript.1 := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    let pre := trace cfg h qh n (Fin.init roster) (Fin.init ranks)
    let s := one cfg (roster (Fin.last n)) pre.history pre.transcript (ranks (Fin.last n))
    have hp := ih (Fin.init roster) (Fin.init ranks)
    have hn := one_counts cfg (roster (Fin.last n)) pre.history pre.transcript (ranks (Fin.last n))
    change pre.transcript.1 ≤ qh.1 + 2 * n ∧
      pre.history.1 + qh.1 = h.1 + 4 * n + pre.transcript.1 at hp
    change s.transcript.1 ≤ pre.transcript.1 + 2 ∧
      s.history.1 + pre.transcript.1 = pre.history.1 + 4 + s.transcript.1 at hn
    change s.transcript.1 ≤ qh.1 + 2 * (n + 1) ∧
      s.history.1 + qh.1 = h.1 + 4 * (n + 1) + s.transcript.1
    constructor <;> omega

theorem trace_queryCap {k m n : ℕ} (cfg : Config k m) (h : History k) (qh : QueryHistory k)
    (roster : Fin n ↪ Agent k) (ranks : Fin n → FourRanks) :
    (trace cfg h qh n roster ranks).transcript.1 ≤ qh.1 + 2 * k := by
  have hn : n ≤ k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective roster roster.injective
  have hcap := (trace_counts cfg h qh roster ranks).1
  omega

/-- A real eval event, not a value inferred from the random cell identity. -/
def HasEval {k : ℕ} (h : History k) (q : EvalQuery k) (v : ℝ) : Prop :=
  ∃ t : Fin h.1, h.2 t = .inl (q, v)

private theorem HasEval.push {k : ℕ} {h : History k} {q : EvalQuery k} {v : ℝ}
    (hv : HasEval h q v) (e : Event k) : HasEval (h.push e) q v := by
  obtain ⟨t, ht⟩ := hv
  exact ⟨t.succ, by simpa [History.push] using ht⟩

private theorem one_preserves_eval {k m : ℕ} (cfg : Config k m) (i : Agent k)
    (h : History k) (qh : QueryHistory k) (r : FourRanks) (q : EvalQuery k) (v : ℝ)
    (hv : HasEval h q v) : HasEval (one cfg i h qh r).history q v := by
  have h4 : HasEval (recordFour h r) q v := .push (.push (.push (.push hv _) _) _) _
  let c := choices cfg r
  change HasEval (SuggestionStage.execute cfg.positive cfg.kind i cfg.grid cfg.policy cfg.eval
    (recordFour h r) qh c).history q v
  by_cases ha : c.1
  · by_cases hb : c.2.1
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_left hb]
      exact (h4.push _).push _
    · simp only [SuggestionStage.execute, ite_eq_left ha, ite_eq_right hb]
      exact h4.push _
  · simpa only [SuggestionStage.execute, ite_eq_right ha] using h4

theorem trace_recorded {k m n : ℕ} (cfg : Config k m) (h : History k) (qh : QueryHistory k)
    (roster : Fin n → Agent k) (ranks : Fin n → FourRanks) (a : Fin n) (j : Cell m) (v : ℝ)
    (hv : (trace cfg h qh n roster ranks).observed a = some (j, v)) :
    HasEval (trace cfg h qh n roster ranks).history
      (SuggestionStage.evalRequest cfg.grid (roster a) j) v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    revert hv
    refine Fin.lastCases ?_ (fun b => ?_) a
    · intro hv
      simp only [trace, Fin.snoc_last] at hv ⊢
      have hs := SuggestionStage.execute_recorded cfg.positive cfg.kind (roster (Fin.last n))
        cfg.grid cfg.policy cfg.eval _ _ _ j v hv
      exact hs.2.1
    · intro hv
      simp only [trace, Fin.snoc_castSucc] at hv ⊢
      exact one_preserves_eval cfg _ _ _ _ _ _ (ih (Fin.init roster) (Fin.init ranks) b hv)

/-- Suggestions are indexed by a frozen roster, not by raw draw occurrences. -/
def Suggested {k m n : ℕ} (roster : Fin n → Agent k) (out : Trace k m n)
    (i : Agent k) (j : Cell m) : Prop :=
  ∃ a : Fin n, roster a = i ∧ ∃ v, out.observed a = some (j, v)

theorem suggestions_disjoint {k m n : ℕ} (roster : Fin n ↪ Agent k) (out : Trace k m n)
    (i : Agent k) (j l : Cell m) (hj : Suggested roster out i j) (hl : Suggested roster out i l) :
    j = l := by
  obtain ⟨a, ha, v, hv⟩ := hj
  obtain ⟨b, hb, w, hw⟩ := hl
  have he := roster.injective (ha.trans hb.symm)
  subst b
  exact congrArg Prod.fst (Option.some.inj (hv.symm.trans hw))

theorem suggestion_unlisted {k m n : ℕ} (roster : Fin n → Agent k)
    (listed : Cell m → Finset (Agent k)) (hn : ∀ a j, roster a ∉ listed j)
    (out : Trace k m n) {i : Agent k} {j : Cell m} (hj : Suggested roster out i j) :
    ∀ l, i ∉ listed l := by
  obtain ⟨a, ha, _⟩ := hj
  exact ha ▸ hn a

private def five {k m : ℕ} (cfg : Config k m) (i : Agent k) (qh : QueryHistory k)
    (r : SuggestionStage.RawRanks) : Option (Cell m) :=
  SuggestionStage.offer cfg.positive cfg.kind i cfg.grid cfg.policy qh
    (SuggestionStage.decode m cfg.p cfg.s cfg.s_nonneg r)

private theorem measurable_five {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (i : Agent k) (qh : QueryHistory k) : Measurable (five cfg i qh) := by
  unfold five
  simpa only [SuggestionStage.run, SuggestionStage.execute_offer] using
    SuggestionStage.measurable_run_offer cfg.positive cfg.kind i cfg.grid cfg.policy cfg.eval
      History.empty qh cfg.p cfg.s cfg.s_nonneg

private theorem measurable_inflate : Measurable inflate := by
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))

theorem measurable_reduced {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (i : Agent k) (qh : QueryHistory k) : Measurable (reduced cfg i qh) :=
  (measurable_five cfg i qh).comp measurable_inflate

private theorem five_formula {k m : ℕ} (cfg : Config k m) (i : Agent k) (qh : QueryHistory k)
    (a b : Point) (w : GridStage.Ranks) (u : Point) :
    five cfg i qh (a, b, w, u) =
      if SuggestionStage.flip cfg.p a then
        if SuggestionStage.flip (CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg) b then
          some (GridCells.cellIndex cfg.grid
            (SuggestionStage.cutPoint cfg.positive cfg.kind i cfg.policy qh w))
        else some (UniformChoice.bin (m + 1) (Nat.succ_pos m) u)
      else none := by
  by_cases ha : SuggestionStage.flip cfg.p a <;>
    by_cases hb : SuggestionStage.flip (CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg) b <;>
    simp [five, SuggestionStage.offer, SuggestionStage.decode, SuggestionStage.selectCell,
      Prod.map, CellSampling.branch, ha, hb]

private theorem measurable_cutPoint {k m : ℕ} (cfg : Config k m) (i : Agent k)
    (qh : QueryHistory k) :
    Measurable (SuggestionStage.cutPoint cfg.positive cfg.kind i cfg.policy qh) := by
  have hm : Measurable (SuggestionStage.cutRequest cfg.positive cfg.kind i) := by
    cases cfg.kind
    · exact measurable_const.prodMk
        (measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd))
    · exact GridStage.measurable_request cfg.positive
  exact cfg.policy.measurable_reply.comp (measurable_const.prodMk hm)

/-- Reusing the mutually exclusive selector preserves the entire reduced law. -/
theorem four_reduced_map {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (i : Agent k) (qh : QueryHistory k) :
    fourLaw.map (reduced cfg i qh) = SuggestionStage.rawLaw.map (five cfg i qh) := by
  ext t ht
  have h4 := measurable_reduced cfg i qh ht
  have h5 := measurable_five cfg i qh ht
  rw [Measure.map_apply (measurable_reduced cfg i qh) ht,
    Measure.map_apply (measurable_five cfg i qh) ht, Measure.prod_apply h4, Measure.prod_apply h5]
  apply lintegral_congr
  intro a
  rw [Measure.prod_apply (measurable_prodMk_left h4),
    Measure.prod_apply (measurable_prodMk_left h5)]
  apply lintegral_congr
  intro b
  change GridStage.pairLaw ((fun w => reduced cfg i qh (a, b, w)) ⁻¹' t) =
    (GridStage.pairLaw.prod (volume : Measure Point))
      ((fun z => five cfg i qh (a, b, z.1, z.2)) ⁻¹' t)
  have hfour (w : GridStage.Ranks) :
      reduced cfg i qh (a, b, w) = five cfg i qh (a, b, w, w.1) := rfl
  simp only [hfour, five_formula]
  by_cases ha : SuggestionStage.flip cfg.p a
  · simp only [ite_eq_left ha]
    by_cases hb : SuggestionStage.flip (CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg) b
    · simp only [ite_eq_left hb]
      let f := GridCells.cellIndex cfg.grid ∘
        SuggestionStage.cutPoint cfg.positive cfg.kind i cfg.policy qh
      have hm : Measurable (some ∘ f) := (measurable_of_countable some).comp
        ((GridCells.measurable_cellIndex cfg.grid).comp (measurable_cutPoint cfg i qh))
      change GridStage.pairLaw ((some ∘ f) ⁻¹' t) =
        (GridStage.pairLaw.prod (volume : Measure Point)) (Prod.fst ⁻¹' ((some ∘ f) ⁻¹' t))
      rw [← Measure.map_apply measurable_fst (hm ht), measurePreserving_fst.map_eq]
    · simp only [ite_eq_right hb]
      let g := UniformChoice.bin (m + 1) (Nat.succ_pos m)
      have hm : Measurable (some ∘ g) := (measurable_of_countable some).comp
        (UniformChoice.measurable_bin _ _)
      change GridStage.pairLaw (Prod.fst ⁻¹' ((some ∘ g) ⁻¹' t)) =
        (GridStage.pairLaw.prod (volume : Measure Point)) (Prod.snd ⁻¹' ((some ∘ g) ⁻¹' t))
      rw [← Measure.map_apply measurable_fst (hm ht), measurePreserving_fst.map_eq,
        ← Measure.map_apply measurable_snd (hm ht), measurePreserving_snd.map_eq]
  · by_cases hn : (none : Option (Cell m)) ∈ t <;> simp [ha, hn]

/-- A canonical frozen-history marginal; its masses are the one-agent offer law. -/
def marginal {k m : ℕ} [MeasurableSpace (Option (Cell m))] (cfg : Config k m) (i : Agent k) :
    Measure (Option (Cell m)) := SuggestionStage.rawLaw.map (five cfg i QueryHistory.empty)

instance marginal_probability {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (i : Agent k) : IsProbabilityMeasure (marginal cfg i) := by
  unfold marginal
  infer_instance

private theorem five_law {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    [MeasurableSingletonClass (Option (Cell m))] (cfg : Config k m) (i : Agent k)
    (profile : Profile k) (hn : ∀ a, (profile a).total = 1)
    (hp : cfg.policy.Legal profile) (qh : QueryHistory k) :
    (SuggestionStage.rawLaw.map (five cfg i qh)) {none} = ENNReal.ofReal (1 - cfg.p.val) ∧
    ∀ j, (SuggestionStage.rawLaw.map (five cfg i qh)) {some j} =
      ENNReal.ofReal (cfg.p.val * (((SuggestionStage.targetLaw cfg.kind profile i).real
        (GridCells.ownedCell cfg.grid j) + cfg.s) / CellSampling.normalizer (m + 1) cfg.s)) := by
  simp only [Measure.map_apply (measurable_five cfg i qh) (measurableSet_singleton _),
    preimage, mem_singleton_iff, five]
  simpa only [SuggestionStage.run, SuggestionStage.execute_offer] using
    SuggestionStage.run_offer_law cfg.positive cfg.kind i cfg.grid profile hn cfg.policy hp
      cfg.eval History.empty qh cfg.p cfg.s cfg.s_nonneg

theorem reduced_map_eq_marginal {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    [MeasurableSingletonClass (Option (Cell m))] (cfg : Config k m) (i : Agent k)
    (profile : Profile k) (hn : ∀ a, (profile a).total = 1)
    (hp : cfg.policy.Legal profile) (qh : QueryHistory k) :
    fourLaw.map (reduced cfg i qh) = marginal cfg i := by
  rw [four_reduced_map, marginal]
  apply Measure.ext_of_singleton
  intro o
  rcases o with _ | j
  · exact (five_law cfg i profile hn hp qh).1.trans
      (five_law cfg i profile hn hp QueryHistory.empty).1.symm
  · exact ((five_law cfg i profile hn hp qh).2 j).trans
      ((five_law cfg i profile hn hp QueryHistory.empty).2 j).symm

theorem marginal_singletons {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    [MeasurableSingletonClass (Option (Cell m))] (cfg : Config k m) (i : Agent k)
    (profile : Profile k) (hn : ∀ a, (profile a).total = 1) (hp : cfg.policy.Legal profile) :
    marginal cfg i {none} = ENNReal.ofReal (1 - cfg.p.val) ∧
    ∀ j, marginal cfg i {some j} = ENNReal.ofReal
      (cfg.p.val * (((SuggestionStage.targetLaw cfg.kind profile i).real
        (GridCells.ownedCell cfg.grid j) + cfg.s) / CellSampling.normalizer (m + 1) cfg.s)) :=
  five_law cfg i profile hn hp QueryHistory.empty

def outcomes {k m n : ℕ} (cfg : Config k m) (h : History k) (qh : QueryHistory k)
    (roster : Fin n → Agent k) (ranks : Fin n → FourRanks) (a : Fin n) : Option (Cell m) :=
  ((trace cfg h qh n roster ranks).observed a).map Prod.fst

private def peel {X : Type*} [MeasurableSpace X] (n : ℕ) :
    (Fin (n + 1) → X) ≃ᵐ (Fin n → X) × X :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n)).trans MeasurableEquiv.prodComm

@[simp] private theorem peel_apply {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) : peel n x = (Fin.init x, x (Fin.last n)) := by
  simp [peel, MeasurableEquiv.prodComm]

private theorem peel_preserving {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure X) [∀ a, SigmaFinite (μ a)] :
    MeasurePreserving (peel n) (Measure.pi μ)
      ((Measure.pi fun i : Fin n => μ i.castSucc).prod (μ (Fin.last n))) := by
  have h := (Measure.measurePreserving_swap (μ := μ (Fin.last n))
    (ν := Measure.pi fun j => μ ((Fin.last n).succAbove j))).comp
      (measurePreserving_piFinSuccAbove μ (Fin.last n))
  change MeasurePreserving (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last n))
    (Measure.pi μ) _
  simpa only [Fin.succAbove_last] using h

/-- Joint measurability of the next reduced observation on bounded prefixes. -/
def MeasurableSections {k m n : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (h : History k) (qh : QueryHistory k) (roster : Fin n → Agent k) : Prop :=
  ∀ j (hj : j < n), Measurable (fun z : (Fin j → FourRanks) × FourRanks =>
    reduced cfg (roster ⟨j, hj⟩)
      (trace cfg h qh j (fun a => roster ⟨a.val, a.isLt.trans hj⟩) z.1).transcript z.2)

/-- Conditional on the frozen grid, roster and initial histories, the output
law is the product of the agent-specific marginals. The raw cut replies need
not be independent. -/
theorem outcomes_preserving_of_sections {k m n : ℕ} [MeasurableSpace (Option (Cell m))]
    [MeasurableSingletonClass (Option (Cell m))] (cfg : Config k m) (profile : Profile k)
    (hn : ∀ a, (profile a).total = 1) (hp : cfg.policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (roster : Fin n → Agent k)
    (hm : MeasurableSections cfg h qh roster) :
    MeasurePreserving (outcomes cfg h qh roster) (Measure.pi fun _ : Fin n => fourLaw)
      (Measure.pi fun a : Fin n => marginal cfg (roster a)) := by
  induction n with
  | zero =>
    have hf : Measurable (outcomes cfg h qh roster) := measurable_pi_iff.mpr fun a => Fin.elim0 a
    refine ⟨hf, ?_⟩
    rw [Measure.pi_of_empty, Measure.map_dirac' hf, Measure.pi_of_empty]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let pre := Fin.init roster
    let next (z : (Fin n → FourRanks) × FourRanks) := reduced cfg (roster (Fin.last n))
      (trace cfg h qh n pre z.1).transcript z.2
    let joint (z : (Fin n → FourRanks) × FourRanks) := (outcomes cfg h qh pre z.1, next z)
    have hpast := ih pre (fun j hj => hm j (Nat.lt_succ_of_lt hj))
    have hnext : Measurable next := hm n (Nat.lt_succ_self n)
    have hjoint : Measurable joint := (hpast.measurable.comp measurable_fst).prodMk hnext
    let pout := peel (X := Option (Cell m)) n
    let pin := peel (X := FourRanks) n
    have hcomp : pout ∘ outcomes cfg h qh roster = joint ∘ pin := by
      funext r
      change peel n (outcomes cfg h qh roster r) = joint (peel n r)
      rw [peel_apply, peel_apply]
      apply Prod.ext
      · funext a
        simp [joint, outcomes, trace, pre, Fin.init]
      · simp [joint, next, outcomes, trace, pre, one_reduced]
    have hfun : outcomes cfg h qh roster = pout.symm ∘ joint ∘ pin := by
      funext r
      exact (pout.eq_symm_apply).mpr (congrFun hcomp r)
    have hmeas : Measurable (outcomes cfg h qh roster) := by
      rw [hfun]
      exact pout.symm.measurable.comp (hjoint.comp pin.measurable)
    refine ⟨hmeas, ?_⟩
    apply pout.map_measurableEquiv_injective
    rw [Measure.map_map pout.measurable hmeas, hcomp, ← Measure.map_map hjoint pin.measurable,
      (peel_preserving (fun _ : Fin (n + 1) => fourLaw)).map_eq,
      (peel_preserving (fun a : Fin (n + 1) => marginal cfg (roster a))).map_eq]
    have hstep := GridIID.map_joint_of_section_law (Measure.pi fun _ : Fin n => fourLaw)
      fourLaw (marginal cfg (roster (Fin.last n))) (outcomes cfg h qh pre) next
      hpast.measurable hnext (Filter.Eventually.of_forall fun r =>
        reduced_map_eq_marginal cfg _ profile hn hp (trace cfg h qh n pre r).transcript)
    change _ = (Measure.pi fun a : Fin n => marginal cfg (pre a)).prod _
    exact hstep.trans (congrArg (fun μ : Measure (Fin n → Option (Cell m)) =>
      μ.prod (marginal cfg (roster (Fin.last n)))) hpast.map_eq)

private theorem sigmaEntry {E : Type*} [MeasurableSpace E] (n : ℕ) :
    MeasurableEmbedding (@Sigma.mk ℕ (fun j => Fin j → E) n) := by
  classical
  let mk := @Sigma.mk ℕ (fun j => Fin j → E)
  have hi : Function.Injective (mk n) := fun _ _ h => by simpa [mk] using h
  refine ⟨hi, Measurable.of_le_map (iInf_le
    (fun j => (inferInstance : MeasurableSpace (Fin j → E)).map (mk j)) n), ?_⟩
  intro s hs
  change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (Fin j → E)).map (mk j)] (mk n '' s)
  refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
  change MeasurableSet (mk j ⁻¹' (mk n '' s))
  by_cases hj : j = n
  · subst j
    simpa only [hi.preimage_image] using hs
  · have h0 : mk j ⁻¹' (mk n '' s) = ∅ := by
      ext x
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨y, _, h⟩
      exact hj (congrArg Sigma.fst h).symm
    rw [h0]
    exact MeasurableSet.empty

private theorem measurable_transcriptPush {k : ℕ} :
    Measurable (fun z : QueryHistory k × QueryEvent k => z.1.push z.2) := by
  let e (j : ℕ) := Prod.map (@Sigma.mk ℕ (fun i => Fin i → QueryEvent k) j) (@id (QueryEvent k))
  have he (j : ℕ) : MeasurableEmbedding (e j) := (sigmaEntry j).prodMap MeasurableEmbedding.id
  let f := fun z : QueryHistory k × QueryEvent k => z.1.push z.2
  have hf (j : ℕ) : Measurable (f ∘ e j) := by
    change Measurable (fun z : (Fin j → QueryEvent k) × QueryEvent k =>
      (⟨j + 1, Fin.cons z.2 z.1⟩ : QueryHistory k))
    apply (sigmaEntry (j + 1)).measurable.comp
    apply measurable_pi_iff.mpr
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [Fin.cons_zero] using
        (measurable_snd : Measurable (Prod.snd : (Fin j → QueryEvent k) × QueryEvent k → _))
    · simpa only [Fin.cons_succ, Function.comp_def] using
        (measurable_pi_apply (X := fun _ : Fin j => QueryEvent k) b).comp measurable_fst
  intro s hs
  have heq : f ⁻¹' s = ⋃ j, e j '' ((f ∘ e j) ⁻¹' s) := by
    ext ⟨⟨j, a⟩, b⟩
    simp only [mem_preimage, mem_iUnion, mem_image, Function.comp_apply]
    exact ⟨fun h => ⟨j, (a, b), h, rfl⟩, fun ⟨_, _, hz, h⟩ => h ▸ hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (he j).measurableSet_image.2 (hf j hs)

private theorem measurable_choices {k m : ℕ} (cfg : Config k m) : Measurable (choices cfg) :=
  (SuggestionStage.measurable_decode m cfg.p cfg.s cfg.s_nonneg).comp measurable_inflate

private theorem measurable_cutRequest {k m : ℕ} (cfg : Config k m) (i : Agent k) :
    Measurable (SuggestionStage.cutRequest cfg.positive cfg.kind i) := by
  cases cfg.kind
  · exact measurable_const.prodMk
      (measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd))
  · exact GridStage.measurable_request cfg.positive

private theorem measurable_reduced_joint {k m : ℕ} [MeasurableSpace (Option (Cell m))]
    (cfg : Config k m) (i : Agent k) :
    Measurable (fun z : QueryHistory k × FourRanks => reduced cfg i z.1 z.2) := by
  let c := fun z : QueryHistory k × FourRanks => choices cfg z.2
  have hc : Measurable c := (measurable_choices cfg).comp measurable_snd
  have ha : MeasurableSet {z | (c z).1 = true} :=
    (measurable_fst.comp hc) (measurableSet_singleton true)
  have hb : MeasurableSet {z | (c z).2.1 = true} :=
    (measurable_fst.comp (measurable_snd.comp hc)) (measurableSet_singleton true)
  have hr := measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc))
  have hu := measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))
  have hy := cfg.policy.measurable_reply.comp (measurable_fst.prodMk
    ((measurable_cutRequest cfg i).comp hr))
  have hcell : Measurable (fun z => if (c z).2.1 then
      GridCells.cellIndex cfg.grid (cfg.policy.reply
        (z.1, SuggestionStage.cutRequest cfg.positive cfg.kind i (c z).2.2.1))
      else (c z).2.2.2) :=
    ((GridCells.measurable_cellIndex cfg.grid).comp hy).ite hb hu
  exact ((measurable_of_countable some).comp hcell).ite ha measurable_const

private theorem measurable_one_transcript {Ω : Type*} [MeasurableSpace Ω] {k m : ℕ}
    (cfg : Config k m) (he : Measurable cfg.eval) (i : Agent k)
    (h : Ω → History k) {qh : Ω → QueryHistory k} {r : Ω → FourRanks}
    (hq : Measurable qh) (hr : Measurable r) :
    Measurable (fun z => (one cfg i (h z) (qh z) (r z)).transcript) := by
  let c := choices cfg ∘ r
  have hc : Measurable c := (measurable_choices cfg).comp hr
  let rq (z : Ω) := SuggestionStage.cutRequest cfg.positive cfg.kind i (c z).2.2.1
  have hrq : Measurable rq := (measurable_cutRequest cfg i).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hc)))
  let y (z : Ω) := cfg.policy.reply (qh z, rq z)
  have hy : Measurable y := cfg.policy.measurable_reply.comp (hq.prodMk hrq)
  let cutT (z : Ω) := (qh z).push (.inr (rq z, y z))
  have hCutT : Measurable cutT := measurable_transcriptPush.comp
    (hq.prodMk (measurable_inr.comp (hrq.prodMk hy)))
  let emit (z : QueryHistory k × Cell m) :=
    let q := SuggestionStage.evalRequest cfg.grid i z.2
    z.1.push (.inl (q, cfg.eval q))
  have hEmit : Measurable emit := by
    have hreq := (measurable_of_countable (SuggestionStage.evalRequest cfg.grid i)).comp
      (measurable_snd : Measurable (Prod.snd : QueryHistory k × Cell m → Cell m))
    exact measurable_transcriptPush.comp (measurable_fst.prodMk
      (measurable_inl.comp (hreq.prodMk (he.comp hreq))))
  have ha : MeasurableSet {z | (c z).1 = true} :=
    (measurable_fst.comp hc) (measurableSet_singleton true)
  have hb : MeasurableSet {z | (c z).2.1 = true} :=
    (measurable_fst.comp (measurable_snd.comp hc)) (measurableSet_singleton true)
  have hcut : Measurable (fun z => emit (cutT z, GridCells.cellIndex cfg.grid (y z))) :=
    hEmit.comp (hCutT.prodMk ((GridCells.measurable_cellIndex cfg.grid).comp hy))
  have huni : Measurable (fun z => emit (qh z, (c z).2.2.2)) :=
    hEmit.comp (hq.prodMk (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc))))
  have hf : Measurable (fun z => if (c z).1 then
      if (c z).2.1 then emit (cutT z, GridCells.cellIndex cfg.grid (y z))
      else emit (qh z, (c z).2.2.2) else qh z) := (hcut.ite hb huni).ite ha hq
  convert hf using 1
  funext z
  have hc' : c z = choices cfg (r z) := rfl
  by_cases h₁ : (c z).1 <;> by_cases h₂ : (c z).2.1 <;>
    simp [one, SuggestionStage.execute, ← hc', h₁, h₂, emit, cutT, rq, y,
      SuggestionStage.cutPoint] <;> rfl

theorem measurable_trace_transcript {k m n : ℕ} (cfg : Config k m) (he : Measurable cfg.eval)
    (h : History k) (qh : QueryHistory k) (roster : Fin n → Agent k) :
    Measurable (fun r : Fin n → FourRanks => (trace cfg h qh n roster r).transcript) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hinit : Measurable (Fin.init : (Fin (n + 1) → FourRanks) → Fin n → FourRanks) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc
    exact measurable_one_transcript cfg he (roster (Fin.last n)) _
      ((ih (Fin.init roster)).comp hinit) (measurable_pi_apply (Fin.last n))

/-- The whole reduced observation vector has a product law, despite adaptive legal replies. -/
theorem outcomes_preserving {k m n : ℕ} [MeasurableSpace (Option (Cell m))]
    [MeasurableSingletonClass (Option (Cell m))] (cfg : Config k m) (he : Measurable cfg.eval)
    (profile : Profile k) (hn : ∀ a, (profile a).total = 1) (hp : cfg.policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (roster : Fin n → Agent k) :
    MeasurePreserving (outcomes cfg h qh roster) (Measure.pi fun _ : Fin n => fourLaw)
      (Measure.pi fun a : Fin n => marginal cfg (roster a)) := by
  apply outcomes_preserving_of_sections cfg profile hn hp h qh roster
  intro j hj
  exact (measurable_reduced_joint cfg _).comp
    (((measurable_trace_transcript cfg he h qh (fun a : Fin j =>
      roster ⟨a.val, a.isLt.trans hj⟩)).comp measurable_fst).prodMk measurable_snd)

end RandomizedProportionalCake.Upper.SuggestionSweep
