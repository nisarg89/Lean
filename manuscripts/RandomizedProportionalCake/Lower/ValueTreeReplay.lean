import RandomizedProportionalCake.Lower.ValueTreeAdversary
import FairDivision.Cake.Protocol.TranscriptExtension

/-! Replay raw deterministic queries against a family of partial ternary value trees. -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.ValueTreeReplay

open FairDivision.Cake

open ValueTree MeasureTheory Set TranscriptExtension
open scoped BigOperators

structure Ledger (P : Parameters) (n : ℕ) where
  trees : Agent n → Partial P
  counts : Agent n → ℕ
  heavyBound : ∀ i, (trees i).HeavyBound (counts i)

variable {P : Parameters} {n : ℕ}

def Ledger.total (L : Ledger P n) : ℕ := ∑ i, L.counts i

def Ledger.Refines (L L' : Ledger P n) : Prop := ∀ i, (L.trees i).Refines (L'.trees i)

structure Realization (kind : Kind) (A : Partial P) where
  selector : Selector
  cdf : Point ≃o Point
  agrees : A.Agrees selector
  fits : FitsCDF P selector cdf
  goods : CakeMeasure
  burnt : CakeMeasure
  uses : UsesCDF cdf goods burnt
  goodsTotal : goods.total = 1
  burntTotal : burnt.total = 1
  evals : ∀ a b : Point, a ≤ b →
    goods.eval a b = (cdf b).val - (cdf a).val ∧ burnt.eval a b = (cdf.symm b).val - (cdf.symm a).val
  dual : ∀ S : Set Point, MeasurableSet S →
    MeasurableSet (cdf.symm '' S) ∧ goods.measure.real (cdf.symm '' S) = (volume : Measure Point).real S ∧
    burnt.measure.real S = (volume : Measure Point).real (cdf.symm '' S)

abbrev Completion (kind : Kind) (L : Ledger P n) := (i : Agent n) → Realization kind (L.trees i)

def Realization.measure {kind : Kind} {A : Partial P} (R : Realization kind A) : CakeMeasure :=
  match kind with | .cake => R.goods | .burntCake => R.burnt

def Realization.rank {kind : Kind} {A : Partial P} (R : Realization kind A) : Point ≃o Point :=
  match kind with | .cake => R.cdf | .burntCake => R.cdf.symm

def Completion.profile {kind : Kind} {L : Ledger P n} (C : Completion kind L) : Profile n :=
  fun i => (C i).measure

def rankProbe (kind : Kind) (x : Point) : Probe :=
  match kind with | .cake => .prefix x | .burntCake => .inverse x

def inverseRankProbe (kind : Kind) (y : Point) : Probe :=
  match kind with | .cake => .inverse y | .burntCake => .prefix y

theorem Ledger.Refines.refl (L : Ledger P n) : L.Refines L :=
  fun i => Partial.Refines.refl (L.trees i)

theorem Ledger.Refines.trans {A B C : Ledger P n} (hAB : A.Refines B) (hBC : B.Refines C) :
    A.Refines C := fun i => (hAB i).trans (hBC i)

theorem Ledger.empty (P : Parameters) (n : ℕ) : ∃ L : Ledger P n, L.total = 0 := by
  obtain ⟨A, _, hA⟩ := emptyPartial P
  exact ⟨⟨fun _ => A, fun _ => 0, fun _ => hA⟩, by simp [Ledger.total]⟩

theorem Completion.exists (kind : Kind) (L : Ledger P n) : Nonempty (Completion kind L) := by
  have arg (i : Agent n) : Nonempty (Realization kind (L.trees i)) := by
    obtain ⟨T, hT⟩ := completeSelector (L.trees i)
    obtain ⟨F, hF⟩ := cdfExists P T
    obtain ⟨goods, burnt, hμ, hG, hB, hEval, hDual⟩ := measurePair hF
    exact ⟨⟨T, F, hT, hF, goods, burnt, hμ, hG, hB, hEval, hDual⟩⟩
  exact ⟨fun i => Classical.choice (arg i)⟩

def Completion.weaken {kind : Kind} {A B : Ledger P n} (C : Completion kind B)
    (h : A.Refines B) : Completion kind A := fun i => by
  exact {C i with agrees := (h i).agrees (C i).agrees}

@[simp] theorem Completion.weaken_profile {kind : Kind} {A B : Ledger P n}
    (C : Completion kind B) (h : A.Refines B) : (C.weaken h).profile = C.profile := by
  cases kind <;> rfl

@[simp] theorem Completion.weaken_rank {kind : Kind} {A B : Ledger P n}
    (C : Completion kind B) (h : A.Refines B) (i : Agent n) :
    (C.weaken h i).rank = (C i).rank := by cases kind <;> rfl

theorem Realization.eval {kind : Kind} {A : Partial P} (R : Realization kind A) (a b : Point)
    (hab : a ≤ b) : R.measure.eval a b = (R.rank b).val - (R.rank a).val := by
  cases kind
  · exact (R.evals a b hab).1
  · exact (R.evals a b hab).2

theorem Realization.total {kind : Kind} {A : Partial P} (R : Realization kind A) :
    R.measure.total = 1 := by
  cases kind
  · exact R.goodsTotal
  · exact R.burntTotal

theorem rankProbe_answer {kind : Kind} {A : Partial P} (R : Realization kind A) {x a : Point}
    (h : Probe.Answered R.cdf (rankProbe kind x) a) : R.rank x = a := by cases kind <;> exact h

theorem inverseRankProbe_answer {kind : Kind} {A : Partial P} (R : Realization kind A) {y a : Point}
    (h : Probe.Answered R.cdf (inverseRankProbe kind y) a) : R.rank.symm y = a := by
  cases kind <;> exact h

/-- One charged probe extends one agent's tree and permanently fixes a reply and an exposed leaf. -/
theorem Ledger.probe (A : Ledger P n) (i : Agent n) (ask : Probe) :
    ∃ (B : Ledger P n) (leaf : Path) (answer : Point),
      A.Refines B ∧ B.total = A.total + 1 ∧ (B.trees i).Exposed leaf ∧
        ask.physicalEnd answer ∈ physicalCell leaf ∧
        ∀ (kind : Kind) (C : Completion kind B), ask.Answered (C i).cdf answer := by
  obtain ⟨B', leaf, answer, hpath, hphys, hreply⟩ := answerProbe (A.trees i) ask
  let B : Ledger P n := {
    trees := Function.update A.trees i B'
    counts := fun j => A.counts j + if j = i then 1 else 0
    heavyBound := by
      intro j q hq
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self, eq_self, ite_true] using
          (newHeavyBound hpath q hq).trans (Nat.add_le_add_right (A.heavyBound i q hq) 1)
      · simpa only [Function.update_of_ne hj, ite_eq_right hj, add_zero] using A.heavyBound j q hq }
  have href : A.Refines B := by
    intro j
    by_cases hj : j = i
    · subst j
      change (A.trees i).Refines (Function.update A.trees i B' i)
      rw [Function.update_self]
      exact hpath.1
    · change (A.trees j).Refines (Function.update A.trees i B' j)
      rw [Function.update_of_ne hj]
      exact Partial.Refines.refl _
  have hcost : B.total = A.total + 1 := by
    simp [B, Ledger.total, Finset.sum_add_distrib]
  have hB : B.trees i = B' := Function.update_self i B' A.trees
  refine ⟨B, leaf, answer, href, hcost, hB ▸ hpath.2.1, hphys, fun kind C => ?_⟩
  exact hreply (C i).selector (C i).cdf (hB ▸ (C i).agrees) (C i).fits

structure RawState (kind : Kind) (p : Protocol n) (P : Parameters) where
  ledger : Ledger P n
  events : List (QueryEvent n)
  follows : Follows p events
  compatible : ∀ C : Completion kind ledger, Compatible C.profile events
  charge : ledger.total ≤ 2 * events.length

def UniversallyLegal (p : Protocol n) : Prop :=
  ∀ profile policy, policy.Legal profile → p.Legal profile policy

theorem RawState.next_legal {kind : Kind} {p : Protocol n} (S : RawState kind p P)
    (hp : UniversallyLegal p) (C : Completion kind S.ledger) :
    match p.next (observedProtocolHistory S.events) with
    | .inl (.inl req) => req.2.1 ≤ req.2.2
    | .inl (.inr req) => req.Feasible C.profile
    | .inr _ => True := by
  obtain ⟨policy, hlegal, _, hreplay⟩ := exists_replay_policy p C.profile S.events S.follows
    (S.compatible C)
  have ht := hreplay deterministicSeed S.events.length le_rfl
  rw [List.take_length] at ht
  exact (hp C.profile policy hlegal) _ _ _ _ _ ht

private theorem append_event {kind : Kind} {p : Protocol n} (S : RawState kind p P)
    (L : Ledger P n) (e : QueryEvent n)
    (hRef : S.ledger.Refines L) (hcost : L.total ≤ S.ledger.total + 2)
    (he : p.next (observedProtocolHistory S.events) = nextQueryStep e)
    (hvalid : ∀ C : Completion kind L, EventCompatible C.profile e) :
    ∃ S' : RawState kind p P, S'.events = S.events ++ [e] := by
  refine ⟨⟨L, S.events ++ [e], follows_append_event p _ e S.follows he, ?_, ?_⟩, rfl⟩
  · intro C entry hentry
    simp only [List.mem_append, List.mem_singleton] at hentry
    rcases hentry with h | rfl
    · simpa only [Completion.weaken_profile] using S.compatible (C.weaken hRef) entry h
    · exact hvalid C
  · simp only [List.length_append, List.length_singleton]
    have h := S.charge
    omega

private theorem advance_eval {kind : Kind} {p : Protocol n} (S : RawState kind p P)
    (hp : UniversallyLegal p) (req : EvalQuery n)
    (hstep : p.next (observedProtocolHistory S.events) = .inl (.inl req)) :
    ∃ S' : RawState kind p P, S'.events.length = S.events.length + 1 := by
  obtain ⟨C⟩ := Completion.exists kind S.ledger
  have hle := S.next_legal hp C
  rw [hstep] at hle
  obtain ⟨L₁, _, a, hR₁, hcost₁, _, _, hA⟩ := S.ledger.probe req.1 (rankProbe kind req.2.1)
  obtain ⟨L₂, _, b, hR₂, hcost₂, _, _, hB⟩ := L₁.probe req.1 (rankProbe kind req.2.2)
  have hV (C' : Completion kind L₂) : EventCompatible C'.profile (.inl (req, b.val - a.val)) := by
    have ha : (C' req.1).rank req.2.1 = a := by
      simpa only [Completion.weaken_rank] using
        rankProbe_answer (C'.weaken hR₂ req.1) (hA kind (C'.weaken hR₂))
    have hb := rankProbe_answer (C' req.1) (hB kind C')
    refine ⟨hle, ?_⟩
    change (C' req.1).measure.eval req.2.1 req.2.2 = _
    rw [(C' req.1).eval _ _ hle, ha, hb]
  obtain ⟨S', hs⟩ := append_event S L₂ (.inl (req, b.val - a.val)) (hR₁.trans hR₂)
    (by omega) hstep hV
  exact ⟨S', by simp [hs]⟩

private theorem rank_one {kind : Kind} {A : Partial P} (R : Realization kind A) :
    R.rank 1 = 1 := by
  obtain ⟨x, hx⟩ := R.rank.surjective (1 : Point)
  apply le_antisymm le_top
  calc
    (1 : Point) = R.rank x := hx.symm
    _ ≤ R.rank 1 := R.rank.monotone le_top

private theorem advance_cut {kind : Kind} {p : Protocol n} (S : RawState kind p P)
    (hp : UniversallyLegal p) (req : CutQuery n)
    (hstep : p.next (observedProtocolHistory S.events) = .inl (.inr req)) :
    ∃ S' : RawState kind p P, S'.events.length = S.events.length + 1 := by
  obtain ⟨L₁, _, a, hR₁, hcost₁, _, _, hA⟩ := S.ledger.probe req.1 (rankProbe kind req.2.1)
  obtain ⟨C₁⟩ := Completion.exists kind L₁
  have hvalid := S.next_legal hp (C₁.weaken hR₁)
  simp only [hstep, Completion.weaken_profile] at hvalid
  change 0 ≤ req.2.2 ∧ req.2.2 ≤ (C₁ req.1).measure.eval req.2.1 1 at hvalid
  have ha₁ := rankProbe_answer (C₁ req.1) (hA kind C₁)
  rw [(C₁ req.1).eval _ _ (show req.2.1 ≤ 1 from le_top), rank_one, ha₁] at hvalid
  have hupper : req.2.2 ≤ 1 - a.val := hvalid.2
  let target : Point := ⟨a.val + req.2.2, add_nonneg a.property.1 hvalid.1, by linarith only [hupper]⟩
  obtain ⟨L₂, _, y, hR₂, hcost₂, _, _, hY⟩ := L₁.probe req.1 (inverseRankProbe kind target)
  have hV (C' : Completion kind L₂) : EventCompatible C'.profile (.inr (req, y)) := by
    have ha : (C' req.1).rank req.2.1 = a := by
      simpa only [Completion.weaken_rank] using
        rankProbe_answer (C'.weaken hR₂ req.1) (hA kind (C'.weaken hR₂))
    have hyInv := inverseRankProbe_answer (C' req.1) (hY kind C')
    have hy : (C' req.1).rank y = target := by
      rw [← hyInv, OrderIso.apply_symm_apply]
    have hxy : req.2.1 ≤ y := by
      apply (C' req.1).rank.le_iff_le.mp
      rw [ha, hy]
      exact le_add_of_nonneg_right hvalid.1
    refine ⟨hxy, ?_⟩
    change (C' req.1).measure.eval req.2.1 y = req.2.2
    rw [(C' req.1).eval _ _ hxy, ha, hy]
    change a.val + req.2.2 - a.val = req.2.2
    ring
  obtain ⟨S', hs⟩ := append_event S L₂ (.inr (req, y)) (hR₁.trans hR₂) (by omega) hstep hV
  exact ⟨S', by simp [hs]⟩

/-- Stop at a return or attain the requested number of physical queries. -/
theorem raw_prefix (kind : Kind) (p : Protocol n) (P : Parameters) (hdet : IsDeterministic p)
    (hp : UniversallyLegal p) (m : ℕ) : ∃ S : RawState kind p P,
      S.events.length = m ∨ ∃ D : Division n, p.next (observedProtocolHistory S.events) = .inr (.inr D) := by
  induction m with
  | zero =>
    obtain ⟨L, hL⟩ := Ledger.empty P n
    refine ⟨⟨L, [], ?_, ?_, by simp [hL]⟩, Or.inl rfl⟩
    · intro k hk
      exact (Nat.not_lt_zero _ hk).elim
    · intro C e he
      simp at he
  | succ m ih =>
    obtain ⟨S, hlen | hret⟩ := ih
    · cases he : p.next (observedProtocolHistory S.events) with
      | inl query =>
        cases query with
        | inl req =>
          obtain ⟨S', h⟩ := advance_eval S hp req he
          exact ⟨S', Or.inl (by simpa [hlen] using h)⟩
        | inr req =>
          obtain ⟨S', h⟩ := advance_cut S hp req he
          exact ⟨S', Or.inl (by simpa [hlen] using h)⟩
      | inr step =>
        cases step with
        | inl draw => cases draw; exact (hdet _ he).elim
        | inr D => exact ⟨S, Or.inr ⟨D, he⟩⟩
    · exact ⟨S, Or.inr hret⟩

end RandomizedProportionalCake.ValueTreeReplay
