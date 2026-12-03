import CutEvalTradeoff.DeterministicReplay
import FairDivision.Cake.Algorithms.OutputCompression

/-! Transfer a valid output to the cells determined by its transcript. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Lower

open FairDivision.Cake MeasureTheory Set
open scoped ENNReal

open OutputCompression

variable {n : ℕ}

/-- Validity of each recorded evaluation or successful cut on a profile. -/
abbrev TraceCompatible (profile : NormalizedProfile n) (h : DetHistory n) : Prop :=
  RobertsonWebb.Legal profile h

private theorem compatible_detEvents {profile : NormalizedProfile n} {h : DetHistory n}
    (valid : TraceCompatible profile h) : TranscriptExtension.Compatible (cakeProfile profile) (detEvents h) := by
  intro e he
  unfold detEvents at he
  obtain ⟨⟨q, r⟩, hmem, hr⟩ := List.mem_filterMap.mp he
  have hv := valid ⟨q, r⟩ hmem
  cases q with
  | eval i a b hab =>
    change some (.inl ((i, a, b), r)) = some e at hr
    cases hr
    change r = (profile i).value a b at hv
    rw [Valuation.value_coe_eq_eval] at hv
    exact ⟨hab, hv.symm⟩
  | cut i a amount =>
    cases r with
    | none =>
      change none = some e at hr
      contradiction
    | some b =>
      change some (.inr ((i, a, amount), b)) = some e at hr
      cases hr
      change a ≤ b ∧ (profile i).value a b = amount at hv
      rw [Valuation.value_coe_eq_eval] at hv
      exact hv

private theorem trace_of_compatible_detEvents {profile : NormalizedProfile n} {h : DetHistory n}
    (success : SuccessfulHistory h) (valid : TranscriptExtension.Compatible (cakeProfile profile) (detEvents h)) :
    TraceCompatible profile h := by
  rintro ⟨q, r⟩ hmem
  cases q with
  | eval i a b hab =>
    have he : Sum.inl ((i, a, b), r) ∈ detEvents h :=
      List.mem_filterMap.mpr ⟨⟨.eval i a b hab, r⟩, hmem, rfl⟩
    have hv := (valid _ he).2
    change r = (profile i).value a b
    rw [Valuation.value_coe_eq_eval]
    exact hv.symm
  | cut i a amount =>
    cases r with
    | none => exact (success i a amount hmem).elim
    | some b =>
      have he : Sum.inr ((i, a, amount), b) ∈ detEvents h :=
        List.mem_filterMap.mpr ⟨⟨.cut i a amount, some b⟩, hmem, rfl⟩
      have hv := valid _ he
      change a ≤ b ∧ (profile i).value a b = amount
      rw [Valuation.value_coe_eq_eval]
      exact hv

private def normalizedSpread {events : List (QueryEvent n)} {cells : QueryCells events}
    {D : Division n} {fallback : Agent n} (plan : CompressionPlan cells D fallback)
    (profile : NormalizedProfile n) : NormalizedProfile n :=
  normalizedProfileOf (spreadProfile plan (cakeProfile profile)) (fun i => by
    rw [spreadProfile_total]
    change ((profile i).toCakeMeasure.measure univ).toReal = 1
    rw [(profile i).normalized, ENNReal.toReal_one])

private theorem normalizedSpread_similar {events : List (QueryEvent n)}
    {cells : QueryCells events} {D : Division n} {fallback : Agent n}
    (plan : CompressionPlan cells D fallback) (profile : NormalizedProfile n) {K : ℝ}
    (hK : 0 ≤ K) (hsim : KSimilar K Finset.univ profile) :
    KSimilar K Finset.univ (normalizedSpread plan profile) := by
  intro i hi j hj S _
  let A := spreadMeasure plan (cakeProfile profile i)
  let B := spreadMeasure plan (cakeProfile profile j)
  change (A S).toReal ≤ K * (B S).toReal
  have hle : A S ≤ ENNReal.ofReal K * B S := by
    unfold A B spreadMeasure
    rw [Measure.finsetSum_apply, Measure.finsetSum_apply, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    change UniformInterval.uniformMass _ _
      ((cakeProfile profile i).measure.real (cells.interval k).points) S ≤
      ENNReal.ofReal K * UniformInterval.uniformMass _ _
        ((cakeProfile profile j).measure.real (cells.interval k).points) S
    dsimp only [UniformInterval.uniformMass, Measure.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    gcongr 1
    rw [← ENNReal.ofReal_mul hK, ← mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (hsim i hi j hj _ (DivisionGeometry.measurableSet_interval _))
      (sub_nonneg.mpr (plan.within k).2.1.le)
  haveI : IsFiniteMeasure B := (spreadMeasure_regular plan (cakeProfile profile j)).1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top B S)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at hr

private theorem exists_compressed_division_of_closed (hn : 0 < n)
    (p : DetProtocol n) (domain : NormalizedProfile n → Prop)
    (kind : Kind) (ε : ℝ) (h : DetHistory n) (D : Division n)
    (hreturn : p h = .inr D) (hfollows : DetFollows p h) (hSuccess : SuccessfulHistory h)
    (hcompatible : ∃ profile, domain profile ∧ TraceCompatible profile h)
    (hclosed : ∀ {events : List (QueryEvent n)} {cells : QueryCells events}
      {fallback : Agent n} (plan : CompressionPlan cells D fallback) (profile : NormalizedProfile n),
      domain profile → domain (normalizedSpread plan profile))
    (hsolves : DetSolves p domain kind ε (fun _ _ => True)) :
    ∃ D' : Division n, D'.Complete ∧ D'.1 ≤ 2 * h.length + 1 ∧
      ∀ profile, domain profile → TraceCompatible profile h →
        ApproxProportional ε D' kind profile := by
  obtain ⟨original, hOriginal, hTrace⟩ := hcompatible
  obtain ⟨policy, hLegal, hRun⟩ := exists_det_replay p original h hfollows hTrace hSuccess
  have hD := (hsolves.return_sound hOriginal hLegal ⟨hRun, hreturn⟩).1
  let fallback : Agent n := ⟨0, hn⟩
  obtain ⟨cells⟩ := queryCells_exist (detEvents h)
  have hdisjoint : DisjointOwners D := DivisionGeometry.complete_pairwise D hD
  obtain ⟨plan⟩ := compressionPlan_exists cells D fallback hdisjoint
  have hlen : (detEvents h).length ≤ h.length := List.length_filterMap_le ..
  refine ⟨plan.division, compressedDivision_complete plan, ?_, ?_⟩
  · change cells.count ≤ 2 * h.length + 1
    have := cells.count_le
    omega
  intro profile hDomain hTrace
  let spread := normalizedSpread plan profile
  have hSpread : domain spread := hclosed plan profile hDomain
  have compat : TranscriptExtension.Compatible (cakeProfile spread) (detEvents h) :=
    spreadProfile_compatible plan (cakeProfile profile) (compatible_detEvents hTrace)
  have hSpreadTrace : TraceCompatible spread h := trace_of_compatible_detEvents hSuccess compat
  obtain ⟨policy', hLegal', hRun'⟩ :=
    exists_det_replay p spread h hfollows hSpreadTrace hSuccess
  have hFair := (hsolves.return_sound hSpread hLegal' ⟨hRun', hreturn⟩).2.1
  have hmass (i : Agent n) : (cakeProfile spread i).measure.real (D.piece i) =
      (cakeProfile profile i).measure.real (plan.division.piece i) := by
    have hc : completedPiece D fallback i = D.piece i := by
      simp [completedPiece, DivisionGeometry.complete_cover D hD]
    rw [← hc]
    exact spreadProfile_completedPiece plan hdisjoint (cakeProfile profile) i
  intro i
  have hi := hFair i
  cases kind <;> simpa only [hmass i] using hi

/-- Preserve compatibility and proportionality by spreading each cell into an
interior subinterval chosen jointly for all agents. -/
theorem exists_compressed_division (hn : 0 < n) (K : ℝ) (hK : 0 ≤ K)
    (p : DetProtocol n) (kind : Kind) (ε : ℝ) (h : DetHistory n) (D : Division n)
    (hreturn : p h = .inr D) (hfollows : DetFollows p h) (hSuccess : SuccessfulHistory h)
    (hcompatible : ∃ profile, KSimilar K Finset.univ profile ∧ TraceCompatible profile h)
    (hsolves : DetSolves p (KSimilar K Finset.univ) kind ε (fun _ _ => True)) :
    ∃ D' : Division n, D'.Complete ∧ D'.1 ≤ 2 * h.length + 1 ∧
      ∀ profile, KSimilar K Finset.univ profile → TraceCompatible profile h →
        ApproxProportional ε D' kind profile :=
  exists_compressed_division_of_closed hn p _ kind ε h D hreturn hfollows hSuccess hcompatible
    (fun plan profile => normalizedSpread_similar plan profile hK) hsolves

theorem exists_compressed_division_unrestricted (hn : 0 < n)
    (p : DetProtocol n) (kind : Kind) (ε : ℝ) (h : DetHistory n) (D : Division n)
    (hreturn : p h = .inr D) (hfollows : DetFollows p h) (hSuccess : SuccessfulHistory h)
    (hcompatible : ∃ profile, TraceCompatible profile h)
    (hsolves : DetSolves p (fun _ => True) kind ε (fun _ _ => True)) :
    ∃ D' : Division n, D'.Complete ∧ D'.1 ≤ 2 * h.length + 1 ∧
      ∀ profile, TraceCompatible profile h → ApproxProportional ε D' kind profile := by
  obtain ⟨D', hComplete, hCount, hCorrect⟩ :=
    exists_compressed_division_of_closed hn p (fun _ => True) kind ε h D hreturn hfollows hSuccess
      (hcompatible.imp fun _ h => ⟨True.intro, h⟩) (fun _ _ _ => True.intro) hsolves
  exact ⟨D', hComplete, hCount, fun profile => hCorrect profile True.intro⟩

end CutEvalTradeoff.Lower
