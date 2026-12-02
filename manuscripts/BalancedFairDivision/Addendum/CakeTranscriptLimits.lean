import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.UnitInterval

/-!
# Limits of infinite cake-query transcripts

Each stage supplies normalized cumulative functions with common slope bounds.
The limit argument only uses these bounds, not the knots of the stage functions.
-/

namespace FairDivision.BF.Addendum.CakeTranscriptLimits

open Filter Set
open scoped Topology BoundedContinuousFunction

abbrev Point := Icc (0 : ℝ) 1

noncomputable def leftEndpoint : Point := 0

noncomputable def rightEndpoint : Point := 1

def Normalized (cumulative : Point → ℝ) : Prop :=
  cumulative leftEndpoint = 0 ∧ cumulative rightEndpoint = 1

def SlopeBounds (lower upper : ℝ) (cumulative : Point → ℝ) : Prop :=
  ∀ ⦃start finish : Point⦄, start ≤ finish →
    lower * ((finish : ℝ) - start) ≤ cumulative finish - cumulative start ∧
    cumulative finish - cumulative start ≤ upper * ((finish : ℝ) - start)

private theorem strictMono_of_slopeBounds {lower upper : ℝ} (hlower : 0 < lower)
    {cumulative : Point → ℝ} (hslope : SlopeBounds lower upper cumulative) :
    StrictMono cumulative := by
  intro start finish hlt
  have hpos : 0 < (finish : ℝ) - start := sub_pos.mpr hlt
  exact sub_pos.mp ((mul_pos hlower hpos).trans_le (hslope hlt.le).1)

private theorem mem_Icc_of_normalized {cumulative : Point → ℝ}
    (hnorm : Normalized cumulative) (hmono : Monotone cumulative) (point : Point) :
    cumulative point ∈ Icc (0 : ℝ) 1 := by
  have hleft : leftEndpoint ≤ point := point.property.1
  have hright : point ≤ rightEndpoint := point.property.2
  exact ⟨by rw [← hnorm.1]; exact hmono hleft, by rw [← hnorm.2]; exact hmono hright⟩

/-- Every target in the normalized range has exactly one inverse coordinate. -/
theorem existsUnique_inverse {lower upper : ℝ} (hlower : 0 < lower)
    {cumulative : Point → ℝ} (hcont : Continuous cumulative) (hnorm : Normalized cumulative)
    (hslope : SlopeBounds lower upper cumulative) (target : Point) :
    ∃! point : Point, cumulative point = (target : ℝ) := by
  obtain ⟨point, hpoint⟩ := intermediate_value_univ₂ (a := leftEndpoint) (b := rightEndpoint)
    hcont (continuous_const : Continuous fun _ : Point => (target : ℝ))
    (by rw [hnorm.1]; exact target.property.1) (by rw [hnorm.2]; exact target.property.2)
  exact ⟨point, hpoint, fun _ heq => (strictMono_of_slopeBounds hlower hslope).injective
    (heq.trans hpoint.symm)⟩

/-- One subsequence converges uniformly across all agents and coordinates. Every recorded
pair may have its own stabilization time; no uniform bound on those times is required. -/
theorem exists_transcript_limit {ι : Type*} [Fintype ι] {lower upper : ℝ}
    (hlower : 0 < lower) (hupper : 0 ≤ upper) (stage : ℕ → ι → Point → ℝ)
    (hnorm : ∀ step agent, Normalized (stage step agent))
    (hslope : ∀ step agent, SlopeBounds lower upper (stage step agent))
    (recorded : ι → Point → ℝ → Prop)
    (hstable : ∀ agent point value, recorded agent point value →
      ∀ᶠ step in atTop, stage step agent point = value) :
    ∃ (subseq : ℕ → ℕ) (limit : Point →ᵇ (ι → ℝ)),
      StrictMono subseq ∧
      (∀ ε > 0, ∀ᶠ step in atTop, ∀ agent point,
        |stage (subseq step) agent point - limit point agent| < ε) ∧
      (∀ agent, Normalized (fun point => limit point agent) ∧
        SlopeBounds lower upper (fun point => limit point agent)) ∧
      (∀ agent point value, recorded agent point value → limit point agent = value) ∧
      ∀ agent (target : Point), ∃! point : Point, limit point agent = (target : ℝ) := by
  have hmono step agent := strictMono_of_slopeBounds hlower (hslope step agent)
  have hdist (step : ℕ) (start finish : Point) :
      dist (fun agent => stage step agent start) (fun agent => stage step agent finish) ≤
        upper * dist start finish := by
    apply (dist_pi_le_iff (mul_nonneg hupper dist_nonneg)).2
    intro agent
    rcases le_total start finish with hle | hle
    · have hcoord : (start : ℝ) ≤ (finish : ℝ) := hle
      rw [dist_comm start finish, dist_comm (stage step agent start), Subtype.dist_eq,
        Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcoord),
        abs_of_nonneg (sub_nonneg.mpr ((hmono step agent).monotone hle))]
      exact (hslope step agent hle).2
    · have hcoord : (finish : ℝ) ≤ (start : ℝ) := hle
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcoord),
        abs_of_nonneg (sub_nonneg.mpr ((hmono step agent).monotone hle))]
      exact (hslope step agent hle).2
  let profile (step : ℕ) : Point →ᵇ (ι → ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun point agent => stage step agent point,
      (LipschitzWith.of_dist_le_mul (K := ⟨upper, hupper⟩) (hdist step)).continuous⟩
  let forgetRange (values : ι → Point) : ι → ℝ := fun agent => values agent
  have hrange : IsCompact (range forgetRange) :=
    isCompact_range (continuous_pi fun agent => continuous_subtype_val.comp (continuous_apply agent))
  have hequi : Equicontinuous
      (fun member : range profile => (member.val : Point → ι → ℝ)) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun distance => upper * distance)
    · have hmod : Continuous (fun distance : ℝ => upper * distance) :=
      continuous_const.mul continuous_id
      simpa only [mul_zero] using hmod.tendsto (0 : ℝ)
    · intro start finish member
      obtain ⟨step, hstep⟩ := member.property
      rw [← hstep]
      exact hdist step start finish
  have hcompact := BoundedContinuousFunction.arzela_ascoli _ hrange (range profile)
    (fun _ point ⟨step, hstep⟩ => hstep ▸
      ⟨fun agent => ⟨stage step agent point,
          mem_Icc_of_normalized (hnorm step agent) (hmono step agent).monotone point⟩, rfl⟩)
    hequi
  obtain ⟨limit, _, subseq, hsubseq, hlim⟩ :=
    hcompact.tendsto_subseq (fun step => subset_closure (mem_range_self step))
  have hcont (agent : ι) : Continuous (fun point => limit point agent) :=
    (continuous_apply agent).comp limit.continuous
  have heval (agent : ι) (point : Point) :
      Tendsto (fun step => stage (subseq step) agent point) atTop (𝓝 (limit point agent)) := by
    have hcontinuous : Continuous (fun (f : Point →ᵇ (ι → ℝ)) => f point agent) :=
      (continuous_apply agent).comp
        ((continuous_apply point).comp BoundedContinuousFunction.continuous_coe)
    exact (hcontinuous.tendsto limit).comp hlim
  have hproperties (agent : ι) : Normalized (fun point => limit point agent) ∧
      SlopeBounds lower upper (fun point => limit point agent) := by
    constructor
    · exact ⟨tendsto_nhds_unique (heval agent leftEndpoint)
        (tendsto_const_nhds.congr fun step => (hnorm (subseq step) agent).1.symm),
        tendsto_nhds_unique (heval agent rightEndpoint)
          (tendsto_const_nhds.congr fun step => (hnorm (subseq step) agent).2.symm)⟩
    · intro start finish hle
      have hdiff := (heval agent finish).sub (heval agent start)
      exact ⟨ge_of_tendsto' hdiff (fun step => (hslope (subseq step) agent hle).1),
        le_of_tendsto' hdiff (fun step => (hslope (subseq step) agent hle).2)⟩
  refine ⟨subseq, limit, hsubseq, ?_, hproperties, ?_, fun agent target =>
    existsUnique_inverse hlower (hcont agent) (hproperties agent).1 (hproperties agent).2 target⟩
  · intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with step hstep agent point
    exact (dist_le_pi_dist _ _ agent).trans (BoundedContinuousFunction.dist_coe_le_dist point)
      |>.trans_lt hstep
  · intro agent point value hrecorded
    have heq : (fun step => stage (subseq step) agent point) =ᶠ[atTop] fun _ => value :=
      hsubseq.tendsto_atTop.eventually (hstable agent point value hrecorded)
    exact tendsto_nhds_unique (heval agent point) (tendsto_const_nhds.congr' heq.symm)


end FairDivision.BF.Addendum.CakeTranscriptLimits
