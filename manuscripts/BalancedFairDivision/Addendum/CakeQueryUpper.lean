import BalancedFairDivision.Addendum.CakeGridQueryAssembly
import BalancedFairDivision.Addendum.CakeIdenticalExistence

set_option autoImplicit false

namespace FairDivision.BF.Addendum.CakeQueryUpper

open CakeQueryModel CakeGridQueryAssembly CakeGridTransport
open scoped BigOperators

def leftCut {slots : ℕ} (slot : Fin slots) : Fin (slots + 1) := slot.castSucc

def rightCut {slots : ℕ} (slot : Fin slots) : Fin (slots + 1) := slot.succ

def owned {Agent : Type*} [DecidableEq Agent] {slots : ℕ}
    (label : Fin slots → Agent) (agent : Agent) : Finset (Fin slots) :=
  Finset.univ.filter (fun slot => label slot = agent)

def shareLength {Agent : Type*} [DecidableEq Agent] {slots : ℕ}
    (label : Fin slots → Agent) (cuts : Fin (slots + 1) → Point) (agent : Agent) : ℝ :=
  ∑ slot ∈ owned label agent, ((cuts (rightCut slot) : ℝ) - cuts (leftCut slot))

noncomputable def shareValue {Agent : Type*} [DecidableEq Agent] {slots : ℕ}
    (label : Fin slots → Agent) (cuts : Fin (slots + 1) → Point)
    (valuation : Valuation) (agent : Agent) : ℝ :=
  ∑ slot ∈ owned label agent, valuation.value (cuts (leftCut slot)) (cuts (rightCut slot))

structure OrderedPlannerContract {Agent Cell : Type*} [DecidableEq Agent] [LinearOrder Cell]
    {slots : ℕ} (label : Fin slots → Agent) (plan : GridPlan (Fin (slots + 1)) Cell)
    (valuation : Valuation) (epsilon exactLength commonValue : ℝ) : Prop where
  valid : plan.Valid valuation
  width : ∀ cell, (plan.upper cell : ℝ) - plan.lower cell ≤ epsilon / 8
  start : (plan.original 0 : ℝ) = 0
  finish : (plan.original (Fin.last slots) : ℝ) = 1
  start_fixed : 0 ∉ plan.internal
  finish_fixed : Fin.last slots ∉ plan.internal
  internal_count : plan.internal.card ≤ slots - 1
  two : ∀ agent, (owned label agent).card ≤ 2
  length_eq : ∀ agent, shareLength label plan.original agent = exactLength
  value_eq : ∀ agent, (∑ slot ∈ owned label agent,
    (plan.target (rightCut slot) - plan.target (leftCut slot))) = commonValue

theorem ordered_plan_protocol_correct {Agent Cell : Type*} [DecidableEq Agent]
    [LinearOrder Cell] {slots : ℕ} (label : Fin slots → Agent)
    (plan : GridPlan (Fin (slots + 1)) Cell) (reader : Agent)
    {profile : Profile Agent} {oracle : Oracle Agent} (hvalid : oracle.Valid profile)
    {epsilon exactLength commonValue : ℝ} (hepsilon : 0 ≤ epsilon)
    (candidate : OrderedPlannerContract label plan (profile reader) epsilon exactLength commonValue) :
    ∃ queries cuts,
      queries ≤ slots - 1 ∧ (plan.protocol reader).HaltsAt oracle (queries + 1) cuts ∧
      Monotone cuts ∧ (cuts 0 : ℝ) = 0 ∧ (cuts (Fin.last slots) : ℝ) = 1 ∧
      (∀ agent, (owned label agent).card ≤ 2 ∧
        shareValue label cuts (profile reader) agent = commonValue) ∧
      (∀ agent, |shareLength label cuts agent - exactLength| ≤ epsilon / 2) ∧
      ∀ first second, |shareLength label cuts first - shareLength label cuts second| ≤ epsilon := by
  obtain ⟨queries, reply, hcount, hhalt, hmono, hcell, hvalue⟩ :=
    plan.protocol_correct reader (owned label) leftCut rightCut
      (fun slot => Fin.le_iff_val_le_val.mpr (Nat.le_succ slot.val)) candidate.two commonValue
      candidate.value_eq hvalid candidate.valid
  have movement (index : Fin (slots + 1)) :
      |(plan.replace reply index : ℝ) - plan.original index| ≤ epsilon / 8 :=
    abs_sub_le_of_mem_cell (candidate.valid.in_cell index) (hcell index)
      (candidate.width (plan.cell index))
  obtain ⟨hshare, hpair⟩ := epsilon_balance_of_two_interval_transport (owned label)
    hepsilon candidate.two candidate.length_eq
    (fun _ slot _ => movement (leftCut slot)) (fun _ slot _ => movement (rightCut slot))
  refine ⟨queries, plan.replace reply, hcount.trans candidate.internal_count, hhalt, hmono,
    ?_, ?_, hvalue, hshare, hpair⟩
  · rw [plan.replace_eq_of_not_internal reply candidate.start_fixed, candidate.start]
  · rw [plan.replace_eq_of_not_internal reply candidate.finish_fixed, candidate.finish]


section PhysicalPieces

open Set MeasureTheory BalancedFairDivision.Addendum
open CakePhysicalPieces CakeFeasibilityClosed CakeIdenticalExistence

private theorem positive_interval_subset {left right : ℝ} (ordered : left < right)
    {target : Set ℝ} (closed : IsClosed target)
    (included : ∀ᵐ point ∂volume, point ∈ Icc left right → point ∈ target) :
    Icc left right ⊆ target := by
  rw [← closure_Ioo ordered.ne]
  apply closure_minimal _ closed
  have empty : Ioo left right \ target =ᵐ[volume] (∅ : Set ℝ) := by
    filter_upwards [included] with point hpoint
    exact propext ⟨fun h => h.2 (hpoint (Ioo_subset_Icc_self h.1)), fun h => h.elim⟩
  exact sdiff_eq_empty.mp
    (((isOpen_Ioo.sdiff closed).ae_eq_empty_iff_eq (μ := volume)).mp empty)

private theorem interval_inclusion_transfer (valuation : Valuation) {left right : ℝ}
    (ordered : left ≤ right) {target : Set ℝ} (closed : IsClosed target)
    (included : ∀ᵐ point ∂volume, point ∈ Icc left right → point ∈ target) :
    ∀ᵐ point ∂valuation.measure, point ∈ Icc left right → point ∈ target := by
  rcases ordered.eq_or_lt with rfl | strict
  · have notMem : ∀ᵐ point ∂valuation.measure, point ∉ Icc left left := by
      rw [ae_iff]
      simp
    filter_upwards [notMem] with point hpoint hmem
    exact (hpoint hmem).elim
  · exact Filter.Eventually.of_forall fun _ hmem => positive_interval_subset strict closed included hmem

private theorem endpoint_ae_transfer (valuation : Valuation)
    {first second : {ends : Endpoints // Ordered ends}}
    (equal : endpointSet first.val =ᵐ[volume] endpointSet second.val) :
    endpointSet first.val =ᵐ[valuation.measure] endpointSet second.val := by
  have transfer (source target : {ends : Endpoints // Ordered ends})
      (heq : endpointSet source.val =ᵐ[volume] endpointSet target.val) :
      ∀ᵐ point ∂valuation.measure, point ∈ endpointSet source.val →
        point ∈ endpointSet target.val := by
    have closed : IsClosed (endpointSet target.val) := isClosed_Icc.union isClosed_Icc
    have first := interval_inclusion_transfer valuation source.property.2.1 closed (by
      filter_upwards [heq] with point hp hi
      exact hp.mp (Or.inl hi))
    have second := interval_inclusion_transfer valuation source.property.2.2.2.1 closed (by
      filter_upwards [heq] with point hp hi
      exact hp.mp (Or.inr hi))
    filter_upwards [first, second] with point hfirst hsecond hmem
    exact hmem.elim hfirst hsecond
  filter_upwards [transfer first second equal, transfer second first equal.symm] with point hf hs
  exact propext ⟨hf, hs⟩

noncomputable def endpointValue (valuation : Valuation) (ends : Endpoints) : ℝ :=
  valuation.value ends.1 ends.2.1 + valuation.value ends.2.2.1 ends.2.2.2

theorem endpointValue_eq (valuation : Valuation) (ends : {ends : Endpoints // Ordered ends}) :
    endpointValue valuation ends.val = valuation.measure.real (endpointSet ends.val) := by
  have null : valuation.measure
      (Icc ends.val.1 ends.val.2.1 ∩ Icc ends.val.2.2.1 ends.val.2.2.2) = 0 := by
    apply measure_mono_null (t := {ends.val.2.1}) _ (measure_singleton _)
    intro point hp
    exact mem_singleton_iff.mpr (le_antisymm hp.1.2 (ends.property.2.2.1.trans hp.2.1))
  have hadd := measureReal_union_add_inter (μ := valuation.measure)
    (s := Icc ends.val.1 ends.val.2.1)
    (t := Icc ends.val.2.2.1 ends.val.2.2.2) measurableSet_Icc
  simpa only [endpointSet, endpointValue, Valuation.value, Measure.real, null,
    ENNReal.toReal_zero, add_zero] using hadd.symm

private theorem continuous_endpointValue (valuation : Valuation) :
    Continuous (fun ends : {ends : Endpoints // Ordered ends} => endpointValue valuation ends.val) := by
  have comp (coord : {ends : Endpoints // Ordered ends} → ℝ) (hcoord : Continuous coord)
      (hmem : ∀ ends, coord ends ∈ Icc (0 : ℝ) 1) :
      Continuous (fun ends => valuation.value 0 (coord ends)) :=
    (valuation.continuousOn_cumulative 0 1).comp_continuous hcoord hmem
  have bounds (ends : {ends : Endpoints // Ordered ends}) := ends.property
  have first := comp (fun ends => ends.val.1) continuous_subtype_val.fst
    fun ends => ⟨(bounds ends).1, (bounds ends).2.1.trans
      ((bounds ends).2.2.1.trans ((bounds ends).2.2.2.1.trans (bounds ends).2.2.2.2))⟩
  have second := comp (fun ends => ends.val.2.1) continuous_subtype_val.snd.fst
    fun ends => ⟨(bounds ends).1.trans (bounds ends).2.1,
      (bounds ends).2.2.1.trans ((bounds ends).2.2.2.1.trans (bounds ends).2.2.2.2)⟩
  have third := comp (fun ends => ends.val.2.2.1) continuous_subtype_val.snd.snd.fst
    fun ends => ⟨(bounds ends).1.trans ((bounds ends).2.1.trans (bounds ends).2.2.1),
      (bounds ends).2.2.2.1.trans (bounds ends).2.2.2.2⟩
  have fourth := comp (fun ends => ends.val.2.2.2) continuous_subtype_val.snd.snd.snd
    fun ends => ⟨(bounds ends).1.trans ((bounds ends).2.1.trans
      ((bounds ends).2.2.1.trans (bounds ends).2.2.2.1)), (bounds ends).2.2.2.2⟩
  refine ((second.sub first).add (fourth.sub third)).congr ?_
  intro ends
  obtain ⟨ha, hab, hbc, hcd, _⟩ := ends.property
  change (valuation.value 0 ends.val.2.1 - valuation.value 0 ends.val.1) +
    (valuation.value 0 ends.val.2.2.2 - valuation.value 0 ends.val.2.2.1) =
      valuation.value ends.val.1 ends.val.2.1 + valuation.value ends.val.2.2.1 ends.val.2.2.2
  linarith [valuation.value_add ha hab, valuation.value_add (ha.trans (hab.trans hbc)) hcd]

private theorem endpointValue_project_eq {agents : ℕ} (valuation : Valuation)
    {first second : Parent agents 1} (eq : project first = project second) :
    endpointValue valuation first.val.val = endpointValue valuation second.val.val := by
  rw [endpointValue_eq, endpointValue_eq]
  exact measureReal_congr (endpoint_ae_transfer valuation
    ((mk_eq_mk_iff _ _).mp (congrArg Subtype.val eq)))

theorem exists_exact_physical_pieces {agents : ℕ} (positive : 0 < agents)
    (valuation : Valuation) :
    ∃ commonValue : ℝ, ∃ pieces : Fin agents → Parent agents 1,
      IsPartition (wholeCake positive) (fun agent => project (pieces agent)) ∧
      ∀ agent, endpointValue valuation (pieces agent).val.val = commonValue := by
  let preimage := fun child : Q agents 1 =>
    Classical.choose ((project_quotient agents 1).surjective child)
  have project_preimage (child : Q agents 1) : project (preimage child) = child :=
    Classical.choose_spec ((project_quotient agents 1).surjective child)
  let score := fun child : Q agents 1 => endpointValue valuation (preimage child).val.val
  have score_project (parent : Parent agents 1) :
      score (project parent) = endpointValue valuation parent.val.val :=
    endpointValue_project_eq valuation (project_preimage (project parent))
  have continuous_score : Continuous (fun parent : Parent agents 1 => score (project parent)) :=
    ((continuous_endpointValue valuation).comp continuous_subtype_val).congr
      (fun parent => (score_project parent).symm)
  obtain ⟨commonValue, children, hpartition, hvalue⟩ :=
    cake_identical_of_endpoint_continuous positive score continuous_score
  refine ⟨commonValue, preimage ∘ children, ?_, hvalue⟩
  simpa only [Function.comp_apply, project_preimage] using hpartition


end PhysicalPieces

end FairDivision.BF.Addendum.CakeQueryUpper
