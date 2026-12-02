import FairDivision.Cake.Allocation.FiniteRank
import FairDivision.Cake.Protocol.PrefixLaws
import RandomizedProportionalCake.Upper.GridMoments
import RandomizedProportionalCake.Upper.TrialReplay
import RandomizedProportionalCake.Upper.RepairReplay
import RandomizedProportionalCake.Upper.GoodsGainLaw
import FairDivision.Cake.Protocol.FreshTape
import FairDivision.Cake.Protocol.FiniteCalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The measured acceptance test and its five failure bounds -/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.RoundAcceptance

open FairDivision.Cake

open FairDivision.Cake.PrefixLaws

open MeasureTheory Set
open scoped ENNReal

def successFloor : Kind → ℝ≥0∞
  | .cake => 87 / 100
  | .burntCake => 86 / 100

structure FailureEvents (kind : Kind) where
  grid : Set Seed
  reference : Set Seed
  repair : Set Seed
  probes : Set Seed
  gains : Set Seed
  measurable_grid : MeasurableSet grid
  measurable_reference : MeasurableSet reference
  measurable_repair : MeasurableSet repair
  measurable_probes : MeasurableSet probes
  measurable_gains : MeasurableSet gains
  grid_bound : seedLaw grid ≤ 1 / 100
  reference_bound : seedLaw reference ≤ 1 / 10
  repair_bound : seedLaw repair ≤ 1 / 100
  probe_bound : seedLaw probes ≤ (match kind with | .cake => 0 | .burntCake => 1 / 100)
  gain_bound : seedLaw gains ≤ 1 / 100

def FailureEvents.all {kind : Kind} (E : FailureEvents kind) : Set Seed :=
  E.grid ∪ E.reference ∪ E.repair ∪ E.probes ∪ E.gains

theorem FailureEvents.measurable_all {kind : Kind} (E : FailureEvents kind) : MeasurableSet E.all :=
  ((((E.measurable_grid.union E.measurable_reference).union E.measurable_repair).union
    E.measurable_probes).union E.measurable_gains)

private instance : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

private def probeLimit : Kind → ℝ≥0∞
  | .cake => 0
  | .burntCake => 1 / 100

private theorem successFloor_ne_top (kind : Kind) : successFloor kind ≠ ⊤ := by
  cases kind <;> simp only [successFloor] <;> finiteness

private theorem sum_rates_add_floor (kind : Kind) :
    (1 / 100 + 1 / 10 + 1 / 100 + probeLimit kind + 1 / 100) + successFloor kind ≤ 1 := by
  cases kind <;> simp only [probeLimit, successFloor] <;>
    apply (ENNReal.toReal_le_toReal (by finiteness) (by simp)).1 <;>
    (repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]) <;>
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_zero] <;>
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem FailureEvents.mass_add_floor_le {kind : Kind} (E : FailureEvents kind) :
    seedLaw E.all + successFloor kind ≤ 1 := by
  have h₂ : seedLaw (E.grid ∪ E.reference) ≤ 1 / 100 + 1 / 10 :=
    (measure_union_le _ _).trans (add_le_add E.grid_bound E.reference_bound)
  have h₃ : seedLaw (E.grid ∪ E.reference ∪ E.repair) ≤ 1 / 100 + 1 / 10 + 1 / 100 :=
    (measure_union_le _ _).trans (add_le_add h₂ E.repair_bound)
  have h₄ : seedLaw (E.grid ∪ E.reference ∪ E.repair ∪ E.probes) ≤
      1 / 100 + 1 / 10 + 1 / 100 + probeLimit kind :=
    (measure_union_le _ _).trans (add_le_add h₃ E.probe_bound)
  have h₅ : seedLaw E.all ≤ 1 / 100 + 1 / 10 + 1 / 100 + probeLimit kind + 1 / 100 :=
    (measure_union_le _ _).trans (add_le_add h₄ E.gain_bound)
  exact (add_le_add h₅ (le_refl (successFloor kind))).trans (sum_rates_add_floor kind)

/-- Any event containing all tapes that avoid the five explicit failures has
the success probability in the manuscript. -/
theorem FailureEvents.success_probability {kind : Kind} (E : FailureEvents kind)
    (accepted : Set Seed) (haccept : E.allᶜ ⊆ accepted) :
    successFloor kind ≤ seedLaw accepted := by
  have hm : seedLaw E.all ≤ 1 := by
    rw [← measure_univ (μ := seedLaw)]
    exact measure_mono (subset_univ _)
  have hs : successFloor kind ≤ 1 - seedLaw E.all := by
    have ht : 1 - seedLaw E.all ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    apply (ENNReal.toReal_le_toReal (successFloor_ne_top kind) ht).1
    rw [ENNReal.toReal_sub_of_le hm ENNReal.one_ne_top]
    have hfin : seedLaw E.all + successFloor kind ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, successFloor_ne_top kind⟩
    have hsum := (ENNReal.toReal_le_toReal hfin ENNReal.one_ne_top).2 E.mass_add_floor_le
    rw [ENNReal.toReal_add (measure_ne_top _ _) (successFloor_ne_top kind)] at hsum
    linarith
  have hc : seedLaw (E.allᶜ) = 1 - seedLaw E.all := by
    rw [measure_compl E.measurable_all (measure_ne_top _ _), measure_univ]
  exact (hs.trans_eq hc.symm).trans (measure_mono haccept)


open Rounding CellOptimization
open scoped BigOperators

private theorem measurable_apply_fin {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {f : Ω → Fin k → ℝ} {i : Ω → Fin k} (hf : Measurable f) (hi : Measurable i) :
    Measurable (fun w => f w (i w)) := by
  have he : Measurable (fun z : (Fin k → ℝ) × Fin k => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  exact he.comp (hf.prodMk hi)

private theorem measurable_greedy {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {cap : Ω → Amounts k} {total : Ω → ℝ}
    (hprefix : ∀ t, Measurable (fun c : Amounts k => prefixSum c t))
    (hc : Measurable cap) (ht : Measurable total) :
    Measurable (fun w => greedy (cap w) (total w)) := by
  apply Measurable.of_eval
  intro i
  exact (ht.min ((hprefix (i.val + 1)).comp hc)).sub
    (ht.min ((hprefix i.val).comp hc))

private theorem measurable_goodsAmounts {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {u coeff : Ω → Amounts k} {Γ : Ω → ℝ}
    (hprefix : ∀ t, Measurable (fun c : Amounts k => prefixSum c t))
    (hu : Measurable u) (hc : Measurable coeff) (hΓ : Measurable Γ) :
    Measurable (fun w => goodsAmounts (u w) (coeff w) (Γ w)) := by
  have hcap : Measurable (fun w i => u w i / coeff w i) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp hu).div ((measurable_pi_apply i).comp hc)
  have hg := measurable_greedy hprefix hcap hΓ
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hc).mul ((measurable_pi_apply i).comp hg)

private theorem measurable_burntWork {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {u coeff : Ω → Amounts k} {Γ : Ω → ℝ}
    (hprefix : ∀ t, Measurable (fun c : Amounts k => prefixSum c t))
    (hu : Measurable u) (hc : Measurable coeff) (hΓ : Measurable Γ) :
    Measurable (fun w => burntWork (u w) (coeff w) (Γ w)) := by
  have hcap : Measurable (fun w => burntWorkCaps (u w) (coeff w) (Γ w)) := by
    apply Measurable.of_eval
    intro i
    have hc' := (measurable_pi_apply i).comp hc
    exact Measurable.ite (measurableSet_eq_fun hc' measurable_const) hΓ
      (((measurable_pi_apply i).comp hu).div hc')
  exact measurable_greedy hprefix hcap hΓ

private theorem measurable_topUp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {u start : Ω → Amounts k} {Γ : Ω → ℝ}
    (hprefix : ∀ t, Measurable (fun c : Amounts k => prefixSum c t))
    (hu : Measurable u) (hs : Measurable start) (hΓ : Measurable Γ) :
    Measurable (fun w => topUp (u w) (start w) (Γ w)) := by
  have hcap : Measurable (fun w i => u w i - start w i) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp hu).sub ((measurable_pi_apply i).comp hs)
  have hsum : Measurable (fun w => ∑ i, start w i) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp hs
  have hg := measurable_greedy hprefix hcap (hΓ.sub hsum)
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hs).add ((measurable_pi_apply i).comp hg)

private theorem measurable_perm_symm_eval {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {σ : Ω → Equiv.Perm (Fin k)}
    (hσ : ∀ i, Measurable (fun w => σ w i)) (j : Fin k) :
    Measurable (fun w => (σ w).symm j) := by
  apply measurable_to_countable'
  intro i
  convert hσ i (measurableSet_singleton j) using 1
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact (Equiv.symm_apply_eq (σ w)).trans eq_comm

private theorem measurable_comp_perm {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {σ : Ω → Equiv.Perm (Fin k)}
    (hσ : ∀ i, Measurable (fun w => σ w i)) {f : Ω → Amounts k} (hf : Measurable f) :
    Measurable (fun w => f w ∘ σ w) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun w => f w (σ w i))
  exact measurable_apply_fin hf (hσ i)


open TrialTest

/-- Sum-valued encoding of a measured candidate, with a separate missing tag. -/
def candidateCode {k b : ℕ} (r : Roster k b) (i : Agent k) : Unit ⊕ (Fin b × ℝ) :=
  match r i with
  | none => .inl ()
  | some e => .inr e

def capEntry {k b : ℕ} (kind : Kind) (R : Caps b) :
    Unit ⊕ (Fin b × ℝ) → Unit ⊕ (Fin b × ℝ) :=
  Sum.elim (fun _ => .inl ()) fun (j, x) =>
    match kind with
    | .cake => if 0 < x then .inr (j, min x ((R j : ℝ) / k)) else .inl ()
    | .burntCake => if x ≤ (R j : ℝ) / k then .inr (j, x) else .inl ()

theorem measurable_capEntry {k b : ℕ} (kind : Kind) (R : Caps b) :
    Measurable (capEntry (k := k) kind R) := by
  apply Measurable.sumElim measurable_const
  apply measurable_from_prod_countable_right
  intro j
  have hr : Measurable (fun _ : ℝ => (R j : ℝ) / k) := measurable_const
  have hz : Measurable (fun _ : ℝ => (0 : ℝ)) := measurable_const
  cases kind
  · exact Measurable.ite (measurableSet_lt hz measurable_id)
      (measurable_inr.comp (measurable_const.prodMk (measurable_id.min hr))) measurable_const
  · exact Measurable.ite (measurableSet_le measurable_id hr)
      (measurable_inr.comp (measurable_const.prodMk measurable_id)) measurable_const

theorem capEntry_goods {k b : ℕ} (o : Observed k b) (R : Caps b) (i : Agent k) :
    capEntry (k := k) .cake R (candidateCode o.read i) =
      candidateCode (goodsCandidates o R) i := by
  cases hr : o.read i with
  | none => simp [capEntry, candidateCode, goodsCandidates, selectEntries, hr]
  | some e =>
    rcases e with ⟨j, x⟩
    by_cases hx : 0 < x <;>
      simp [capEntry, candidateCode, goodsCandidates, selectEntries, goodsRate, hr, hx]

theorem capEntry_burnt {k b : ℕ} (o : Observed k b) (R : Caps b) (i : Agent k) :
    capEntry (k := k) .burntCake R (candidateCode o.read i) =
      candidateCode (burntCandidates o R) i := by
  cases hr : o.read i with
  | none => simp [capEntry, candidateCode, burntCandidates, selectEntries, hr]
  | some e =>
    rcases e with ⟨j, x⟩
    by_cases hx : x ≤ (R j : ℝ) / k <;>
      simp [capEntry, candidateCode, burntCandidates, selectEntries, burntRate, hr, hx]

theorem measurableSet_member {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {r : Ω → Roster k b} {i : Agent k} {j : Fin b}
    (hr : Measurable (fun w => candidateCode (r w) i)) :
    MeasurableSet {w | i ∈ members (r w) j} := by
  let slot : Unit ⊕ (Fin b × ℝ) → Bool :=
    Sum.elim (fun _ => false) fun e => decide (e.1 = j)
  have hslot : Measurable slot := measurable_const.sumElim
    ((measurable_of_countable fun a : Fin b => decide (a = j)).comp measurable_fst)
  convert (hslot.comp hr) (measurableSet_singleton true) using 1
  ext w
  cases he : r w i with
  | none => simp [slot, candidateCode, group, he]
  | some e =>
    rcases e with ⟨a, v⟩
    simp [slot, candidateCode, group, he]

theorem measurable_coeff {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {r : Ω → Roster k b} {i : Agent k}
    (hr : Measurable (fun w => candidateCode (r w) i)) :
    Measurable (fun w => coeff (r w) i) := by
  let read : Unit ⊕ (Fin b × ℝ) → ℝ := Sum.elim (fun _ => 1) Prod.snd
  have hm : Measurable read := measurable_const.sumElim measurable_snd
  convert hm.comp hr using 1
  funext w
  cases he : r w i <;> simp [read, candidateCode, coeff, he]

private theorem measurable_cellCap {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {r : Ω → Roster k b} {u : Ω → Amounts k} (hu : Measurable u)
    (hr : ∀ i, Measurable (fun w => candidateCode (r w) i)) (j : Fin b) :
    Measurable (fun w => cellCap (r w) (u w) j) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_member (hr i))
    ((measurable_pi_apply i).comp hu) measurable_const

private theorem measurable_cellCoeff {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {r : Ω → Roster k b} (hr : ∀ i, Measurable (fun w => candidateCode (r w) i)) (j : Fin b) :
    Measurable (fun w => cellCoeff (r w) j) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_member (hr i))
    (measurable_coeff (hr i)) measurable_const


private theorem measurable_goodsCell {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {u e : Ω → Amounts k} {Γ : Ω → ℝ}
    (hu : Measurable u) (he : Measurable e) (hΓ : Measurable Γ) :
    Measurable (fun w => goodsCell (u w) (e w) (Γ w)) := by
  let order (w : Ω) := goodsOrder (e w)
  have hm (i : Fin k) : Measurable (fun w => order w i) :=
    (FiniteSorting.measurable_revTupleSortSlot i).comp he
  have hg := measurable_goodsAmounts TrialReplay.measurable_prefixSum
    (measurable_comp_perm hm hu) (measurable_comp_perm hm he) hΓ
  apply Measurable.of_eval
  intro i
  change Measurable (fun w => goodsAmounts (u w ∘ order w) (e w ∘ order w)
    (Γ w) ((order w).symm i))
  exact measurable_apply_fin hg (measurable_perm_symm_eval hm i)

private theorem measurable_burntCell {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {u c : Ω → Amounts k} {Γ : Ω → ℝ}
    (hu : Measurable u) (hc : Measurable c) (hΓ : Measurable Γ) :
    Measurable (fun w => burntCell (u w) (c w) (Γ w)) := by
  let order (w : Ω) := Tuple.sort (c w)
  have hm (i : Fin k) : Measurable (fun w => order w i) :=
    (FiniteSorting.measurable_tupleSortSlot i).comp hc
  have hg := measurable_burntWork TrialReplay.measurable_prefixSum
    (measurable_comp_perm hm hu) (measurable_comp_perm hm hc) hΓ
  apply Measurable.of_eval
  intro i
  change Measurable (fun w => burntWork (u w ∘ order w) (c w ∘ order w)
    (Γ w) ((order w).symm i))
  exact measurable_apply_fin hg (measurable_perm_symm_eval hm i)

private theorem measurable_halfWeights {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {w : Ω → Amounts k} (hw : Measurable w) :
    Measurable (fun ω i => w ω i / 2) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp hw).div_const 2

private theorem measurable_pack {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {f : Ω → Fin b → Amounts k} (hf : ∀ j, Measurable (fun w => f w j)) :
    Measurable (fun w => pack (f w)) := by
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply i).comp (hf j)

abbrev AcceptanceCode (k b : ℕ) := Unit ⊕ (Caps b × Amounts k)

def acceptanceCode {k b : ℕ} : Option (Accepted k b) → AcceptanceCode k b
  | none => .inl ()
  | some A => .inr (A.caps, A.amounts)

private theorem measurable_goodsForCaps {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (p : Parameters.RoundParameters) (R : Caps b) {w : Ω → Amounts k}
    {o : Ω → Observed k b} (hw : Measurable w)
    (ho : ∀ i, Measurable (fun ω => candidateCode (o ω).read i)) :
    Measurable (fun ω => acceptanceCode (goodsForCaps p (w ω) (o ω) R)) := by
  classical
  have hc (i : Fin k) : Measurable (fun ω => candidateCode (goodsCandidates (o ω) R) i) := by
    simpa only [Function.comp_def, capEntry_goods] using
      (measurable_capEntry (k := k) .cake R).comp (ho i)
  have hlocal (j : Fin b) : Measurable (fun ω => goodsLocal p (w ω) (o ω) R j) :=
    measurable_goodsCell (measurable_cellCap (measurable_halfWeights hw) hc j)
      (measurable_cellCoeff hc j) measurable_const
  have hraw : Measurable (fun ω => pack (goodsLocal p (w ω) (o ω) R)) :=
    measurable_pack hlocal
  have hsum : Measurable (fun ω => ∑ i, pack (goodsLocal p (w ω) (o ω) R) i) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp hraw
  have hg := measurable_greedy TrialReplay.measurable_prefixSum hraw
    (measurable_const (a := p.γ))
  have hyes : Measurable (fun ω : Ω =>
      (Sum.inr (R, greedy (pack (goodsLocal p (w ω) (o ω) R)) p.γ) : AcceptanceCode k b)) :=
    measurable_inr.comp ((measurable_const (a := R)).prodMk hg)
  have hno : Measurable (fun _ : Ω => (Sum.inl () : AcceptanceCode k b)) := measurable_const
  have ht : Measurable (fun ω : Ω =>
      if p.γ ≤ ∑ i, pack (goodsLocal p (w ω) (o ω) R) i then
        (Sum.inr (R, greedy (pack (goodsLocal p (w ω) (o ω) R)) p.γ) : AcceptanceCode k b)
      else .inl ()) :=
    Measurable.ite (measurableSet_le (measurable_const (a := p.γ)) hsum) hyes hno
  convert ht using 1
  funext ω
  by_cases hpass : p.γ ≤ ∑ i, pack (goodsLocal p (w ω) (o ω) R) i <;>
    simp [goodsForCaps, acceptanceCode, hpass]

private theorem measurable_burntForCaps {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (p : Parameters.RoundParameters) (R : Caps b) {w : Ω → Amounts k}
    {o : Ω → Observed k b} (hw : Measurable w)
    (ho : ∀ i, Measurable (fun ω => candidateCode (o ω).read i)) :
    Measurable (fun ω => acceptanceCode (burntForCaps p (w ω) (o ω) R)) := by
  classical
  have hc (i : Fin k) : Measurable (fun ω => candidateCode (burntCandidates (o ω) R) i) := by
    simpa only [Function.comp_def, capEntry_burnt] using
      (measurable_capEntry (k := k) .burntCake R).comp (ho i)
  have hcoeff (j : Fin b) := measurable_cellCoeff hc j
  have hlocal (j : Fin b) : Measurable (fun ω => burntLocal p (w ω) (o ω) R j) :=
    measurable_burntCell (measurable_cellCap (measurable_halfWeights hw) hc j)
      (hcoeff j) measurable_const
  have hspent (j : Fin b) : Measurable (fun ω => burntSpent p (w ω) (o ω) R j) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp (hcoeff j)).mul
      ((measurable_pi_apply i).comp (hlocal j))
  have hraw : Measurable (fun ω => pack (burntSpent p (w ω) (o ω) R)) :=
    measurable_pack hspent
  have hs (j : Fin b) : Measurable (fun ω => ∑ i, burntLocal p (w ω) (o ω) R j i) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp (hlocal j)
  have hf : MeasurableSet {ω | ∀ j, (∑ i, burntLocal p (w ω) (o ω) R j i) = p.γ} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_eq_fun (hs j) measurable_const
  have hsum : Measurable (fun ω => ∑ i, pack (burntSpent p (w ω) (o ω) R) i) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp hraw
  have hpass := hf.inter (measurableSet_le hsum (measurable_const (a := p.γ)))
  have htop := measurable_topUp TrialReplay.measurable_prefixSum
    (measurable_halfWeights hw) hraw (measurable_const (a := p.γ))
  have hyes : Measurable (fun ω : Ω =>
      (Sum.inr (R, topUp (fun i => w ω i / 2)
        (pack (burntSpent p (w ω) (o ω) R)) p.γ) : AcceptanceCode k b)) :=
    measurable_inr.comp ((measurable_const (a := R)).prodMk htop)
  have hno : Measurable (fun _ : Ω => (Sum.inl () : AcceptanceCode k b)) := measurable_const
  have ht : Measurable (fun ω : Ω =>
      if (∀ j, (∑ i, burntLocal p (w ω) (o ω) R j i) = p.γ) ∧
        (∑ i, pack (burntSpent p (w ω) (o ω) R) i) ≤ p.γ then
        (Sum.inr (R, topUp (fun i => w ω i / 2)
          (pack (burntSpent p (w ω) (o ω) R)) p.γ) : AcceptanceCode k b)
      else .inl ()) :=
    Measurable.ite hpass hyes hno
  convert ht using 1
  funext ω
  by_cases htape : (∀ j, (∑ i, burntLocal p (w ω) (o ω) R j i) = p.γ) ∧
      (∑ i, pack (burntSpent p (w ω) (o ω) R) i) ≤ p.γ <;>
    simp [burntForCaps, acceptanceCode, htape]

private theorem measurable_findSomeCode {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (l : List (Caps b)) (f : Caps b → Ω → Option (Accepted k b))
    (hf : ∀ R, Measurable (fun ω => acceptanceCode (f R ω))) :
    Measurable (fun ω => acceptanceCode (l.findSome? fun R => f R ω)) := by
  induction l with
  | nil => exact measurable_const
  | cons R rs ih =>
    let pick (z : AcceptanceCode k b × AcceptanceCode k b) :=
      z.2.elim (fun _ => z.1) Sum.inr
    have h : Measurable pick := Replay.measurable_prod_sum measurable_fst
      (measurable_inr.comp measurable_snd)
    have hcomp := h.comp (ih.prodMk (hf R))
    convert hcomp using 1
    funext ω
    cases he : f R ω <;> simp [pick, acceptanceCode, he]

def selectTest {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind) (w : Amounts k)
    (o : Observed k b) : Option (Accepted k b) :=
  match kind with
  | .cake => goodsTest p w o
  | .burntCake => burntTest p w o

/-- The test is measurable on recorded candidate data, with a varying weight
vector. The cap vectors and their enumeration order depend only on the
round parameters and the two finite index types. -/
theorem measurable_selectTest {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (p : Parameters.RoundParameters) (kind : Kind) {w : Ω → Amounts k}
    {o : Ω → Observed k b} (hw : Measurable w)
    (ho : ∀ i, Measurable (fun ω => candidateCode (o ω).read i)) :
    Measurable (fun ω => acceptanceCode (selectTest p kind (w ω) (o ω))) := by
  let L := (capVectors p.C₀ k b).toList
  cases kind with
  | cake =>
    exact measurable_findSomeCode L (fun R ω => goodsForCaps p (w ω) (o ω) R)
      (fun R => measurable_goodsForCaps p R hw ho)
  | burntCake =>
    exact measurable_findSomeCode L (fun R ω => burntForCaps p (w ω) (o ω) R)
      (fun R => measurable_burntForCaps p R hw ho)


/-- Feasibility for the observed candidates and one enumerated cap vector. -/
def Feasible {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind) (w : Amounts k)
    (o : Observed k b) : Prop :=
  ∃ R, CubicBudget p.C₀ k R ∧
    match kind with
    | .cake => ∃ x, GoodsWitness (goodsCandidates o R) (fun i => w i / 2) p.γ x
    | .burntCake => ∃ x, BurntWitness (burntCandidates o R) (fun i => w i / 2) p.γ x

def TestValid {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind) (w : Amounts k)
    (o : Observed k b) (A : Accepted k b) : Prop :=
  match kind with
  | .cake => GoodsValid p w o A
  | .burntCake => BurntValid p w o A

theorem selectTest_certified {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (kind : Kind) (w : Amounts k) (a : ℝ) (hw : WeightsValid w a) (o : Observed k b) :
    (∀ A, selectTest p kind w o = some A → TestValid p kind w o A) ∧
      (Feasible p kind w o → (selectTest p kind w o).isSome = true) := by
  cases kind with
  | cake =>
    have ht := goods_test (b := b) p w a hp hw
    refine ⟨ht.1 o, ?_⟩
    rintro ⟨R, hR, x, hx⟩
    exact ht.2 o R hR x hx
  | burntCake =>
    have ht := burnt_test (b := b) p w a hp hw
    refine ⟨ht.1 o, ?_⟩
    rintro ⟨R, hR, x, hx⟩
    exact ht.2 o R hR x hx

abbrev RosterCode (k b : ℕ) := Agent k → Unit ⊕ (Fin b × ℝ)

def readRoster {k b : ℕ} (r : RosterCode k b) : Observed k b where
  read i := (r i).elim (fun _ => none) (fun a => some (a.1, max 0 a.2))
  nonneg i j v h := by
    cases he : r i with
    | inl u => simp [he] at h
    | inr a =>
      simp only [he, Sum.elim_inr, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ le_max_left _ _

private theorem observed_eq_of_read {k b : ℕ} {o o' : Observed k b}
    (h : o.read = o'.read) : o = o' := by
  cases o
  cases o'
  cases h
  rfl

theorem readRoster_code {k b : ℕ} (o : Observed k b) :
    readRoster (candidateCode o.read) = o := by
  apply observed_eq_of_read
  funext i
  cases he : o.read i with
  | none => simp [readRoster, candidateCode, he]
  | some a =>
    simp [readRoster, candidateCode, he, max_eq_right (o.nonneg i a.1 a.2 he)]

theorem measurable_readRoster_code {k b : ℕ} (i : Agent k) :
    Measurable (fun r : RosterCode k b => candidateCode (readRoster r).read i) := by
  let fixValue : Unit ⊕ (Fin b × ℝ) → Unit ⊕ (Fin b × ℝ) :=
    Sum.map id (fun z => (z.1, max 0 z.2))
  have hclip : Measurable fixValue :=
    measurable_id.sumMap (measurable_fst.prodMk (measurable_const.max measurable_snd))
  have hi : Measurable (fun r : RosterCode k b => r i) := measurable_pi_apply i
  convert hclip.comp hi using 1
  funext r
  cases he : r i <;> simp [readRoster, candidateCode, fixValue, he]

/-- A single measurable test for all weight vectors and observed candidate
tables. Numeric entries produced by a legal observation phase are nonnegative. -/
theorem measured_test (p : Parameters.RoundParameters) (hp : p.Valid) (kind : Kind)
    (k b : ℕ) :
    ∃ code : Amounts k × RosterCode k b → AcceptanceCode k b,
      Measurable code ∧
      ∀ w a (_hw : WeightsValid w a) (o : Observed k b),
        code (w, candidateCode o.read) = acceptanceCode (selectTest p kind w o) ∧
        (∀ A, selectTest p kind w o = some A → TestValid p kind w o A) ∧
        (Feasible p kind w o → (selectTest p kind w o).isSome = true) := by
  let code (z : Amounts k × RosterCode k b) :=
    acceptanceCode (selectTest p kind z.1 (readRoster z.2))
  refine ⟨code, measurable_selectTest p kind measurable_fst
    (fun i => (measurable_readRoster_code i).comp measurable_snd), ?_⟩
  intro w a hw o
  exact ⟨by simp [code, readRoster_code], selectTest_certified p hp kind w a hw o⟩

theorem measurableSet_accepts {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (p : Parameters.RoundParameters) (kind : Kind) {w : Ω → Amounts k}
    {o : Ω → Observed k b} (hw : Measurable w)
    (ho : ∀ i, Measurable (fun ω => candidateCode (o ω).read i)) :
    MeasurableSet {ω | (selectTest p kind (w ω) (o ω)).isSome = true} := by
  let passed : AcceptanceCode k b → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hm : Measurable passed := measurable_const.sumElim measurable_const
  convert (hm.comp (measurable_selectTest p kind hw ho)) (measurableSet_singleton true) using 1
  ext ω
  cases he : selectTest p kind (w ω) (o ω) <;> simp [passed, acceptanceCode, he]

/-- Once a feasible measured plan is witnessed outside the five failure
events, the actual finite test accepts with the advertised probability. -/
theorem measured_acceptance_rate {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    {kind : Kind} (E : FailureEvents kind) (w : Amounts k) (a : ℝ) (hw : WeightsValid w a)
    (o : Seed → Observed k b) (ho : ∀ i, Measurable (fun seed => candidateCode (o seed).read i))
    (hwitness : ∀ seed ∉ E.all, Feasible p kind w (o seed)) :
    MeasurableSet {seed | (selectTest p kind w (o seed)).isSome = true} ∧
      successFloor kind ≤ seedLaw {seed | (selectTest p kind w (o seed)).isSome = true} := by
  refine ⟨measurableSet_accepts p kind (measurable_const (a := w)) ho,
    E.success_probability _ ?_⟩
  intro seed hseed
  exact (selectTest_certified p hp kind w a hw (o seed)).2 (hwitness seed hseed)


theorem seed_rankPair_law (d : ℕ) :
    seedLaw.map (fun u => GridStage.rankPair u d) = GridStage.pairLaw := by
  let block (u : Seed) (i : Fin 2) : Point := u (d + i.val)
  have hb : Measurable block := Measurable.of_eval fun i => measurable_pi_apply (d + i.val)
  have hi : Function.Injective (fun i : Fin 2 => d + i.val) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel he)
  have hblock :
      seedLaw.map block = Measure.pi (fun _ : Fin 2 => (volume : Measure Point)) := by
    unfold seedLaw block
    rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]
  change seedLaw.map (MeasurableEquiv.finTwoArrow ∘ block) = _
  rw [← Measure.map_map MeasurableEquiv.finTwoArrow.measurable hb, hblock,
    (measurePreserving_finTwoArrow (volume : Measure Point)).map_eq]



def repairAnalysisStep {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (z : TrialReplay.RepairData k b × GridStage.Ranks) : TrialReplay.RepairData k b :=
  (TrialReplay.repairOfferCode kind z.1 z.2.1 z.2.2).elim (fun _ => z.1) fun o =>
    TrialReplay.repairFinishCode kind o z.1 (M.mass o.2 o.1)

set_option maxHeartbeats 900000 in
-- Infer measurability for the finite state and a fixed reply.
private theorem measurable_repairTableFinish {k b : ℕ} (kind : Kind)
    (M : Thresholds.MassTable k b) :
    Measurable (fun z : TrialReplay.RepairData k b × (Fin b × Agent k) =>
      TrialReplay.repairFinishCode kind z.2 z.1 (M.mass z.2.2 z.2.1)) := by
  apply measurable_from_prod_countable_left
  intro o
  let f (s : TrialReplay.RepairData k b) := (o, s, M.mass o.2 o.1)
  have hf : Measurable f :=
    (measurable_const (a := o)).prodMk
      (measurable_id.prodMk (measurable_const (a := M.mass o.2 o.1)))
  have h := (TrialReplay.measurable_repairFinishCode (k := k) (b := b) kind).comp hf
  simpa only [Function.comp_def, f] using h

theorem measurable_repairAnalysisStep {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b) :
    Measurable (repairAnalysisStep kind M) := by
  let X := TrialReplay.RepairData k b
  let C := Unit ⊕ (Fin b × Agent k)
  let Z := X × GridStage.Ranks
  let finish (z : X × C) : X :=
    z.2.elim (fun _ => z.1) fun o => TrialReplay.repairFinishCode kind o z.1 (M.mass o.2 o.1)
  have hmiss : Measurable (fun z : X × Unit => z.1) := measurable_fst
  have hfinish : Measurable finish :=
    Replay.measurable_prod_sum hmiss (measurable_repairTableFinish kind M)
  have hchoice : Measurable (fun z : Z => TrialReplay.repairOfferCode kind z.1 z.2.1 z.2.2) :=
    TrialReplay.measurable_repairOfferCode (k := k) (b := b) kind
  have hargs : Measurable (fun z : Z => (z.1, TrialReplay.repairOfferCode kind z.1 z.2.1 z.2.2)) :=
    measurable_fst.prodMk hchoice
  exact hfinish.comp hargs

private theorem repairData_state {k b : ℕ} (S : RepairStage.State k b) :
    (TrialReplay.repairData S).state = S := by cases S; rfl

theorem repairAnalysisStep_eq_attempt {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (ranks : GridStage.Ranks) (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ)
    (hEval : RepairReplay.Evaluates M G eval) :
    (repairAnalysisStep kind M (S, ranks)).state =
      (RepairStage.attempt kind S.state G ranks.1 ranks.2 eval).next := by
  cases he : RepairStage.chooseOffer kind S.state ranks.1 ranks.2 with
  | none =>
    have htag : TrialReplay.repairOfferCode kind S ranks.1 ranks.2 = .inl () := by
      unfold TrialReplay.repairOfferCode
      rw [he]
      rfl
    simp [repairAnalysisStep, htag, RepairStage.attempt, he]
  | some o =>
    have htag : TrialReplay.repairOfferCode kind S ranks.1 ranks.2 = .inr (o.cell, o.agent) := by
      unfold TrialReplay.repairOfferCode
      rw [he]
      rfl
    have hv : eval (RepairStage.evalFor G o) = M.mass o.agent o.cell := hEval o
    simp only [repairAnalysisStep, htag, Sum.elim_inr, RepairStage.attempt, he, hv,
      TrialReplay.repairFinishCode, repairData_state]

private theorem repairAnalysisStep_ref {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (ranks : GridStage.Ranks) :
    (repairAnalysisStep kind M (S, ranks)).2.1 = S.2.1 := by
  unfold repairAnalysisStep
  cases ho : TrialReplay.repairOfferCode kind S ranks.1 ranks.2 with
  | inl _ => rfl
  | inr o =>
    change (RepairStage.finish kind S.state ⟨o.1, o.2⟩
      (M.mass o.2 o.1)).reference = _
    unfold RepairStage.finish
    cases RepairStage.victim kind S.state ⟨o.1, o.2⟩ (M.mass o.2 o.1) <;> rfl

def repairAnalysis {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (seed : Seed) : ℕ → TrialReplay.RepairData k b
  | 0 => S
  | t + 1 => repairAnalysisStep kind M (repairAnalysis kind M S seed t,
    GridStage.rankPair seed (2 * t))

theorem measurable_repairAnalysis {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (t : ℕ) : Measurable (fun seed => repairAnalysis kind M S seed t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    exact (measurable_repairAnalysisStep kind M).comp
      (ih.prodMk ((measurable_pi_apply (2 * t)).prodMk (measurable_pi_apply (2 * t + 1))))

theorem repairAnalysis_prefix {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (u v : Seed) (t : ℕ) (he : ∀ j < 2 * t, u j = v j) :
    repairAnalysis kind M S u t = repairAnalysis kind M S v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he' : GridStage.rankPair u (2 * t) = GridStage.rankPair v (2 * t) :=
      Prod.ext (he _ (by omega)) (he _ (by omega))
    rw [repairAnalysis, repairAnalysis, ih (fun j hj => he j (by omega)), he']

theorem repairAnalysis_eq_ideal {k b T : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (G : TrialReplay.Grid b) (profile : Profile k)
    (hEval : RepairReplay.Evaluates M G (TrialReplay.runEval profile))
    (seed : Seed) (t : ℕ) (ht : t ≤ T) :
    (repairAnalysis kind M S seed t).state =
      TrialReplay.repairIdeal kind profile G (GridStage.rankBlock seed 0 T) S.state t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < T := ht
    rw [repairAnalysis, repairAnalysisStep_eq_attempt kind M _ _ G _ hEval, ih ht'.le,
      TrialReplay.repairIdeal, dite_eq_left ht']
    simp [GridStage.rankBlock]

private theorem measurable_score_kind (kind : Kind) : Measurable (RepairStage.score kind) := by
  cases kind
  · exact measurable_id
  · exact measurable_neg

private theorem measurable_repairRemaining {k b : ℕ} (kind : Kind) (θ : Fin b → ℝ) :
    Measurable (fun S : TrialReplay.RepairData k b => RepairStage.belowCount kind S.state θ) := by
  have hf (j : Fin b) : Measurable
      (fun S : TrialReplay.RepairData k b => RepairStage.belowCell kind S.state θ j) := by
    apply measurable_finset_iff.2
    intro i
    apply measurableSet_setOfPred.1
    have hl : MeasurableSet {S : TrialReplay.RepairData k b | i ∈ S.state.lists j} :=
      (MeasurableSet.of_discrete : MeasurableSet {L : Finset (Agent k) | i ∈ L}).preimage
        ((measurable_pi_apply j).comp measurable_fst)
    have hm : Measurable (fun S : TrialReplay.RepairData k b => S.state.mass j i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd.snd)
    have hlt := measurableSet_lt ((measurable_score_kind kind).comp hm)
      (measurable_const (a := RepairStage.score kind (θ j)))
    simpa only [RepairStage.belowCell, Finset.mem_filter, Set.ofPred_and, Function.comp_def]
      using hl.inter hlt
  unfold RepairStage.belowCount
  exact Finset.measurable_sum Finset.univ fun j _ =>
    ((measurable_of_countable fun s : Finset (Agent k) => s.card)).comp (hf j)

private theorem measurable_repairDeficitSum {k b : ℕ} (kind : Kind) :
    Measurable (fun S : TrialReplay.RepairData k b => RepairStage.totalDeficit kind S.state) := by
  unfold RepairStage.totalDeficit RepairStage.total
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (measurable_pi_apply j).comp (TrialReplay.measurable_repairDeficit kind)

private theorem measurable_repairLevel {k b : ℕ} (kind : Kind) (θ : Fin b → ℝ) :
    Measurable (fun S : TrialReplay.RepairData k b => RepairReplay.level kind S.state θ) := by
  unfold RepairReplay.level
  apply Finset.measurable_sum
  intro j _
  have h : Measurable (fun S : TrialReplay.RepairData k b => S.state.reference j) :=
    (measurable_pi_apply j).comp measurable_snd.fst
  have hs := (measurable_score_kind kind).comp h
  exact measurable_const.max (hs.sub (measurable_const (a := RepairStage.score kind (θ j))))

def repairBad {k b : ℕ} (kind : Kind) (θ : Fin b → ℝ) : Set (TrialReplay.RepairData k b) :=
  {S | 2 * RepairReplay.level kind S.state θ < RepairStage.totalDeficit kind S.state}

theorem measurableSet_repairBad {k b : ℕ} (kind : Kind) (θ : Fin b → ℝ) :
    MeasurableSet (repairBad (k := k) kind θ) :=
  measurableSet_lt ((measurable_const (a := (2 : ℝ))).mul (measurable_repairLevel kind θ))
    (measurable_repairDeficitSum kind)

private theorem attempt_agrees {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : RepairStage.State k b) (r : Agent k) (hS : RepairStage.Agrees S M r)
    (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ) (hEval : RepairReplay.Evaluates M G eval)
    (u v : Point) :
    RepairStage.Agrees (RepairStage.attempt kind S G u v eval).next M r := by
  cases ho : RepairStage.chooseOffer kind S u v with
  | none => simpa [RepairStage.attempt, ho] using hS
  | some o =>
    have hr : eval (RepairStage.evalFor G o) = M.mass o.agent o.cell := hEval o
    simpa [RepairStage.attempt, ho] using RepairStage.finish_agrees kind hS o _ hr

private theorem repairAnalysis_preserves {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (r : Agent k) (hS : S.state.Valid)
    (ha : RepairStage.Agrees S.state M r) (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ)
    (hEval : RepairReplay.Evaluates M G eval) (seed : Seed) (t : ℕ) :
    let R := (repairAnalysis kind M S seed t).state
    R.Valid ∧ RepairStage.Agrees R M r ∧ ∀ j, (R.lists j).card = (S.1 j).card := by
  dsimp only
  induction t with
  | zero => exact ⟨hS, ha, fun _ => rfl⟩
  | succ t ih =>
    let pre := repairAnalysis kind M S seed t
    let rank := GridStage.rankPair seed (2 * t)
    have hh : pre.state.Valid ∧ RepairStage.Agrees pre.state M r ∧
        ∀ j, (pre.state.lists j).card = (S.1 j).card := ih
    rw [repairAnalysis, repairAnalysisStep_eq_attempt kind M _ _ G _ hEval]
    have hs := RepairStage.attempt_progress kind pre.state (fun _ => 0) G rank.1 rank.2 eval hh.1
    exact ⟨hs.2.1, attempt_agrees kind M pre.state r hh.2.1 G eval hEval rank.1 rank.2,
      fun j => (hs.2.2.1 j).trans (hh.2.2 j)⟩

private theorem repair_listed_card {k b : ℕ} (S : RepairStage.State k b) (hS : S.Valid) :
    (RepairStage.listed S).card = ∑ j, (S.lists j).card := by
  unfold RepairStage.listed
  apply Finset.card_biUnion
  exact fun j _ j' _ hne => hS.2 j j' hne

private theorem repairAnalysis_progress {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (r : Agent k) (hS : S.state.Valid)
    (ha : RepairStage.Agrees S.state M r) (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ)
    (hEval : RepairReplay.Evaluates M G eval) (θ : Fin b → ℝ) (seed : Seed) (t : ℕ) :
    let pre := (repairAnalysis kind M S seed t).state
    let post := (repairAnalysis kind M S seed (t + 1)).state
    RepairStage.totalDeficit kind post ≤ RepairStage.totalDeficit kind pre ∧
      RepairStage.belowCount kind post θ ≤ RepairStage.belowCount kind pre θ ∧
      RepairReplay.level kind post θ = RepairReplay.level kind pre θ := by
  dsimp only
  let pre := repairAnalysis kind M S seed t
  let rank := GridStage.rankPair seed (2 * t)
  have hs := (repairAnalysis_preserves kind M S r hS ha G eval hEval seed t).1
  have hp := RepairStage.attempt_progress kind pre.state θ G rank.1 rank.2 eval hs
  have hstep : (repairAnalysis kind M S seed (t + 1)).state =
      (RepairStage.attempt kind pre.state G rank.1 rank.2 eval).next :=
    repairAnalysisStep_eq_attempt kind M pre rank G eval hEval
  refine ⟨hstep.symm ▸ hp.2.2.2.1, hstep.symm ▸ hp.2.2.2.2.1, ?_⟩
  have href : (repairAnalysis kind M S seed (t + 1)).state.reference = pre.state.reference :=
    repairAnalysisStep_ref kind M pre rank
  simp only [RepairReplay.level, href, pre]

private def extendPrefix (t : ℕ) (z : Fin t → Point) : Seed :=
  fun n => if h : n < t then z ⟨n, h⟩ else 0

private theorem measurable_extendPrefix (t : ℕ) : Measurable (extendPrefix t) := by
  apply Measurable.of_eval
  intro n
  by_cases h : n < t
  · simpa only [extendPrefix, dite_eq_left h] using
      (measurable_pi_apply (X := fun _ : Fin t => Point) ⟨n, h⟩)
  · simpa only [extendPrefix, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin t → Point => (0 : Point)))

private theorem repairAnalysis_drift {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (r : Agent k) (hS : S.state.Valid) (ha : RepairStage.Agrees S.state M r)
    (hk : 0 < k) (hcap : ((RepairStage.listed S.state).card : ℝ) ≤ Thresholds.δ * k / 2)
    (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ) (hEval : RepairReplay.Evaluates M G eval)
    (θ : Fin b → ℝ) (hθ : RepairReplay.ThresholdCount kind M θ) (t : ℕ) :
    seedLaw {ω | repairAnalysis kind M S ω t ∈ repairBad kind θ} *
        ENNReal.ofReal (Thresholds.δ / 4) ≤
      seedLaw (Repair.progress (fun n => {ω | repairAnalysis kind M S ω n ∈ repairBad kind θ})
        (fun n ω => RepairStage.belowCount kind (repairAnalysis kind M S ω n).state θ) t) := by
  let count (s : TrialReplay.RepairData k b) := RepairStage.belowCount kind s.state θ
  let first := 2 * t
  let obs (z : Fin first → Point) := repairAnalysis kind M S (extendPrefix first z) t
  have hobs : Measurable obs :=
    (measurable_repairAnalysis kind M S t).comp (measurable_extendPrefix first)
  let X := Set.range obs
  let observed (z : Fin first → Point) : X := ⟨obs z, ⟨z, rfl⟩⟩
  have hseen : Measurable observed := hobs.subtype_mk
  let active : Set X := Subtype.val ⁻¹' repairBad kind θ
  have hactive : MeasurableSet active := (measurableSet_repairBad kind θ).preimage measurable_subtype_coe
  let E : Set (X × Seed) := {u | u.1 ∈ active ∧
    count (repairAnalysisStep kind M (u.1.val, GridStage.rankPair u.2 0)) < count u.1.val}
  have hcount := measurable_repairRemaining (k := k) kind θ
  have hpair : Measurable (fun u : Seed => GridStage.rankPair u 0) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hA : MeasurableSet E := by
    have hpre : Measurable (fun u : X × Seed => u.1.val) := measurable_subtype_coe.comp measurable_fst
    have hpost := (measurable_repairAnalysisStep kind M).comp
      (hpre.prodMk (hpair.comp measurable_snd))
    exact (hactive.preimage measurable_fst).inter
      (measurableSet_lt (hcount.comp hpost) (hcount.comp hpre))
  have hsection (x : X) (hx : x ∈ active) :
      ENNReal.ofReal (Thresholds.δ / 4) ≤ seedLaw (Prod.mk x ⁻¹' E) := by
    obtain ⟨ranks, hprefix⟩ := x.property
    have hpres := repairAnalysis_preserves kind M S r hS ha G eval hEval
      (extendPrefix first ranks) t
    have hpreValue : (repairAnalysis kind M S (extendPrefix first ranks) t) = x.val := hprefix
    rw [hpreValue] at hpres
    have hc : (RepairStage.listed x.val.state).card = (RepairStage.listed S.state).card := by
      rw [repair_listed_card _ hpres.1, repair_listed_card _ hS]
      exact Finset.sum_congr rfl fun j _ => hpres.2.2 j
    have hc' : ((RepairStage.listed x.val.state).card : ℝ) ≤ Thresholds.δ * k / 2 := by
      rw [hc]
      exact hcap
    let improve : Set GridStage.Ranks := {rank |
      count (repairAnalysisStep kind M (x.val, rank)) < count x.val}
    have hm : MeasurableSet improve := measurableSet_lt
      (hcount.comp ((measurable_repairAnalysisStep kind M).comp
        (measurable_const.prodMk measurable_id))) measurable_const
    have he : Prod.mk x ⁻¹' E = (fun u : Seed => GridStage.rankPair u 0) ⁻¹' improve := by
      ext u
      simp [E, improve, hx]
    rw [he, ← Measure.map_apply hpair hm, seed_rankPair_law]
    have hd := RepairReplay.one_step_drift kind x.val.state M r θ G eval hpres.1 hpres.2.1
      hk hc' hθ hEval hx
    have hevents :
        improve = {rank : GridStage.Ranks |
          RepairStage.belowCount kind (RepairStage.attempt kind x.val.state G rank.1 rank.2 eval).next θ <
            RepairStage.belowCount kind x.val.state θ} := by
      ext rank
      simp only [improve, Set.mem_ofPred_eq, count, repairAnalysisStep_eq_attempt kind M _ _ G eval hEval]
    rw [hevents]
    exact hd
  have hbound := fixedPrefixTail_section_ge first observed hseen E hA active hactive _ hsection
  have hprefix (ω : Seed) :
      (observed (Replay.seedPrefix first ω)).val = repairAnalysis kind M S ω t := by
    change repairAnalysis kind M S (extendPrefix first (Replay.seedPrefix first ω)) t = _
    apply repairAnalysis_prefix kind M S _ _ t
    intro i hi
    simp [extendPrefix, Replay.seedPrefix, first, hi]
  have hpreimage : (observed ∘ Replay.seedPrefix first) ⁻¹' active =
      {ω | repairAnalysis kind M S ω t ∈ repairBad kind θ} := by
    ext ω
    simp only [active, Function.comp_def, Set.mem_preimage, Set.mem_ofPred_eq, hprefix]
  have hfull : ((fun u => (observed (Replay.seedPrefix first u), Replay.seedTail first u)) ⁻¹' E) =
      Repair.progress (fun n => {ω | repairAnalysis kind M S ω n ∈ repairBad kind θ})
        (fun n ω => RepairStage.belowCount kind (repairAnalysis kind M S ω n).state θ) t := by
    ext ω
    simp only [E, active, Set.mem_preimage, Set.mem_ofPred_eq, hprefix, count, Repair.progress]
    change _ ↔ _ ∧ count (repairAnalysis kind M S ω (t + 1)) < count (repairAnalysis kind M S ω t)
    rw [repairAnalysis]
    simp [GridStage.rankPair, Replay.seedTail, first, count]
  rw [hpreimage, hfull] at hbound
  exact hbound

/-- The supplied repair block reaches the manuscript deficit threshold with
failure probability at most one percent at a fixed measured entry. -/
theorem repair_failure_rate {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (r : Agent k) (hS : S.state.Valid) (ha : RepairStage.Agrees S.state M r)
    (hk : 0 < k) (hcap : ((RepairStage.listed S.state).card : ℝ) ≤ Thresholds.δ * k / 2)
    (G : TrialReplay.Grid b) (eval : EvalQuery k → ℝ) (hEval : RepairReplay.Evaluates M G eval)
    (θ : Fin b → ℝ) (hθ : RepairReplay.ThresholdCount kind M θ) :
    let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
    seedLaw {ω | repairAnalysis kind M S ω T ∈ repairBad kind θ} ≤ 1 / 100 := by
  let bad (n : ℕ) : Set Seed := {ω | repairAnalysis kind M S ω n ∈ repairBad kind θ}
  let remaining (n : ℕ) (ω : Seed) := RepairStage.belowCount kind (repairAnalysis kind M S ω n).state θ
  let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
  have hbad (t : ℕ) : MeasurableSet (bad t) :=
    measurable_repairAnalysis kind M S t (measurableSet_repairBad kind θ)
  have hrem (t : ℕ) : Measurable (remaining t) :=
    (measurable_repairRemaining kind θ).comp (measurable_repairAnalysis kind M S t)
  have law : Repair.RepairStepLaw seedLaw Thresholds.δ T bad remaining := by
    refine ⟨fun t _ => hbad t, hbad T, ?_, ?_, ?_, ?_⟩
    · intro t _ ω hw
      have hp := repairAnalysis_progress kind M S r hS ha G eval hEval θ ω t
      change 2 * RepairReplay.level kind (repairAnalysis kind M S ω t).state θ <
        RepairStage.totalDeficit kind (repairAnalysis kind M S ω t).state
      change 2 * RepairReplay.level kind (repairAnalysis kind M S ω (t + 1)).state θ <
        RepairStage.totalDeficit kind (repairAnalysis kind M S ω (t + 1)).state at hw
      rw [hp.2.2] at hw
      exact hw.trans_le hp.1
    · intro t _
      exact repairAnalysis_drift kind M S r hS ha hk hcap G eval hEval θ hθ t
    · intro t _
      exact (hbad t).inter (measurableSet_lt (hrem (t+1)) (hrem t))
    · intro t _ ω
      exact (repairAnalysis_progress kind M S r hS ha G eval hEval θ ω t).2.1
  have hstart (ω : Seed) : remaining 0 ω ≤ k := by
    change RepairStage.belowCount kind S.state θ ≤ k
    calc
      _ ≤ ∑ j, (S.1 j).card := Finset.sum_le_sum fun j _ =>
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = (RepairStage.listed S.state).card := (repair_listed_card _ hS).symm
      _ ≤ k := by simpa using Finset.card_le_univ (RepairStage.listed S.state)
  exact Repair.repair_bound seedLaw Thresholds.δ (by norm_num [Thresholds.δ]) k hk
    bad remaining law hstart

theorem physical_repair_failure_rate {k b : ℕ} (kind : Kind) (M : Thresholds.MassTable k b)
    (S : TrialReplay.RepairData k b) (r : Agent k) (hS : S.state.Valid)
    (ha : RepairStage.Agrees S.state M r)
    (hk : 0 < k) (hcap : ((RepairStage.listed S.state).card : ℝ) ≤ Thresholds.δ * k / 2)
    (G : TrialReplay.Grid b) (profile : Profile k)
    (hEval : RepairReplay.Evaluates M G (TrialReplay.runEval profile))
    (θ : Fin b → ℝ) (hθ : RepairReplay.ThresholdCount kind M θ)
    (h : History k) (qh : QueryHistory k) :
    let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
    seedLaw {ω |
      (TrialReplay.repairTrace kind profile (0, G, GridStage.rankBlock ω 0 T, S) h qh T).work.2.2.2
        ∈ repairBad kind θ} ≤ 1 / 100 := by
  let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
  have he :
      {ω | (TrialReplay.repairTrace kind profile
        (0, G, GridStage.rankBlock ω 0 T, S) h qh T).work.2.2.2 ∈ repairBad kind θ} =
      {ω | repairAnalysis kind M S ω T ∈ repairBad kind θ} := by
    ext ω
    simp only [repairBad, Set.mem_ofPred_eq, TrialReplay.repairTrace_eq_ideal
      kind profile G (GridStage.rankBlock ω 0 T) S h qh T le_rfl,
      repairAnalysis_eq_ideal kind M S G profile hEval ω T (show T ≤ T from le_rfl)]
  change seedLaw {ω | (TrialReplay.repairTrace kind profile
    (0, G, GridStage.rankBlock ω 0 T, S) h qh T).work.2.2.2 ∈ repairBad kind θ} ≤ _
  rw [he]
  exact repair_failure_rate kind M S r hS ha hk hcap G (TrialReplay.runEval profile) hEval θ hθ

open ProbabilityTheory (uniformOn uniformOn_univ)

theorem reference_failure_rate {k b : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) (θ : Fin b → ℝ) :
    (volume : Measure Point) {u | ¬ Thresholds.referenceGood kind M θ (UniformChoice.bin k hk u)}
      ≤ 1 / 10 := by
  classical
  let good := (Finset.univ : Finset (Agent k)).filter (Thresholds.referenceGood kind M θ)
  let bad := (Finset.univ : Finset (Agent k)).filter (fun i => ¬ Thresholds.referenceGood kind M θ i)
  have hcard : good.card + bad.card = k := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Agent k)))
      (p := Thresholds.referenceGood kind M θ)
  have hcast : (good.card : ℝ) + (bad.card : ℝ) = k := by exact_mod_cast hcard
  have hgood : (9 / 10 : ℝ) * k ≤ good.card := Thresholds.reference_rank kind M θ
  have hbad : (bad.card : ℝ) ≤ (k : ℝ) / 10 := by linarith
  have hE :
      {u | ¬ Thresholds.referenceGood kind M θ (UniformChoice.bin k hk u)} =
      (UniformChoice.bin k hk) ⁻¹' (bad : Set (Agent k)) := by
    ext u
    simp [bad]
  rw [hE, ← Measure.map_apply (UniformChoice.measurable_bin k hk) bad.finite_toSet.measurableSet,
    GridStage.agent_bin_law hk, uniformOn_univ, Measure.count_apply_finset, Fintype.card_fin]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  norm_num
  rw [div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  linarith

theorem measurable_seedRankBlock (d m : ℕ) : Measurable (fun u => GridStage.rankBlock u d m) :=
  Measurable.of_eval fun i => (measurable_pi_apply (d + 2 * i.val)).prodMk
    (measurable_pi_apply (d + 2 * i.val + 1))

/-- The two private ranks of every grid frame form iid pairs on the tape. -/
theorem seedRankBlock_law (d m : ℕ) :
    seedLaw.map (fun u => GridStage.rankBlock u d m) =
      Measure.pi (fun _ : Fin m => GridStage.pairLaw) := by
  let idx (p : Fin m × Fin 2) := d + 2 * p.1.val + p.2.val
  have hi : Function.Injective idx := by
    rintro ⟨i, j⟩ ⟨a, b⟩ h
    change d + 2 * i.val + j.val = d + 2 * a.val + b.val at h
    have hj := j.isLt
    have hb := b.isLt
    apply Prod.ext
    · apply Fin.ext
      change i.val = a.val
      omega
    · apply Fin.ext
      change j.val = b.val
      omega
  let sample (u : Seed) (p : Fin m × Fin 2) : Point := u (idx p)
  have hsample : Measurable sample := Measurable.of_eval fun i => measurable_pi_apply (idx i)
  have hraw : seedLaw.map sample =
      Measure.infinitePi (fun _ : Fin m × Fin 2 => (volume : Measure Point)) := by
    unfold sample seedLaw
    exact Measure.map_infinitePi_infinitePi_of_inj hi
  let curry := MeasurableEquiv.curry (Fin m) (Fin 2) Point
  let pack (u : Fin m → Fin 2 → Point) (i : Fin m) : GridStage.Ranks :=
    MeasurableEquiv.finTwoArrow (u i)
  have hpack : Measurable pack := Measurable.of_eval fun i =>
    MeasurableEquiv.finTwoArrow.measurable.comp (measurable_pi_apply i)
  have he : (fun u => GridStage.rankBlock u d m) = (pack ∘ curry) ∘ sample := by
    funext u i
    rfl
  have hcurry : (Measure.infinitePi (fun _ : Fin m × Fin 2 => (volume : Measure Point))).map
      curry = Measure.infinitePi (fun _ : Fin m =>
        Measure.infinitePi (fun _ : Fin 2 => (volume : Measure Point))) :=
    Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin 2) => volume)
  have hpair : (Measure.infinitePi (fun _ : Fin 2 => (volume : Measure Point))).map
      MeasurableEquiv.finTwoArrow = GridStage.pairLaw := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_finTwoArrow (volume : Measure Point)).map_eq
  rw [he, ← Measure.map_map (hpack.comp curry.measurable) hsample, hraw,
    ← Measure.map_map hpack curry.measurable, hcurry]
  change (Measure.infinitePi (fun _ : Fin m =>
      Measure.infinitePi (fun _ : Fin 2 => (volume : Measure Point)))).map
      (fun u i => MeasurableEquiv.finTwoArrow (u i)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => MeasurableEquiv.finTwoArrow.measurable)]
  simp_rw [hpair]
  exact Measure.infinitePi_eq_pi _

theorem physical_grid_iid {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) :
    seedLaw.map (fun u => (GridStage.trace hk policy h qh m
      (GridStage.rankBlock u d m)).raw) =
      Measure.pi (fun _ : Fin m => GridStage.averageLaw profile) := by
  let sample := fun r => (GridStage.trace hk policy h qh m r).raw
  have hm : Measurable sample := GridStage.measurable_trace_raw hk policy h qh m
  change seedLaw.map (sample ∘ fun u => GridStage.rankBlock u d m) = _
  rw [← Measure.map_map hm (measurable_seedRankBlock d m), seedRankBlock_law]
  exact GridStage.trace_raw_iid hk profile hn policy hp h qh m

theorem physical_grid_ae_valid {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hp : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) :
    ∀ᵐ u ∂seedLaw, GridStage.GoodRaw
      (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw := by
  have hs := GridStage.trace_ae_not_rejected hk profile hn policy hp h qh m
  rw [← seedRankBlock_law d m] at hs
  filter_upwards [ae_of_ae_map (measurable_seedRankBlock d m).aemeasurable hs] with u hu
  by_contra hbad
  exact hu (by simp [GridStage.finish,hbad])

theorem measure_ownedCell_eq_rankGap (μ : Measure Point) [NullSingletonClass μ]
    {m : ℕ} (raw : Fin m → Point) (j : Fin (m + 1)) :
    μ (GridCells.ownedCell raw j) = μ (GridMoments.gap raw j) := by
  apply measure_congr
  have hboundary : ∀ᵐ y ∂μ, y ∉ Set.range raw :=
    (Set.finite_range raw).countable.ae_notMem μ
  filter_upwards [hboundary] with y hy
  apply propext
  rw [GridCells.mem_ownedCell_iff, Fin.ext_iff]
  change (Finset.univ.filter fun i => raw i ≤ y).card = j.val ↔
    (Finset.univ.filter fun i => raw i < y).card = j.val
  have he : (Finset.univ.filter fun i => raw i ≤ y) =
      (Finset.univ.filter fun i => raw i < y) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hle => lt_of_le_of_ne hle (fun eq => hy ⟨i, eq⟩), le_of_lt⟩
  rw [he]

theorem measurable_ownedCell_mass (μ : Measure Point) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {m : ℕ} (j : Fin (m + 1)) : Measurable (fun raw : Fin m → Point =>
      μ (GridCells.ownedCell raw j)) := by
  simpa only [measure_ownedCell_eq_rankGap] using GridMoments.measurable_gap_mass μ j

theorem physical_grid_cell_thirdMoment {k : ℕ} (hk : 0 < k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hl : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) (j : Fin (m + 1)) :
    let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
    let μ := GridStage.averageLaw profile
    (∫⁻ u, (μ (GridCells.ownedCell (raw u) j)) ^ 3 ∂seedLaw) =
      (((m + 3).choose 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
  let μ := GridStage.averageLaw profile
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (GridStage.averageLaw profile)
    rw [← GridStage.sample_law hk profile hn policy hl qh]
    infer_instance
  let _ : NullSingletonClass μ := ⟨fun _ => by
    simp [μ, GridStage.averageLaw, Measure.smul_apply, Measure.finsetSum_apply]⟩
  have hmraw : Measurable raw := (GridStage.measurable_trace_raw hk policy h qh m).comp
    (measurable_seedRankBlock d m)
  have hm : Measurable (fun raw : Fin m → Point => (μ (GridCells.ownedCell raw j)) ^ 3) :=
    (measurable_ownedCell_mass μ j).pow_const _
  change (∫⁻ u, (μ (GridCells.ownedCell (raw u) j)) ^ 3 ∂seedLaw) = _
  rw [← lintegral_map hm hmraw, show seedLaw.map raw = GridMoments.iid μ (Fin m) from
    physical_grid_iid hk profile hn policy hl h qh m d]
  simp only [measure_ownedCell_eq_rankGap]
  exact GridMoments.rank_grid_moments μ j

private theorem measurable_thresholdScore (kind : Thresholds.Kind) :
    Measurable (Thresholds.better kind) := by
  cases kind
  · exact measurable_id
  · exact measurable_neg

theorem measurableSet_referenceGood {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (kind : Thresholds.Kind) (M : Ω → Thresholds.MassTable k b) (θ : Ω → Fin b → ℝ)
    (hm : ∀ i j, Measurable (fun w => (M w).mass i j))
    (ht : ∀ j, Measurable (fun w => θ w j)) (ref : Agent k) :
    MeasurableSet {w | Thresholds.referenceGood kind (M w) (θ w) ref} := by
  let excess (i : Agent k) (w : Ω) := Thresholds.excess kind (M w) (θ w) i
  have hex (i : Agent k) : Measurable (excess i) := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.max (((measurable_thresholdScore kind).comp (hm i j)).sub
      ((measurable_thresholdScore kind).comp (ht j)))
  let good (s : Finset (Agent k)) : Set Ω :=
    {w | (s.card : ℝ) ≤ (k : ℝ) / 20 →
      (k : ℝ) / 20 ≤ ((Finset.univ.filter fun i => i ∉ s ∧ excess ref w ≤ excess i w).card : ℝ)}
  have he : {w | Thresholds.referenceGood kind (M w) (θ w) ref} = ⋂ s, good s := by
    ext w
    simp [good, excess, Thresholds.referenceGood, Thresholds.ReferenceGood]
  rw [he]
  apply MeasurableSet.iInter
  intro s
  by_cases hc : (s.card : ℝ) ≤ (k : ℝ) / 20
  · let high (w : Ω) := Finset.univ.filter fun i => i ∉ s ∧ excess ref w ≤ excess i w
    have hh : Measurable high := by
      apply measurable_finset_iff.2
      intro i
      apply measurableSet_setOfPred.1
      by_cases hi : i ∈ s
      · simp [high, hi]
      · simpa only [high, Finset.mem_filter, Finset.mem_univ, true_and, hi, not_false_eq_true]
          using measurableSet_le (hex ref) (hex i)
    have hm' : Measurable (fun w : Ω => ((high w).card : ℝ)) :=
      (measurable_of_countable (fun f : Finset (Agent k) => (f.card : ℝ))).comp hh
    simpa only [good, hc, true_implies, high] using
      measurableSet_le (measurable_const (a := (k : ℝ) / 20)) hm'
  · simp [good, hc]

/-- Condition on a measured grid prefix. Every prefix gives the same uniform
law for the reference draw, regardless of its normalized mass table. -/
theorem reference_failure_after_prefix {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (hk : 0 < k) (d : ℕ) (obs : (Fin d → Point) → Ω) (ho : Measurable obs)
    (kind : Thresholds.Kind) (M : Ω → Thresholds.MassTable k b) (θ : Ω → Fin b → ℝ)
    (hm : ∀ i j, Measurable (fun w => (M w).mass i j))
    (ht : ∀ j, Measurable (fun w => θ w j)) :
    let bad : Set Seed := {u |
      let x := obs (Replay.seedPrefix d u)
      ¬ Thresholds.referenceGood kind (M x) (θ x) (UniformChoice.bin k hk (u d))}
    MeasurableSet bad ∧ seedLaw bad ≤ 1 / 10 := by
  dsimp only
  let ref (u : Seed) := UniformChoice.bin k hk (u 0)
  let E : Set (Ω × Seed) := {z | ¬ Thresholds.referenceGood kind (M z.1) (θ z.1) (ref z.2)}
  have hE : MeasurableSet E := by
    have he : E = ⋃ i : Agent k,
        {w : Ω | ¬ Thresholds.referenceGood kind (M w) (θ w) i} ×ˢ (ref ⁻¹' {i}) := by
      ext w
      simp only [E, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨ref w.2, h, rfl⟩, fun ⟨i, hf, hi⟩ => hi ▸ hf⟩
    rw [he]
    exact MeasurableSet.iUnion fun i =>
      ((measurableSet_referenceGood kind M θ hm ht i).compl).prod
        (((UniformChoice.measurable_bin k hk).comp (measurable_pi_apply 0))
          (measurableSet_singleton i))
  have hsections (w : Ω) : seedLaw (Prod.mk w ⁻¹' E) ≤ 1 / 10 := by
    let fail : Set Point := {r | ¬ Thresholds.referenceGood kind (M w) (θ w) (UniformChoice.bin k hk r)}
    have hf : MeasurableSet fail :=
      (UniformChoice.measurable_bin k hk)
        (MeasurableSet.of_discrete :
          MeasurableSet {i : Agent k | ¬ Thresholds.referenceGood kind (M w) (θ w) i})
    have he : Prod.mk w ⁻¹' E = (fun u : Seed => u 0) ⁻¹' fail := rfl
    have hmap : seedLaw.map (fun u : Seed => u 0) = (volume : Measure Point) := by
      unfold seedLaw
      exact Measure.infinitePi_map_eval (fun _ : ℕ => (volume : Measure Point)) 0
    rw [he, ← Measure.map_apply (measurable_pi_apply 0) hf, hmap]
    exact reference_failure_rate hk kind (M w) (θ w)
  have hh := measurable_fixedPrefixTail d obs ho hE
  have hp := fixedPrefixTail_section_le d obs ho E hE _ hsections
  simpa only [E, ref, Replay.seedTail, Nat.add_zero, Set.preimage_ofPred_eq] using And.intro hh hp

private theorem quantile_exists (k : ℕ) (hk : 0 < k) :
    ∃ r : Fin k, Thresholds.δ * (k : ℝ) ≤ (r.val : ℝ) + 1 ∧
      (r.val : ℝ) < Thresholds.δ * k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hδ : 0 < Thresholds.δ := by norm_num [Thresholds.δ]
  have hδ' : Thresholds.δ ≤ 1 := by norm_num [Thresholds.δ]
  exact FiniteRank.exists_quantile_position (mul_pos hδ hkR)
    (mul_le_of_le_one_left hkR.le hδ')

/-- Select the rank before reading the mass table. This makes the
manuscript's quantile a measurable function of all measured cell masses. -/
def thresholdCode {k b : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) (j : Fin b) : ℝ :=
  let r := (quantile_exists k hk).choose
  let score (i : Agent k) := Thresholds.better kind (M.mass i j)
  M.mass (FiniteRank.descending score r) j

theorem thresholdCode_threshold {k b : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) : Thresholds.Threshold kind M (thresholdCode hk kind M) := by
  intro j
  let r := (quantile_exists k hk).choose
  let score (i : Agent k) := Thresholds.better kind (M.mass i j)
  obtain ⟨lo, hi⟩ := (quantile_exists k hk).choose_spec
  obtain ⟨hw, hs⟩ := FiniteRank.descending_rank_counts score r
  have hw' : (r.val : ℝ) + 1 ≤ ((Finset.univ.filter fun i =>
      score (FiniteRank.descending score r) ≤ score i).card : ℝ) := by exact_mod_cast hw
  have hs' : ((Finset.univ.filter fun i =>
      score (FiniteRank.descending score r) < score i).card : ℝ) ≤ r.val := by exact_mod_cast hs
  exact ⟨lo.trans hw', hs'.trans_lt hi⟩

private theorem threshold_unique {k b : ℕ} (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) (θ ψ : Fin b → ℝ)
    (hθ : Thresholds.Threshold kind M θ) (hψ : Thresholds.Threshold kind M ψ) : θ = ψ := by
  funext j
  have hf (u v : ℝ) (huv : Thresholds.better kind u < Thresholds.better kind v) :
      ((Finset.univ.filter fun i => Thresholds.better kind v ≤
          Thresholds.better kind (M.mass i j)).card : ℝ) ≤
        ((Finset.univ.filter fun i => Thresholds.better kind u <
          Thresholds.better kind (M.mass i j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact huv.trans_le hi)
  have he : Thresholds.better kind (θ j) = Thresholds.better kind (ψ j) := by
    rcases lt_trichotomy (Thresholds.better kind (θ j)) (Thresholds.better kind (ψ j)) with h | h | h
    · exact False.elim ((not_lt_of_ge ((hψ j).1.trans (hf _ _ h))) (hθ j).2)
    · exact h
    · exact False.elim ((not_lt_of_ge ((hθ j).1.trans (hf _ _ h))) (hψ j).2)
  cases kind <;> simpa [Thresholds.better] using he

theorem thresholdCode_upper {k b : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) (j : Fin b) :
    match kind with
    | .cake => thresholdCode hk kind M j ≤ M.mean j / Thresholds.δ
    | .burntCake => thresholdCode hk kind M j ≤ M.mean j / (1 - Thresholds.δ) := by
  obtain ⟨θ, ht, hb⟩ := Thresholds.threshold_exists kind M hk
  have he := threshold_unique kind M _ _ (thresholdCode_threshold hk kind M) ht
  rw [he]
  cases kind <;> exact hb j

theorem measurable_thresholdCode {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (hk : 0 < k) (kind : Thresholds.Kind) (M : Ω → Thresholds.MassTable k b)
    (hM : ∀ i j, Measurable (fun w => (M w).mass i j)) (j : Fin b) :
    Measurable (fun w => thresholdCode hk kind (M w) j) := by
  let r := (quantile_exists k hk).choose
  let score (w : Ω) (i : Agent k) := Thresholds.better kind ((M w).mass i j)
  have hs : Measurable score :=
    Measurable.of_eval fun i => (measurable_thresholdScore kind).comp (hM i j)
  have ha : Measurable (fun w => FiniteRank.descending (score w) r) :=
    (FiniteSorting.measurable_revTupleSortSlot r).comp hs
  have hm : Measurable (fun w i => (M w).mass i j) :=
    Measurable.of_eval fun i => hM i j
  change Measurable (fun w => (M w).mass (FiniteRank.descending (score w) r) j)
  exact measurable_apply_fin (f := fun w i => (M w).mass i j) (i := fun w => FiniteRank.descending (score w) r) hm ha

theorem measurable_gridTableMass {k m : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (i : Agent k) (j : Fin (m + 1)) :
    Measurable (fun x : Fin m → Point => (TrialReplay.gridMassTable profile x hn).mass i j) :=
  ENNReal.measurable_toReal.comp (measurable_ownedCell_mass (profile i).measure j)

theorem physical_reference_failure_rate {k : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) :
    let bad : Set Seed := {u |
      let x := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
      let M := TrialReplay.gridMassTable profile x hn
      ¬ Thresholds.referenceGood kind M (thresholdCode hk kind M)
        (UniformChoice.bin k hk (u (d + 2 * m)))}
    MeasurableSet bad ∧ seedLaw bad ≤ 1 / 10 := by
  dsimp only
  let last := d + 2 * m
  let ranks (w : Fin last → Point) (i : Fin m) : GridStage.Ranks :=
    (w ⟨d + 2 * i.val, by have := i.isLt; omega⟩,
      w ⟨d + 2 * i.val + 1, by have := i.isLt; omega⟩)
  have hmRanks : Measurable ranks := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply (⟨d + 2 * i.val, by have := i.isLt; omega⟩ : Fin last)).prodMk
      (measurable_pi_apply (⟨d + 2 * i.val + 1, by have := i.isLt; omega⟩ : Fin last))
  let obs (w : Fin last → Point) := (GridStage.trace hk policy h qh m (ranks w)).raw
  have hObs : Measurable obs := (GridStage.measurable_trace_raw hk policy h qh m).comp hmRanks
  let M (x : Fin m → Point) := TrialReplay.gridMassTable profile x hn
  let θ (x : Fin m → Point) := thresholdCode hk kind (M x)
  have hM := measurable_gridTableMass (m := m) profile hn
  have hθ := measurable_thresholdCode hk kind M hM
  exact reference_failure_after_prefix hk last obs hObs kind M θ hM hθ

private theorem measurable_repairAnalysisFamilyStep {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (kind : Kind) (M : Ω → Thresholds.MassTable k b)
    (hm : ∀ i j, Measurable (fun ω => (M ω).mass i j)) :
    Measurable (fun z : Ω × (TrialReplay.RepairData k b × GridStage.Ranks) =>
      repairAnalysisStep kind (M z.1) z.2) := by
  let X := Ω × (TrialReplay.RepairData k b × GridStage.Ranks)
  let C := Fin b × Agent k
  let result (z : X × (Unit ⊕ C)) :=
    z.2.elim (fun _ => z.1.2.1) fun o =>
      TrialReplay.repairFinishCode kind o z.1.2.1 ((M z.1.1).mass o.2 o.1)
  have hnone : Measurable (fun z : X × Unit => z.1.2.1) := measurable_fst.snd.fst
  have hsome : Measurable (fun z : X × C =>
      TrialReplay.repairFinishCode kind z.2 z.1.2.1 ((M z.1.1).mass z.2.2 z.2.1)) := by
    apply measurable_from_prod_countable_left
    intro o
    let f (z : X) := (o, z.2.1, (M z.1).mass o.2 o.1)
    have hf : Measurable f :=
      (measurable_const (a := o)).prodMk (measurable_snd.fst.prodMk
        ((hm o.2 o.1).comp measurable_fst))
    have he := (TrialReplay.measurable_repairFinishCode (k := k) (b := b) kind).comp hf
    simpa only [Function.comp_def, f] using he
  have hresult : Measurable result := Replay.measurable_prod_sum hnone hsome
  have hc : Measurable (fun z : X => TrialReplay.repairOfferCode kind z.2.1 z.2.2.1 z.2.2.2) :=
    (TrialReplay.measurable_repairOfferCode (k := k) (b := b) kind).comp measurable_snd
  exact hresult.comp (measurable_id.prodMk hc)

theorem measurable_repairAnalysis_family {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (kind : Kind) (M : Ω → Thresholds.MassTable k b)
    (hm : ∀ i j, Measurable (fun ω => (M ω).mass i j))
    (S : Ω → TrialReplay.RepairData k b) (hs : Measurable S) (t : ℕ) :
    Measurable (fun z : Ω × Seed => repairAnalysis kind (M z.1) (S z.1) z.2 t) := by
  induction t with
  | zero => exact hs.comp measurable_fst
  | succ t ih =>
    have hr : Measurable (fun z : Ω × Seed => GridStage.rankPair z.2 (2 * t)) :=
      ((measurable_pi_apply (2 * t)).comp measurable_snd).prodMk
        ((measurable_pi_apply (2 * t + 1)).comp measurable_snd)
    exact (measurable_repairAnalysisFamilyStep kind M hm).comp
      (measurable_fst.prodMk (ih.prodMk hr))

theorem measurableSet_repairBad_family {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (kind : Kind) (θ : Ω → Fin b → ℝ) (ht : ∀ j, Measurable (fun ω => θ ω j))
    (S : Ω → TrialReplay.RepairData k b) (hs : Measurable S) :
    MeasurableSet {ω | S ω ∈ repairBad kind (θ ω)} := by
  have level : Measurable (fun ω => RepairReplay.level kind (S ω).state (θ ω)) := by
    unfold RepairReplay.level
    apply Finset.measurable_sum
    intro j _
    have hw : Measurable (fun ω => (S ω).state.reference j) :=
      (measurable_pi_apply j).comp hs.snd.fst
    have href := (measurable_score_kind kind).comp hw
    have hquantile := (measurable_score_kind kind).comp (ht j)
    exact measurable_const.max (href.sub hquantile)
  exact measurableSet_lt ((measurable_const (a := (2 : ℝ))).mul level)
    ((measurable_repairDeficitSum kind).comp hs)

/-- The local one-percent repair estimate integrates over every measured
prefix from which the stage is legitimately reached. -/
theorem repair_failure_after_prefix {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (d : ℕ) (obs : (Fin d → Point) → Ω) (ho : Measurable obs)
    (kind : Kind) (hk : 0 < k) (active : Set Ω) (hActive : MeasurableSet active)
    (M : Ω → Thresholds.MassTable k b) (hm : ∀ i j, Measurable (fun x => (M x).mass i j))
    (S : Ω → TrialReplay.RepairData k b) (hs : Measurable S)
    (r : Ω → Agent k) (θ : Ω → Fin b → ℝ) (ht : ∀ j, Measurable (fun x => θ x j))
    (G : Ω → TrialReplay.Grid b) (eval : EvalQuery k → ℝ)
    (halign : ∀ x ∈ active, (S x).state.Valid ∧
      RepairStage.Agrees (S x).state (M x) (r x) ∧
      ((RepairStage.listed (S x).state).card : ℝ) ≤ Thresholds.δ * k / 2 ∧
      RepairReplay.Evaluates (M x) (G x) eval ∧ RepairReplay.ThresholdCount kind (M x) (θ x)) :
    let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
    let bad : Set Seed := {u |
      let x := obs (Replay.seedPrefix d u)
      x ∈ active ∧ repairAnalysis kind (M x) (S x) (Replay.seedTail d u) T ∈ repairBad kind (θ x)}
    MeasurableSet bad ∧ seedLaw bad ≤ 1 / 100 := by
  dsimp only
  let T := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊
  let E : Set (Ω × Seed) := {z | z.1 ∈ active ∧
    repairAnalysis kind (M z.1) (S z.1) z.2 T ∈ repairBad kind (θ z.1)}
  have hm' := measurable_repairAnalysis_family kind M hm S hs T
  have hE : MeasurableSet E := (hActive.preimage measurable_fst).inter
    (measurableSet_repairBad_family kind (θ ∘ Prod.fst)
      (fun j => (ht j).comp measurable_fst) _ hm')
  have hsection (x : Ω) : seedLaw (Prod.mk x ⁻¹' E) ≤ 1 / 100 := by
    by_cases hx : x ∈ active
    · obtain ⟨hv, ha, hc, hEval, hθ⟩ := halign x hx
      have hb := repair_failure_rate kind (M x) (S x) (r x) hv ha hk hc (G x) eval hEval (θ x) hθ
      have he : Prod.mk x ⁻¹' E =
          {u | repairAnalysis kind (M x) (S x) u T ∈ repairBad kind (θ x)} := by
        ext u
        simp [E, hx]
      rw [he]
      exact hb
    · have he : Prod.mk x ⁻¹' E = ∅ := by ext u; simp [E, hx]
      simp [he]
  exact ⟨(measurable_fixedPrefixTail d obs ho) hE,
    fixedPrefixTail_section_le d obs ho E hE _ hsection⟩

theorem goods_caps_of_grid_cubes {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 0 < k) (hb : b ≤ k) (M : Thresholds.MassTable k b)
    (hcubes : (k : ℝ)^3 * (∑ j, (M.mean j)^3) ≤ 2400 * (p.g : ℝ)^2 * k) :
    TrialTest.CubicBudget p.C₀ k (GoodsWitness.integerCaps p M) := by
  let δ := Parameters.δ
  let A := 1 + 2 * p.ell / δ
  let B (j : Fin b) := (2 / δ) * ((k : ℝ) * M.mean j)
  let R := GoodsWitness.integerCaps p M
  have hδ : 0 < δ := by norm_num [δ, Parameters.δ, Parameters.K]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hℓ := Parameters.ell_pos hp
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmean (j : Fin b) : 0 ≤ M.mean j := by
    exact div_nonneg (Finset.sum_nonneg (fun i _ => M.nonneg i j)) hkR.le
  have hB (j : Fin b) : 0 ≤ B j := by
    unfold B
    exact mul_nonneg (div_nonneg (by norm_num) hδ.le) (mul_nonneg hkR.le (hmean j))
  have hC (j : Fin b) : (k : ℝ) * GoodsWitness.goodsCap p M j =
      (2 * p.ell / δ) + B j := by
    simp only [GoodsWitness.goodsCap, Parameters.RoundParameters.s, B, δ]
    field_simp [hkR.ne', (show Parameters.δ ≠ 0 from hδ.ne')]
    all_goals ring
  have hRpos (j : Fin b) : 0 < (k : ℝ) * GoodsWitness.goodsCap p M j := by
    rw [hC]
    exact add_pos_of_pos_of_nonneg (div_pos (by positivity) hδ) (hB j)
  have point (j : Fin b) : (1 + (R j : ℝ)) ^ 3 ≤ 32 * (A^3 + (B j)^3) := by
    have hR := Nat.ceil_lt_add_one (hRpos j).le
    have hceil : (R j : ℝ) < 2 * p.ell / δ + B j + 1 := by
      change (⌈(k : ℝ) * GoodsWitness.goodsCap p M j⌉₊ : ℝ) < _
      rw [← hC]
      exact hR
    have hlin : (1 + (R j : ℝ)) ≤ 2 * (A + B j) := by
      have hc : 0 ≤ 2 * p.ell / δ := by positivity
      dsimp [A]
      linarith [hB j]
    calc
      _ ≤ (2 * (A + B j)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin _
      _ = 8 * (A + B j)^3 := by ring
      _ ≤ 32 * (A^3 + (B j)^3) := by
        have h := add_pow_le hA (hB j) 3
        norm_num at h
        linarith
  have hsum : (∑ j, (B j)^3) = (2 / δ)^3 * ((k : ℝ)^3 * (∑ j, (M.mean j)^3)) := by
    simp [B, mul_pow, Finset.mul_sum]
  have hbR : (b : ℝ) ≤ k := by exact_mod_cast hb
  have hscale : (∑ j, (1 + (R j : ℝ))^3) ≤ (p.C₀ : ℝ) * k := by
    calc
      _ ≤ ∑ j : Fin b, 32 * (A^3 + (B j)^3) :=
        Finset.sum_le_sum fun j _ => point j
      _ = 32 * ((b : ℝ)*A^3 + ∑ j, (B j)^3) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp
      _ ≤ 32 * ((k : ℝ)*A^3 + (2 / δ)^3 * (2400 * (p.g : ℝ)^2 * k)) := by
        rw [hsum]
        gcongr
      _ ≤ 800 * p.Cstar * k := by
        rw [Parameters.RoundParameters.Cstar]
        change 32 * ((k : ℝ) * (1 + 2 * p.ell / δ)^3 +
          (2 / δ)^3 * (2400 * (p.g : ℝ)^2 * k)) ≤
          800 * (4 * (1 + 2 * p.ell / δ)^3 + 768 * (p.g : ℝ)^2 / δ^3) * k
        have he : (2 / δ)^3 = 8 / δ^3 := by norm_num [div_pow]
        rw [he]
        have hδ3 : 0 < δ^3 := pow_pos hδ 3
        apply (le_of_mul_le_mul_right ?_ hδ3)
        field_simp
        ring_nf
        gcongr <;> norm_num
      _ ≤ (p.C₀ : ℝ) * k := mul_le_mul_of_nonneg_right hp.goods_cap hkR.le
  refine ⟨fun j => Nat.succ_le_of_lt (Nat.ceil_pos.mpr (hRpos j)), ?_⟩
  exact_mod_cast hscale

/-- The average measure of a sampled cell equals its mean normalized value. -/
theorem gridMassTable_mean_eq {k m : ℕ} (profile : Profile k) (raw : Fin m → Point)
    (hn : ∀ i, (profile i).total = 1) (j : Fin (m + 1)) :
    (TrialReplay.gridMassTable profile raw hn).mean j =
      (GridStage.averageLaw profile (GridCells.ownedCell raw j)).toReal := by
  rw [GridStage.averageLaw, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply _ _ _,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [Thresholds.MassTable.mean, TrialReplay.gridMassTable, measureReal_def]
  ring

/-- The scaled cubic grid cost exceeds its goods envelope with probability at most one percent. -/
theorem physical_grid_cubic_failure {k : ℕ} (hk : 0 < k) (p : Parameters.RoundParameters)
    (hp : p.Valid) (hklarge : 2 * p.g ≤ k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hl : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) (hb : m + 1 = p.cells k) :
    let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
    let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
    let E : Set Seed := {u | 2400 * (p.g : ℝ)^2 * k < (k : ℝ)^3 * ∑ j, (M u).mean j ^ 3}
    MeasurableSet E ∧ seedLaw E ≤ 1 / 100 := by
  let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
  let μ := GridStage.averageLaw profile
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (GridStage.averageLaw profile)
    rw [← GridStage.sample_law hk profile hn policy hl qh]
    infer_instance
  let _ : NullSingletonClass μ := ⟨fun _ => by
    simp [μ, GridStage.averageLaw, Measure.smul_apply, Measure.finsetSum_apply]⟩
  let mass (j : Fin (m + 1)) (u : Seed) := μ (GridCells.ownedCell (raw u) j)
  have hmraw : Measurable raw := (GridStage.measurable_trace_raw hk policy h qh m).comp
    (measurable_seedRankBlock d m)
  have hm (j : Fin (m + 1)) : Measurable (mass j) :=
    (measurable_ownedCell_mass μ j).comp hmraw
  let cubic (u : Seed) : ℝ≥0∞ := (k : ℝ≥0∞)^3 * ∑ j, mass j u ^ 3
  have hmcubic : Measurable cubic := measurable_const.mul <|
    Finset.measurable_sum _ fun j _ => (hm j).pow_const _
  have hcast : m + 1 = k / p.g := hb
  have hexact (j : Fin (m + 1)) : (∫⁻ u, mass j u ^ 3 ∂seedLaw) =
      (((k / p.g + 2).choose 3 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hs : m + 3 = k / p.g + 2 := by omega
    simpa only [← hs] using physical_grid_cell_thirdMoment hk profile hn policy hl h qh m d j
  have hg := (Parameters.trial_bounds p hp hklarge).g_pos
  let e := finCongr hcast.symm
  have hi := (GridBudget.grid_budget_moments seedLaw k p.g hg hklarge
    (fun j => mass (e j)) (fun j => hm (e j)) (fun j => hexact (e j))).1
  have hsum : (∑ j : Fin (k / p.g), ∫⁻ u, mass (e j) u ^ 3 ∂seedLaw) =
      ∑ j : Fin (m + 1), ∫⁻ u, mass j u ^ 3 ∂seedLaw :=
    Equiv.sum_comp e (fun j => ∫⁻ u, mass j u ^ 3 ∂seedLaw)
  rw [hsum] at hi
  have hmoment : (∫⁻ u, cubic u ∂seedLaw) ≤ 24 * (p.g : ℝ≥0∞)^2 * k := by
    change (∫⁻ u, (k : ℝ≥0∞)^3 * ∑ j, mass j u ^ 3 ∂seedLaw) ≤ _
    rw [lintegral_const_mul' _ _ (by simp),
      lintegral_finsetSum _ (f := fun j u => mass j u ^ 3) (fun j _ => (hm j).pow_const _)]
    exact hi
  let cap : ℝ≥0∞ := 2400 * (p.g : ℝ≥0∞)^2 * k
  have hcap0 : cap ≠ 0 := by dsimp [cap]; positivity
  have hcapt : cap ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
    (ENNReal.natCast_ne_top _)
  have hcap : seedLaw {u | cap ≤ cubic u} ≤ 1 / 100 := by
    apply (ENNReal.mul_le_mul_iff_right hcap0 hcapt).mp
    calc
      cap * seedLaw {u | cap ≤ cubic u} ≤ 24 * (p.g : ℝ≥0∞)^2 * k :=
        (mul_meas_ge_le_lintegral hmcubic cap).trans hmoment
      _ = cap * (1 / 100) := by
        have hc : (1 / 100 : ℝ≥0∞) * 2400 = 24 := by
          rw [show (2400 : ℝ≥0∞) = 100 * 24 by norm_num, ← mul_assoc,
            ENNReal.div_mul_cancel (by norm_num) (by simp), one_mul]
        rw [mul_comm cap]
        simp only [cap, ← hc, mul_assoc]
  have hreal (u : Seed) : (cubic u).toReal =
      (k : ℝ)^3 * ∑ j, (TrialReplay.gridMassTable profile (raw u) hn).mean j ^ 3 := by
    unfold cubic
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.pow_ne_top (measure_ne_top μ _))]
    simp_rw [ENNReal.toReal_pow, gridMassTable_mean_eq]
    rfl
  have hrealCap : cap.toReal = 2400 * (p.g : ℝ)^2 * k := by
    simp [cap, ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [← hrealCap]
  change MeasurableSet {u | cap.toReal < (k : ℝ)^3 * ∑ j,
    (TrialReplay.gridMassTable profile (raw u) hn).mean j ^ 3} ∧
    seedLaw {u | cap.toReal < (k : ℝ)^3 * ∑ j,
      (TrialReplay.gridMassTable profile (raw u) hn).mean j ^ 3} ≤ 1 / 100
  simp_rw [← hreal]
  refine ⟨measurableSet_lt measurable_const (ENNReal.measurable_toReal.comp hmcubic), ?_⟩
  refine (measure_mono ?_).trans hcap
  intro u hu
  change cap.toReal < (cubic u).toReal at hu
  exact le_of_not_gt fun hx => (not_lt_of_ge (ENNReal.toReal_mono hcapt hx.le)) hu

/-- Except on a measurable event of mass at most one percent, the actual
sampled grid is nondegenerate and the manuscript comparison caps fit the budget. -/
theorem physical_goods_grid {k : ℕ} (hk : 0 < k) (p : Parameters.RoundParameters)
    (hp : p.Valid) (hklarge : 2 * p.g ≤ k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hl : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (m d : ℕ) (hb : m + 1 = p.cells k) :
    let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
    let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
    ∃ E : Set Seed, MeasurableSet E ∧ seedLaw E ≤ 1 / 100 ∧
      ∀ u ∉ E, GridStage.GoodRaw (raw u) ∧
        TrialTest.CubicBudget p.C₀ k (GoodsWitness.integerCaps p (M u)) := by
  let raw (u : Seed) := (GridStage.trace hk policy h qh m (GridStage.rankBlock u d m)).raw
  let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
  let cubicBad : Set Seed := {u | 2400 * (p.g : ℝ)^2 * k < (k : ℝ)^3 * ∑ j, (M u).mean j ^ 3}
  let geomBad : Set Seed := {u | ¬ GridStage.GoodRaw (raw u)}
  have hcubic : MeasurableSet cubicBad ∧ seedLaw cubicBad ≤ 1 / 100 :=
    physical_grid_cubic_failure hk p hp hklarge profile hn policy hl h qh m d hb
  have hraw : Measurable raw := (GridStage.measurable_trace_raw hk policy h qh m).comp
    (measurable_seedRankBlock d m)
  have hgeom : MeasurableSet geomBad := (TrialReplay.measurableSet_goodRaw.preimage hraw).compl
  have hgeom0 : seedLaw geomBad = 0 := ae_iff.mp
    (physical_grid_ae_valid hk profile hn policy hl h qh m d)
  refine ⟨geomBad ∪ cubicBad, hgeom.union hcubic.1, ?_, ?_⟩
  · exact (measure_union_le _ _).trans (by simpa only [hgeom0, zero_add] using hcubic.2)
  · intro u hu
    have houtside := not_or.mp hu
    have hm : m + 1 ≤ k := hb.trans_le (Nat.div_le_self _ _)
    refine ⟨not_not.mp houtside.1, goods_caps_of_grid_cubes p hp hk hm (M u) ?_⟩
    exact le_of_not_gt houtside.2

/-- A fixed rectangular block of tape coordinates, grouped by frame. -/
def seedFrames (u : Seed) (d n width : ℕ) (i : Fin n) (j : Fin width) : Point :=
  u (d + width * i.val + j.val)

theorem measurable_seedFrames (d n width : ℕ) : Measurable (fun u => seedFrames u d n width) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_pi_apply (d + width * i.val + j.val)

theorem seedFrames_map_law {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (d n width : ℕ) (pack : (Fin width → Point) → X) (hpack : Measurable pack)
    (hp : (Measure.pi (fun _ : Fin width => (volume : Measure Point))).map pack = μ) :
    seedLaw.map (fun u i => pack (seedFrames u d n width i)) =
      Measure.pi (fun _ : Fin n => μ) := by
  let idx (p : Fin n × Fin width) := d + width * p.1.val + p.2.val
  have hi : Function.Injective idx := by
    rintro ⟨i, j⟩ ⟨a, b⟩ he
    change d + width * i.val + j.val = d + width * a.val + b.val at he
    have hij (x y : Fin n) (r : Fin width) (hxy : x.val < y.val) :
        width * x.val + r.val < width * y.val := by
      calc
        _ < width * x.val + width := Nat.add_lt_add_left r.isLt _
        _ = width * (x.val + 1) := (Nat.mul_succ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hxy
    have hia : i.val = a.val := by
      rcases lt_trichotomy i.val a.val with h | h | h
      · have hbad := hij i a j h
        omega
      · exact h
      · have hbad := hij a i b h
        omega
    have hjb : j.val = b.val := by rw [hia] at he; omega
    exact Prod.ext (Fin.ext hia) (Fin.ext hjb)
  let sample (u : Seed) (p : Fin n × Fin width) : Point := u (idx p)
  have hsample : Measurable sample := Measurable.of_eval fun i => measurable_pi_apply (idx i)
  have hsample_law : seedLaw.map sample =
      Measure.infinitePi (fun _ : Fin n × Fin width => (volume : Measure Point)) := by
    unfold sample seedLaw
    exact Measure.map_infinitePi_infinitePi_of_inj hi
  let curry := MeasurableEquiv.curry (Fin n) (Fin width) Point
  let encode (u : Fin n → Fin width → Point) (i : Fin n) := pack (u i)
  have hencode : Measurable encode := Measurable.of_eval fun i =>
    hpack.comp (measurable_pi_apply i)
  have he : (fun u i => pack (seedFrames u d n width i)) = (encode ∘ curry) ∘ sample := rfl
  rw [he, ← Measure.map_map (hencode.comp curry.measurable) hsample, hsample_law,
    ← Measure.map_map hencode curry.measurable,
    Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin width) => volume)]
  change (Measure.infinitePi (fun _ : Fin n =>
      Measure.infinitePi (fun _ : Fin width => (volume : Measure Point)))).map
      (fun u i => pack (u i)) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hpack)]
  simp_rw [Measure.infinitePi_eq_pi, hp]

private def encodeFourRanks (x : Fin 4 → Point) : SuggestionSweep.FourRanks :=
  (x 0, x 1, x 2, x 3)

private theorem measurable_encodeFourRanks : Measurable encodeFourRanks :=
  (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk
    ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))

private theorem encodeFourRanks_map_law :
    (Measure.pi (fun _ : Fin 4 => (volume : Measure Point))).map encodeFourRanks =
      SuggestionSweep.fourLaw := by
  let peel4 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Point) 0
  let peel3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Point) 0
  let pack2 : (Fin 2 → Point) ≃ᵐ Point × Point := MeasurableEquiv.finTwoArrow
  have h4 : MeasurePreserving peel4 (Measure.pi (fun _ : Fin 4 => (volume : Measure Point)))
      ((volume : Measure Point).prod (Measure.pi (fun _ : Fin 3 => volume))) :=
    measurePreserving_piFinSuccAbove _ 0
  have h3 : MeasurePreserving peel3 (Measure.pi (fun _ : Fin 3 => (volume : Measure Point)))
      ((volume : Measure Point).prod (Measure.pi (fun _ : Fin 2 => volume))) :=
    measurePreserving_piFinSuccAbove _ 0
  have h2 : MeasurePreserving pack2 (Measure.pi (fun _ : Fin 2 => (volume : Measure Point)))
      GridStage.pairLaw := measurePreserving_finTwoArrow _
  have hId := MeasurePreserving.id (volume : Measure Point)
  have hp := (hId.prod ((hId.prod h2).comp h3)).comp h4
  have he : Prod.map id (Prod.map id pack2 ∘ peel3) ∘ peel4 = encodeFourRanks := rfl
  rw [← he]
  exact hp.map_eq

theorem measurable_suggestionRankBlock (d n : ℕ) :
    Measurable (fun u => SuggestionSweep.rankBlock u d n) := by
  change Measurable (fun u i => encodeFourRanks (seedFrames u d n 4 i))
  exact Measurable.of_eval fun i => measurable_encodeFourRanks.comp
    ((measurable_pi_apply i).comp (measurable_seedFrames d n 4))

/-- The physical padded suggestion block gives the verified supplied-block input law. -/
theorem suggestionRankBlock_law (d n : ℕ) :
    seedLaw.map (fun u => SuggestionSweep.rankBlock u d n) =
      Measure.pi (fun _ : Fin n => SuggestionSweep.fourLaw) :=
  seedFrames_map_law d n 4 encodeFourRanks measurable_encodeFourRanks encodeFourRanks_map_law

theorem physical_suggestions_preserving {k m n : ℕ}
    [MeasurableSpace (Option (Fin (m + 1)))] [MeasurableSingletonClass (Option (Fin (m + 1)))]
    (cfg : SuggestionSweep.Config k m) (he : Measurable cfg.eval) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (hp : cfg.policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (roster : Fin n → Agent k) (d : ℕ) :
    MeasurePreserving (fun u => SuggestionSweep.outcomes cfg h qh roster
      (SuggestionSweep.rankBlock u d n)) seedLaw
        (Measure.pi fun i : Fin n => SuggestionSweep.marginal cfg (roster i)) :=
  (SuggestionSweep.outcomes_preserving cfg he profile hn hp h qh roster).comp
    ⟨measurable_suggestionRankBlock d n, suggestionRankBlock_law d n⟩

/-- The goods comparison value is the lower of the repaired list floor and
its unobserved quantile, with the reference value as the original ceiling. -/
def goodsBaseline {k b : ℕ} (S : RepairStage.State k b) (θ : Fin b → ℝ) (j : Fin b) : ℝ :=
  min (min (S.reference j) (RepairStage.worstValue .cake S j)) (θ j)

theorem goodsBaseline_spec {k b : ℕ} (p : Parameters.RoundParameters)
    (M : Thresholds.MassTable k b) (S : RepairStage.State k b) (r : Agent k)
    (hS : S.Valid) (ha : RepairStage.Agrees S M r)
    (θ : Fin b → ℝ) (hθn : ∀ j, 0 ≤ θ j)
    (hθcap : ∀ j, θ j ≤ GoodsWitness.goodsCap p M j) :
    ∀ j, 0 ≤ goodsBaseline S θ j ∧
      goodsBaseline S θ j ≤ min (M.mass r j) (θ j) ∧
      ∀ i ∈ S.lists j, goodsBaseline S θ j ≤ GoodsWitness.cappedGoods p M i j := by
  intro j
  obtain ⟨l, hl⟩ := RepairStage.worst_exists .cake S j (hS.1 j)
  have hs := RepairStage.worst_spec hl
  have he : RepairStage.worstValue .cake S j = M.mass l j := by
    simp [RepairStage.worstValue, hl, RepairStage.score, ha.2 j l hs.1]
  have hw (i : Agent k) (hi : i ∈ S.lists j) : M.mass l j ≤ M.mass i j := by
    simpa [RepairStage.score, ha.2 j l hs.1, ha.2 j i hi] using hs.2.1 i hi
  rw [goodsBaseline, ha.1 j, he]
  refine ⟨le_min (le_min (M.nonneg r j) (M.nonneg l j)) (hθn j),
    le_min ((min_le_left ..).trans (min_le_left ..)) (min_le_right ..), ?_⟩
  intro i hi
  exact le_min (((min_le_left ..).trans (min_le_right ..)).trans (hw i hi))
    ((min_le_right ..).trans (hθcap j))

/-- Reaching the repair target bounds the shortfall by three times the reference excess. -/
theorem goodsBaseline_shortfall {k b : ℕ} (M : Thresholds.MassTable k b)
    (S : RepairStage.State k b) (r : Agent k) (ha : RepairStage.Agrees S M r)
    (θ : Fin b → ℝ) (hrepair : RepairStage.totalDeficit .cake S ≤ 2 * RepairReplay.level .cake S θ) :
    1 - ∑ j, goodsBaseline S θ j ≤ 3 * Thresholds.excess .cake M θ r := by
  have hlevel : RepairReplay.level .cake S θ = Thresholds.excess .cake M θ r := by
    simp [RepairReplay.level, RepairStage.score, Thresholds.excess,
      Thresholds.better, ha.1]
  have point (j : Fin b) : M.mass r j - goodsBaseline S θ j ≤
      RepairStage.deficit .cake S j + max 0 (M.mass r j - θ j) := by
    rw [goodsBaseline, RepairStage.deficit, RepairStage.score, ha.1 j]
    rcases le_total (M.mass r j) (RepairStage.worstValue .cake S j) with hx | hx
    · rw [min_eq_left hx]
      rcases le_total (M.mass r j) (θ j) with hy | hy
      · rw [min_eq_left hy, sub_self]
        exact add_nonneg (le_max_left ..) (le_max_left ..)
      · rw [min_eq_right hy]
        exact (le_max_right ..).trans (le_add_of_nonneg_left (le_max_left ..))
    · rw [min_eq_right hx]
      rcases le_total (RepairStage.worstValue .cake S j) (θ j) with hy | hy
      · rw [min_eq_left hy]
        exact (le_max_right ..).trans (le_add_of_nonneg_right (le_max_left ..))
      · rw [min_eq_right hy]
        exact (le_max_right ..).trans (le_add_of_nonneg_left (le_max_left ..))
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin b))) => point j
  rw [Finset.sum_sub_distrib, M.row_total r, Finset.sum_add_distrib] at hsum
  change 1 - (∑ j, goodsBaseline S θ j) ≤
    RepairStage.totalDeficit .cake S + Thresholds.excess .cake M θ r at hsum
  rw [hlevel] at hrepair
  linarith

open ProbabilityTheory (iIndepFun iIndepFun_iff_map_fun_eq_pi_map)
open scoped Classical

/-- A product law gives both the coordinate laws and the independence
interface used in the gain estimate. -/
theorem independent_product_outputs {Ω ι X : Type*}
    [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (laws : ι → Measure X)
    [∀ i, IsProbabilityMeasure (laws i)] {f : Ω → ι → X}
    (hf : MeasurePreserving f μ (Measure.pi laws)) :
    (∀ i, MeasurePreserving (fun ω => f ω i) μ (laws i)) ∧
      iIndepFun (fun i ω => f ω i) μ := by
  have h (i : ι) : MeasurePreserving (fun ω => f ω i) μ (laws i) :=
    (measurePreserving_eval laws i).comp hf
  refine ⟨h, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (h i).measurable.aemeasurable)).2 ?_⟩
  simp only [(h _).map_eq]
  exact hf.map_eq

/-- This form of the gain bound accepts the physical grid's cell index type
as soon as its cardinality equals the prescribed number of cells. -/
theorem goods_retained_gain_bound_of_cells {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ] {k b : ℕ}
    {p : Parameters.RoundParameters} (hb : b = p.cells k)
    [MeasurableSpace (Option (Fin b))] [MeasurableSingletonClass (Option (Fin b))]
    {M : Thresholds.MassTable k b} {w : Rounding.Amounts k} {a : ℝ} {θ d : Fin b → ℝ}
    (hp : p.Valid) (hk : 2 * p.g ≤ k) (hw : TrialTest.WeightsValid w a)
    (hθ : Thresholds.Threshold .cake M θ) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ θ j)
    (agent : ι ↪ Agent k) (draw : ι → Ω → Option (Fin b))
    (hm : ∀ i, Measurable (draw i)) (hi : iIndepFun draw μ)
    (hlaw : ∀ i j, μ (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (Parameters.K * p.γ * ((M.mass (agent i) j + p.s k) / p.Z k)))
    (L : ℝ) (hL : 0 < L) (hex : (k : ℝ) / 20 ≤ ((Finset.univ.filter fun i =>
      L ≤ Thresholds.excess .cake M θ (agent i)).card : ℝ)) :
    let c (i : ι) := GoodsGainLaw.load p M w θ (agent i)
    let g (i : ι) := GoodsGainLaw.gain p M w θ d (agent i)
    μ {ω | (∑ i, if ω ∈ GoodsGainLaw.discarded p.γ draw c i then 0
        else (draw i ω).elim 0 (g i)) < Parameters.K * p.γ * k * L / 1280} ≤ 1 / 100 := by
  subst b
  have hr := GoodsGainLaw.goods_retained_gain_bound μ ⟨hp, hk, hw, hθ, hd⟩
    agent draw hm hi hlaw L hL hex
  exact hr.trans <| by simpa using ENNReal.ofReal_le_ofReal (Parameters.gain_failure_lt hp).le

/-- Retain strictly eligible offers at a cell only if the total proposed charge fits. -/
def goodsRetained {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : Parameters.RoundParameters) (M : Thresholds.MassTable k b) (w : Rounding.Amounts k)
    (θ : Fin b → ℝ) (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b))
    (ω : Ω) (j : Fin b) : Finset ι :=
  (Finset.univ.filter fun i => draw i ω = some j ∧ θ j < M.mass (agent i) j).filter fun i =>
    ω ∉ GoodsGainLaw.discarded p.γ draw (fun l => GoodsGainLaw.load p M w θ (agent l)) i

private theorem goodsCellCharge {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (draw : ι → Ω → Option (Fin b)) (c : ι → Fin b → ℝ) {i : ι} {j : Fin b} {ω : Ω}
    (hi : draw i ω = some j) :
    c i j + GoodsGainLaw.otherLoad draw c i j ω =
      ∑ l with draw l ω = some j, c l j := by
  rw [Finset.sum_filter]
  simp only [GoodsGainLaw.otherLoad, RetainedGain.fiber, Set.indicator_apply, Set.mem_ofPred_eq]
  have h := Finset.sum_erase_add Finset.univ (fun l => if draw l ω = some j then c l j else 0)
    (Finset.mem_univ i)
  simpa only [hi, ite_true, add_comm] using h

theorem goodsRetained_charge {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : Parameters.RoundParameters) (M : Thresholds.MassTable k b) (w : Rounding.Amounts k)
    (θ : Fin b → ℝ) (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b))
    (hc : ∀ i j, 0 ≤ GoodsGainLaw.load p M w θ (agent i) j)
    (hγ : 0 ≤ p.γ) (ω : Ω) (j : Fin b) :
    (∑ i ∈ goodsRetained p M w θ agent draw ω j, GoodsWitness.goodsCharge p M w (agent i) j) ≤
      p.γ / 2 := by
  let R := goodsRetained p M w θ agent draw ω j
  let c (i : ι) := GoodsGainLaw.load p M w θ (agent i)
  have hmem (i : ι) (hi : i ∈ R) :
      (draw i ω = some j ∧ θ j < M.mass (agent i) j) ∧
        ω ∉ GoodsGainLaw.discarded p.γ draw c i := by
    simpa [R, goodsRetained, c] using hi
  by_cases hempty : R.Nonempty
  · obtain ⟨i, hi⟩ := hempty
    have hn := (hmem i hi).2
    have hall : c i j + GoodsGainLaw.otherLoad draw c i j ω ≤ p.γ / 2 := by
      apply le_of_not_gt
      intro hover
      apply hn
      exact Set.mem_iUnion.mpr ⟨j, (hmem i hi).1.1, hover⟩
    have hb : R ⊆ Finset.univ.filter (fun l => draw l ω = some j) := fun l hl =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem l hl).1.1⟩
    change (∑ l ∈ R, GoodsWitness.goodsCharge p M w (agent l) j) ≤ _
    calc
      _ = ∑ l ∈ R, c l j := Finset.sum_congr rfl fun l hl =>
        (ite_eq_left ((hmem l hl).1.2 : θ j < M.mass (agent l) j)).symm
      _ ≤ ∑ l with draw l ω = some j, c l j :=
        Finset.sum_le_sum_of_subset_of_nonneg hb (fun l _ _ => hc l j)
      _ = c i j + GoodsGainLaw.otherLoad draw c i j ω := (goodsCellCharge draw c (hmem i hi).1.1).symm
      _ ≤ _ := hall
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hempty
    change (∑ i ∈ R, GoodsWitness.goodsCharge p M w (agent i) j) ≤ _
    rw [hh, Finset.sum_empty]
    exact div_nonneg hγ (by norm_num)

/-- The pathwise gain reported by the probability theorem is the comparison
witness's sum over the actual retained finite groups. -/
theorem goodsRetained_gain {Ω ι : Type*} [Fintype ι] [DecidableEq ι] {k b : ℕ}
    (p : Parameters.RoundParameters) (M : Thresholds.MassTable k b) (w : Rounding.Amounts k)
    (θ d : Fin b → ℝ) (agent : ι → Agent k) (draw : ι → Ω → Option (Fin b)) (ω : Ω) :
    let c (i : ι) := GoodsGainLaw.load p M w θ (agent i)
    let g (i : ι) := GoodsGainLaw.gain p M w θ d (agent i)
    (∑ j, ∑ i ∈ goodsRetained p M w θ agent draw ω j,
        GoodsWitness.shiftGain p M w d (agent i) j) =
      ∑ i, if ω ∈ GoodsGainLaw.discarded p.γ draw c i then 0 else (draw i ω).elim 0 (g i) := by
  dsimp only
  simp only [goodsRetained, Finset.filter_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : ω ∈ GoodsGainLaw.discarded p.γ draw
    (fun l => GoodsGainLaw.load p M w θ (agent l)) i
  · simp only [hr, not_true_eq_false, and_false, ite_false, ite_true, Finset.sum_const_zero]
  · cases hd : draw i ω with
    | none => simp [hr]
    | some j =>
      simp only [hr, Option.some.injEq, not_false_eq_true, and_true, ite_false, Option.elim_some]
      rw [Finset.sum_eq_single j]
      · simp [GoodsGainLaw.gain]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp

/-- The baseline can be computed from the measured reference and deficit. -/
theorem goodsBaseline_eq_deficit {k b : ℕ} (S : RepairStage.State k b)
    (θ : Fin b → ℝ) (j : Fin b) :
    goodsBaseline S θ j = min (S.reference j - RepairStage.deficit .cake S j) (θ j) := by
  unfold goodsBaseline
  congr 1
  unfold RepairStage.deficit
  rw [RepairStage.score]
  rcases le_total (S.reference j) (RepairStage.worstValue .cake S j) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

theorem measurable_goodsBaseline {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    {S : Ω → TrialReplay.RepairData k b} {θ : Ω → Fin b → ℝ}
    (hS : Measurable S) (hθ : Measurable θ) :
    Measurable (fun ω j => goodsBaseline (S ω).state (θ ω) j) := by
  apply Measurable.of_eval
  intro j
  simp_rw [goodsBaseline_eq_deficit]
  have href : Measurable (fun ω => (S ω).2.1 j) := (measurable_pi_apply j).comp hS.snd.fst
  have hdef := ((measurable_pi_apply j).comp (TrialReplay.measurable_repairDeficit .cake)).comp hS
  exact (href.sub hdef).min ((measurable_pi_apply j).comp hθ)

/-- The reference rank event applies to the actual unlisted roster regardless
of which agents the repair chose for the lists. -/
theorem referenceGood_roster_count {k b : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kind : Thresholds.Kind) (M : Thresholds.MassTable k b) (θ : Fin b → ℝ) (r : Agent k)
    (L : Finset (Agent k)) (agent : ι ↪ Agent k)
    (hcover : ∀ i, i ∉ L ↔ ∃ a, agent a = i)
    (hL : (L.card : ℝ) ≤ (k : ℝ) / 20) (hr : Thresholds.referenceGood kind M θ r) :
    (k : ℝ) / 20 ≤ ((Finset.univ.filter fun a =>
      Thresholds.excess kind M θ r ≤ Thresholds.excess kind M θ (agent a)).card : ℝ) := by
  have h := hr L hL
  have he : (Finset.univ.filter fun a =>
      Thresholds.excess kind M θ r ≤ Thresholds.excess kind M θ (agent a)).map agent =
      Finset.univ.filter (fun i => i ∉ L ∧
        Thresholds.excess kind M θ r ≤ Thresholds.excess kind M θ i) := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcover _).2 ⟨a, rfl⟩,
        (Finset.mem_filter.mp ha).2⟩
    · intro hi
      obtain ⟨hl, hle⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨a, rfl⟩ := (hcover i).1 hl
      exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
  change (k : ℝ) / 20 ≤ ((Finset.univ.filter fun i => i ∉ L ∧
    Thresholds.excess kind M θ r ≤ Thresholds.excess kind M θ i).card : ℝ) at h
  rw [← he, Finset.card_map] at h
  exact h

/-- The retained gain is jointly measurable in the recorded offers and in
all comparison charges and gains supplied by an earlier stage. -/
theorem measurable_goodsGain_family {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {b : ℕ} [MeasurableSpace (Option (Fin b))]
    [MeasurableSingletonClass (Option (Fin b))] (γ : ℝ) (draw : ι → Ω → Option (Fin b))
    (c g : Ω → ι → Fin b → ℝ) (hdraw : ∀ i, Measurable (draw i))
    (hc : ∀ i j, Measurable (fun ω => c ω i j)) (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => ∑ i, if ω ∈ GoodsGainLaw.discarded γ draw (c ω) i then 0
      else (draw i ω).elim 0 (g ω i)) := by
  have hf (i : ι) (j : Fin b) : MeasurableSet (RetainedGain.fiber (draw i) j) :=
    hdraw i (measurableSet_singleton (some j))
  have hload (i : ι) (j : Fin b) :
      Measurable (fun ω => GoodsGainLaw.otherLoad draw (c ω) i j ω) := by
    simp only [GoodsGainLaw.otherLoad]
    apply Finset.measurable_sum
    intro l _
    exact (hc l j).indicator (hf l j)
  have hd (i : ι) : MeasurableSet {ω | ω ∈ GoodsGainLaw.discarded γ draw (c ω) i} := by
    have he : {ω | ω ∈ GoodsGainLaw.discarded γ draw (c ω) i} =
        ⋃ j, (RetainedGain.fiber (draw i) j) ∩
          {ω | γ / 2 < c ω i j + GoodsGainLaw.otherLoad draw (c ω) i j ω} := by
      ext ω
      simp only [GoodsGainLaw.discarded, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [he]
    exact MeasurableSet.iUnion fun j => (hf i j).inter
      (measurableSet_lt measurable_const ((hc i j).add (hload i j)))
  have hvalue (i : ι) : Measurable (fun ω => (draw i ω).elim 0 (g ω i)) := by
    have he : (fun ω => (draw i ω).elim 0 (g ω i)) = fun ω =>
        ∑ j, (RetainedGain.fiber (draw i) j).indicator (fun ω' => g ω' i j) ω := by
      funext ω
      cases hw : draw i ω with
      | none => simp [RetainedGain.fiber, hw]
      | some j =>
        rw [Finset.sum_eq_single j]
        · simp [RetainedGain.fiber, hw]
        · intro l _ hl
          simp [RetainedGain.fiber, hw, Ne.symm hl]
        · simp
    rw [he]
    exact Finset.measurable_sum _ fun j _ => (hg i j).indicator (hf i j)
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hd i) measurable_const (hvalue i)

/-- At a fixed reached suggestion entry, the actual private ranks and legal
cut replies give the one-percent retained goods gain bound. -/
theorem physical_goods_gain_failure {k m n : ℕ}
    [MeasurableSpace (Option (Fin (m + 1)))] [MeasurableSingletonClass (Option (Fin (m + 1)))]
    (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2 * p.g ≤ k)
    (hb : m + 1 = p.cells k) (w : Rounding.Amounts k) (a : ℝ) (hw : TrialTest.WeightsValid w a)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (cfg : SuggestionSweep.Config k m) (hkind : cfg.kind = .cake)
    (hl : cfg.policy.Legal profile) (he : Measurable cfg.eval)
    (hp_rate : cfg.p.val = Parameters.K * p.γ) (hs : cfg.s = p.s k)
    (h : History k) (qh : QueryHistory k) (agent : Fin n ↪ Agent k) (offset : ℕ)
    (θ d : Fin (m + 1) → ℝ)
    (hθ : Thresholds.Threshold .cake (TrialReplay.gridMassTable profile cfg.grid hn) θ)
    (hd : ∀ j, 0 ≤ d j ∧ d j ≤ θ j)
    (L : ℝ) (hL : 0 < L)
    (hcount : (k : ℝ) / 20 ≤ ((Finset.univ.filter fun i =>
      L ≤ Thresholds.excess .cake (TrialReplay.gridMassTable profile cfg.grid hn) θ (agent i)).card : ℝ)) :
    let M := TrialReplay.gridMassTable profile cfg.grid hn
    let draw (i : Fin n) (ω : Seed) := SuggestionSweep.outcomes cfg h qh agent
      (SuggestionSweep.rankBlock ω offset n) i
    seedLaw {ω | (∑ j, ∑ i ∈ goodsRetained p M w θ agent draw ω j,
        GoodsWitness.shiftGain p M w d (agent i) j) < Parameters.K * p.γ * k * L / 1280} ≤
      1 / 100 := by
  dsimp only
  let M := TrialReplay.gridMassTable profile cfg.grid hn
  let draw (i : Fin n) (ω : Seed) := SuggestionSweep.outcomes cfg h qh agent
    (SuggestionSweep.rankBlock ω offset n) i
  have hproduct := physical_suggestions_preserving cfg he profile hn hl h qh agent offset
  have hind : (∀ i, MeasurePreserving (draw i) seedLaw (SuggestionSweep.marginal cfg (agent i))) ∧
      ProbabilityTheory.iIndepFun draw seedLaw :=
    independent_product_outputs (fun i => SuggestionSweep.marginal cfg (agent i)) hproduct
  have hm (i : Fin n) : Measurable (draw i) := (hind.1 i).measurable
  have hprob (i : Fin n) (j : Fin (m + 1)) : seedLaw (RetainedGain.fiber (draw i) j) =
      ENNReal.ofReal (Parameters.K * p.γ * ((M.mass (agent i) j + p.s k) / p.Z k)) := by
    have heq : seedLaw (RetainedGain.fiber (draw i) j) = SuggestionSweep.marginal cfg (agent i) {some j} := by
      rw [← (hind.1 i).map_eq, Measure.map_apply (hm i) (measurableSet_singleton _)]
      rfl
    rw [heq, (SuggestionSweep.marginal_singletons cfg (agent i) profile hn hl).2 j,
      SuggestionStage.targetLaw_real, hkind, hp_rate, hs]
    simp only [CellSampling.normalizer, Parameters.RoundParameters.Z, hb]
    rfl
  have hbound := goods_retained_gain_bound_of_cells seedLaw hb hp hk hw hθ hd agent draw hm hind.2
    hprob L hL hcount
  change seedLaw {ω | (∑ j, ∑ i ∈ goodsRetained p M w θ agent draw ω j,
        GoodsWitness.shiftGain p M w d (agent i) j) < _} ≤ _
  simp_rw [goodsRetained_gain p M w θ d agent draw]
  exact hbound

/-- Every recorded suggestion value equals the honest closed query's owned-cell mass. -/
theorem suggestionSweep_observed_mass {k m n : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (cfg : SuggestionSweep.Config k m)
    (heval : cfg.eval = TrialReplay.runEval profile) (h : History k) (qh : QueryHistory k)
    (roster : Fin n → Agent k) (ranks : Fin n → SuggestionSweep.FourRanks)
    (i : Fin n) (j : Fin (m + 1)) (v : ℝ)
    (hv : (SuggestionSweep.trace cfg h qh n roster ranks).observed i = some (j, v)) :
    v = (TrialReplay.gridMassTable profile cfg.grid hn).mass (roster i) j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hv
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro hv
      simp only [SuggestionSweep.trace, Fin.snoc_last] at hv
      have hval := (SuggestionStage.execute_recorded cfg.positive cfg.kind (roster (Fin.last n))
        cfg.grid cfg.policy cfg.eval _ _ _ j v hv).1
      rw [heval] at hval
      exact hval.trans (SuggestionStage.eval_reply_mass profile _ cfg.grid j)
    · intro hv
      simp only [SuggestionSweep.trace, Fin.snoc_castSucc] at hv
      exact ih (Fin.init roster) (Fin.init ranks) a hv

/-- From the recorded final lists, recorded unlisted offers and the retained
suggestion bound, construct exactly a witness for the finite goods test. -/
theorem goodsFeasible_of_recorded_gain {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2 * p.g ≤ k)
    (M : Thresholds.MassTable k b) (S : RepairStage.State k b) (hS : S.Valid)
    (w : Rounding.Amounts k) (a : ℝ) (hw : TrialTest.WeightsValid w a)
    (θ : Fin b → ℝ) (hθn : ∀ j, 0 ≤ θ j) (hθcap : ∀ j, θ j ≤ GoodsWitness.goodsCap p M j)
    (r : Agent k) (ha : RepairStage.Agrees S M r)
    (hsize : ∀ j, 2 * p.γ * M.mass r j / a ≤ ((S.lists j).card : ℝ))
    (hrepair : RepairStage.totalDeficit .cake S ≤ 2 * RepairReplay.level .cake S θ)
    (hbudget : TrialTest.CubicBudget p.C₀ k (GoodsWitness.integerCaps p M))
    (agent : ι ↪ Agent k) (hunlisted : ∀ i j, agent i ∉ S.lists j)
    (draw : ι → Ω → Option (Fin b)) (ω : Ω) (o : TrialTest.Observed k b)
    (hlist : ∀ j i, i ∈ S.lists j → o.read i = some (j, M.mass i j))
    (hoff : ∀ i j, draw i ω = some j → o.read (agent i) = some (j, M.mass (agent i) j))
    (hcharge : ∀ i j, 0 ≤ GoodsGainLaw.load p M w θ (agent i) j)
    (hgain : Parameters.K * p.γ * k * Thresholds.excess .cake M θ r / 1280 ≤
      ∑ j, ∑ i ∈ goodsRetained p M w θ agent draw ω j,
        GoodsWitness.shiftGain p M w (goodsBaseline S θ) (agent i) j) :
    Feasible p .cake w o := by
  let d := goodsBaseline S θ
  let R (j : Fin b) := (goodsRetained p M w θ agent draw ω j).map agent
  have hmem (i : ι) (j : Fin b) (hi : i ∈ goodsRetained p M w θ agent draw ω j) :
      draw i ω = some j ∧ θ j < M.mass (agent i) j :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hkn : 0 < k := by
    have hgn := (Parameters.trial_bounds p hp hk).g_pos
    omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkn
  have hL : 0 ≤ Thresholds.excess .cake M θ r :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hcomparison : (k : ℝ) * p.γ * (1 - ∑ j, d j) ≤
      ∑ j, ∑ i ∈ R j, GoodsWitness.shiftGain p M w d i j := by
    calc
      _ ≤ (k : ℝ) * p.γ * (3 * Thresholds.excess .cake M θ r) :=
        mul_le_mul_of_nonneg_left (goodsBaseline_shortfall M S r ha θ hrepair)
          (mul_nonneg hkR.le hp.gamma_pos.le)
      _ ≤ Parameters.K * p.γ * k * Thresholds.excess .cake M θ r / 1280 := by
        have hscale := (Parameters.trial_bounds p hp hk).gain_scale_ge
        have h := mul_le_mul_of_nonneg_right hscale
          (mul_nonneg (mul_nonneg hkR.le hp.gamma_pos.le) hL)
        convert h using 1 <;> ring
      _ ≤ _ := by simpa only [R, Finset.sum_map, d, Function.Embedding.coeFn_mk] using hgain
  have H : GoodsWitness.Conditions p M w a o S.lists R θ d (M.mass r) := by
    refine ⟨hS.1, hlist, ?_, ?_, goodsBaseline_spec p M S r hS ha θ hθn hθcap,
      hsize, ?_, ?_, hcomparison⟩
    · intro j i hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hi
      exact hoff l j (hmem l j hl).1
    · intro j
      refine Finset.disjoint_left.mpr fun i hi hr => ?_
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hr
      exact hunlisted l j hi
    · intro j i hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hi
      exact (hmem l j hl).2
    · intro j
      simpa only [R, Finset.sum_map] using
        goodsRetained_charge p M w θ agent draw hcharge hp.gamma_pos.le ω j
  exact ⟨GoodsWitness.integerCaps p M, hbudget, _, GoodsWitness.goods_witness_from_retained
    p M w a o S.lists R θ d (M.mass r) hp hkn hw hbudget H⟩

abbrev TrialInput (k : ℕ) := Rounding.Amounts k × ℝ
abbrev AcceptedFrame (k b : ℕ) :=
  TrialReplay.Grid b × (RosterCode k b × (TrialTest.Caps b × Rounding.Amounts k))

/-- Bounded observation and a joint measurable decoder for its returned history. -/
structure TrialFamily (k b : ℕ) where
  protocol : TrialInput k × History k → Protocol k
  measurable_next : Calls.MeasurableFamily protocol
  decode : (TrialInput k × History k) × History k → Unit ⊕ AcceptedFrame k b
  measurable_decode : Measurable decode
  steps : ℕ
  gap : ℕ

/-- The actual returned, accepted executions at one fixed physical entry. -/
def TrialFamily.acceptedTapes {k b : ℕ} (F : TrialFamily k b) (x : TrialInput k)
    (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) : Set Seed :=
  {seed | ∃ hf q A, (F.protocol (x, h)).runFrom profile policy seed (.running h qh 0) F.steps =
      .returned hf ⟨0, Fin.elim0⟩ q ∧ F.decode ((x, h), hf) = .inr A}

/-- The accepted row supplies the measured test witness together with the
actual grid and its already observed physical cut boundaries. -/
def FrameValid {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind) (x : TrialInput k)
    (profile : Profile k) (hf : History k) (A : AcceptedFrame k b) : Prop :=
  A.1.Valid ∧
    (∀ t, A.1 t ≠ 0 → A.1 t ≠ 1 → hf.HasCut (A.1 t)) ∧
    (∀ i j v, (readRoster A.2.1).read i = some (j, v) →
      v = (profile i).measure.real (A.1.cell j).points) ∧
    TestValid p kind x.1 (readRoster A.2.1) ⟨A.2.2.1, A.2.2.2⟩

/-- Uniform success and query bounds for a real trial at every legal entry. -/
def TrialFamily.Certified {k : ℕ} (p : Parameters.RoundParameters) (kind : Kind)
    (queryCoeff : ℕ) (F : TrialFamily k (p.cells k)) : Prop :=
  ∀ x : TrialInput k, TrialTest.WeightsValid x.1 x.2 →
    ∀ (profile : Profile k), (∀ i, (profile i).total = 1) →
      ∀ (policy : CutPolicy k), policy.Legal profile → ∀ h qh,
        FiniteCalls.AtStartLegal (F.protocol (x, h)) profile policy h qh ∧
        Calls.StartProgress (F.protocol (x, h)) profile policy h qh F.gap ∧
        (∀ seed, ∃ hf q,
          (F.protocol (x, h)).runFrom profile policy seed (.running h qh 0) F.steps =
              .returned hf ⟨0, Fin.elim0⟩ q ∧
            qh.1 < q ∧ q ≤ qh.1 + queryCoeff * k ∧
            ∀ A, F.decode ((x, h), hf) = .inr A → FrameValid p kind x profile hf A) ∧
        MeasurableSet (F.acceptedTapes x profile policy h qh) ∧
        successFloor kind ≤ seedLaw (F.acceptedTapes x profile policy h qh)

/-- Attach the actual grid and roster to the witness found by the measured test. -/
def decodeFrame {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind)
    (w : Rounding.Amounts k) (G : TrialReplay.Grid b) (r : RosterCode k b) :
    Unit ⊕ AcceptedFrame k b :=
  (acceptanceCode (selectTest p kind w (readRoster r))).elim (fun _ => .inl ())
    (fun capsAndAmounts => .inr (G, r, capsAndAmounts))

theorem measurable_decodeFrame {Ω : Type*} [MeasurableSpace Ω] {k b : ℕ}
    (p : Parameters.RoundParameters) (kind : Kind) {w : Ω → Rounding.Amounts k}
    {G : Ω → TrialReplay.Grid b} {r : Ω → RosterCode k b}
    (hw : Measurable w) (hG : Measurable G) (hr : Measurable r) :
    Measurable (fun ω => decodeFrame p kind (w ω) (G ω) (r ω)) := by
  have hcode := measurable_selectTest p kind hw
    (fun i => (measurable_readRoster_code i).comp hr)
  have hpack : Measurable (fun z : Ω × (Unit ⊕ (TrialTest.Caps b × Rounding.Amounts k)) =>
      z.2.elim (fun _ => .inl ()) (fun q => (.inr (G z.1, r z.1, q) : Unit ⊕ AcceptedFrame k b))) :=
    Replay.measurable_prod_sum measurable_const (measurable_inr.comp
      ((hG.comp measurable_fst).prodMk ((hr.comp measurable_fst).prodMk measurable_snd)))
  exact hpack.comp (measurable_id.prodMk hcode)

theorem decodeFrame_spec {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid) (kind : Kind)
    (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2) (G : TrialReplay.Grid b)
    (r : RosterCode k b) (A : AcceptedFrame k b)
    (ha : decodeFrame p kind x.1 G r = .inr A) :
    A.1 = G ∧ A.2.1 = r ∧
      TestValid p kind x.1 (readRoster r) ⟨A.2.2.1, A.2.2.2⟩ := by
  cases ht : selectTest p kind x.1 (readRoster r) with
  | none => simp [decodeFrame, ht, acceptanceCode] at ha
  | some w =>
    have he : (G, r, w.caps, w.amounts) = A := by
      simpa [decodeFrame, ht, acceptanceCode] using ha
    subst A
    exact ⟨rfl, rfl, (selectTest_certified p hp kind x.1 x.2 hw (readRoster r)).1 _ ht⟩

private def decodeAtRaw {k m : ℕ} (p : Parameters.RoundParameters) (kind : Kind)
    (z : (Fin m → Point) × (Rounding.Amounts k × RosterCode k (m + 1))) :
    Unit ⊕ AcceptedFrame k (m + 1) :=
  if GridStage.GoodRaw z.1 then decodeFrame p kind z.2.1 (GridCells.grid z.1) z.2.2 else .inl ()

private theorem measurable_decodeAtRaw {k m : ℕ} (p : Parameters.RoundParameters) (kind : Kind) :
    Measurable (decodeAtRaw (k := k) (m := m) p kind) := by
  let X := (Fin m → Point) × (Rounding.Amounts k × RosterCode k (m + 1))
  have hw : Measurable (fun z : X => z.2.1) := measurable_snd.fst
  have hr : Measurable (fun z : X => z.2.2) := measurable_snd.snd
  have hg : Measurable (fun z : X => GridCells.grid z.1) := GridCells.measurable_grid.comp measurable_fst
  have hgood : MeasurableSet {z : X | GridStage.GoodRaw z.1} :=
    TrialReplay.measurableSet_goodRaw.preimage measurable_fst
  exact Measurable.ite hgood (measurable_decodeFrame p kind hw hg hr) measurable_const

private def goodsDecodeArguments {k : ℕ} (p : Parameters.RoundParameters) (prob coin : Point)
    (m budget : ℕ) (z : (TrialInput k × History k) × History k) :
    (Fin m → Point) × (Rounding.Amounts k × RosterCode k (m + 1)) :=
  (TrialReplay.observedGridCuts m z.1.2.1 z.2, z.1.1.1,
    TrialReplay.goodsCandidate prob coin p.γ z.1.1.2 m z.1.2.1 budget z.2)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 800000 in
-- Express the two histories and observed candidate roster as separate measurable maps.
private theorem measurable_goodsDecodeArguments {k : ℕ} (p : Parameters.RoundParameters)
    (prob coin : Point) (m budget : ℕ) : Measurable (goodsDecodeArguments (k := k) p prob coin m budget) := by
  let X := (TrialInput k × History k) × History k
  have hentry : Measurable (fun z : X => z.1.2.1) := TrialReplay.measurable_historyLength.comp measurable_fst.snd
  have hw : Measurable (fun z : X => z.1.1.1) := measurable_fst.fst.fst
  have ha : Measurable (fun z : X => z.1.1.2) := measurable_fst.fst.snd
  have hraw : Measurable (fun z : X => TrialReplay.observedGridCuts m z.1.2.1 z.2) :=
    (TrialReplay.measurable_observedGridCuts m).comp (hentry.prodMk measurable_snd)
  have hargs : Measurable (fun z : X => ((z.1.1.2, z.1.2.1), z.2)) :=
    (ha.prodMk hentry).prodMk measurable_snd
  let roster (z : X) (i : Agent k) :=
    TrialReplay.goodsCandidate prob coin p.γ z.1.1.2 m z.1.2.1 budget z.2 i
  have hrow (i : Agent k) : Measurable (fun z : X => roster z i) := by
    let f (z : (ℝ × ℕ) × History k) :=
      TrialReplay.goodsCandidate prob coin p.γ z.1.1 m z.1.2 budget z.2 i
    have hf : Measurable f := TrialReplay.measurable_goodsCandidate (k := k) prob coin p.γ m budget i
    let obs (z : X) : (ℝ × ℕ) × History k := ((z.1.1.2, z.1.2.1), z.2)
    change Measurable (f ∘ obs)
    exact hf.comp hargs
  have hr : Measurable roster := measurable_pi_iff.mpr hrow
  change Measurable (fun z : X => (TrialReplay.observedGridCuts m z.1.2.1 z.2, z.1.1.1, roster z))
  exact hraw.prodMk (hw.prodMk hr)

/-- The goods trial exposes measured acceptance only when the sampled grid is nondegenerate. -/
def goodsTrialDecode {k : ℕ} (p : Parameters.RoundParameters) (prob coin : Point)
    (m budget : ℕ) : (TrialInput k × History k) × History k → Unit ⊕ AcceptedFrame k (m + 1) :=
  decodeAtRaw p .cake ∘ goodsDecodeArguments p prob coin m budget

theorem measurable_goodsTrialDecode {k : ℕ} (p : Parameters.RoundParameters) (prob coin : Point)
    (m budget : ℕ) : Measurable (goodsTrialDecode (k := k) p prob coin m budget) :=
  (measurable_decodeAtRaw p .cake).comp (measurable_goodsDecodeArguments p prob coin m budget)

def goodsTrialFamily {k : ℕ} (p : Parameters.RoundParameters) (hk : 0 < k) (prob coin : Point)
    (m budget : ℕ) : TrialFamily k (m + 1) where
  protocol z := TrialReplay.goodsObservation hk prob coin p.γ z.1.2 m z.2.1 budget
  measurable_next := by
    let X := (TrialInput k × History k) × History k
    have hentry : Measurable (fun z : X => z.1.2.1) := TrialReplay.measurable_historyLength.comp measurable_fst.snd
    have ha : Measurable (fun z : X => z.1.1.2) := measurable_fst.fst.snd
    have hargs : Measurable (fun z : X => ((z.1.1.2, z.1.2.1), z.2)) :=
      (ha.prodMk hentry).prodMk measurable_snd
    exact (TrialReplay.measurable_goodsTrialNext hk prob coin p.γ m budget).comp hargs
  decode := goodsTrialDecode p prob coin m budget
  measurable_decode := measurable_goodsTrialDecode p prob coin m budget
  steps := TrialReplay.goodsObservationSteps k m budget
  gap := TrialReplay.goodsObservationSteps k m budget

/-- A decoded repair and suggestion block records exactly one candidate per agent.
Listed agents get their recorded list entries and unlisted agents their own paid reply. -/
def observedAfterFixedSuggestions {k m : ℕ} (profile : Profile k)
    (cfg : SuggestionSweep.Config k m) (h : History k) (qh : QueryHistory k)
    (seed : Seed) (offset : ℕ) (S : TrialReplay.RepairData k (m + 1)) :
    TrialTest.Observed k (m + 1) :=
  let c := CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg
  let anchor := (h.1, cfg.grid, S)
  let pre := TrialReplay.fixedDrawHistory h seed offset (4 * k)
  let input := TrialReplay.suggestionsInput cfg.p c (anchor, pre)
  let out := TrialReplay.suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy
    input.2 input.1 (pre, qh)
  readRoster (TrialReplay.suggestCandidate cfg.p c (anchor, out.1))

theorem observedAfterFixedSuggestions_spec {k m : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (cfg : SuggestionSweep.Config k m)
    (heval : cfg.eval = TrialReplay.runEval profile) (h : History k) (qh : QueryHistory k)
    (seed : Seed) (offset : ℕ) (S : TrialReplay.RepairData k (m + 1))
    (hS : S.state.Valid) (r : Agent k)
    (hagree : RepairStage.Agrees S.state (TrialReplay.gridMassTable profile cfg.grid hn) r) :
    let M := TrialReplay.gridMassTable profile cfg.grid hn
    let o := observedAfterFixedSuggestions profile cfg h qh seed offset S
    let draw := SuggestionSweep.outcomes cfg h qh S.unlistedEmbedding
      (SuggestionSweep.rankBlock seed offset S.unlistedRoster.length)
    (∀ j i, i ∈ S.1 j → o.read i = some (j, M.mass i j)) ∧
    ∀ i j, draw i = some j → o.read (S.unlistedEmbedding i) = some (j, M.mass (S.unlistedEmbedding i) j) := by
  dsimp only
  let M := TrialReplay.gridMassTable profile cfg.grid hn
  let c := CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg
  let anchor := (h.1, cfg.grid, S)
  let pre := TrialReplay.fixedDrawHistory h seed offset (4 * k)
  let input := TrialReplay.suggestionsInput cfg.p c (anchor, pre)
  let out := TrialReplay.suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy
    input.2 input.1 (pre, qh)
  let ranks := SuggestionSweep.rankBlock seed offset S.unlistedRoster.length
  let sweep := SuggestionSweep.trace cfg h qh S.unlistedRoster.length S.unlistedEmbedding ranks
  constructor
  · intro j i hi
    have hread := TrialReplay.candidateFromStages_listed (suggested :=
      TrialReplay.suggestionsRead cfg.p c (anchor, out.1)) hS hi
    change ((TrialReplay.suggestCandidate cfg.p c (anchor, out.1) i).elim _ _) = _
    change ((TrialReplay.candidateFromStages S
      (TrialReplay.suggestionsRead cfg.p c (anchor, out.1)) i).elim _ _) = _
    rw [hread]
    simp only [Sum.elim_inr]
    rw [show S.2.2 j i = M.mass i j from hagree.2 j i hi, max_eq_right (M.nonneg i j)]
  · intro i j hj
    change (sweep.observed i).map Prod.fst = some j at hj
    obtain ⟨e, he, hj⟩ := Option.map_eq_some_iff.mp hj
    rcases e with ⟨j', v⟩
    change j' = j at hj
    subst j'
    have hv := suggestionSweep_observed_mass profile hn cfg heval h qh S.unlistedEmbedding ranks i j v he
    have hu : ∀ l, S.unlistedEmbedding i ∉ S.1 l := by
      apply TrialReplay.mem_unlistedRoster.mp
      exact List.get_mem _ _
    have hr := TrialReplay.suggestionsRead_from_fixedBlock profile cfg heval h qh seed offset S i
    change TrialReplay.suggestionsRead cfg.p c (anchor, out.1) (S.unlistedEmbedding i) = _ at hr
    change ((TrialReplay.candidateFromStages S
      (TrialReplay.suggestionsRead cfg.p c (anchor, out.1)) (S.unlistedEmbedding i)).elim _ _) = _
    rw [TrialReplay.candidateFromStages_unlisted _ _ hu, hr, he]
    change some (j, max 0 v) = _
    rw [hv, max_eq_right (M.nonneg _ _)]

/-- Decode acceptance from the same bounded physical run used by the family. -/
def TrialFamily.decodeState {k b : ℕ} (F : TrialFamily k b) (x : TrialInput k)
    (entry : History k) : RunState k → Unit ⊕ AcceptedFrame k b
  | .running _ _ _ => .inl ()
  | .returned hf _ _ => F.decode ((x, entry), hf)

set_option synthInstance.maxSize 1024 in
theorem TrialFamily.measurable_decodeState {k b : ℕ} (F : TrialFamily k b)
    (x : TrialInput k) (entry : History k) : Measurable (F.decodeState x entry) := by
  let code : Replay.StateCode k → Unit ⊕ AcceptedFrame k b :=
    Sum.elim (fun _ => .inl ()) (fun z => F.decode ((x, entry), z.1))
  have hc : Measurable code := measurable_const.sumElim
    (F.measurable_decode.comp (measurable_const.prodMk measurable_fst))
  have hs : Measurable (@Replay.stateCode k) := comap_measurable _
  have he : F.decodeState x entry = code ∘ Replay.stateCode := by
    funext s
    cases s <;> rfl
  rw [he]
  exact hc.comp hs

theorem TrialFamily.measurableSet_acceptedTapes {k b : ℕ} (F : TrialFamily k b)
    (x : TrialInput k) (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k)
    (hret : ∀ seed, ∃ hf q, (F.protocol (x, h)).runFrom profile policy seed (.running h qh 0) F.steps =
      .returned hf ⟨0, Fin.elim0⟩ q) : MeasurableSet (F.acceptedTapes x profile policy h qh) := by
  let run (seed : Seed) := (F.protocol (x, h)).runFrom profile policy seed (.running h qh 0) F.steps
  let code (seed : Seed) := F.decodeState x h (run seed)
  have hm : Measurable run := (Replay.measurable_runFrom (F.protocol (x, h)) profile policy F.steps).comp
    (measurable_id.prodMk measurable_const)
  have hc : Measurable code := (F.measurable_decodeState x h).comp hm
  have he : F.acceptedTapes x profile policy h qh = code ⁻¹'
      Set.range (Sum.inr : AcceptedFrame k b → Unit ⊕ AcceptedFrame k b) := by
    ext seed
    obtain ⟨H, Q, hrun⟩ := hret seed
    change run seed = _ at hrun
    constructor
    · intro hs
      obtain ⟨hf, q, A, hr, hA⟩ := hs
      change run seed = _ at hr
      rw [hrun] at hr
      obtain ⟨rfl, _, _⟩ := RunState.returned.inj hr
      change ∃ a, Sum.inr a = code seed
      exact ⟨A, by simpa [code, hrun, TrialFamily.decodeState] using hA.symm⟩
    · rintro ⟨A, hA⟩
      refine ⟨H, Q, A, hrun, ?_⟩
      simpa [code, hrun, TrialFamily.decodeState] using hA.symm
  rw [he]
  exact measurableSet_range_inr.preimage hc

/-- Read the actual physical history after a bounded replay. -/
def replayHistory {k : ℕ} : RunState k → History k
  | .running h _ _ => h
  | .returned h _ _ => h

set_option synthInstance.maxSize 1024 in
theorem measurable_replayHistory {k : ℕ} : Measurable (@replayHistory k) := by
  let go : Replay.StateCode k → History k := Sum.elim Prod.fst Prod.fst
  have hgo : Measurable go := measurable_fst.sumElim measurable_fst
  have hcode : Measurable (@Replay.stateCode k) := comap_measurable _
  have he : (@replayHistory k) = go ∘ Replay.stateCode := by
    funext s
    cases s <;> rfl
  rw [he]
  exact hgo.comp hcode

theorem goods_gain_load_of_cells {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hb : b = p.cells k) (M : Thresholds.MassTable k b)
    (w : Rounding.Amounts k) (a : ℝ) (hw : TrialTest.WeightsValid w a) (θ d : Fin b → ℝ)
    (hθ : Thresholds.Threshold .cake M θ) (hd : ∀ j, 0 ≤ d j ∧ d j ≤ θ j) (i : Agent k) (j : Fin b) :
    0 ≤ GoodsGainLaw.gain p M w θ d i j ∧ 0 ≤ GoodsGainLaw.load p M w θ i j := by
  subst b
  have h : GoodsGainLaw.Setup p M w a θ d := ⟨hp, hk, hw, hθ, hd⟩
  exact ⟨(GoodsGainLaw.gain_load_bounds h i j).1, (GoodsGainLaw.gain_load_bounds h i j).2.1⟩

theorem thresholdCode_nonnegative {k b : ℕ} (hk : 0 < k) (kind : Thresholds.Kind)
    (M : Thresholds.MassTable k b) (j : Fin b) : 0 ≤ thresholdCode hk kind M j :=
  M.nonneg _ _

theorem goodsThresholdCode_le_cap {k b : ℕ} (hk : 0 < k) (p : Parameters.RoundParameters)
    (hp : p.Valid) (M : Thresholds.MassTable k b) (j : Fin b) :
    thresholdCode hk .cake M j ≤ GoodsWitness.goodsCap p M j := by
  have h₀ := thresholdCode_upper hk .cake M j
  have hδ : 0 < Parameters.δ := by norm_num [Parameters.δ, Parameters.K]
  have hmean : 0 ≤ M.mean j := div_nonneg (Finset.sum_nonneg fun i _ => M.nonneg i j) (by positivity)
  have hs : 0 ≤ p.s k := div_nonneg (Parameters.ell_pos hp).le (by positivity)
  change thresholdCode hk .cake M j ≤ M.mean j / Parameters.δ at h₀
  calc
    _ ≤ M.mean j / Parameters.δ := h₀
    _ ≤ _ := by
      unfold GoodsWitness.goodsCap
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith

private theorem seedPrefix_eq_of_le {a b : ℕ} (hab : a ≤ b) {u v : Seed}
    (h : Replay.seedPrefix b u = Replay.seedPrefix b v) :
    Replay.seedPrefix a u = Replay.seedPrefix a v := by
  funext i
  exact congrFun h ⟨i.val, i.isLt.trans_le hab⟩

private theorem rankBlock_eq_of_prefix {u v : Seed} {m d last : ℕ}
    (h : Replay.seedPrefix last u = Replay.seedPrefix last v) (hl : d + 2 * m ≤ last) :
    GridStage.rankBlock u d m = GridStage.rankBlock v d m := by
  funext i
  apply Prod.ext
  · exact congrFun h ⟨d + 2 * i.val, by have hi := i.isLt; omega⟩
  · exact congrFun h ⟨d + 2 * i.val + 1, by have hi := i.isLt; omega⟩

private theorem rankBlock_joinSeed_tail {d m : ℕ} (r : Fin d → Point) (u : Seed) :
    GridStage.rankBlock (joinSeed (r,u)) d m = GridStage.rankBlock u 0 m := by
  funext i
  apply Prod.ext
  · have he : ¬d + 2 * i.val < d := by omega
    simp [GridStage.rankBlock, GridStage.rankPair, joinSeed, he]
  · have he : ¬d + 2 * i.val + 1 < d := by omega
    have ht : d + 2 * i.val + 1 - d = 2 * i.val + 1 := by omega
    simp [GridStage.rankBlock, GridStage.rankPair, joinSeed, he, ht]

/-- The measured starting lists are fixed by the grid and reference draws. -/
theorem goodsReached_initial_prefix {k m : ℕ} (hk : 0 < k) (prob coin : Point)
    (γ a : ℝ) (T : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) {u v : Seed}
    {Hu Hv : History k} (U V : TrialReplay.GoodsReached k m)
    (hu : U.Valid hk prob coin γ a T profile hn policy u h qh 0 Hu)
    (hv : V.Valid hk prob coin γ a T profile hn policy v h qh 0 Hv)
    (hprefix : Replay.seedPrefix (2 * m + 1) u = Replay.seedPrefix (2 * m + 1) v) :
    U.initial = V.initial := by
  simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hu hv
  obtain ⟨_, _, ur, _, ui, _, _, _, _, _, _, _, _, ut, _⟩ := hu
  obtain ⟨_, _, vr, _, vi, _, _, _, _, _, _, _, _, vt, _⟩ := hv
  have hb := rankBlock_eq_of_prefix (m := m) (d := 0) hprefix (by omega)
  have hr : u (2 * m) = v (2 * m) := congrFun hprefix ⟨2 * m, Nat.lt_succ_self _⟩
  have ht : U.listTime = V.listTime := by rw [ut, vt, hb, hr]
  have hRun := TrialReplay.runFrom_running_prefix
    (TrialReplay.goodsObservation hk prob coin γ a m h.1 T) profile policy
    (.running h qh 0) ur hprefix
  rw [ht] at hRun
  have hhist := (RunState.running.inj (hRun.symm.trans vr)).1
  rw [ui, vi, hhist]

/-- Before the next draw, repair has a unique physical handoff, determined
by the fixed grid, reference, and repair prefixes. -/
theorem goodsReached_repair_prefix {k m : ℕ} (hk : 0 < k) (prob coin : Point)
    (γ a : ℝ) (T : ℕ) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) {u v : Seed}
    {Hu Hv : History k} (U V : TrialReplay.GoodsReached k m)
    (hu : U.Valid hk prob coin γ a T profile hn policy u h qh 0 Hu)
    (hv : V.Valid hk prob coin γ a T profile hn policy v h qh 0 Hv)
    (hprefix : Replay.seedPrefix (2 * m + 1 + 2 * T) u = Replay.seedPrefix (2 * m + 1 + 2 * T) v) :
    U.readyAt = V.readyAt ∧ U.repaired = V.repaired := by
  have hshort := seedPrefix_eq_of_le (show 2 * m + 1 ≤ 2 * m + 1 + 2 * T by omega) hprefix
  have hI := goodsReached_initial_prefix hk prob coin γ a T profile hn policy h qh U V hu hv hshort
  simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hu hv
  obtain ⟨_, _, _, ur, _, _, _, _, _, _, uideal, _, _, _, un⟩ := hu
  obtain ⟨_, _, _, vr, _, _, _, _, _, _, videal, _, _, _, vn⟩ := hv
  let prog := TrialReplay.goodsObservation hk prob coin γ a m h.1 T
  have hRun := TrialReplay.runFrom_running_prefix prog profile policy (.running h qh 0) ur hprefix
  have hs := TrialReplay.unique_preDraw_mark prog profile policy v (.running h qh 0)
    (2 * m + 1 + 2 * T) hRun vr un vn
  refine ⟨Prod.ext hs.2.1 hs.2.2, ?_⟩
  have hgrid := rankBlock_eq_of_prefix (m := m) (d := 0) hshort (by omega)
  have hr := rankBlock_eq_of_prefix (m := T) (d := 2*m+1) hprefix le_rfl
  have hrep : U.repaired.state = V.repaired.state := by
    rw [uideal, videal, hgrid, hr, hI]
  have hfields := RepairStage.State.mk.inj hrep
  exact Prod.ext hfields.1 (Prod.ext hfields.2.1 hfields.2.2)

theorem observedAfterFixedSuggestions_truth {k m : ℕ} (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (cfg : SuggestionSweep.Config k m)
    (heval : cfg.eval = TrialReplay.runEval profile) (h : History k) (qh : QueryHistory k)
    (seed : Seed) (offset : ℕ) (S : TrialReplay.RepairData k (m + 1))
    (hS : S.state.Valid) (r : Agent k)
    (ha : RepairStage.Agrees S.state (TrialReplay.gridMassTable profile cfg.grid hn) r) :
    let M := TrialReplay.gridMassTable profile cfg.grid hn
    let o := observedAfterFixedSuggestions profile cfg h qh seed offset S
    ∀ i j v, o.read i = some (j, v) → v = M.mass i j := by
  dsimp only
  let M := TrialReplay.gridMassTable profile cfg.grid hn
  let o := observedAfterFixedSuggestions profile cfg h qh seed offset S
  let c := CellSampling.cutProbability (m + 1) cfg.s cfg.s_nonneg
  let anchor := (h.1, cfg.grid, S)
  let pre := TrialReplay.fixedDrawHistory h seed offset (4 * k)
  let input := TrialReplay.suggestionsInput cfg.p c (anchor, pre)
  let out := TrialReplay.suggestionSeriesTrace cfg.positive cfg.kind profile cfg.policy
    input.2 input.1 (pre, qh)
  let ranks := SuggestionSweep.rankBlock seed offset S.unlistedRoster.length
  let sweep := SuggestionSweep.trace cfg h qh S.unlistedRoster.length S.unlistedEmbedding ranks
  have hspec := observedAfterFixedSuggestions_spec profile hn cfg heval h qh seed offset S hS r ha
  intro i j v hv
  by_cases hl : ∃ t, i ∈ S.1 t
  · obtain ⟨t, ht⟩ := hl
    have h := Option.some.inj ((hspec.1 t i ht).symm.trans hv)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · have hu : ∀ t, i ∉ S.1 t := fun t ht => hl ⟨t, ht⟩
    have hm : i ∈ S.unlistedRoster := TrialReplay.mem_unlistedRoster.mpr hu
    obtain ⟨a, hai⟩ := List.mem_iff_get.mp hm
    change S.unlistedEmbedding a = i at hai
    subst i
    have hr := TrialReplay.suggestionsRead_from_fixedBlock profile cfg heval h qh seed offset S a
    change TrialReplay.suggestionsRead cfg.p c (anchor, out.1) (S.unlistedEmbedding a) = _ at hr
    change ((TrialReplay.candidateFromStages S
      (TrialReplay.suggestionsRead cfg.p c (anchor, out.1)) (S.unlistedEmbedding a)).elim _ _) = _ at hv
    rw [TrialReplay.candidateFromStages_unlisted _ _ hu, hr] at hv
    cases he : sweep.observed a with
    | none =>
      have hfalse : (none : Option (Fin (m + 1) × ℝ)) = some (j, v) := by
        rwa [he] at hv
      cases hfalse
    | some z =>
      obtain ⟨t, v'⟩ := z
      have h := suggestionSweep_observed_mass profile hn cfg heval h qh S.unlistedEmbedding
        ranks a t v' he
      have heq : some (t, max 0 v') = some (j, v) := by rwa [he] at hv
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
      exact (congrArg (max 0) h).trans (max_eq_right (M.nonneg _ _))

private def goodsRawAt {k m : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (u : Seed) : Fin m → Point :=
  (GridStage.trace hk policy h qh m (GridStage.rankBlock u 0 m)).raw

private theorem measurable_goodsRawAt {k m : ℕ} (hk : 0 < k) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) : Measurable (goodsRawAt (m := m) hk policy h qh) :=
  (GridStage.measurable_trace_raw hk policy h qh m).comp (measurable_seedRankBlock 0 m)

/-- A repair failure reads the actual repaired lists in the returned history. -/
def goodsRepairEvent {k : ℕ} (p : Parameters.RoundParameters) (hk : 0 < k) (prob coin : Point)
    (m T : ℕ) (x : TrialInput k) (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) : Set Seed :=
  let prog := TrialReplay.goodsObservation hk prob coin p.γ x.2 m h.1 T
  let raw := goodsRawAt (m := m) hk policy h qh
  {u | GridStage.GoodRaw (raw u) ∧
    let H := replayHistory (prog.runFrom profile policy u (.running h qh 0)
      (TrialReplay.goodsObservationSteps k m T))
    let D := (TrialReplay.goodsSuggestionPhase p.γ x.2 m h.1 T H).1.2.2
    D ∈ repairBad .cake (thresholdCode hk .cake (TrialReplay.gridMassTable profile (raw u) hn))}

set_option maxHeartbeats 800000 in
-- Separate the three measured quantities in the physical repair event.
theorem measurableSet_goodsRepairEvent {k : ℕ} (p : Parameters.RoundParameters) (hk : 0 < k)
    (prob coin : Point) (m T : ℕ) (x : TrialInput k) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    MeasurableSet (goodsRepairEvent p hk prob coin m T x profile hn policy h qh) := by
  let prog := TrialReplay.goodsObservation hk prob coin p.γ x.2 m h.1 T
  let X := (Fin m → Point) × TrialReplay.RepairData k (m + 1)
  let B : Set X := {z | GridStage.GoodRaw z.1 ∧
    z.2 ∈ repairBad .cake (thresholdCode hk .cake (TrialReplay.gridMassTable profile z.1 hn))}
  let M (z : X) := TrialReplay.gridMassTable profile z.1 hn
  let θ (z : X) := thresholdCode hk .cake (M z)
  have hmM (i : Agent k) (j : Fin (m + 1)) : Measurable (fun z => (M z).mass i j) :=
    (measurable_gridTableMass (m := m) profile hn i j).comp measurable_fst
  have hmθ (j : Fin (m + 1)) : Measurable (fun z => θ z j) := measurable_thresholdCode hk .cake M hmM j
  have hS : Measurable (Prod.snd : X → TrialReplay.RepairData k (m + 1)) := measurable_snd
  have hB : MeasurableSet B := (TrialReplay.measurableSet_goodRaw.preimage measurable_fst).inter
    (measurableSet_repairBad_family .cake θ hmθ Prod.snd hS)
  let H (u : Seed) := replayHistory (prog.runFrom profile policy u (.running h qh 0)
    (TrialReplay.goodsObservationSteps k m T))
  have hmH : Measurable H := measurable_replayHistory.comp
    ((Replay.measurable_runFrom prog profile policy (TrialReplay.goodsObservationSteps k m T)).comp
      (measurable_id.prodMk measurable_const))
  let observe (z : (ℝ × ℕ) × History k) := (TrialReplay.goodsSuggestionPhase p.γ z.1.1 m z.1.2 T z.2).1.2.2
  let arg (u : Seed) : (ℝ × ℕ) × History k := ((x.2,h.1), H u)
  have hobs : Measurable observe := (TrialReplay.measurable_goodsSuggestionPhase (k := k) p.γ m T).fst.snd.snd
  have harg : Measurable arg := measurable_const.prodMk hmH
  have hmeas : Measurable (observe ∘ arg) := hobs.comp harg
  let input : Seed → X := fun u => (goodsRawAt (m := m) hk policy h qh u, (observe ∘ arg) u)
  have hinp : Measurable input := (measurable_goodsRawAt hk policy h qh).prodMk hmeas
  have he : goodsRepairEvent p hk prob coin m T x profile hn policy h qh = input ⁻¹' B := rfl
  rw [he]
  exact hB.preimage hinp

/-- The accepted trial decoder and fixed-entry suggestion decoder read the
same observed rows from the same physical terminal history. -/
theorem goodsTrial_observation_eq {k m : ℕ} (hk : 0 < k) (prob : Point)
    (s : ℝ) (hs : 0 ≤ s) (γ a : ℝ) (T : ℕ) (profile : Profile k)
    (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k)
    (h : History k) (qh : QueryHistory k) (seed : Seed) (H : History k)
    (E : TrialReplay.GoodsReached k m)
    (he : E.Valid hk prob (CellSampling.cutProbability (m + 1) s hs) γ a T
      profile hn policy seed h qh 0 H) :
    let raw := (GridStage.trace hk policy h qh m (GridStage.rankBlock seed 0 m)).raw
    let cfg : SuggestionSweep.Config k m := ⟨hk, .cake, raw, policy, TrialReplay.runEval profile,
      prob, s, hs⟩
    let coin := CellSampling.cutProbability (m + 1) s hs
    readRoster (TrialReplay.goodsCandidate prob coin γ a m h.1 T H) =
      observedAfterFixedSuggestions profile cfg E.readyAt.1 E.readyAt.2 seed
        (2 * m + 1 + 2 * T) E.repaired := by
  dsimp only
  simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at he
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hEnd, hphase, _, _⟩ := he
  unfold TrialReplay.goodsCandidate observedAfterFixedSuggestions
  rw [hphase, hEnd]

/-- The prescribed number of bounded repair attempts for a roster. -/
def repairBudget (k : ℕ) : ℕ := ⌈400 * (k : ℝ) / Thresholds.δ⌉₊

def trialQueryCoeff : ℕ := 5 + ⌈(400 : ℝ) / Thresholds.δ⌉₊

theorem repairBudget_le (k : ℕ) : repairBudget k ≤ ⌈(400 : ℝ) / Thresholds.δ⌉₊ * k := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right (Nat.le_ceil ((400 : ℝ) / Thresholds.δ))
    (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  convert h using 1
  all_goals ring

theorem goodsObservationQueryCap_le {k m : ℕ} (hcell : m + 1 ≤ k) :
    TrialReplay.goodsObservationQueryCap k m (repairBudget k) ≤ trialQueryCoeff * k := by
  have h := repairBudget_le k
  unfold TrialReplay.goodsObservationQueryCap trialQueryCoeff
  rw [Nat.add_mul]
  omega

def goodsParticipation {k : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2 * p.g ≤ k) : Point :=
  ⟨Parameters.K * p.γ, (Parameters.trial_bounds p hp hk).rate_pos.le,
    (Parameters.trial_bounds p hp hk).rate_lt_one.le⟩

theorem goodsSmoothNonneg (k : ℕ) (p : Parameters.RoundParameters) (hp : p.Valid) : 0 ≤ p.s k :=
  div_nonneg (Parameters.ell_pos hp).le (Nat.cast_nonneg k)

def goodsCoin (k m : ℕ) (p : Parameters.RoundParameters) (hp : p.Valid) : Point :=
  CellSampling.cutProbability (m + 1) (p.s k) (goodsSmoothNonneg k p hp)

def goodsSuggestionConfig {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hk₀ : 0 < k) (profile : Profile k) (policy : CutPolicy k)
    (raw : Fin m → Point) : SuggestionSweep.Config k m :=
  ⟨hk₀, .cake, raw, policy, TrialReplay.runEval profile, goodsParticipation p hp hk, p.s k,
    goodsSmoothNonneg k p hp⟩

theorem goods_list_card_bound {k b : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hb : b = p.cells k) (x : TrialInput k)
    (hw : TrialTest.WeightsValid x.1 x.2) (M : Thresholds.MassTable k b) (r : Agent k)
    (S : RepairStage.State k b) (hs : S.Valid)
    (hc : ∀ j, (S.lists j).card = TrialReplay.goodsListSize p.γ x.2 (M.mass r) j) :
    ((RepairStage.listed S).card : ℝ) ≤ min (Thresholds.δ * k / 2) ((k : ℝ) / 20) := by
  subst b
  rw [repair_listed_card S hs]
  simp_rw [hc]
  exact (TrialReplay.goodsListSize_caps p hp hk hw (M.mass r) (M.nonneg r) (M.row_total r)).2.2

/-- The measured terminal state of the physical trial. -/
def TrialFamily.terminalHistory {k b : ℕ} (F : TrialFamily k b) (x : TrialInput k)
    (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) (u : Seed) :
    History k := replayHistory ((F.protocol (x, h)).runFrom profile policy u (.running h qh 0) F.steps)

theorem TrialFamily.measurable_terminalHistory {k b : ℕ} (F : TrialFamily k b) (x : TrialInput k)
    (profile : Profile k) (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    Measurable (F.terminalHistory x profile policy h qh) :=
  measurable_replayHistory.comp
    ((Replay.measurable_runFrom (F.protocol (x, h)) profile policy F.steps).comp
      (measurable_id.prodMk measurable_const))

/-- On an actual good grid, the physical decoder returns only test-certified
frames and inherits truth and cut provenance from the observed rows. -/
theorem goodsTrialDecode_frame_valid {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (prob coin : Point) (T : ℕ) (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (entry H : History k)
    (raw : Fin m → Point) (hraw : TrialReplay.observedGridCuts m entry.1 H = raw)
    (hcut : ∀ t, GridCells.grid raw t ≠ 0 → GridCells.grid raw t ≠ 1 → H.HasCut (GridCells.grid raw t))
    (htruth : ∀ i j v, (readRoster (TrialReplay.goodsCandidate prob coin p.γ x.2 m entry.1 T H)).read i =
      some (j, v) → v = (TrialReplay.gridMassTable profile raw hn).mass i j)
    (A : AcceptedFrame k (m + 1)) (hA : goodsTrialDecode p prob coin m T ((x, entry), H) = .inr A) :
    FrameValid p .cake x profile H A := by
  let r := TrialReplay.goodsCandidate prob coin p.γ x.2 m entry.1 T H
  change ((if GridStage.GoodRaw (TrialReplay.observedGridCuts m entry.1 H) then
    decodeFrame p .cake x.1 (GridCells.grid (TrialReplay.observedGridCuts m entry.1 H)) r
    else .inl ()) = .inr A) at hA
  rw [hraw] at hA
  by_cases hg : GridStage.GoodRaw raw
  · rw [ite_eq_left hg] at hA
    obtain ⟨hG, hr, hT⟩ := decodeFrame_spec p hp .cake x hw _ _ A hA
    unfold FrameValid
    rw [hG, hr]
    refine ⟨TrialReplay.sampledGrid_valid raw hg, hcut, ?_, hT⟩
    intro i j v hv
    rw [TrialReplay.grid_cell_points_eq_ownedCell]
    exact htruth i j v hv
  · simp only [hg, ite_false, reduceCtorEq] at hA

theorem goodsTrialDecode_accepts_if_Feasible {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (prob coin : Point) (T : ℕ) (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2)
    (entry H : History k) (hg : GridStage.GoodRaw (TrialReplay.observedGridCuts m entry.1 H))
    (hfeasible : Feasible p .cake x.1
      (readRoster (TrialReplay.goodsCandidate prob coin p.γ x.2 m entry.1 T H))) :
    ∃ A, goodsTrialDecode p prob coin m T ((x, entry), H) = .inr A := by
  let raw := TrialReplay.observedGridCuts m entry.1 H
  let r := TrialReplay.goodsCandidate prob coin p.γ x.2 m entry.1 T H
  have hf := (selectTest_certified p hp .cake x.1 x.2 hw (readRoster r)).2 hfeasible
  change ∃ A, (if GridStage.GoodRaw raw then decodeFrame p .cake x.1 (GridCells.grid raw) r
    else .inl ()) = .inr A
  rw [ite_eq_left hg]
  cases he : selectTest p .cake x.1 (readRoster r) with
  | none => simp [he] at hf
  | some w =>
    exact ⟨(GridCells.grid raw,r,w.caps,w.amounts), by simp [decodeFrame, he, acceptanceCode]⟩

set_option maxHeartbeats 1300000 in
-- Pin the physical start to the finite prefix before supplying the fresh repair tail.
/-- The actual returned repair stage fails on at most one percent of tapes. -/
theorem physical_goodsRepairEvent_bound {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hk₀ : 0 < k) (hm : 0 < m) (hb : m + 1 = p.cells k)
    (prob coin : Point) (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (policy : CutPolicy k) (h : History k) (qh : QueryHistory k) :
    seedLaw (goodsRepairEvent p hk₀ prob coin m (repairBudget k) x profile hn policy h qh) ≤ 1 / 100 := by
  let T := repairBudget k
  let preLen := 2 * m + 1
  let bad := goodsRepairEvent p hk₀ prob coin m T x profile hn policy h qh
  let raw := goodsRawAt (m := m) hk₀ policy h qh
  let G (u : Seed) := GridCells.grid (raw u)
  let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
  let r (u : Seed) := TrialReplay.referenceAgent hk₀ (u (2 * m))
  let θ (u : Seed) := thresholdCode hk₀ .cake (M u)
  let prog := TrialReplay.goodsObservation hk₀ prob coin p.γ x.2 m h.1 T
  have hfit := TrialReplay.goodsObservation_lists_fit p hp hk hb.symm hw
  have hB : MeasurableSet bad := measurableSet_goodsRepairEvent p hk₀ prob coin m T x profile hn policy h qh
  have hgood (u : Seed) (hu : u ∈ bad) : GridStage.GoodRaw (raw u) := hu.1
  apply seedLaw_le_of_sections preLen bad hB
  intro pre
  let tails : Set Seed := {u | joinSeed (pre,u) ∈ bad}
  change seedLaw tails ≤ 1 / 100
  by_cases hsec : tails.Nonempty
  · obtain ⟨base, hbase⟩ := hsec
    let u₀ := joinSeed (pre,base)
    obtain ⟨H₀, _, hret₀, _, _, _, he₀⟩ := TrialReplay.goodsObservation_bounded_return_stages
      hk₀ prob coin p.γ x.2 m T hm profile hn hfit policy u₀ h qh 0
    obtain ⟨S₀, hs₀⟩ := he₀ (hgood u₀ hbase)
    have hout := hs₀
    simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hout
    obtain ⟨_, _, _, _, _, hval, ha, _, _, hcards, _, _, _, _, _⟩ := hout
    have hcap : ((RepairStage.listed S₀.initial.state).card : ℝ) ≤ Thresholds.δ * k / 2 :=
      (goods_list_card_bound p hp hk hb x hw (M u₀) (r u₀) S₀.initial.state hval
        (fun j => (hcards j).1)).trans (min_le_left _ _)
    have heval : RepairReplay.Evaluates (M u₀) (G u₀) (TrialReplay.runEval profile) := by
      intro o
      exact TrialReplay.gridMassTable_eval profile (raw u₀) hn o.agent o.cell
    have hθ : RepairReplay.ThresholdCount .cake (M u₀) (θ u₀) := fun j =>
      (thresholdCode_threshold hk₀ .cake (M u₀) j).1
    have hrate := repair_failure_rate .cake (M u₀) S₀.initial (r u₀) hval ha hk₀ hcap
      (G u₀) (TrialReplay.runEval profile) heval (θ u₀) hθ
    refine (measure_mono ?_).trans hrate
    intro v hv
    let u := joinSeed (pre,v)
    obtain ⟨H, q, hret, _, _, _, he⟩ := TrialReplay.goodsObservation_bounded_return_stages
      hk₀ prob coin p.γ x.2 m T hm profile hn hfit policy u h qh 0
    obtain ⟨S, hs⟩ := he (hgood u hv)
    have hprefix : Replay.seedPrefix preLen u = Replay.seedPrefix preLen u₀ := by simp [u,u₀]
    have hstart := goodsReached_initial_prefix hk₀ prob coin p.γ x.2 T profile hn policy h qh
      S S₀ hs hs₀ hprefix
    have hg : raw u = raw u₀ := by
      unfold raw goodsRawAt
      rw [rankBlock_eq_of_prefix (m := m) (d := 0) hprefix (by dsimp [preLen]; omega)]
    simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hs
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hideal, _, hphase, _, _⟩ := hs
    have hideal' : S.repaired.state = TrialReplay.repairIdeal .cake profile (G u₀)
        (GridStage.rankBlock v 0 T) S₀.initial.state T := by
      change S.repaired.state = TrialReplay.repairIdeal .cake profile (GridCells.grid (raw u₀)) _ _ _
      change S.repaired.state = TrialReplay.repairIdeal .cake profile (GridCells.grid (raw u))
        (GridStage.rankBlock u preLen T) S.initial.state T at hideal
      rw [hideal, hg, hstart]
      rw [rankBlock_joinSeed_tail pre v]
    have hmatch : S.repaired.state = (repairAnalysis .cake (M u₀) S₀.initial v T).state :=
      hideal'.trans (repairAnalysis_eq_ideal .cake (M u₀) S₀.initial (G u₀) profile heval v T
        (show T ≤ T by exact le_rfl)).symm
    have hu : u ∈ bad := hv
    change GridStage.GoodRaw (raw u) ∧ (TrialReplay.goodsSuggestionPhase p.γ x.2 m h.1 T
      (replayHistory (prog.runFrom profile policy u (.running h qh 0)
        (TrialReplay.goodsObservationSteps k m T)))).1.2.2 ∈ repairBad .cake (θ u) at hu
    change prog.runFrom profile policy u (.running h qh 0) (TrialReplay.goodsObservationSteps k m T) =
      .returned H ⟨0,Fin.elim0⟩ q at hret
    have hθeq : θ u = θ u₀ := by unfold θ M; rw [hg]
    rw [hret, replayHistory, hphase, hθeq] at hu
    change (repairAnalysis .cake (M u₀) S₀.initial v T) ∈ repairBad .cake (θ u₀)
    simpa only [repairBad, Set.mem_ofPred_eq, ← hmatch] using hu.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hsec, measure_empty]
    positivity

/-- Prepending consumed ranks preserves the measured suffix at its actual offset. -/
theorem observedAfterFixedSuggestions_joinSeed {k m d : ℕ} (profile : Profile k)
    (cfg : SuggestionSweep.Config k m) (h : History k) (qh : QueryHistory k)
    (r : Fin d → Point) (u : Seed) (S : TrialReplay.RepairData k (m + 1)) :
    observedAfterFixedSuggestions profile cfg h qh (joinSeed (r,u)) d S =
      observedAfterFixedSuggestions profile cfg h qh u 0 S := by
  have he (t : ℕ) : TrialReplay.fixedDrawHistory h (joinSeed (r,u)) d t =
      TrialReplay.fixedDrawHistory h u 0 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [TrialReplay.fixedDrawHistory, ih, Nat.zero_add]
      have he : joinSeed (r,u) (d + t) = u t := congrFun (joinSeed_tail r u) t
      rw [he]
  unfold observedAfterFixedSuggestions
  rw [he]

set_option maxHeartbeats 1300000 in
-- Carry the measured row and the fixed-entry gain law through the case of zero reference excess.
/-- The actual measured suggestion decoder fails to exhibit a goods witness
on at most one percent of fresh tails at a good repaired entry. -/
theorem fixed_goods_feasible_failure {k m : ℕ}
    [MeasurableSpace (Option (Fin (m + 1)))] [MeasurableSingletonClass (Option (Fin (m + 1)))]
    (p : Parameters.RoundParameters) (hp : p.Valid) (hk : 2 * p.g ≤ k) (hb : m + 1 = p.cells k)
    (w : Rounding.Amounts k) (a : ℝ) (hw : TrialTest.WeightsValid w a)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1)
    (cfg : SuggestionSweep.Config k m) (hkind : cfg.kind = .cake)
    (hl : cfg.policy.Legal profile) (heval : cfg.eval = TrialReplay.runEval profile)
    (hprob : cfg.p.val = Parameters.K * p.γ) (hs : cfg.s = p.s k)
    (h : History k) (qh : QueryHistory k) (r : Agent k) (S : TrialReplay.RepairData k (m + 1))
    (hvalid : S.state.Valid) (hagrees : RepairStage.Agrees S.state (TrialReplay.gridMassTable profile cfg.grid hn) r)
    (hsize : ∀ j, 2 * p.γ * (TrialReplay.gridMassTable profile cfg.grid hn).mass r j / a ≤ ((S.1 j).card : ℝ))
    (hcard : ((RepairStage.listed S.state).card : ℝ) ≤ (k : ℝ) / 20)
    (θ : Fin (m + 1) → ℝ)
    (hθ : Thresholds.Threshold .cake (TrialReplay.gridMassTable profile cfg.grid hn) θ)
    (hθn : ∀ j, 0 ≤ θ j)
    (hθcap : ∀ j, θ j ≤ GoodsWitness.goodsCap p (TrialReplay.gridMassTable profile cfg.grid hn) j)
    (href : Thresholds.referenceGood .cake (TrialReplay.gridMassTable profile cfg.grid hn) θ r)
    (hrepair : RepairStage.totalDeficit .cake S.state ≤ 2 * RepairReplay.level .cake S.state θ)
    (hbudget : TrialTest.CubicBudget p.C₀ k (GoodsWitness.integerCaps p (TrialReplay.gridMassTable profile cfg.grid hn))) :
    seedLaw {u | ¬ Feasible p .cake w (observedAfterFixedSuggestions profile cfg h qh u 0 S)} ≤ 1 / 100 := by
  let M := TrialReplay.gridMassTable profile cfg.grid hn
  let a' := S.unlistedEmbedding
  let n := S.unlistedRoster.length
  let L := Thresholds.excess .cake M θ r
  let d := goodsBaseline S.state θ
  let draw (i : Fin n) (u : Seed) := SuggestionSweep.outcomes cfg h qh a'
    (SuggestionSweep.rankBlock u 0 n) i
  let gain (u : Seed) := ∑ j, ∑ i ∈ goodsRetained p M w θ a' draw u j,
    GoodsWitness.shiftGain p M w d (a' i) j
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hEval : Measurable cfg.eval := heval ▸ Replay.measurable_eval profile
  have hbase (j : Fin (m + 1)) : 0 ≤ d j ∧ d j ≤ θ j := by
    have hj := goodsBaseline_spec p M S.state r hvalid hagrees θ hθn hθcap j
    exact ⟨hj.1, hj.2.1.trans (min_le_right _ _)⟩
  have hcl (i : Fin n) (j : Fin (m + 1)) :
      0 ≤ GoodsGainLaw.gain p M w θ d (a' i) j ∧ 0 ≤ GoodsGainLaw.load p M w θ (a' i) j :=
    goods_gain_load_of_cells p hp hk hb M w a hw θ d hθ hbase (a' i) j
  have hU (i : Fin n) (j : Fin (m + 1)) : a' i ∉ S.1 j :=
    (TrialReplay.mem_unlistedRoster.mp (show a' i ∈ S.unlistedRoster from List.get_mem _ _)) j
  have hwitness (u : Seed) (hu : Parameters.K * p.γ * k * L / 1280 ≤ gain u) :
      Feasible p .cake w (observedAfterFixedSuggestions profile cfg h qh u 0 S) := by
    have hread := observedAfterFixedSuggestions_spec profile hn cfg heval h qh u 0 S hvalid r hagrees
    exact goodsFeasible_of_recorded_gain p hp hk M S.state hvalid w a hw θ hθn hθcap r hagrees
      hsize hrepair hbudget a' hU draw u _ hread.1 hread.2 (fun i j => (hcl i j).2) hu
  by_cases hpL : 0 < L
  · have hcover (i : Agent k) : i ∉ RepairStage.listed S.state ↔ ∃ j, a' j = i := by
      have he : (i ∉ RepairStage.listed S.state) = (∀ j, i ∉ S.1 j) := by
        apply propext
        simp [RepairStage.listed, TrialReplay.RepairData.state]
      rw [he, ← TrialReplay.mem_unlistedRoster]
      exact List.mem_iff_get
    have hcount := referenceGood_roster_count .cake M θ r (RepairStage.listed S.state)
      a' hcover hcard href
    have hfail := physical_goods_gain_failure p hp hk hb w a hw profile hn cfg hkind hl hEval hprob hs
      h qh a' 0 θ d hθ hbase L hpL hcount
    refine (measure_mono ?_).trans hfail
    intro u hu
    exact lt_of_not_ge (fun ht => hu (hwitness u ht))
  · have hz : L = 0 := le_antisymm (le_of_not_gt hpL) hL
    have hnon (u : Seed) : 0 ≤ gain u := by
      unfold gain
      rw [goodsRetained_gain]
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact le_rfl
      · cases hh : draw i u with
        | none => exact le_rfl
        | some j => exact (hcl i j).1
    have hempty : {u | ¬ Feasible p .cake w (observedAfterFixedSuggestions profile cfg h qh u 0 S)} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      apply hwitness u
      rw [hz, mul_zero, zero_div]
      exact hnon u
    rw [hempty, measure_empty]
    positivity

set_option maxHeartbeats 1500000 in
-- Fix the entire privately consumed prefix, then use the same reached repair state on every tail.
/-- Among good earlier executions, failing the actual measured goods test has probability at most one percent. -/
theorem physical_goods_masked_gain_failure {k m : ℕ} (p : Parameters.RoundParameters) (hp : p.Valid)
    (hk : 2 * p.g ≤ k) (hk₀ : 0 < k) (hm : 0 < m) (hb : m + 1 = p.cells k)
    (x : TrialInput k) (hw : TrialTest.WeightsValid x.1 x.2)
    (profile : Profile k) (hn : ∀ i, (profile i).total = 1) (policy : CutPolicy k) (hl : policy.Legal profile)
    (h : History k) (qh : QueryHistory k) (A : Set Seed) (hA : MeasurableSet A)
    (qual : ∀ u ∈ A,
      let raw := goodsRawAt (m := m) hk₀ policy h qh u
      let M := TrialReplay.gridMassTable profile raw hn
      let r := TrialReplay.referenceAgent hk₀ (u (2 * m))
      GridStage.GoodRaw raw ∧ TrialTest.CubicBudget p.C₀ k (GoodsWitness.integerCaps p M) ∧
      Thresholds.referenceGood .cake M (thresholdCode hk₀ .cake M) r ∧
      u ∉ goodsRepairEvent p hk₀ (goodsParticipation p hp hk) (goodsCoin k m p hp) m (repairBudget k)
        x profile hn policy h qh) :
    let F := goodsTrialFamily p hk₀ (goodsParticipation p hp hk) (goodsCoin k m p hp) m (repairBudget k)
    seedLaw (A \ F.acceptedTapes x profile policy h qh) ≤ 1 / 100 := by
  dsimp only
  let _ : MeasurableSpace (Option (Fin (m + 1))) := ⊤
  let _ : DiscreteMeasurableSpace (Option (Fin (m + 1))) := inferInstanceAs
    (@DiscreteMeasurableSpace (Option (Fin (m + 1))) ⊤)
  let T := repairBudget k
  let prob := goodsParticipation p hp hk
  let coin := goodsCoin k m p hp
  let F := goodsTrialFamily p hk₀ prob coin m T
  let last := 2 * m + 1 + 2 * T
  let raw := goodsRawAt (m := m) hk₀ policy h qh
  let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
  let r (u : Seed) := TrialReplay.referenceAgent hk₀ (u (2 * m))
  let θ (u : Seed) := thresholdCode hk₀ .cake (M u)
  let bad := A \ F.acceptedTapes x profile policy h qh
  have hfit := TrialReplay.goodsObservation_lists_fit p hp hk hb.symm hw
  have hret (u : Seed) := TrialReplay.goodsObservation_bounded_return_stages
    hk₀ prob coin p.γ x.2 m T hm profile hn hfit policy u h qh 0
  have hacc : MeasurableSet (F.acceptedTapes x profile policy h qh) :=
    F.measurableSet_acceptedTapes x profile policy h qh (fun u => by
      obtain ⟨H,q,hH,_,_,_,_⟩ := hret u
      exact ⟨H,q,hH⟩)
  have hmBad : MeasurableSet bad := hA.diff hacc
  change seedLaw bad ≤ 1 / 100
  apply seedLaw_le_of_sections last bad hmBad
  intro pre
  let tails : Set Seed := {u | joinSeed (pre,u) ∈ bad}
  change seedLaw tails ≤ 1 / 100
  by_cases htails : tails.Nonempty
  · obtain ⟨base, hbase⟩ := htails
    let u₀ := joinSeed (pre,base)
    have hA₀ : u₀ ∈ A := hbase.1
    obtain ⟨hg₀, hbudget, href, hnotRepair⟩ := qual u₀ hA₀
    obtain ⟨H₀,q₀,hH₀,_,_,_,heast⟩ := hret u₀
    obtain ⟨S₀,hS₀⟩ := heast hg₀
    have hfacts := hS₀
    simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hfacts
    obtain ⟨_,_,_,_,_,_,_,hvalid,hagree,hcards,_,_,hphase,_,_⟩ := hfacts
    let cfg := goodsSuggestionConfig p hp hk hk₀ profile policy (raw u₀)
    have hcards' (j : Fin (m + 1)) : (S₀.repaired.1 j).card =
        TrialReplay.goodsListSize p.γ x.2 ((M u₀).mass (r u₀)) j :=
      (hcards j).2.trans (hcards j).1
    have hcard : ((RepairStage.listed S₀.repaired.state).card : ℝ) ≤ (k : ℝ) / 20 :=
      (goods_list_card_bound p hp hk hb x hw (M u₀) (r u₀) S₀.repaired.state hvalid hcards').trans
        (min_le_right _ _)
    have hsize (j : Fin (m + 1)) :
        2 * p.γ * (M u₀).mass (r u₀) j / x.2 ≤ ((S₀.repaired.1 j).card : ℝ) := by
      rw [hcards' j]
      exact TrialReplay.goodsListSize_mass_le p.γ x.2 ((M u₀).mass (r u₀)) j
    have hrepair : RepairStage.totalDeficit .cake S₀.repaired.state ≤
        2 * RepairReplay.level .cake S₀.repaired.state (θ u₀) := by
      apply le_of_not_gt
      intro hbr
      apply hnotRepair
      change GridStage.GoodRaw (raw u₀) ∧
        (TrialReplay.goodsSuggestionPhase p.γ x.2 m h.1 T
          (replayHistory ((F.protocol (x,h)).runFrom profile policy u₀ (.running h qh 0) F.steps))).1.2.2 ∈
          repairBad .cake (θ u₀)
      have hh : (F.protocol (x,h)).runFrom profile policy u₀ (.running h qh 0) F.steps =
          .returned H₀ ⟨0,Fin.elim0⟩ q₀ := hH₀
      rw [hh, replayHistory, hphase]
      exact ⟨hg₀, hbr⟩
    have hrate := fixed_goods_feasible_failure p hp hk hb x.1 x.2 hw profile hn cfg rfl hl rfl rfl rfl
      S₀.readyAt.1 S₀.readyAt.2 (r u₀) S₀.repaired hvalid hagree hsize hcard (θ u₀)
      (thresholdCode_threshold hk₀ .cake (M u₀)) (thresholdCode_nonnegative hk₀ .cake (M u₀))
      (goodsThresholdCode_le_cap hk₀ p hp (M u₀)) href hrepair hbudget
    refine (measure_mono ?_).trans hrate
    intro v hv
    let u := joinSeed (pre,v)
    have hAv : u ∈ A := hv.1
    have hgv : GridStage.GoodRaw (raw u) := (qual u hAv).1
    obtain ⟨H,q,hH,_,_,hraw,heast⟩ := hret u
    obtain ⟨S,hS⟩ := heast hgv
    have hpre : Replay.seedPrefix last u = Replay.seedPrefix last u₀ := by simp [u,u₀]
    have hPair := goodsReached_repair_prefix hk₀ prob coin p.γ x.2 T profile hn policy h qh
      S S₀ hS hS₀ hpre
    have hrawEq : raw u = raw u₀ := by
      unfold raw goodsRawAt
      rw [rankBlock_eq_of_prefix (d := 0) (m := m) hpre (by dsimp [last]; omega)]
    have hread := goodsTrial_observation_eq hk₀ prob (p.s k) (goodsSmoothNonneg k p hp) p.γ x.2 T
      profile hn policy h qh u H S hS
    change readRoster (TrialReplay.goodsCandidate prob coin p.γ x.2 m h.1 T H) =
      observedAfterFixedSuggestions profile (goodsSuggestionConfig p hp hk hk₀ profile policy (raw u))
        S.readyAt.1 S.readyAt.2 u last S.repaired at hread
    rw [hPair.1, hPair.2, hrawEq] at hread
    have hshift := observedAfterFixedSuggestions_joinSeed profile cfg S₀.readyAt.1 S₀.readyAt.2 pre v S₀.repaired
    intro hfeasible
    have hgood : GridStage.GoodRaw (TrialReplay.observedGridCuts m h.1 H) := by rw [hraw]; exact hgv
    have hFeasible : Feasible p .cake x.1
        (readRoster (TrialReplay.goodsCandidate prob coin p.γ x.2 m h.1 T H)) := by
      rw [hread, hshift]
      exact hfeasible
    obtain ⟨val,hdec⟩ := goodsTrialDecode_accepts_if_Feasible p hp prob coin T x hw h H hgood hFeasible
    exact hv.2 ⟨H,q,val,hH,hdec⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp htails, measure_empty]
    positivity

/-- Reindex an already certified measured controller by its exact cell count. -/
theorem trialFamily_certified_of_cells {k b : ℕ} (p : Parameters.RoundParameters) (kind : Kind)
    (queryCoeff : ℕ) (F : TrialFamily k b) (hb : b = p.cells k)
    (cert : ∀ x : TrialInput k, TrialTest.WeightsValid x.1 x.2 →
      ∀ (profile : Profile k), (∀ i, (profile i).total = 1) →
        ∀ (policy : CutPolicy k), policy.Legal profile → ∀ h qh,
          FiniteCalls.AtStartLegal (F.protocol (x,h)) profile policy h qh ∧
          Calls.StartProgress (F.protocol (x,h)) profile policy h qh F.gap ∧
          (∀ seed, ∃ hf q,
            (F.protocol (x,h)).runFrom profile policy seed (.running h qh 0) F.steps =
                .returned hf ⟨0,Fin.elim0⟩ q ∧
              qh.1 < q ∧ q ≤ qh.1 + queryCoeff * k ∧
              ∀ A, F.decode ((x,h),hf) = .inr A → FrameValid p kind x profile hf A) ∧
          MeasurableSet (F.acceptedTapes x profile policy h qh) ∧
          successFloor kind ≤ seedLaw (F.acceptedTapes x profile policy h qh)) :
    ∃ F' : TrialFamily k (p.cells k), TrialFamily.Certified p kind queryCoeff F' := by
  subst b
  exact ⟨F, cert⟩

set_option maxHeartbeats 1600000 in
-- Assemble the five failure events for the same returned physical execution.
/-- An ordinary cake trial certifiably accepts with probability at least 87/100
from every legal physical entry and has a deterministic linear paid cap. -/
theorem certified_goods_trials (p : Parameters.RoundParameters) (hp : p.Valid)
    (k : ℕ) (hk : 2 * p.g ≤ k) :
    ∃ F : TrialFamily k (p.cells k), TrialFamily.Certified p .cake trialQueryCoeff F := by
  let m := p.cells k - 1
  have hnCells := (Parameters.trial_bounds p hp hk).cells_ge_two
  have hb : m + 1 = p.cells k := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hk₀ : 0 < k := by have h := (Parameters.trial_bounds p hp hk).g_pos; omega
  have hcell : m + 1 ≤ k := hb.trans_le (Nat.div_le_self _ _)
  let T := repairBudget k
  let prob := goodsParticipation p hp hk
  let coin := goodsCoin k m p hp
  let F := goodsTrialFamily p hk₀ prob coin m T
  apply trialFamily_certified_of_cells p .cake trialQueryCoeff F hb
  intro x hw profile hn policy hl h qh
  let raw (u : Seed) := goodsRawAt (m := m) hk₀ policy h qh u
  let M (u : Seed) := TrialReplay.gridMassTable profile (raw u) hn
  let r (u : Seed) := TrialReplay.referenceAgent hk₀ (u (2 * m))
  let θ (u : Seed) := thresholdCode hk₀ .cake (M u)
  let accepted := F.acceptedTapes x profile policy h qh
  have hfit := TrialReplay.goodsObservation_lists_fit p hp hk hb.symm hw
  have hr (u : Seed) := TrialReplay.goodsObservation_bounded_return_stages
    hk₀ prob coin p.γ x.2 m T hm profile hn hfit policy u h qh 0
  have hlegal : FiniteCalls.AtStartLegal (F.protocol (x,h)) profile policy h qh := by
    intro u t H Q d _
    exact TrialReplay.goodsTrialNext_legal hk₀ prob coin p.γ x.2 m h.1 T profile hn H
  have hprogress : Calls.StartProgress (F.protocol (x,h)) profile policy h qh F.gap :=
    TrialReplay.goodsObservation_progress hk₀ prob coin p.γ x.2 m T hm profile hn hfit policy h qh
  have haccepted : MeasurableSet accepted := F.measurableSet_acceptedTapes x profile policy h qh fun u => by
    obtain ⟨H,q,hrun,_,_,_,_⟩ := hr u
    exact ⟨H,q,hrun⟩
  refine ⟨hlegal,hprogress,?_,haccepted,?_⟩
  · intro u
    obtain ⟨H,q,hrun,hpos,hcap,hraw,hex⟩ := hr u
    refine ⟨H,q,hrun,hpos,hcap.trans (Nat.add_le_add_left (goodsObservationQueryCap_le hcell) _),?_⟩
    intro A hA
    by_cases hgood : GridStage.GoodRaw (raw u)
    · obtain ⟨S,hS⟩ := hex hgood
      have heq := goodsTrial_observation_eq hk₀ prob (p.s k) (goodsSmoothNonneg k p hp) p.γ x.2 T
        profile hn policy h qh u H S hS
      simp only [TrialReplay.GoodsReached.Valid, Nat.zero_add] at hS
      obtain ⟨_,hcut,_,_,_,_,_,hval,hagree,_,_,_,_,_,_⟩ := hS
      let cfg := goodsSuggestionConfig p hp hk hk₀ profile policy (raw u)
      have ht := observedAfterFixedSuggestions_truth profile hn cfg rfl S.readyAt.1 S.readyAt.2
        u (2*m+1+2*T) S.repaired hval (r u) hagree
      change readRoster (TrialReplay.goodsCandidate prob coin p.γ x.2 m h.1 T H) =
        observedAfterFixedSuggestions profile cfg S.readyAt.1 S.readyAt.2 u (2*m+1+2*T) S.repaired at heq
      exact goodsTrialDecode_frame_valid p hp prob coin T x hw profile hn h H (raw u) hraw hcut
        (by rw [heq]; exact ht) A hA
    · change (if GridStage.GoodRaw (TrialReplay.observedGridCuts m h.1 H) then
        decodeFrame p .cake x.1 (GridCells.grid (TrialReplay.observedGridCuts m h.1 H))
          (TrialReplay.goodsCandidate prob coin p.γ x.2 m h.1 T H)
        else .inl ()) = .inr A at hA
      rw [hraw] at hA
      change ¬ GridStage.GoodRaw (GridStage.trace hk₀ policy h qh m (GridStage.rankBlock u 0 m)).raw at hgood
      simp only [hgood, ite_false, reduceCtorEq] at hA
  · obtain ⟨Bgrid,hgridM,hgridBound,hgrid⟩ :=
      physical_goods_grid hk₀ p hp hk profile hn policy hl h qh m 0 hb
    let Bref : Set Seed := {u | ¬ Thresholds.referenceGood .cake (M u) (θ u) (r u)}
    have href : MeasurableSet Bref ∧ seedLaw Bref ≤ 1 / 10 := by
      simpa only [Bref, M, θ, r, raw, goodsRawAt, TrialReplay.referenceAgent, Nat.zero_add] using
        physical_reference_failure_rate hk₀ .cake profile hn policy h qh m 0
    let Brepair := goodsRepairEvent p hk₀ prob coin m T x profile hn policy h qh
    have hmRepair := measurableSet_goodsRepairEvent p hk₀ prob coin m T x profile hn policy h qh
    have hrepair := physical_goodsRepairEvent_bound p hp hk hk₀ hm hb prob coin x hw profile hn policy h qh
    let active := (Bgrid ∪ Bref ∪ Brepair)ᶜ
    have hactive : MeasurableSet active := ((hgridM.union href.1).union hmRepair).compl
    have hgains := physical_goods_masked_gain_failure p hp hk hk₀ hm hb x hw
      profile hn policy hl h qh active hactive (by
        intro u hu
        change ¬ ((u ∈ Bgrid ∨ u ∈ Bref) ∨ u ∈ Brepair) at hu
        obtain ⟨hgRef, hrp⟩ := not_or.mp hu
        obtain ⟨hg, hrf⟩ := not_or.mp hgRef
        exact ⟨(hgrid u hg).1, (hgrid u hg).2, not_not.mp hrf, hrp⟩)
    let E : FailureEvents .cake :=
      ⟨Bgrid, Bref, Brepair, ∅, active \ accepted,
        hgridM, href.1, hmRepair, MeasurableSet.empty, hactive.diff haccepted,
        hgridBound, href.2, hrepair, by simp, hgains⟩
    apply E.success_probability accepted
    intro u hu
    by_contra hnacc
    have ha : u ∈ active := fun hbad => hu (Or.inl (Or.inl hbad))
    exact hu (Or.inr ⟨ha, hnacc⟩)

end RandomizedProportionalCake.Upper.RoundAcceptance
