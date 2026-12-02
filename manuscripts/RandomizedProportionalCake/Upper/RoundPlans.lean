import RandomizedProportionalCake.Upper.LocalPlan
import RandomizedProportionalCake.Upper.RoundAcceptance

/-! Measurable sorting, rounding and plan selection on the accepted public observation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

noncomputable section

namespace RandomizedProportionalCake.Upper.RoundPlans

open FairDivision.Cake

open MeasureTheory Set
open Parameters (RoundParameters)
open Rounding
open LocalPlan
open TrialTest
open RoundAcceptance (RosterCode readRoster TestValid)
open scoped BigOperators

abbrev Input (k b : ℕ) := ℝ × (Amounts k × (RosterCode k b × (Caps b × Amounts k)))
abbrev Result (k b : ℕ) := (Fin b → LocalPlan.PlanCode k) × Amounts k

def candidates {k b : ℕ} (kind : Kind) (x : Input k b) : Roster k b :=
  match kind with
  | .cake => goodsCandidates (readRoster x.2.2.1) x.2.2.2.1
  | .burntCake => burntCandidates (readRoster x.2.2.1) x.2.2.2.1

def PlanSupported {k b : ℕ} (r : Roster k b) (j : Fin b) : LocalPlan.Plan k → Prop
  | .spare => True
  | .give i => i ∈ members r j
  | .split f => ∀ i, 0 < f i → i ∈ members r j

def CellOK {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b) (z : Result k b)
    (j : Fin b) : Prop :=
  let r := candidates kind x
  let s := LocalPlan.decode (z.1 j)
  let y := restrict r z.2 j
  PlanSupported r j s ∧ match kind with
  | .cake => LocalPlan.GoodsOK p.γ (x.2.2.2.1 j) (coeff r) y s
  | .burntCake => LocalPlan.BurntOK p.γ (x.2.2.2.1 j) (coeff r) y s

def Valid {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b) (z : Result k b) : Prop :=
  CubicBudget p.C₀ k x.2.2.2.1 ∧ (∑ i, z.2 i) = p.γ ∧
  (∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ x.2.1 i) ∧
  (partials x.2.1 z.2).card ≤ 6*(b+1) ∧
  (∀ i ∈ partials x.2.1 z.2, z.2 i ≤ 5*x.2.1 i/8) ∧
  (∀ g : Option (Fin b),
    (∑ i : {i : Agent k // group (candidates kind x) i = g}, z.2 i.1) =
      ∑ i : {i : Agent k // group (candidates kind x) i = g}, x.2.2.2.2 i.1) ∧
  (kind = .cake → ∀ i, group (candidates kind x) i = none → z.2 i = 0) ∧
  ∀ j, CellOK p kind x z j

private def push {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s) (f : Amounts m) : Amounts k :=
  fun i => if h : i ∈ s then f (σ.symm ⟨i,h⟩) else 0

private def pushPlan {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s) : PlanCode m → PlanCode k :=
  Sum.map id (Sum.map (fun i => (σ i).val) (push σ))

@[simp] private theorem push_at {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s)
    (f : Amounts m) (i : Fin m) : push σ f (σ i).val = f i := by
  simp [push, (σ i).property]

private theorem push_sum {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s)
    (f : Amounts m) : (∑ i, push σ f i) = ∑ i, f i := by
  classical
  calc
    _ = ∑ i ∈ s, push σ f i :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [push,hi])).symm
    _ = ∑ i : ↥s, push σ f i.val := (Finset.sum_coe_sort s _).symm
    _ = ∑ i : Fin m, push σ f (σ i).val := (Equiv.sum_comp σ _).symm
    _ = _ := by simp

private theorem pushPlan_measurable {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s) :
    Measurable (pushPlan σ) := by
  have h : Measurable (push σ) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ s
    · simpa [push,hi] using
        (measurable_pi_apply (X := fun _ : Fin m => ℝ) (σ.symm ⟨i,hi⟩))
    · simp [push,hi]
  exact measurable_id.sumMap ((measurable_of_countable _).sumMap h)

private theorem push_split_ok {k m R : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s)
    (f : Amounts m) (h : SplitOK R f) : SplitOK R (push σ f) := by
  classical
  have hSupport : positive (push σ f) = (positive f).image (fun i => (σ i).val) := by
    ext i
    by_cases hi : i ∈ s
    · simp only [push, hi, dite_eq_left, mem_positive, Finset.mem_image]
      constructor
      · exact fun hp => ⟨σ.symm ⟨i,hi⟩,hp,by simp⟩
      · rintro ⟨j,hp,hj⟩
        have he : (⟨i,hi⟩ : ↥s) = σ j := Subtype.ext hj.symm
        simpa only [he,Equiv.symm_apply_apply] using hp
    · have hz : push σ f i = 0 := by simp [push,hi]
      rw [mem_positive,hz,Finset.mem_image]
      simp only [lt_irrefl,false_iff,not_exists]
      rintro j ⟨_,hj⟩
      exact hi (hj ▸ (σ j).property)
  have hcard : (positive (push σ f)).card = (positive f).card := by
    rw [hSupport, Finset.card_image_of_injective]
    exact Subtype.val_injective.comp σ.injective
  refine ⟨?_,hcard ▸ h.2.1,?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simpa [push,hi] using h.1 (σ.symm ⟨i,hi⟩)
    · simp [push,hi]
  · intro i hp
    by_cases hi : i ∈ s
    · simp only [push,hi,dite_eq_left] at hp ⊢
      exact h.2.2 _ hp
    · simp [push,hi] at hp

private theorem pushPlan_valid {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s)
    (γ : ℝ) (R : ℕ) (c : Amounts k) (y : Amounts m) (P : PlanCode m) :
    (match decode (pushPlan σ P) with
      | .spare => True
      | .give i => i ∈ s
      | .split f => ∀ i, 0 < f i → i ∈ s) ∧
      (GoodsOK γ R (pullback σ c) y (decode P) →
        GoodsOK γ R c (push σ y) (decode (pushPlan σ P))) ∧
      (BurntOK γ R (pullback σ c) y (decode P) →
        BurntOK γ R c (push σ y) (decode (pushPlan σ P))) := by
  rcases P with u | (i | f)
  · simp only [pushPlan, Sum.map_inl, id_eq, decode, Sum.elim_inl, GoodsOK, BurntOK,
      false_implies, and_true, true_and]
    intro hy j
    by_cases hj : j ∈ s <;> simp [push,hj,hy]
  · change (σ i).val ∈ s ∧
      (GoodsOK γ R (pullback σ c) y (.give i) → GoodsOK γ R c (push σ y) (.give (σ i).val)) ∧
      (BurntOK γ R (pullback σ c) y (.give i) → BurntOK γ R c (push σ y) (.give (σ i).val))
    refine ⟨(σ i).property, ?_, ?_⟩
    · intro hy
      refine ⟨by simpa [pullback] using hy.1, ?_⟩
      intro j hj
      by_cases hs : j ∈ s
      · let l := σ.symm ⟨j,hs⟩
        have hl : (σ l).val = j := by simp [l]
        have hne : l ≠ i := by
          intro he
          exact hj (he ▸ hl).symm
        rw [← hl, push_at]
        exact hy.2 l hne
      · simp [push,hs]
    · intro hy
      simpa [BurntOK,pullback] using hy
  · change (∀ i, 0 < push σ f i → i ∈ s) ∧
      (GoodsOK γ R (pullback σ c) y (.split f) → GoodsOK γ R c (push σ y) (.split (push σ f))) ∧
      (BurntOK γ R (pullback σ c) y (.split f) → BurntOK γ R c (push σ y) (.split (push σ f)))
    have hzero (i : Fin k) (hi : i ∉ s) (a : Amounts m) : push σ a i = 0 := by simp [push,hi]
    refine ⟨fun i hp => by by_contra hi; simp only [hzero i hi,lt_irrefl] at hp, ?_, ?_⟩
    · intro hy
      refine ⟨push_split_ok σ f hy.1, (push_sum σ f).le.trans hy.2.1, ?_⟩
      intro j
      by_cases hj : j ∈ s
      · let l := σ.symm ⟨j,hj⟩
        have hl : (σ l).val = j := by simp [l]
        rw [← hl,push_at,push_at]
        exact hy.2.2 l
      · simp [hzero j hj]
    · intro hy
      refine ⟨push_split_ok σ f hy.1, (push_sum σ f).trans hy.2.1, ?_⟩
      intro j
      by_cases hj : j ∈ s
      · let l := σ.symm ⟨j,hj⟩
        have hl : (σ l).val = j := by simp [l]
        rw [← hl,push_at,push_at]
        exact hy.2.2 l
      · simp [hzero j hj]

theorem measurable_sort (m : ℕ) :
    @Measurable (Fin m → ℝ) (Equiv.Perm (Fin m)) inferInstance ⊤ Tuple.sort := by
  letI : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
  change Measurable (Tuple.sort : (Fin m → ℝ) → Equiv.Perm (Fin m))
  apply measurable_to_countable'
  intro σ
  have heq : (Tuple.sort : (Fin m → ℝ) → Equiv.Perm (Fin m)) ⁻¹' {σ} =
      {f | Monotone (f ∘ σ) ∧
        ∀ i j, i < j → f (σ i) = f (σ j) → σ i < σ j} := by
    ext f
    simpa only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, eq_comm] using
      (Tuple.eq_sort_iff (f := f) (σ := σ))
  rw [heq]
  change MeasurableSet ({f : Fin m → ℝ | Monotone (f ∘ σ)} ∩
    {f | ∀ i j, i < j → f (σ i) = f (σ j) → σ i < σ j})
  refine MeasurableSet.inter ?_ ?_
  · simp only [Monotone, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply (σ i))
        (measurable_pi_apply (σ j))
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    by_cases h : σ i < σ j
    · simp [h]
    · simp only [h, imp_false]
      change MeasurableSet ({f : Fin m → ℝ | f (σ i) = f (σ j)}ᶜ)
      exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl

private abbrev Numeric (k : ℕ) := ℝ × Amounts k × Amounts k × Amounts k

private def withPerm {k : ℕ} (s : Finset (Fin k)) (π : Equiv.Perm (Fin s.card)) :
    Fin s.card ≃ ↥s :=
  π.trans (s.orderIsoOfFin rfl).toEquiv

private def key (kind : Kind) (v : ℝ) : ℝ :=
  match kind with
  | .cake => -v
  | .burntCake => v

private def chosenPerm {k : ℕ} (kind : Kind) (s : Finset (Fin k)) (z : Numeric k) :
    Equiv.Perm (Fin s.card) :=
  Tuple.sort fun i => key kind (z.2.2.2 (s.orderIsoOfFin rfl i).val)

private def order {k : ℕ} (kind : Kind) (s : Finset (Fin k)) (z : Numeric k) :
    Fin s.card ≃ ↥s := withPerm s (chosenPerm kind s z)

private theorem goods_ordered {k : ℕ} (s : Finset (Fin k)) (z : Numeric k) :
    Antitone (pullback (order .cake s z) z.2.2.2) := by
  intro i j hij
  exact neg_le_neg_iff.mp (Tuple.monotone_sort
    (fun i => key .cake (z.2.2.2 (s.orderIsoOfFin rfl i).val)) hij)

private theorem burnt_ordered {k : ℕ} (s : Finset (Fin k)) (z : Numeric k) :
    Monotone (pullback (order .burntCake s z) z.2.2.2) := by
  exact Tuple.monotone_sort (fun i => key .burntCake (z.2.2.2 (s.orderIsoOfFin rfl i).val))

private def orderedAmounts {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s) (z : Numeric k) :
    Amounts m :=
  roundAssignment z.1 (pullback σ z.2.1) (pullback σ z.2.2.1)

private def localCode {k m : ℕ} {s : Finset (Fin k)} (γ : ℝ) (kind : Kind)
    (σ : Fin m ≃ ↥s) (z : Numeric k) : PlanCode m :=
  let values : PlanInput m := (γ, pullback σ z.2.2.2, orderedAmounts σ z)
  match kind with
  | .cake => selectGoods values
  | .burntCake => selectBurnt values

private def localResult {k : ℕ} (γ : ℝ) (kind : Kind) (s : Finset (Fin k)) (z : Numeric k) :
    PlanCode k × Amounts k :=
  let σ := order kind s z
  (pushPlan σ (localCode γ kind σ z), push σ (orderedAmounts σ z))

private theorem measurable_pullback {k m : ℕ} {s : Finset (Fin k)} (σ : Fin m ≃ ↥s) :
    Measurable (pullback σ) :=
  Measurable.of_eval fun i => measurable_pi_apply (σ i).val

private theorem measurable_orderedAmounts {k m : ℕ} {s : Finset (Fin k)}
    (σ : Fin m ≃ ↥s) : Measurable (orderedAmounts σ) :=
  (measurable_roundAssignment m).comp (measurable_fst.prodMk
    (((measurable_pullback σ).comp measurable_snd.fst).prodMk
      ((measurable_pullback σ).comp measurable_snd.snd.fst)))

private theorem measurable_localCode {k m : ℕ} {s : Finset (Fin k)} (γ : ℝ)
    (kind : Kind) (σ : Fin m ≃ ↥s) : Measurable (localCode γ kind σ) := by
  have hu : Measurable (fun z : Numeric k => (γ, pullback σ z.2.2.2, orderedAmounts σ z)) :=
    measurable_const.prodMk (((measurable_pullback σ).comp measurable_snd.snd.snd).prodMk
      (measurable_orderedAmounts σ))
  cases kind
  · exact measurable_selectGoods.comp hu
  · exact measurable_selectBurnt.comp hu

set_option maxHeartbeats 0 in
private theorem measurable_localResult {k : ℕ} (γ : ℝ) (kind : Kind)
    (s : Finset (Fin k)) : Measurable (localResult γ kind s) := by
  letI : MeasurableSpace (Equiv.Perm (Fin s.card)) := ⊤
  letI : MeasurableSingletonClass (Equiv.Perm (Fin s.card)) := ⟨fun _ => trivial⟩
  have hkey : Measurable (key kind) := by
    cases kind
    · exact measurable_neg
    · exact measurable_id
  have hscores : Measurable (fun z : Numeric k =>
      (fun i : Fin s.card => key kind (z.2.2.2 (s.orderIsoOfFin rfl i).val))) :=
    Measurable.of_eval (fun i => hkey.comp
      ((measurable_pi_apply (s.orderIsoOfFin rfl i).val).comp measurable_snd.snd.snd))
  have hs : Measurable (chosenPerm kind s) := (measurable_sort s.card).comp hscores
  let fromOrder : Equiv.Perm (Fin s.card) × Numeric k → PlanCode k × Amounts k :=
    fun ⟨π,z⟩ =>
      let σ := withPerm s π
      (pushPlan σ (localCode γ kind σ z), push σ (orderedAmounts σ z))
  have hm : Measurable fromOrder := by
    apply measurable_from_prod_countable_right
    intro π
    let σ := withPerm s π
    have hpush : Measurable (push σ) := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i ∈ s
      · simpa [push,hi] using
          (measurable_pi_apply (X := fun _ : Fin s.card => ℝ) (σ.symm ⟨i,hi⟩))
      · simp [push,hi]
    change Measurable (fun z : Numeric k =>
      (pushPlan σ (localCode γ kind σ z), push σ (orderedAmounts σ z)))
    exact ((pushPlan_measurable σ).comp (measurable_localCode γ kind σ)).prodMk
      (hpush.comp (measurable_orderedAmounts σ))
  have hi : Measurable (fun z : Numeric k => (chosenPerm kind s z,z)) :=
    hs.prodMk measurable_id
  have he : fromOrder ∘ (fun z : Numeric k => (chosenPerm kind s z,z)) =
      localResult γ kind s := by
    funext z
    rfl
  rw [← he]
  exact hm.comp hi

private abbrev GroupMap (k b : ℕ) := Agent k → Option (Fin b)

private def fiber {k b : ℕ} (g : GroupMap k b) (j : Option (Fin b)) : Finset (Agent k) :=
  Finset.univ.filter (fun i => g i = j)

private theorem mem_fiber {k b : ℕ} {g : GroupMap k b} {j : Option (Fin b)} {i : Agent k} :
    i ∈ fiber g j ↔ g i = j := by simp [fiber]

private def outputAt {k b : ℕ} (p : RoundParameters) (kind : Kind)
    (g : GroupMap k b) (z : Numeric k) : Result k b :=
  let prepared :=  fun j => localResult p.γ kind (fiber g j) z
  (fun j => (prepared (some j)).1, fun i => (prepared (g i)).2 i)

private def inputData {k b : ℕ} (kind : Kind) (x : Input k b) : GroupMap k b × Numeric k :=
  (group (candidates kind x), x.1, x.2.1, x.2.2.2.2, coeff (candidates kind x))

private def output {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b) : Result k b :=
  outputAt p kind (inputData kind x).1 (inputData kind x).2

private theorem measurable_capped_code {k b : ℕ} (kind : Kind) (i : Agent k) :
    Measurable (fun x : Input k b => RoundAcceptance.candidateCode (candidates kind x) i) := by
  let g : Caps b × RosterCode k b → Unit ⊕ (Fin b × ℝ) :=
    fun z => RoundAcceptance.capEntry (k := k) kind z.1
      (RoundAcceptance.candidateCode (readRoster z.2).read i)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro R
    exact (RoundAcceptance.measurable_capEntry (k := k) kind R).comp
      (RoundAcceptance.measurable_readRoster_code i)
  have hx : Measurable (fun x : Input k b => (x.2.2.2.1,x.2.2.1)) :=
    measurable_snd.snd.snd.fst.prodMk measurable_snd.snd.fst
  convert hg.comp hx using 1
  funext x
  cases kind
  · exact (RoundAcceptance.capEntry_goods (readRoster x.2.2.1) x.2.2.2.1 i).symm
  · exact (RoundAcceptance.capEntry_burnt (readRoster x.2.2.1) x.2.2.2.1 i).symm

private abbrev GroupCode (k b : ℕ) := Agent k → Fin (b+1)

private def encodeGroup {b : ℕ} : Option (Fin b) → Fin (b+1)
  | none => 0
  | some j => j.succ

private def decodeGroup {b : ℕ} : Fin (b+1) → Option (Fin b) :=
  Fin.cases none some

private theorem decode_encodeGroup {b : ℕ} (g : Option (Fin b)) :
    decodeGroup (encodeGroup g) = g := by cases g <;> rfl

private theorem measurable_coded_inputData {k b : ℕ} (kind : Kind) :
    Measurable (fun x : Input k b =>
      (((fun i => encodeGroup ((inputData kind x).1 i)) : GroupCode k b), (inputData kind x).2)) := by
  have hc : Measurable (fun x : Input k b => coeff (candidates kind x)) :=
    Measurable.of_eval fun i => RoundAcceptance.measurable_coeff (measurable_capped_code kind i)
  have hg : Measurable (fun x : Input k b => fun i => encodeGroup (group (candidates kind x) i)) := by
    apply Measurable.of_eval
    intro i
    let read : Unit ⊕ (Fin b × ℝ) → Fin (b+1) :=
      Sum.elim (fun _ => 0) (fun z => z.1.succ)
    have hm : Measurable read := measurable_const.sumElim
      ((measurable_of_countable fun j : Fin b => j.succ).comp measurable_fst)
    convert hm.comp (measurable_capped_code kind i) using 1
    funext x
    cases he : candidates kind x i <;> simp [read,RoundAcceptance.candidateCode,group,encodeGroup,he]
  exact hg.prodMk (measurable_fst.prodMk
    (measurable_snd.fst.prodMk (measurable_snd.snd.snd.snd.prodMk hc)))

private theorem measurable_outputAt {k b : ℕ} (p : RoundParameters) (kind : Kind) :
    Measurable (fun z : GroupCode k b × Numeric k =>
      outputAt p kind (fun i => decodeGroup (z.1 i)) z.2) := by
  apply measurable_from_prod_countable_right
  intro code
  let g : GroupMap k b := fun i => decodeGroup (code i)
  apply Measurable.prodMk
  · exact Measurable.of_eval fun j => (measurable_localResult p.γ kind (fiber g (some j))).fst
  · exact Measurable.of_eval fun i =>
      (measurable_pi_apply i).comp (measurable_localResult p.γ kind (fiber g (g i))).snd

private theorem measurable_output {k b : ℕ} (p : RoundParameters) (kind : Kind) :
    Measurable (@output k b p kind) := by
  convert (measurable_outputAt p kind).comp (measurable_coded_inputData kind) using 1
  funext x
  simp only [output, Function.comp_apply, decode_encodeGroup]

private theorem input_properties {k b : ℕ} (p : RoundParameters) (kind : Kind) (x : Input k b)
    (hA : TestValid p kind x.2.1 (readRoster x.2.2.1) ⟨x.2.2.2.1,x.2.2.2.2⟩) :
    CubicBudget p.C₀ k x.2.2.2.1 ∧ (∑ i, x.2.2.2.2 i) = p.γ ∧
      Box (fun i => x.2.1 i / 2) x.2.2.2.2 ∧
      (kind = .cake → ∀ i, group (candidates kind x) i = none → x.2.2.2.2 i = 0) := by
  cases kind
  · exact ⟨hA.1,hA.2.1,hA.2.2.1,fun _ => hA.2.2.2.2.1⟩
  · exact ⟨hA.1,hA.2.2.1,hA.2.1,fun h => nomatch h⟩

private theorem coefficient_cap {k b : ℕ} (kind : Kind) (x : Input k b) (j : Fin b)
    {i : Agent k} (hi : i ∈ members (candidates kind x) j) :
    coeff (candidates kind x) i ≤ (x.2.2.2.1 j : ℝ)/k := by
  obtain ⟨⟨l,e⟩,he,hl⟩ := Option.map_eq_some_iff.mp (mem_members.mp hi)
  change l = j at hl
  subst l
  cases kind
  · let o := readRoster x.2.2.1
    let R := x.2.2.2.1
    change goodsCandidates o R i = some (j,e) at he
    obtain ⟨_,_,_,hm⟩ := (goods_candidate_iff o R i j e).mp he
    change coeff (goodsCandidates o R) i ≤ _
    simp only [coeff,he, Option.map_some, Option.getD_some,hm]
    exact min_le_right _ _
  · let o := readRoster x.2.2.1
    let R := x.2.2.2.1
    change burntCandidates o R i = some (j,e) at he
    change coeff (burntCandidates o R) i ≤ _
    simpa only [coeff,he,Option.map_some,Option.getD_some] using
      ((burnt_candidate_iff o R i j e).mp he).2

private theorem restrict_output {k b : ℕ} (p : RoundParameters) (kind : Kind)
    (x : Input k b) (j : Fin b) :
    restrict (candidates kind x) (output p kind x).2 j =
      (localResult p.γ kind (fiber (inputData kind x).1 (some j)) (inputData kind x).2).2 := by
  funext i
  let r := candidates kind x
  by_cases hi : i ∈ members r j
  · have hg : group r i = some j := mem_members.mp hi
    change (if i ∈ members r j then
      (localResult p.γ kind (fiber (group r) (group r i)) (inputData kind x).2).2 i else 0) = _
    rw [ite_eq_left hi,hg]
    rfl
  · have hs : i ∉ fiber (inputData kind x).1 (some j) := hi
    change (if i ∈ members r j then (output p kind x).2 i else 0) = _
    rw [ite_eq_right hi]
    simp only [localResult,push,dite_eq_right hs]

private theorem cell_correct {k b : ℕ} (p : RoundParameters) (hp : p.Valid)
    (kind : Kind) (x : Input k b) (hw : WeightsValid x.2.1 x.1)
    (hA : TestValid p kind x.2.1 (readRoster x.2.2.1) ⟨x.2.2.2.1,x.2.2.2.2⟩)
    (j : Fin b) : CellOK p kind x (output p kind x) j := by
  let r := candidates kind x
  let s := fiber (group r) (some j)
  let z := (inputData kind x).2
  let σ := order kind s z
  let y := (orderedAmounts σ z)
  have hEq := restrict_output p kind x j
  change restrict r (output p kind x).2 j = push σ y at hEq
  dsimp only [CellOK]
  rw [hEq]
  change PlanSupported r j (decode (pushPlan σ (localCode p.γ kind σ z))) ∧ _
  have hlift := pushPlan_valid σ p.γ (x.2.2.2.1 j) (coeff r) y (localCode p.γ kind σ z)
  refine ⟨hlift.1,?_⟩
  have hcap (i : Fin s.card) : pullback σ (coeff r) i ≤ (x.2.2.2.1 j : ℝ)/k :=
    coefficient_cap kind x j (σ i).2
  have hk : 0 < k := by
    by_contra! hn
    have he : k = 0 := by omega
    subst k
    have hs := hw.2.1
    simp at hs
  have hscale := weight_scale x.2.1 x.1 hw
  cases kind with
  | cake =>
    let o := readRoster x.2.2.1
    let A : Accepted k b := ⟨x.2.2.2.1,x.2.2.2.2⟩
    have horder : Antitone (pullback σ (coeff (goodsCandidates o A.caps))) := goods_ordered s z
    have hcell := goods_accepted_cell p x.2.1 x.1 hp hk hw o A hA j σ horder
    have hpos (i : Fin s.card) : 0 < pullback σ (coeff (goodsCandidates o A.caps)) i := by
      have ht := goods_coeff_pos o A.caps hA.1 hk j (σ i).val
      have hi : (σ i).val ∈ members (goodsCandidates o A.caps) j := (σ i).2
      simpa only [cellCoeff,ite_eq_left hi,pullback] using ht
    apply hlift.2.1
    exact selectGoods_correct hcell.1 _ hpos hcap hp.gamma_pos hp.gamma_le_half hk hscale hcell.2.1
  | burntCake =>
    let o := readRoster x.2.2.1
    let A : Accepted k b := ⟨x.2.2.2.1,x.2.2.2.2⟩
    have horder : Monotone (pullback σ (coeff (burntCandidates o A.caps))) := burnt_ordered s z
    have hcell := burnt_accepted_cell p x.2.1 x.1 hp hk hw o A hA j σ horder
    apply hlift.2.2
    exact selectBurnt_correct hcell.1 _ hcap hp.gamma_pos hp.gamma_le_half hk hscale hcell.2.1

/-- Round each candidate group and the spare group, and select a supported plan for each cell. -/
theorem accepted_plans (p : RoundParameters) (hp : p.Valid) (kind : Kind) (k b : ℕ) :
    ∃ choose : Input k b → Result k b, Measurable choose ∧
      ∀ x : Input k b, WeightsValid x.2.1 x.1 →
        TestValid p kind x.2.1 (readRoster x.2.2.1) ⟨x.2.2.2.1,x.2.2.2.2⟩ →
        Valid p kind x (choose x) := by
  refine ⟨output p kind,measurable_output p kind,?_⟩
  intro x hw hA
  obtain ⟨hR,hSum,hBox,hExtra⟩ := input_properties p kind x hA
  let r := candidates kind x
  let z := (inputData kind x).2
  let groupMap := group r
  let size (g : Option (Fin b)) := (fiber groupMap g).card
  let enum (g : Option (Fin b)) := order kind (fiber groupMap g) z
  let σ (g : Option (Fin b)) : Fin (size g) ≃ {i : Fin k // groupMap i = g} :=
    (enum g).trans (Equiv.subtypeEquivRight fun _ => mem_fiber)
  let y (g : Option (Fin b)) := orderedAmounts (enum g) z
  let Y := (output p kind x).2
  have hAf : Y = assemble groupMap size σ y := by
    funext i
    change push (enum (groupMap i)) (y (groupMap i)) i = _
    have hi : i ∈ fiber groupMap (groupMap i) := mem_fiber.2 rfl
    rw [push,dite_eq_left hi]
    rfl
  have hr (g : Option (Fin b)) :
      Rounded x.1 (fun i => x.2.1 ((σ g) i).val) (fun i => x.2.2.2.2 ((σ g) i).val) (y g) := by
    apply roundAssignment_spec _ _ _ hw.1 (fun i => hw.2.2 (σ g i).val)
    exact fun i => hBox (σ g i).val
  have hpacks := assemble_rounded groupMap size σ x.1 x.2.1 x.2.2.2.2 y hr
  change (∀ g, (∑ i : {i : Fin k // groupMap i = g}, assemble groupMap size σ y i.1) =
      ∑ i : {i : Fin k // groupMap i = g}, x.2.2.2.2 i.1) ∧ _ at hpacks
  rw [← hAf] at hpacks
  have htotal : ∑ i, Y i = p.γ := by
    rw [← Fintype.sum_fiberwise groupMap Y,← hSum,← Fintype.sum_fiberwise groupMap x.2.2.2.2]
    exact Finset.sum_congr rfl fun g _ => hpacks.1 g
  have hcard := hpacks.2.2.1
  rw [Fintype.card_option,Fintype.card_fin] at hcard
  refine ⟨hR,htotal,hpacks.2.1,hcard,hpacks.2.2.2,hpacks.1,?_,cell_correct p hp kind x hw hA⟩
  intro hKind i hi
  change groupMap i = none at hi
  have hn := hpacks.1 none
  have hzero : (∑ j : {j : Fin k // groupMap j = none}, x.2.2.2.2 j.val) = 0 :=
    Finset.sum_eq_zero (fun j _ => hExtra hKind j.val j.2)
  have hz := hn.trans hzero
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hpacks.2.1 j.val).1)).1 hz
    ⟨i,hi⟩ (Finset.mem_univ _)

end RandomizedProportionalCake.Upper.RoundPlans
