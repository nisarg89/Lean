import RandomizedProportionalCake.Upper.Parameters
import FairDivision.Cake.Allocation.CellOptimization
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Pure acceptance tests

The input is the per-agent projection of the observed transcript. Valid
transcripts have at most one measured candidate entry per agent; reference
and probe-history fields do not enter the test. The returned payload stores
only caps and amounts. Candidate groups and their coefficients are decoded
from the same observations and chosen cap vector.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.Upper.TrialTest

open FairDivision.Cake

open Rounding CellOptimization
open Parameters (RoundParameters)
open scoped BigOperators

abbrev Caps (b : ℕ) := Fin b → ℕ
abbrev Roster (k b : ℕ) := Fin k → Option (Fin b × ℝ)

structure Observed (k b : ℕ) where
  read : Roster k b
  nonneg : ∀ i j v, read i = some (j,v) → 0 ≤ v

structure Accepted (k b : ℕ) where
  caps : Caps b
  amounts : Amounts k

def WeightsValid {k : ℕ} (w : Amounts k) (a : ℝ) : Prop :=
  0 < a ∧ (∑ i, w i) = 1 ∧ ∀ i, a ≤ w i ∧ w i ≤ 2*a

private theorem agents_pos {k : ℕ} {w : Amounts k} {a : ℝ} (hw : WeightsValid w a) : 0 < k := by
  by_contra! h
  have he : k = 0 := by omega
  subst k
  have hh := hw.2.1
  simp at hh

def CubicBudget {b : ℕ} (C k : ℕ) (R : Caps b) : Prop :=
  (∀ j, 1 ≤ R j) ∧ (∑ j, (1 + R j)^3) ≤ C*k

instance {b : ℕ} (C k : ℕ) (R : Caps b) : Decidable (CubicBudget C k R) := by
  unfold CubicBudget
  infer_instance

/-- Fixed finite box followed by the cubic-budget predicate. -/
def capVectors (C k b : ℕ) : Finset (Caps b) :=
  (Fintype.piFinset (fun _ : Fin b => Finset.Icc 1 (C*k))).filter (CubicBudget C k)

@[simp] theorem mem_capVectors {C k b : ℕ} {R : Caps b} :
    R ∈ capVectors C k b ↔ CubicBudget C k R := by
  unfold capVectors
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun j => Finset.mem_Icc.mpr ⟨h.1 j, ?_⟩), h⟩
    have hj := Finset.single_le_sum (f := fun j => (1 + R j)^3)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hpow : R j ≤ (1 + R j)^3 := by
      have hb : R j ≤ 1 + R j := by omega
      exact hb.trans (by
        calc
          1 + R j = (1 + R j) * 1 := by simp
          _ ≤ (1 + R j) * (1 + R j)^2 :=
            Nat.mul_le_mul_left _ (one_le_pow₀ (by omega))
          _ = _ := by ring)
    exact hpow.trans (hj.trans h.2)

private theorem findSome_sound {α β : Type*} (l : List α) (f : α → Option β) (y : β)
    (hy : l.findSome? f = some y) : ∃ a ∈ l, f a = some y := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    cases h : f a with
    | none =>
      obtain ⟨r, hr, hy'⟩ := ih (by simpa [List.findSome?, h] using hy)
      exact ⟨r, by simp [hr], hy'⟩
    | some z =>
      have hz : z = y := by simpa [List.findSome?, h] using hy
      exact ⟨a, by simp, h.trans (congrArg some hz)⟩

private theorem findSome_complete {α β : Type*} (l : List α) (f : α → Option β)
    (a : α) (ha : a ∈ l) (y : β) (hy : f a = some y) : (l.findSome? f).isSome = true := by
  induction l with
  | nil => simp at ha
  | cons r l ih =>
    cases hr : f r with
    | none =>
      have hn : a ≠ r := by intro e; subst a; rw [hy] at hr; contradiction
      exact by simpa [List.findSome?, hr] using ih (by simpa [hn] using ha)
    | some _ => simp [List.findSome?, hr]

/-- The finite list order is fixed by the numerical inputs, not by measurements. -/
def chooseCaps {k b : ℕ} (C : ℕ) (f : Caps b → Option (Accepted k b)) : Option (Accepted k b) :=
  (capVectors C k b).toList.findSome? f

theorem chooseCaps_sound {k b : ℕ} {C : ℕ} {f : Caps b → Option (Accepted k b)}
    {A : Accepted k b} (h : chooseCaps C f = some A) :
    ∃ R, CubicBudget C k R ∧ f R = some A := by
  obtain ⟨R, hR, hr⟩ := findSome_sound _ f A h
  exact ⟨R, mem_capVectors.mp (Finset.mem_toList.mp hR), hr⟩

theorem chooseCaps_complete {k b : ℕ} {C : ℕ} {f : Caps b → Option (Accepted k b)}
    {R : Caps b} (hR : CubicBudget C k R) {A : Accepted k b} (hA : f R = some A) :
    (chooseCaps C f).isSome = true :=
  findSome_complete _ f R (Finset.mem_toList.mpr (mem_capVectors.mpr hR)) A hA

def selectEntries {k b : ℕ} (o : Observed k b) (rate : Fin b → ℝ → Option ℝ) : Roster k b :=
  fun i => (o.read i).bind fun v => (rate v.1 v.2).map (fun e => (v.1,e))

theorem selectEntries_eq_some {k b : ℕ} (o : Observed k b) (rate : Fin b → ℝ → Option ℝ)
    (i : Fin k) (j : Fin b) (e : ℝ) :
    selectEntries o rate i = some (j,e) ↔ ∃ v, o.read i = some (j,v) ∧ rate j v = some e := by
  simp only [selectEntries, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨l,v⟩, h, e', he, hpair⟩
    cases hpair
    exact ⟨v,h,he⟩
  · rintro ⟨v,h,he⟩
    exact ⟨(j,v),h,e,he,rfl⟩

def goodsRate {b : ℕ} (k : ℕ) (R : Caps b) (j : Fin b) (v : ℝ) : Option ℝ :=
  if 0 < v then some (min v ((R j : ℝ) / k)) else none

def burntRate {b : ℕ} (k : ℕ) (R : Caps b) (j : Fin b) (v : ℝ) : Option ℝ :=
  if v ≤ (R j : ℝ) / k then some v else none

def goodsCandidates {k b : ℕ} (o : Observed k b) (R : Caps b) : Roster k b :=
  selectEntries o (goodsRate k R)

def burntCandidates {k b : ℕ} (o : Observed k b) (R : Caps b) : Roster k b :=
  selectEntries o (burntRate k R)

/-- Goods groups are exactly the positive recorded entries, with capped values. -/
theorem goods_candidate_iff {k b : ℕ} (o : Observed k b) (R : Caps b) (i : Fin k)
    (j : Fin b) (e : ℝ) : goodsCandidates o R i = some (j,e) ↔
      ∃ v, o.read i = some (j,v) ∧ 0 < v ∧ e = min v ((R j : ℝ) / k) := by
  rw [goodsCandidates, selectEntries_eq_some]
  apply exists_congr
  intro v
  by_cases hv : 0 < v <;> simp [goodsRate, hv, eq_comm]

/-- Burnt groups include recorded zeros and exclude costs above the cap. -/
theorem burnt_candidate_iff {k b : ℕ} (o : Observed k b) (R : Caps b) (i : Fin k)
    (j : Fin b) (c : ℝ) : burntCandidates o R i = some (j,c) ↔
      o.read i = some (j,c) ∧ c ≤ (R j : ℝ) / k := by
  rw [burntCandidates, selectEntries_eq_some]
  constructor
  · rintro ⟨v, h, hv⟩
    by_cases he : v ≤ (R j : ℝ) / k
    · simp only [burntRate, ite_eq_left he, Option.some.injEq] at hv
      subst v
      exact ⟨h, he⟩
    · simp [burntRate, he] at hv
  · rintro ⟨h, hc⟩
    exact ⟨c,h,by simp [burntRate, hc]⟩

/-- Sorting uses the tuple sort's agent-index tie-break. -/
def goodsOrder {k : ℕ} (e : Amounts k) : Equiv.Perm (Fin k) :=
  Tuple.sort (fun i => OrderDual.toDual (e i))

def goodsCell {k : ℕ} (u e : Amounts k) (Γ : ℝ) : Amounts k :=
  let σ := goodsOrder e
  fun i => goodsAmounts (u ∘ σ) (e ∘ σ) Γ (σ.symm i)

def burntCell {k : ℕ} (u c : Amounts k) (Γ : ℝ) : Amounts k :=
  let σ := Tuple.sort c
  fun i => burntWork (u ∘ σ) (c ∘ σ) Γ (σ.symm i)

theorem goodsCell_spec {k : ℕ} (u e : Amounts k) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hu : ∀ i, 0 ≤ u i) (he : ∀ i, 0 ≤ e i) :
    let y := goodsCell u e Γ
    (∀ i, 0 ≤ y i ∧ y i ≤ u i) ∧ (∑ i, y i / e i) ≤ Γ ∧
    ∀ x : Amounts k, (∀ i, 0 ≤ x i ∧ x i ≤ u i) →
      (∀ i, e i = 0 → x i = 0) → (∑ i, x i / e i) ≤ Γ → (∑ i, x i) ≤ ∑ i, y i := by
  let σ := goodsOrder e
  let ys := goodsAmounts (u ∘ σ) (e ∘ σ) Γ
  let y := goodsCell u e Γ
  have hy (i : Fin k) : y (σ i) = ys i := by simp [y, goodsCell, σ, ys]
  have hs := goods_amounts_feasible (u ∘ σ) (e ∘ σ) Γ hΓ (fun i => hu (σ i)) (fun i => he (σ i))
  refine ⟨fun i => ?_, ?_, fun x hx hz hc => ?_⟩
  · have h := hs.1 (σ.symm i)
    simpa only [y, goodsCell, σ, Function.comp_apply, Equiv.apply_symm_apply] using h
  · rw [← Equiv.sum_comp σ (fun i => y i / e i)]
    simpa only [hy, Function.comp_apply] using hs.2.2
  · have horder : Antitone (e ∘ σ) := by
      intro i j hij
      exact Tuple.monotone_sort (fun i => OrderDual.toDual (e i)) hij
    have hc' : (∑ i, (x ∘ σ) i / (e ∘ σ) i) ≤ Γ := by
      simpa only [Function.comp_apply, Equiv.sum_comp σ (fun i => x i / e i)] using hc
    have ho := goods_cell_optimal (u ∘ σ) (e ∘ σ) (x ∘ σ) Γ
      (fun i => he (σ i)) horder (fun i => hx (σ i)) (fun i => hz (σ i)) hc'
    rw [← Equiv.sum_comp σ y]
    simpa only [Function.comp_apply, Equiv.sum_comp σ x, hy] using ho

theorem burntCell_spec {k : ℕ} (u c x : Amounts k) (Γ : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 ≤ c i) (hx : WorkFeasible u c Γ x) :
    WorkFeasible u c Γ (burntCell u c Γ) ∧
      (∑ i, c i * burntCell u c Γ i) ≤ ∑ i, c i * x i := by
  let σ := Tuple.sort c
  let ys := burntWork (u ∘ σ) (c ∘ σ) Γ
  let y := burntCell u c Γ
  have hy (i : Fin k) : y (σ i) = ys i := by simp [y, burntCell, σ, ys]
  have hx' : WorkFeasible (u ∘ σ) (c ∘ σ) Γ (x ∘ σ) :=
    ⟨fun i => hx.1 (σ i), (Equiv.sum_comp σ x).trans hx.2⟩
  have ho := burnt_cell_optimal (u ∘ σ) (c ∘ σ) (x ∘ σ) Γ
    (fun i => hu (σ i)) (fun i => hc (σ i)) (Tuple.monotone_sort c) hx'
  change WorkFeasible u c Γ y ∧ (∑ i, c i * y i) ≤ ∑ i, c i * x i
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · have h := ho.1.1 (σ.symm i)
    simpa only [y, burntCell, σ, Function.comp_apply, Equiv.apply_symm_apply] using h
  · rw [← Equiv.sum_comp σ y]
    simpa only [hy] using ho.1.2
  · rw [← Equiv.sum_comp σ (fun i => c i * y i), ← Equiv.sum_comp σ (fun i => c i * x i)]
    simpa only [Function.comp_apply, hy] using ho.2

def group {k b : ℕ} (r : Roster k b) (i : Fin k) : Option (Fin b) := (r i).map Prod.fst

def members {k b : ℕ} (r : Roster k b) (j : Fin b) : Finset (Fin k) :=
  Finset.univ.filter fun i => group r i = some j

@[simp] theorem mem_members {k b : ℕ} {r : Roster k b} {i : Fin k} {j : Fin b} :
    i ∈ members r j ↔ group r i = some j := by simp [members]

def coeff {k b : ℕ} (r : Roster k b) (i : Fin k) : ℝ := ((r i).map Prod.snd).getD 1

def cellCap {k b : ℕ} (r : Roster k b) (u : Amounts k) (j : Fin b) (i : Fin k) : ℝ :=
  if i ∈ members r j then u i else 0

/-- The filler coefficient is positive so a noncandidate never gets free burnt work. -/
def cellCoeff {k b : ℕ} (r : Roster k b) (j : Fin b) (i : Fin k) : ℝ :=
  if i ∈ members r j then coeff r i else 1

def charge {k b : ℕ} (r : Roster k b) (j : Fin b) (x : Amounts k) : ℝ :=
  ∑ i ∈ members r j, x i / coeff r i

def Box {k : ℕ} (u x : Amounts k) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ u i

def Supported {k b : ℕ} (r : Roster k b) (y : Fin b → Amounts k) : Prop :=
  ∀ j i, i ∉ members r j → y j i = 0

def pack {k b : ℕ} (y : Fin b → Amounts k) (i : Fin k) : ℝ := ∑ j, y j i

def restrict {k b : ℕ} (r : Roster k b) (x : Amounts k) (j : Fin b) (i : Fin k) : ℝ :=
  if i ∈ members r j then x i else 0

private theorem pack_at {k b : ℕ} {r : Roster k b} {y : Fin b → Amounts k}
    (hs : Supported r y) {j : Fin b} {i : Fin k} (hi : i ∈ members r j) :
    pack y i = y j i := by
  unfold pack
  apply Finset.sum_eq_single j
  · intro l _ hlj
    apply hs l i
    intro hil
    exact hlj (Option.some.inj ((mem_members.mp hil).symm.trans (mem_members.mp hi)))
  · simp

private theorem pack_none {k b : ℕ} {r : Roster k b} {y : Fin b → Amounts k}
    (hs : Supported r y) {i : Fin k} (hi : group r i = none) : pack y i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact hs j i (by simp [hi])

private theorem sum_pack {k b : ℕ} (y : Fin b → Amounts k) :
    (∑ i, pack y i) = ∑ j, ∑ i, y j i := by
  unfold pack
  exact Finset.sum_comm

private theorem restrict_supported {k b : ℕ} (r : Roster k b) (x : Amounts k) :
    Supported r (restrict r x) := by
  intro j i hi
  simp only [restrict, ite_eq_right hi]

private theorem pack_restrict {k b : ℕ} (r : Roster k b) (x : Amounts k)
    (hx : ∀ i, group r i = none → x i = 0) : pack (restrict r x) = x := by
  funext i
  cases h : group r i with
  | none => exact (pack_none (restrict_supported r x) h).trans (hx i h).symm
  | some j =>
    have hm : i ∈ members r j := mem_members.mpr h
    rw [pack_at (restrict_supported r x) hm, restrict, ite_eq_left hm]

private theorem local_charge {k b : ℕ} {r : Roster k b} {y : Fin b → Amounts k}
    (hs : Supported r y) (j : Fin b) :
    (∑ i, y j i / cellCoeff r j i) = charge r j (pack y) := by
  unfold charge members
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ members r j
  · rw [ite_eq_left (mem_members.mp hi), pack_at hs hi, cellCoeff, ite_eq_left hi]
  · rw [ite_eq_right (fun h => hi (mem_members.mpr h)), hs j i hi, zero_div]

private theorem pack_box {k b : ℕ} {r : Roster k b} {y : Fin b → Amounts k} {u : Amounts k}
    (hu : ∀ i, 0 ≤ u i) (hy : ∀ j, Box (cellCap r u j) (y j)) :
    Box u (pack y) := by
  have hs : Supported r y := by
    intro j i hi
    exact le_antisymm (by simpa only [cellCap, ite_eq_right hi] using (hy j i).2) (hy j i).1
  intro i
  cases h : group r i with
  | none => simpa only [pack_none hs h, le_refl, true_and] using hu i
  | some j =>
    have hm : i ∈ members r j := mem_members.mpr h
    rw [pack_at hs hm]
    simpa only [cellCap, ite_eq_left hm] using hy j i

private theorem cellCap_nonneg {k b : ℕ} (r : Roster k b) (u : Amounts k)
    (hu : ∀ i, 0 ≤ u i) (j : Fin b) (i : Fin k) : 0 ≤ cellCap r u j i := by
  unfold cellCap
  split
  · exact hu i
  · exact le_rfl

theorem goods_coeff_pos {k b : ℕ} (o : Observed k b) (R : Caps b) {C : ℕ}
    (hR : CubicBudget C k R) (hk : 0 < k) (j : Fin b) (i : Fin k) :
    0 < cellCoeff (goodsCandidates o R) j i := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold cellCoeff
  split
  · rename_i hi
    have hgroup := mem_members.mp hi
    obtain ⟨⟨j',e⟩, he, hp⟩ := Option.map_eq_some_iff.mp hgroup
    change j' = j at hp
    subst j'
    obtain ⟨v, _, hv, hmin⟩ := (goods_candidate_iff o R i j e).mp he
    have hcap : 0 < (R j : ℝ) := by exact_mod_cast (show 0 < R j by have := hR.1 j; omega)
    simpa [coeff, he, hmin] using (lt_min hv (div_pos hcap hkR))
  · norm_num

/-- Measured goods comparison assignment for one already chosen cap vector. -/
def GoodsWitness {k b : ℕ} (r : Roster k b) (u : Amounts k) (Γ : ℝ) (x : Amounts k) : Prop :=
  Box u x ∧ Γ ≤ ∑ i, x i ∧ (∀ i, group r i = none → x i = 0) ∧
    ∀ j, charge r j x ≤ Γ

def GoodsValid {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (A : Accepted k b) : Prop :=
  CubicBudget p.C₀ k A.caps ∧ (∑ i, A.amounts i) = p.γ ∧
    GoodsWitness (goodsCandidates o A.caps) (fun i => w i / 2) p.γ A.amounts

def goodsLocal {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (R : Caps b) (j : Fin b) : Amounts k :=
  let r := goodsCandidates o R
  goodsCell (cellCap r (fun i => w i / 2) j) (cellCoeff r j) p.γ

def goodsForCaps {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (R : Caps b) : Option (Accepted k b) :=
  let raw := pack (goodsLocal p w o R)
  if p.γ ≤ ∑ i, raw i then some ⟨R, greedy raw p.γ⟩ else none

def goodsTest {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b) :
    Option (Accepted k b) := chooseCaps p.C₀ (goodsForCaps p w o)

private theorem goods_local_spec {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) (j : Fin b) :
    let r := goodsCandidates o R
    let u := fun i => w i / 2
    let y := goodsLocal p w o R j
    Box (cellCap r u j) y ∧ (∑ i, y i / cellCoeff r j i) ≤ p.γ ∧
      ∀ x, Box (cellCap r u j) x → (∑ i, x i / cellCoeff r j i) ≤ p.γ →
        (∑ i, x i) ≤ ∑ i, y i := by
  have he := goods_coeff_pos o R hR (agents_pos hw) j
  have hu (i : Fin k) : 0 ≤ w i / 2 := by have := hw.1.trans_le (hw.2.2 i).1; positivity
  obtain ⟨hb,hc,hopt⟩ := goodsCell_spec _ _ p.γ hp.gamma_pos.le
    (cellCap_nonneg _ _ hu j) (fun i => (he i).le)
  exact ⟨hb,hc,fun x hx hch => hopt x hx (fun i h => ((he i).ne' h).elim) hch⟩

private theorem goodsLocal_supported {k b : ℕ} (p : RoundParameters) (w : Amounts k)
    (a : ℝ) (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) : Supported (goodsCandidates o R) (goodsLocal p w o R) := by
  intro j i hi
  have hb := (goods_local_spec p w a hp hw o R hR j).1 i
  exact le_antisymm (by simpa only [cellCap, ite_eq_right hi] using hb.2) hb.1

theorem goodsForCaps_sound {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) {A : Accepted k b} (hA : goodsForCaps p w o R = some A) :
    GoodsValid p w o A := by
  let r := goodsCandidates o R
  let y := goodsLocal p w o R
  let raw := pack y
  have hs := goodsLocal_supported p w a hp hw o R hR
  have hu (i : Fin k) : 0 ≤ w i / 2 := by have := hw.1.trans_le (hw.2.2 i).1; positivity
  have hb := pack_box hu (fun j => (goods_local_spec p w a hp hw o R hR j).1)
  change (if p.γ ≤ ∑ i, raw i then some ⟨R, greedy raw p.γ⟩ else none) = some A at hA
  split at hA
  · rename_i henough
    have heq := Option.some.inj hA
    subst A
    have hnew := greedy_bounds raw p.γ (fun i => (hb i).1)
    have hsum := (greedy_total_eq_min raw hp.gamma_pos.le).trans (min_eq_left henough)
    refine ⟨hR, hsum, fun i => ⟨(hnew i).1,(hnew i).2.trans (hb i).2⟩, hsum.ge, ?_, ?_⟩
    · intro i hi
      exact le_antisymm ((hnew i).2.trans_eq (pack_none hs hi)) (hnew i).1
    · intro j
      have hcharge : charge r j raw ≤ p.γ :=
        (local_charge hs j).symm.le.trans (goods_local_spec p w a hp hw o R hR j).2.1
      refine le_trans ?_ hcharge
      apply Finset.sum_le_sum
      intro i hi
      have hpos := goods_coeff_pos o R hR (agents_pos hw) j i
      change 0 < cellCoeff r j i at hpos
      rw [cellCoeff, ite_eq_left hi] at hpos
      exact div_le_div_of_nonneg_right (hnew i).2 hpos.le
  · contradiction

theorem goodsForCaps_complete {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) (x : Amounts k)
    (hx : GoodsWitness (goodsCandidates o R) (fun i => w i / 2) p.γ x) :
    ∃ A, goodsForCaps p w o R = some A := by
  let r := goodsCandidates o R
  let xx := restrict r x
  have hs := restrict_supported r x
  have hpack : pack xx = x := pack_restrict r x hx.2.2.1
  have hlocal (j : Fin b) : (∑ i, xx j i) ≤ ∑ i, goodsLocal p w o R j i := by
    apply (goods_local_spec p w a hp hw o R hR j).2.2 (xx j)
    · change Box (cellCap r (fun i => w i / 2) j) (xx j)
      intro i
      by_cases hi : i ∈ members r j
      · simpa only [xx, restrict, cellCap, ite_eq_left hi] using hx.1 i
      · simp only [xx, restrict, cellCap, ite_eq_right hi, le_refl, and_self]
    · rw [local_charge hs j, hpack]
      exact hx.2.2.2 j
  have hall : p.γ ≤ ∑ i, pack (goodsLocal p w o R) i := by
    calc
      _ ≤ ∑ i, pack xx i := by rw [hpack]; exact hx.2.1
      _ = ∑ j, ∑ i, xx j i := sum_pack _
      _ ≤ ∑ j, ∑ i, goodsLocal p w o R j i := Finset.sum_le_sum fun j _ => hlocal j
      _ = _ := (sum_pack _).symm
  exact ⟨⟨R, greedy (pack (goodsLocal p w o R)) p.γ⟩, by simp only [goodsForCaps, ite_eq_left hall]⟩

theorem goods_test {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) :
    (∀ (o : Observed k b) (A : Accepted k b), goodsTest p w o = some A → GoodsValid p w o A) ∧
    (∀ (o : Observed k b) (R : Caps b), CubicBudget p.C₀ k R → ∀ x,
      GoodsWitness (goodsCandidates o R) (fun i => w i / 2) p.γ x → (goodsTest p w o).isSome = true) := by
  constructor
  · intro o A h
    obtain ⟨R,hR,hA⟩ := chooseCaps_sound h
    exact goodsForCaps_sound p w a hp hw o R hR hA
  · intro o R hR x hx
    obtain ⟨A,hA⟩ := goodsForCaps_complete p w a hp hw o R hR x hx
    exact chooseCaps_complete hR hA

/-- The bounded work box holds even when the greedy cell cannot fill its target. -/
theorem burntCell_box {k : ℕ} (u c : Amounts k) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i, 0 ≤ c i) (i : Fin k) :
    0 ≤ burntCell u c Γ i ∧ c i * burntCell u c Γ i ≤ u i := by
  let σ := Tuple.sort c
  let v := burntWorkCaps (u ∘ σ) (c ∘ σ) Γ
  have hv (l : Fin k) : 0 ≤ v l := by
    change 0 ≤ if c (σ l) = 0 then Γ else u (σ l) / c (σ l)
    split
    · exact hΓ
    · exact div_nonneg (hu _) (hc _)
  have hb := greedy_bounds v Γ hv (σ.symm i)
  change 0 ≤ greedy v Γ (σ.symm i) ∧ c i * greedy v Γ (σ.symm i) ≤ u i
  refine ⟨hb.1, ?_⟩
  by_cases h : c i = 0
  · simpa only [h, zero_mul] using hu i
  · have hb' : greedy v Γ (σ.symm i) ≤ u i / c i := by
      simpa only [v, burntWorkCaps, Function.comp_apply, Equiv.apply_symm_apply, ite_eq_right h]
        using hb.2
    have hc' : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm h)
    simpa only [mul_comm] using (le_div_iff₀ hc').mp hb'

private theorem burnt_coeff_nonneg {k b : ℕ} (o : Observed k b) (R : Caps b)
    (i : Fin k) : 0 ≤ coeff (burntCandidates o R) i := by
  cases h : burntCandidates o R i with
  | none => simp [coeff, h]
  | some je =>
    obtain ⟨j,e⟩ := je
    have hread := ((burnt_candidate_iff o R i j e).mp h).1
    simpa [coeff, h] using o.nonneg i j e hread

private theorem burnt_cellCoeff_nonneg {k b : ℕ} (o : Observed k b) (R : Caps b)
    (j : Fin b) (i : Fin k) : 0 ≤ cellCoeff (burntCandidates o R) j i := by
  unfold cellCoeff
  split
  · exact burnt_coeff_nonneg o R i
  · norm_num

/-- Work in noncandidate slots is forced to zero by cap `0` and coefficient `1`. -/
def BurntWitness {k b : ℕ} (r : Roster k b) (u : Amounts k) (Γ : ℝ)
    (x : Fin b → Amounts k) : Prop :=
  (∀ j, WorkFeasible (cellCap r u j) (cellCoeff r j) Γ (x j)) ∧
  (∑ j, ∑ i, cellCoeff r j i * x j i) ≤ Γ

theorem burntWitness_supported {k b : ℕ} {r : Roster k b} {u : Amounts k} {Γ : ℝ}
    {x : Fin b → Amounts k} (hx : BurntWitness r u Γ x) : Supported r x := by
  intro j i hi
  obtain ⟨hn, hcap⟩ := (hx.1 j).1 i
  exact le_antisymm (by simpa only [cellCap, cellCoeff, ite_eq_right hi, one_mul] using hcap) hn

def BurntValid {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (A : Accepted k b) : Prop :=
  let r := burntCandidates o A.caps
  CubicBudget p.C₀ k A.caps ∧ Box (fun i => w i / 2) A.amounts ∧
    (∑ i, A.amounts i) = p.γ ∧ ∀ j,
      (∃ i ∈ members r j, coeff r i = 0) ∨
        (∀ i ∈ members r j, 0 < coeff r i) ∧ p.γ ≤ charge r j A.amounts

def burntLocal {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (R : Caps b) (j : Fin b) : Amounts k :=
  let r := burntCandidates o R
  burntCell (cellCap r (fun i => w i/2) j) (cellCoeff r j) p.γ

def burntSpent {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (R : Caps b) (j : Fin b) (i : Fin k) : ℝ :=
  cellCoeff (burntCandidates o R) j i * burntLocal p w o R j i

def burntForCaps {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b)
    (R : Caps b) : Option (Accepted k b) :=
  let raw := pack (burntSpent p w o R)
  if (∀ j, (∑ i, burntLocal p w o R j i) = p.γ) ∧ (∑ i, raw i) ≤ p.γ then
    some ⟨R, topUp (fun i => w i/2) raw p.γ⟩
  else none

def burntTest {k b : ℕ} (p : RoundParameters) (w : Amounts k) (o : Observed k b) :
    Option (Accepted k b) := chooseCaps p.C₀ (burntForCaps p w o)

private theorem burntSpent_box {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b) (j : Fin b) :
    Box (cellCap (burntCandidates o R) (fun i => w i / 2) j) (burntSpent p w o R j) := by
  have hu (i : Fin k) : 0 ≤ w i / 2 := by have := hw.1.trans_le (hw.2.2 i).1; positivity
  intro i
  have hb := burntCell_box _ _ p.γ hp.gamma_pos.le
    (cellCap_nonneg (burntCandidates o R) _ hu j) (burnt_cellCoeff_nonneg o R j) i
  exact ⟨mul_nonneg (burnt_cellCoeff_nonneg o R j i) hb.1, hb.2⟩

theorem burntForCaps_sound {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) (o : Observed k b) (R : Caps b)
    (hR : CubicBudget p.C₀ k R) {A : Accepted k b} (hA : burntForCaps p w o R = some A) :
    BurntValid p w o A := by
  let r := burntCandidates o R
  let u : Amounts k := fun i => w i / 2
  let y := burntSpent p w o R
  let raw := pack y
  have hu (i : Fin k) : 0 ≤ u i := by
    have := hw.1.trans_le (hw.2.2 i).1
    change 0 ≤ w i / 2
    positivity
  have hy : ∀ j, Box (cellCap r u j) (y j) := burntSpent_box p w a hp hw o R
  have hs : Supported r y := by
    intro j i hi
    exact le_antisymm (by simpa only [cellCap, ite_eq_right hi] using (hy j i).2) (hy j i).1
  have hbox := pack_box hu hy
  change (if (∀ j, (∑ i, burntLocal p w o R j i) = p.γ) ∧ (∑ i, raw i) ≤ p.γ then
    some ⟨R,topUp u raw p.γ⟩ else none) = some A at hA
  split at hA
  · rename_i hguard
    have heq := Option.some.inj hA
    subst A
    have hsumU : (∑ i, u i) = 1/2 := by simp only [u, div_eq_mul_inv, ← Finset.sum_mul, hw.2.1]
    have hup := topUp_spec u raw p.γ (fun i => (hbox i).2) hguard.2
      (hp.gamma_le_half.trans_eq hsumU.symm)
    refine ⟨hR, fun i => ⟨(hbox i).1.trans (hup.1 i).1, (hup.1 i).2⟩, hup.2, ?_⟩
    intro j
    by_cases hz : ∃ i ∈ members r j, coeff r i = 0
    · exact Or.inl hz
    · right
      have he (i : Fin k) (hi : i ∈ members r j) : 0 < coeff r i :=
        lt_of_le_of_ne (burnt_coeff_nonneg o R i) (fun h => hz ⟨i,hi,h.symm⟩)
      refine ⟨he, ?_⟩
      have hc (i : Fin k) : 0 < cellCoeff r j i := by
        unfold cellCoeff
        split
        · exact he i ‹_›
        · norm_num
      have hchg : p.γ = charge r j raw := by
        calc
          _ = ∑ i, burntLocal p w o R j i := (hguard.1 j).symm
          _ = ∑ i, y j i / cellCoeff r j i := by
            apply Finset.sum_congr rfl
            intro i _
            change burntLocal p w o R j i =
              cellCoeff r j i * burntLocal p w o R j i / cellCoeff r j i
            rw [mul_comm, mul_div_cancel_right₀ _ (hc i).ne']
          _ = _ := local_charge hs j
      refine hchg.le.trans ?_
      apply Finset.sum_le_sum
      intro i hi
      exact div_le_div_of_nonneg_right (hup.1 i).1 (he i hi).le
  · contradiction

theorem burntForCaps_complete {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hw : WeightsValid w a) (o : Observed k b) (R : Caps b) (x : Fin b → Amounts k)
    (hx : BurntWitness (burntCandidates o R) (fun i => w i / 2) p.γ x) :
    ∃ A, burntForCaps p w o R = some A := by
  let r := burntCandidates o R
  let y := burntSpent p w o R
  let u : Amounts k := fun i => w i / 2
  have hu (i : Fin k) : 0 ≤ u i := by
    have := hw.1.trans_le (hw.2.2 i).1
    change 0 ≤ w i / 2
    positivity
  have hopt (j : Fin b) := burntCell_spec (cellCap r u j) (cellCoeff r j) (x j) p.γ
    (cellCap_nonneg r u hu j) (burnt_cellCoeff_nonneg o R j) (hx.1 j)
  have hfill (j : Fin b) : (∑ i, burntLocal p w o R j i) = p.γ := (hopt j).1.2
  have hcost : (∑ i, pack y i) ≤ p.γ := by
    rw [sum_pack]
    exact (Finset.sum_le_sum (fun j _ => (hopt j).2)).trans hx.2
  refine ⟨⟨R,topUp u (pack y) p.γ⟩, ?_⟩
  unfold burntForCaps
  rw [ite_eq_left (And.intro hfill hcost)]

theorem burnt_test {k b : ℕ} (p : RoundParameters) (w : Amounts k) (a : ℝ)
    (hp : p.Valid) (hw : WeightsValid w a) :
    (∀ (o : Observed k b) (A : Accepted k b), burntTest p w o = some A → BurntValid p w o A) ∧
    (∀ (o : Observed k b) (R : Caps b), CubicBudget p.C₀ k R → ∀ x,
      BurntWitness (burntCandidates o R) (fun i => w i / 2) p.γ x → (burntTest p w o).isSome = true) := by
  constructor
  · intro o A h
    obtain ⟨R,hR,hA⟩ := chooseCaps_sound h
    exact burntForCaps_sound p w a hp hw o R hR hA
  · intro o R hR x hx
    obtain ⟨A,hA⟩ := burntForCaps_complete p w a hw o R x hx
    exact chooseCaps_complete hR hA

end RandomizedProportionalCake.Upper.TrialTest
