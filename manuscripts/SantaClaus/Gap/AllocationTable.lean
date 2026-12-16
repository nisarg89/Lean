import SantaClaus.Applications.BinaryReplacement
import FairDivision.SC.Model

/-! Exact rational utility tables for the unsplit allocation network. For positive
thresholds up to one we may keep just one claimed good at each gate. -/
noncomputable section
namespace SantaClaus
open Sum

namespace WideNet
variable (N : WideNet)

/-- Distinct slots within a single ordinary row must denote distinct goods.
Goods may occur in arbitrarily many different rows. -/
def separated : Prop :=
  ∀ i : Fin N.O, ∀ d e : Fin (N.D+1), ∀ a, N.gift (i,d) = some a →
    N.gift (i,e) = some a → d = e

def agentIdx : Fin N.G ⊕ Fin N.O ≃ Fin (N.G + N.O) := finSumFinEquiv

def weight (d : Fin (N.D+1)) : ℚ := if d = 0 then 1 else 1 / (N.D : ℚ)

def rowValue : Fin N.G ⊕ Fin N.O → N.Good → ℚ
  | inl g, a => if a ∈ N.choices g then 1 else 0
  | inr i, a => ∑ d : Fin (N.D+1), if N.gift (i,d) = some a then N.weight d else 0

abbrev instanceSC : Inst where
  n := N.G + N.O
  m := N.M + 1
  hn := by have := N.root.isLt; omega
  v i a := N.rowValue (N.agentIdx.symm i) a
  nonneg := by
    intro i g
    cases N.agentIdx.symm i with
    | inl j =>
      rw [rowValue]
      split <;> norm_num
    | inr j =>
      rw [rowValue]
      apply Finset.sum_nonneg
      intro d _
      split
      · unfold weight
        split <;> positivity
      · exact le_rfl

/-- The valued good selected at this slot, ignoring any unvalued goods
assigned to the ordinary agent by the original partial allocation. -/
def occupied (A : Alloc N.instanceSC) (s : N.Slot) : Option N.Good :=
  match N.gift s with
  | none => none
  | some a => if A a = some (N.agentIdx (inr s.1)) then some a else none

private theorem occupied_iff (A : Alloc N.instanceSC) (s : N.Slot) (a : N.Good) :
    N.occupied A s = some a ↔ N.gift s = some a ∧ A a = some (N.agentIdx (inr s.1)) := by
  unfold occupied
  cases h : N.gift s with
  | none => simp
  | some b =>
    dsimp only
    split
    · rename_i he
      simp only [Option.some.injEq]
      exact ⟨fun e => ⟨e, e ▸ he⟩, And.left⟩
    · rename_i he
      simp only [reduceCtorEq, Option.some.injEq, false_iff]
      rintro ⟨rfl, he'⟩
      exact he he'

private theorem gate_util (A : Alloc N.instanceSC) (g : Fin N.G) :
    util N.instanceSC A (N.agentIdx (inl g)) =
      ∑ a : N.Good, if a ∈ N.choices g ∧ A a = some (N.agentIdx (inl g)) then 1 else 0 := by
  unfold util
  refine Finset.sum_congr rfl ?_
  intro a _
  change (if A a = some (N.agentIdx (inl g)) then
    N.rowValue (N.agentIdx.symm (N.agentIdx (inl g))) a else 0) = _
  rw [Equiv.symm_apply_apply, rowValue]
  by_cases e : A a = some (N.agentIdx (inl g)) <;> simp [e]

private theorem ordinary_util (A : Alloc N.instanceSC) (i : Fin N.O) :
    util N.instanceSC A (N.agentIdx (inr i)) =
      (if N.occupied A (i,0) = none then 0 else 1) +
        ∑ d : Fin N.D, if N.occupied A (i,d.succ) = none then 0 else 1 / (N.D : ℚ) := by
  let v := N.agentIdx (inr i)
  calc
    _ = ∑ a : N.Good, ∑ d : Fin (N.D+1),
        if A a = some v then (if N.gift (i,d) = some a then N.weight d else 0) else 0 := by
      unfold util
      refine Finset.sum_congr rfl ?_
      intro a _
      change (if A a = some v then N.rowValue (N.agentIdx.symm (N.agentIdx (inr i))) a else 0) = _
      rw [Equiv.symm_apply_apply, rowValue]
      by_cases e : A a = some v <;> simp [e]
    _ = ∑ d : Fin (N.D+1), if N.occupied A (i,d) = none then 0 else N.weight d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro d _
      cases h : N.gift (i,d) with
      | none => simp [occupied, h]
      | some b =>
        rw [Finset.sum_eq_single b]
        · dsimp [v]
          by_cases e : A b = some (N.agentIdx (inr i)) <;> simp [occupied, h, e]
        · intro a _ hab
          simp [Ne.symm hab]
        · simp
    _ = _ := by
      rw [Fin.sum_univ_succ]
      simp [weight]

private theorem threshold (t : ℚ) :
    t ≤ opt N.instanceSC ↔ ∃ A : Alloc N.instanceSC,
      ∀ u, t ≤ util N.instanceSC A (N.agentIdx u) := by
  erw [opt, Finset.le_sup'_iff]
  constructor
  · rintro ⟨A, _, h⟩
    erw [score, Finset.le_inf'_iff] at h
    exact ⟨A, fun u => h (N.agentIdx u) (Finset.mem_univ _)⟩
  · rintro ⟨A, h⟩
    refine ⟨A, Finset.mem_univ _, ?_⟩
    erw [score, Finset.le_inf'_iff]
    intro i _
    obtain ⟨u, rfl⟩ := N.agentIdx.surjective i
    exact h u

abbrev Claim := Fin N.G ⊕ N.Slot

def recipient : N.Claim → Fin (N.G + N.O)
  | inl g => N.agentIdx (inl g)
  | inr s => N.agentIdx (inr s.1)

private theorem allocate (pick : N.Claim → Option N.Good)
    (hp : ∀ j k a, pick j = some a → pick k = some a → j = k) :
    ∃ A : Alloc N.instanceSC, (∀ j a, pick j = some a → A a = some (N.recipient j)) ∧
      ∀ a, (∀ j, pick j ≠ some a) → A a = none := by
  classical
  let A : Alloc N.instanceSC := fun a =>
    if h : ∃ j, pick j = some a then some (N.recipient h.choose) else none
  refine ⟨A, ?_, ?_⟩
  · intro j a e
    have h : ∃ k, pick k = some a := ⟨j, e⟩
    dsimp only [A]
    rw [dite_eq_left h, hp h.choose j a h.choose_spec e]
  · intro a h
    dsimp only [A]
    exact dite_eq_right (by rintro ⟨j, hj⟩; exact h j hj)

private theorem encode_feasible {t : ℚ} (h₁ : t ≤ 1) (hf : N.feasible t) :
    t ≤ opt N.instanceSC := by
  obtain ⟨c, f, hc, hinj, hv, hu, hcross, hm⟩ := hf
  let pick : N.Claim → Option N.Good := Sum.elim (fun g => some (c g)) f
  have hp : ∀ j k a, pick j = some a → pick k = some a → j = k := by
    rintro (g | s) (k | r) a hj hk
    · exact congrArg inl (hinj (Option.some.inj (hj.trans hk.symm)))
    · exact (hcross g r (hk.trans hj.symm)).elim
    · exact (hcross k s (hj.trans hk.symm)).elim
    · exact congrArg inr (hu s r a hj hk)
  obtain ⟨A, hA, _⟩ := N.allocate pick hp
  have filled (s : N.Slot) (a : N.Good) (hs : f s = some a) :
      N.occupied A s = some a :=
    (N.occupied_iff A s a).mpr ⟨hv s a hs, hA (inr s) a hs⟩
  apply (N.threshold t).mpr
  refine ⟨A, ?_⟩
  rintro (g | i)
  · rw [gate_util]
    have assigned : A (c g) = some (N.agentIdx (inl g)) := hA (inl g) (c g) rfl
    have nn (a : N.Good) (_ : a ∈ Finset.univ) :
        (0 : ℚ) ≤ if a ∈ N.choices g ∧ A a = some (N.agentIdx (inl g)) then 1 else 0 := by
      split <;> norm_num
    refine h₁.trans ?_
    simpa [assigned, hc g] using (Finset.single_le_sum nn (Finset.mem_univ (c g)))
  · rw [ordinary_util]
    split
    · rename_i he
      have hnone : f (i,0) = none := by
        cases e : f (i,0) with
        | none => rfl
        | some a => exact (by have b := filled _ _ e; rw [he] at b; contradiction)
      rw [zero_add]
      apply (hm i hnone).trans
      refine Finset.sum_le_sum ?_
      intro d _
      cases e : f (i,d.succ) with
      | none =>
        simp only [↓reduceIte]
        split <;> positivity
      | some a => simp [filled _ _ e]
    · exact h₁.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by split <;> positivity)))

private theorem decode_feasible (sep : N.separated) {t : ℚ} (ht : 0 < t)
    (h : t ≤ opt N.instanceSC) : N.feasible t := by
  obtain ⟨A, hA⟩ := (N.threshold _).mp h
  have gate (g : Fin N.G) : ∃ a, a ∈ N.choices g ∧ A a = some (N.agentIdx (inl g)) := by
    by_contra hn
    have zero (a : N.Good) : ¬ (a ∈ N.choices g ∧ A a = some (N.agentIdx (inl g))) :=
      fun ha => hn ⟨a, ha⟩
    have b := hA (inl g)
    rw [gate_util] at b
    simp [zero] at b
    exact ht.not_ge b
  choose c hc he using gate
  refine ⟨c, N.occupied A, hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k e
    have hj := he j
    rw [e] at hj
    exact Sum.inl.inj (N.agentIdx.injective (Option.some.inj (hj.symm.trans (he k))))
  · exact fun s a hs => ((N.occupied_iff A s a).mp hs).1
  · rintro ⟨i,d⟩ ⟨k,e⟩ a hs hr
    obtain ⟨h₁,h₂⟩ := (N.occupied_iff A _ _).mp hs
    obtain ⟨h₃,h₄⟩ := (N.occupied_iff A _ _).mp hr
    have hi : i = k := Sum.inr.inj (N.agentIdx.injective (Option.some.inj (h₂.symm.trans h₄)))
    subst k
    rw [sep i d e a h₁ h₃]
  · intro g s h
    have b := ((N.occupied_iff A s _).mp h).2
    have bad := N.agentIdx.injective (Option.some.inj ((he g).symm.trans b))
    contradiction
  · intro i hi
    have hi' := hA (inr i)
    rw [N.ordinary_util, ite_eq_left hi, zero_add] at hi'
    exact hi'

end WideNet

theorem networkFeasible_iff (N : WideNet) (sep : N.separated) {t : ℚ}
    (ht : 0 < t) (h₁ : t ≤ 1) :
    N.feasible t ↔ t ≤ opt N.instanceSC := by
  exact ⟨N.encode_feasible h₁, N.decode_feasible sep ht⟩

theorem networkUpper (N : WideNet) : opt N.instanceSC ≤ 1 := by
  obtain ⟨A, hA⟩ := (N.threshold _).mp (le_refl (opt N.instanceSC))
  have h := hA (inr N.root)
  rw [N.ordinary_util] at h
  have hroot : N.occupied A (N.root,0) = none := by
    simp [WideNet.occupied, WideNet.gift, N.emptyRoot]
  rw [ite_eq_left hroot, zero_add] at h
  have hd : (N.D : ℚ) ≠ 0 := by exact_mod_cast (show N.D ≠ 0 by have := N.large; omega)
  calc
    _ ≤ _ := h
    _ ≤ ∑ _ : Fin N.D, 1 / (N.D : ℚ) := by
      apply Finset.sum_le_sum
      intro d _
      split
      · positivity
      · exact le_rfl
    _ = 1 := by simp [hd]

theorem networkRestricted (N : WideNet) (sep : N.separated)
    (hm : N.M + 1 ≤ 2 * (N.G + N.O)) (hd : N.D ≤ N.G + N.O)
    (he : ∃ k, N.D = 2 ^ k) : Restricted N.instanceSC := by
  obtain ⟨k, hk⟩ := he
  refine ⟨hm, N.D, k, hk, hd, ?_⟩
  intro j a
  change N.rowValue (N.agentIdx.symm j) a = 0 ∨
    N.rowValue (N.agentIdx.symm j) a = 1 / (N.D : ℚ) ∨ N.rowValue (N.agentIdx.symm j) a = 1
  cases N.agentIdx.symm j with
  | inl g =>
    rw [WideNet.rowValue]
    split <;> simp
  | inr i =>
    rw [WideNet.rowValue]
    by_cases h : ∃ d, N.gift (i,d) = some a
    · obtain ⟨d, hd'⟩ := h
      have rest (e : Fin (N.D+1)) (_ : e ∈ Finset.univ) (he : e ≠ d) :
          (if N.gift (i,e) = some a then N.weight e else 0) = 0 := by
        exact ite_eq_right (fun h => he (sep _ _ _ _ h hd'))
      rw [Finset.sum_eq_single d rest (by simp), ite_eq_left hd']
      unfold WideNet.weight
      split <;> simp
    · push Not at h
      simp [h]

-- uses: networkFeasible_iff unsplitScheduleGap
theorem tableScheduleGap (N : WideNet) (sep : N.separated) (A : ℕ) (hA : 0 < A) :
    let x := N.splitNet.table
    twoTimes x ∧ (∀ j i p, x.duration j i = some p → p = 1 ∨ p = 1 / (N.D : ℚ)) ∧
      (opt N.instanceSC = 1 → (∃ a, eligible x a ∧ makespan x a = 1) ∧
        ∀ a, eligible x a → 1 ≤ makespan x a) ∧
      (opt N.instanceSC < 1 / (A : ℚ) →
        ∀ a, eligible x a → 2 - 1 / (A : ℚ) < makespan x a) := by
  obtain ⟨ht, hp, hy, hn⟩ := unsplitScheduleGap N A hA
  refine ⟨ht, hp, ?_, ?_⟩
  · intro h
    exact hy ((networkFeasible_iff N sep zero_lt_one le_rfl).mpr h.ge)
  · intro h
    have h₁ : 1 / (A : ℚ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ A from hA))
    exact hn (fun f => h.not_ge ((networkFeasible_iff N sep (by positivity) h₁).mp f))

end SantaClaus
