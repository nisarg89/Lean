import Algorithms.SC.Scheduling

/-! The binary gate chain and the two-time scheduling instance.
Original goods are the left summand of the machine type. Assigning a job
to its private machine leaves the corresponding good unclaimed. -/
noncomputable section
namespace SantaClaus
open Sum

/-- A gate with one slot per possible good. Each internal link is private
to this chain and adjacent to exactly two consecutive slots. -/
def chainStep {m : ℕ} (good : Fin (m+1) → Prop) (j : Fin (m+1)) :
    Fin (m+1) ⊕ Fin m → Prop
  | inl g => j = g ∧ good g
  | inr k => k.castSucc = j ∨ k.succ = j

theorem gateChainLift {m : ℕ} (good : Fin (m+1) → Prop)
    (a : Fin (m+1)) (h : good a) :
    ∃ f : Fin (m+1) → Fin (m+1) ⊕ Fin m, Function.Injective f ∧
      (∀ i, chainStep good i (f i)) ∧ ∀ i g, f i = inl g ↔ i = a ∧ g = a := by
  let f : Fin (m+1) → Fin (m+1) ⊕ Fin m := fun i =>
    if h₁ : i < a then inr ⟨i.val, by omega⟩
    else if h₂ : a < i then inr ⟨i.val - 1, by omega⟩
    else inl a
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [f] at hij
    split at hij <;> split at hij <;> (try split at hij) <;> (try split at hij) <;>
      simp only [Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq, eq_self] at hij <;> omega
  · intro i
    dsimp only [f]
    split
    · exact Or.inl (Fin.ext rfl)
    · split
      · exact Or.inr (Fin.ext (by simp; omega))
      · exact ⟨by omega, h⟩
  · intro i g
    dsimp only [f]
    split
    · simp only [reduceCtorEq, false_iff]
      omega
    · split
      · simp only [reduceCtorEq, false_iff]
        omega
      · simp only [Sum.inl.injEq]
        omega

theorem gateChainContract {m : ℕ} (good : Fin (m+1) → Prop)
    (f : Fin (m+1) → Fin (m+1) ⊕ Fin m) (hf : Function.Injective f)
    (hs : ∀ i, chainStep good i (f i)) :
    ∃ a, good a ∧ f a = inl a := by
  by_contra hn
  have aux (j : Fin (m+1)) : ∃ k, f j = inr k := by
    cases hj : f j with
    | inl g =>
      have h := hs j
      rw [hj] at h
      obtain ⟨rfl, hg⟩ := (show j = g ∧ good g from h)
      exact (hn ⟨j, hg, hj⟩).elim
    | inr k => exact ⟨k, rfl⟩
  choose k hk using aux
  have hinj : Function.Injective k := by
    intro i j e
    apply hf
    rw [hk, hk, e]
  have bad := Fintype.card_le_of_injective k hinj
  simp at bad

/-- A gate's own good is included in its choice set. Each ordinary agent's
slot zero is the unit job and its other D slots are the outgoing jobs. -/
structure ScheduleNet where
  G : ℕ
  O : ℕ
  M : ℕ
  D : ℕ
  large : 1 < D
  root : Fin O
  own : Fin O → Option (Fin M)
  emptyRoot : own root = none
  edge : Fin O → Fin D → Fin M
  choices : Fin G → Finset (Fin M)
  live : ∀ g, (choices g).Nonempty
  degree : ∀ g, (choices g).card ≤ 3

namespace ScheduleNet
variable (N : ScheduleNet)
abbrev Job := Fin N.G ⊕ (Fin N.O × Fin (N.D+1))
abbrev Mach := Fin N.M ⊕ Fin N.O
abbrev Route := N.Job → N.Mach

def jobIdx : N.Job ≃ Fin (N.G + N.O * (N.D+1)) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def machIdx : N.Mach ≃ Fin (N.M + N.O) := finSumFinEquiv

def gift (i : Fin N.O) : Fin (N.D+1) → Option (Fin N.M) :=
  Fin.cases (N.own i) (fun d => some (N.edge i d))

def permitted : N.Job → N.Mach → Prop
  | inl g, inl a => a ∈ N.choices g
  | inl _, inr _ => False
  | inr (i,d), inl a => N.gift i d = some a
  | inr (i,_), inr j => i = j

def cost : N.Job → N.Mach → ℚ
  | inr (_,d), inr _ => if d = 0 then 1 else 1 / (N.D : ℚ)
  | _, _ => 1

open Classical in
def dur (j : N.Job) (i : N.Mach) : Option ℚ :=
  if N.permitted j i then some (N.cost j i) else none

abbrev table : ScheduleInput where
  m := N.M + N.O
  jobs := N.G + N.O * (N.D+1)
  duration j i := N.dur (N.jobIdx.symm j) (N.machIdx.symm i)
  nonneg := by
    intro j i p hp
    simp only [dur, ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false] at hp
    rw [← hp.2]
    unfold cost
    split
    · split <;> positivity
    · norm_num
  available := by
    intro j
    cases hj : N.jobIdx.symm j with
    | inl g =>
      obtain ⟨a, ha⟩ := N.live g
      refine ⟨N.machIdx (inl a), 1, ?_⟩
      simp [dur, permitted, cost, ha]
    | inr p =>
      refine ⟨N.machIdx (inr p.1), N.cost (inr p) (inr p.1), ?_⟩
      simp [dur, permitted]

def fits (q : N.Route) : Prop := ∀ j, N.permitted j (q j)

def exclusive (q : N.Route) : Prop :=
  ∀ a j k, q j = inl a → q k = inl a → j = k

def smallMass (q : N.Route) (i : Fin N.O) : ℚ :=
  ∑ d : Fin N.D, if q (inr (i,d.succ)) = inr i then 0 else 1 / (N.D : ℚ)

def attains (q : N.Route) (t : ℚ) : Prop :=
  N.fits q ∧ N.exclusive q ∧
    ∀ i : Fin N.O, q (inr (i,0)) = inr i → t ≤ N.smallMass q i

def schedule (q : N.Route) : Schedule N.table :=
  fun j => N.machIdx (q (N.jobIdx.symm j))

def allocation (s : Schedule N.table) : N.Route :=
  fun j => N.machIdx.symm (s (N.jobIdx j))

private theorem duration_eq (j : N.Job) (i : N.Mach) :
    N.table.duration (N.jobIdx j) (N.machIdx i) = N.dur j i := by
  change N.dur (N.jobIdx.symm (N.jobIdx j)) (N.machIdx.symm (N.machIdx i)) = _
  simp

private theorem eligible_iff (q : N.Route) :
    eligible N.table (N.schedule q) ↔ N.fits q := by
  constructor
  · intro h j
    have e := h (N.jobIdx j)
    rw [schedule, Equiv.symm_apply_apply, duration_eq, dur] at e
    split at e
    · assumption
    · contradiction
  · intro h k
    obtain ⟨j, rfl⟩ := N.jobIdx.surjective k
    rw [schedule, Equiv.symm_apply_apply, duration_eq, dur, ite_eq_left (h j)]
    rfl

private theorem recover (s : Schedule N.table) :
    N.schedule (N.allocation s) = s := by
  funext j
  simp [schedule, allocation]

private theorem load_eq (q : N.Route) (hq : N.fits q) (i : N.Mach) :
    load N.table (N.schedule q) (N.machIdx i) =
      ∑ j : N.Job, if q j = i then N.cost j i else 0 := by
  unfold load
  rw [← Equiv.sum_comp N.jobIdx]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [schedule, Equiv.symm_apply_apply, duration_eq]
  simp only [Equiv.apply_eq_iff_eq]
  split
  · rename_i e
    rw [dur, ite_eq_left (show N.permitted j i from e ▸ hq j)]
    rfl
  · rfl

private theorem goodsLoad (q : N.Route) (hq : N.fits q) (a : Fin N.M) :
    load N.table (N.schedule q) (N.machIdx (inl a)) =
      ((Finset.univ.filter fun j : N.Job => q j = inl a).card : ℚ) := by
  rw [load_eq N q hq]
  have hc (j : N.Job) : N.cost j (inl a) = 1 := by cases j <;> rfl
  simp [hc]

private theorem privateLoad (q : N.Route) (hq : N.fits q) (i : Fin N.O) :
    load N.table (N.schedule q) (N.machIdx (inr i)) =
      (if q (inr (i,0)) = inr i then 1 else 0) + (1 - N.smallMass q i) := by
  have hgate (g : Fin N.G) : q (inl g) ≠ inr i := by
    intro e
    have h := hq (inl g)
    rw [e] at h
    exact h
  have hother (k : Fin N.O) (hki : k ≠ i) (d : Fin (N.D+1)) :
      q (inr (k,d)) ≠ inr i := by
    intro e
    have h := hq (inr (k,d))
    rw [e] at h
    exact hki h
  rw [load_eq N q hq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [hgate, ↓reduceIte, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Fin.sum_univ_succ]
    simp only [cost, ↓reduceIte, Fin.succ_ne_zero]
    congr 1
    apply eq_sub_of_add_eq
    unfold smallMass
    rw [← Finset.sum_add_distrib]
    have hd : (N.D : ℚ) ≠ 0 := by exact_mod_cast (show N.D ≠ 0 by have := N.large; omega)
    calc
      _ = ∑ _d : Fin N.D, 1 / (N.D : ℚ) := by
        refine Finset.sum_congr rfl ?_
        intro d _
        split <;> simp only [add_zero, zero_add]
      _ = 1 := by simp [hd]
  · intro k _ hki
    simp [hother k hki]
  · simp

private theorem upper (s : Schedule N.table) {t : ℚ} (ht : 0 ≤ t)
    (h : ∀ i : N.Mach, load N.table s (N.machIdx i) ≤ t) :
    makespan N.table s ≤ t := by
  apply Finset.max'_le
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i, rfl⟩ := N.machIdx.surjective i
  exact h i

private theorem lower (s : Schedule N.table) (i : N.Mach) :
    load N.table s (N.machIdx i) ≤ makespan N.table s := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem degree_bound (j : N.Job) :
    (Finset.univ.filter fun i => (N.table.duration (N.jobIdx j) i).isSome).card ≤ 3 := by
  have allowed (i : Fin (N.M + N.O)) (hi : (N.table.duration (N.jobIdx j) i).isSome) :
      N.permitted j (N.machIdx.symm i) := by
    obtain ⟨a, rfl⟩ := N.machIdx.surjective i
    rw [duration_eq, dur] at hi
    rw [Equiv.symm_apply_apply]
    split at hi
    · assumption
    · contradiction
  cases j with
  | inl g =>
    apply le_trans _ (N.degree g)
    apply le_trans _ (Finset.card_image_le (f := fun a => N.machIdx (inl a)) (s := N.choices g))
    apply Finset.card_le_card
    intro i hi
    obtain ⟨a, rfl⟩ := N.machIdx.surjective i
    have ha := allowed _ (Finset.mem_filter.mp hi).2
    rw [Equiv.symm_apply_apply] at ha
    cases a with
    | inl a => exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    | inr k => exact False.elim ha
  | inr p =>
    let candidates := insert (N.machIdx (inr p.1))
      ((N.gift p.1 p.2).toFinset.image (fun a => N.machIdx (inl a)))
    apply le_trans (b := candidates.card)
    · apply Finset.card_le_card
      intro i hi
      obtain ⟨a, rfl⟩ := N.machIdx.surjective i
      have ha := allowed _ (Finset.mem_filter.mp hi).2
      rw [Equiv.symm_apply_apply] at ha
      cases a with
      | inl a =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨a, by simpa using (show N.gift p.1 p.2 = some a from ha), rfl⟩
      | inr k =>
        have e : p.1 = k := ha
        subst k
        exact Finset.mem_insert_self _ _
    · unfold candidates
      apply (Finset.card_insert_le _ _).trans
      cases N.gift p.1 p.2 <;> simp

end ScheduleNet

theorem scheduleGadgetTimes (N : ScheduleNet) :
    twoTimes N.table ∧ ∀ j i p, N.table.duration j i = some p →
      p = 1 ∨ p = 1 / (N.D : ℚ) := by
  have hd : 1 < (N.D : ℚ) := by exact_mod_cast N.large
  have ht : ∀ j i p, N.table.duration j i = some p → p = 1 ∨ p = 1 / (N.D : ℚ) := by
    intro j i p h
    obtain ⟨a, rfl⟩ := N.jobIdx.surjective j
    obtain ⟨b, rfl⟩ := N.machIdx.surjective i
    rw [N.duration_eq, ScheduleNet.dur] at h
    split at h
    · rw [← Option.some.inj h]
      unfold ScheduleNet.cost
      split
      · split <;> simp
      · exact Or.inl rfl
    · contradiction
  refine ⟨⟨⟨1, 1 / (N.D : ℚ), ?_, ?_, ?_, ht⟩, ?_⟩, ht⟩
  · exact ((div_lt_one (zero_lt_one.trans hd)).mpr hd).ne'
  · refine ⟨N.machIdx (inr N.root), N.jobIdx (inr (N.root,0)), ?_⟩
    rw [N.duration_eq]
    simp [ScheduleNet.dur, ScheduleNet.permitted, ScheduleNet.cost]
  · let d : Fin N.D := ⟨0, Nat.zero_lt_of_lt N.large⟩
    refine ⟨N.machIdx (inr N.root), N.jobIdx (inr (N.root,d.succ)), ?_⟩
    rw [N.duration_eq]
    simp [ScheduleNet.dur, ScheduleNet.permitted, ScheduleNet.cost]
  · intro k
    obtain ⟨j, rfl⟩ := N.jobIdx.surjective k
    exact N.degree_bound j

theorem scheduleGadgetRoot (N : ScheduleNet) (s : Schedule N.table)
    (hs : eligible N.table s) : 1 ≤ makespan N.table s := by
  let q := N.allocation s
  have hq : N.fits q := (N.eligible_iff q).mp (by rw [N.recover]; exact hs)
  have forced : q (inr (N.root,0)) = inr N.root := by
    have e := hq (inr (N.root,0))
    cases h : q (inr (N.root,0)) with
    | inl a =>
      rw [h] at e
      simp [ScheduleNet.permitted, ScheduleNet.gift, N.emptyRoot] at e
    | inr i =>
      rw [h] at e
      exact congrArg inr (show N.root = i from e).symm
  have hl := N.lower (N.schedule q) (inr N.root)
  rw [N.load_eq q hq, show N.schedule q = s from N.recover s] at hl
  apply le_trans _ hl
  have nn (j : N.Job) (_ : j ∈ Finset.univ) :
      0 ≤ if q j = inr N.root then N.cost j (inr N.root) else 0 := by
    split
    · unfold ScheduleNet.cost
      split
      · split <;> positivity
      · norm_num
    · exact le_rfl
  simpa [forced, ScheduleNet.cost] using
    (Finset.single_le_sum nn (Finset.mem_univ (inr (N.root,0) : N.Job)))

-- uses: scheduleGadgetRoot
theorem allocationToSchedule (N : ScheduleNet) (q : N.Route) (hq : N.attains q 1) :
    eligible N.table (N.schedule q) ∧ makespan N.table (N.schedule q) = 1 := by
  have hs := (N.eligible_iff q).mpr hq.1
  refine ⟨hs, le_antisymm (N.upper _ zero_le_one ?_) (scheduleGadgetRoot N _ hs)⟩
  rintro (a | i)
  · rw [N.goodsLoad q hq.1]
    have hc : (Finset.univ.filter fun j : N.Job => q j = inl a).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      exact fun j hj k hk => hq.2.1 a j k (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
    exact_mod_cast hc
  · rw [N.privateLoad q hq.1]
    split
    · rename_i h
      linarith [hq.2.2 i h]
    · have hmass : 0 ≤ N.smallMass q i := by
        unfold ScheduleNet.smallMass
        apply Finset.sum_nonneg
        intro j _
        split <;> positivity
      linarith

theorem scheduleToAllocation (N : ScheduleNet) (s : Schedule N.table)
    (hs : eligible N.table s) (t : ℚ) (ht : 0 < t)
    (h : makespan N.table s ≤ 2 - t) :
    N.attains (N.allocation s) t := by
  let q := N.allocation s
  have hq : N.fits q := (N.eligible_iff q).mp (by rw [N.recover]; exact hs)
  have bound (m : N.Mach) : load N.table (N.schedule q) (N.machIdx m) ≤ 2 - t := by
    rw [show N.schedule q = s from N.recover s]
    exact (N.lower s m).trans h
  refine ⟨hq, ?_, ?_⟩
  · intro a j k hj hk
    have b := bound (inl a)
    rw [N.goodsLoad q hq] at b
    let X := Finset.univ.filter fun j : N.Job => q j = inl a
    have c : (X.card : ℚ) < 2 := b.trans_lt (sub_lt_self _ ht)
    have c' : X.card < 2 := by exact_mod_cast c
    exact Finset.card_le_one.mp (show X.card ≤ 1 by omega) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  · intro i hi
    have b := bound (inr i)
    rw [N.privateLoad q hq, ite_eq_left hi] at b
    change t ≤ N.smallMass q i
    linarith

theorem restrictScheduleAlgorithm {P Q : ScheduleInput → Prop} {c : ℝ}
    (h : ∀ x, Q x → P x) (a : SchedApprox P c) : SchedApprox Q c := by
  obtain ⟨Pgm, C, d, ha⟩ := a
  exact ⟨Pgm, C, d, fun x => ha ⟨x.val, h x.val x.property⟩⟩

end SantaClaus
