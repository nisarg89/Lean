import SantaClaus.Applications.SchedulingGadget

/-! All original gates are split at once. An original good keeps its identity
across all chains, and every link belongs to just one gate. The map on
tables is explicit. No running-time claim is made in this module. -/
noncomputable section
namespace SantaClaus
open Sum

/-- The unsplit incidence table. The gate choice sets include each gate's
own good. The ordinary root is the only agent required to have no own good. -/
structure WideNet where
  G : ℕ
  O : ℕ
  M : ℕ
  D : ℕ
  large : 1 < D
  root : Fin O
  own : Fin O → Option (Fin (M+1))
  emptyRoot : own root = none
  edge : Fin O → Fin D → Fin (M+1)
  choices : Fin G → Finset (Fin (M+1))
  live : ∀ g, (choices g).Nonempty

namespace WideNet
variable (N : WideNet)
abbrev Good := Fin (N.M + 1)
abbrev Slot := Fin N.O × Fin (N.D + 1)
abbrev Link := Fin N.M
abbrev Node := Fin N.G × N.Good
abbrev NewGood := Fin (N.M + 1 + N.G * N.M)

def gift (s : N.Slot) : Option N.Good :=
  Fin.cases (N.own s.1) (fun d => some (N.edge s.1 d)) s.2

/-- Ordinary slot zero selects the own good if kept. Each other occupied
slot selects the corresponding outgoing good, without reusing any good. -/
def feasible (t : ℚ) : Prop :=
  ∃ (c : Fin N.G → N.Good) (f : N.Slot → Option N.Good),
    (∀ g, c g ∈ N.choices g) ∧ Function.Injective c ∧
    (∀ s a, f s = some a → N.gift s = some a) ∧
    (∀ s r a, f s = some a → f r = some a → s = r) ∧
    (∀ g s, f s ≠ some (c g)) ∧
    ∀ i : Fin N.O, f (i,0) = none →
      t ≤ ∑ d : Fin N.D, if f (i,d.succ) = none then 0 else 1 / (N.D : ℚ)

def nodeIdx : N.Node ≃ Fin (N.G * (N.M+1)) := finProdFinEquiv

def goodIdx : N.Good ⊕ (Fin N.G × N.Link) ≃ N.NewGood :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def old (a : N.Good) : N.NewGood := N.goodIdx (inl a)

def join (g : Fin N.G) : N.Good ⊕ N.Link → N.NewGood
  | inl a => N.old a
  | inr k => N.goodIdx (inr (g,k))

open Classical in
def row (g : Fin N.G) (i : N.Good) : Finset N.NewGood :=
  (Finset.univ.filter (chainStep (· ∈ N.choices g) i)).image (N.join g)

private theorem row_mem (g : Fin N.G) (i : N.Good) (a : N.NewGood) :
    a ∈ N.row g i ↔ ∃ u, chainStep (· ∈ N.choices g) i u ∧ N.join g u = a := by
  simp [row]

private theorem row_nonempty (g : Fin N.G) (i : N.Good) : (N.row g i).Nonempty := by
  obtain ⟨a, ha⟩ := N.live g
  obtain ⟨f, _, hf, _⟩ := gateChainLift (· ∈ N.choices g) a ha
  exact ⟨N.join g (f i), (N.row_mem _ _ _).mpr ⟨f i, hf i, rfl⟩⟩

private theorem row_degree (g : Fin N.G) (i : N.Good) : (N.row g i).card ≤ 3 := by
  classical
  let colour : N.Good ⊕ N.Link → Fin 3
    | inl _ => 0
    | inr k => if k.castSucc = i then 1 else 2
  let choices := Finset.univ.filter (chainStep (· ∈ N.choices g) i)
  have hinj : Set.InjOn colour (↑choices) := by
    intro a ha b hb he
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hb).2
    cases a <;> cases b <;> simp only [chainStep, colour, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq] at h₁ h₂ he ⊢
    · exact h₁.1.symm.trans h₂.1
    · split at he <;> contradiction
    · split at he <;> contradiction
    · split at he <;> split at he <;> try contradiction
      · rename_i h₃ h₄
        exact Fin.ext (congrArg (fun x : Fin (N.M+1) => x.val) (h₃.trans h₄.symm))
      · rename_i h₃ h₄
        exact Fin.ext (Nat.succ.inj (congrArg Fin.val
          ((h₁.resolve_left h₃).trans (h₂.resolve_left h₄).symm)))
  calc
    (N.row g i).card ≤ choices.card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card_of_injOn colour (fun _ _ => Finset.mem_univ _) hinj
    _ = 3 := by simp

abbrev splitNet : ScheduleNet where
  G := N.G * (N.M+1)
  O := N.O
  M := N.M + 1 + N.G * N.M
  D := N.D
  large := N.large
  root := N.root
  own i := (N.own i).map N.old
  emptyRoot := by rw [N.emptyRoot]; rfl
  edge i d := N.old (N.edge i d)
  choices j := N.row (N.nodeIdx.symm j).1 (N.nodeIdx.symm j).2
  live j := N.row_nonempty _ _
  degree j := N.row_degree _ _

def place (s : N.Slot) : Option N.Good → N.splitNet.Mach
  | none => inr s.1
  | some a => inl (N.old a)

private theorem gift_map (s : N.Slot) :
    N.splitNet.gift s.1 s.2 = (N.gift s).map N.old := by
  rcases s with ⟨i,d⟩
  refine Fin.cases ?_ (fun k => ?_) d <;> rfl

private theorem place_none (i : Fin N.O) (d : Fin (N.D+1)) (u : Option N.Good) :
    N.place (i,d) u = inr i ↔ u = none := by
  cases u <;> simp [place]

private theorem place_mass (f : N.Slot → Option N.Good) (q : N.splitNet.Route)
    (h : ∀ s, q (inr s) = N.place s (f s)) (i : Fin N.O) :
    N.splitNet.smallMass q i =
      ∑ d : Fin N.D, if f (i,d.succ) = none then 0 else 1 / (N.D : ℚ) := by
  unfold ScheduleNet.smallMass
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [h]
  have e := N.place_none i d.succ (f (i,d.succ))
  split
  · rename_i he
    rw [ite_eq_left (e.mp he)]
  · rename_i he
    rw [ite_eq_right (mt e.mpr he)]

private theorem choose_place (q : N.splitNet.Route) (hf : N.splitNet.fits q) :
    ∃ f : N.Slot → Option N.Good, (∀ s a, f s = some a → N.gift s = some a) ∧
      ∀ s, q (inr s) = N.place s (f s) := by
  have aux (s : N.Slot) : ∃ u : Option N.Good,
      (∀ a, u = some a → N.gift s = some a) ∧ q (inr s) = N.place s u := by
    have h := hf (inr s)
    cases eq : q (inr s) with
    | inl a =>
      rw [eq] at h
      change N.splitNet.gift s.1 s.2 = some a at h
      rw [N.gift_map] at h
      cases hg : N.gift s with
      | none => simp [hg] at h
      | some b =>
        rw [hg] at h
        have e : N.old b = a := Option.some.inj h
        subst a
        exact ⟨some b, fun a ha => ha, rfl⟩
    | inr j =>
      rw [eq] at h
      have e : s.1 = j := h
      subst j
      exact ⟨none, by simp, rfl⟩
  choose f hv hp using aux
  exact ⟨f, hv, hp⟩

private theorem join_old (g : Fin N.G) (j : N.Good ⊕ N.Link) (a : N.Good) :
    N.join g j = N.old a ↔ j = inl a := by
  cases j <;> simp [join, old]

private theorem join_collision (g h : Fin N.G) (u v : N.Good ⊕ N.Link)
    (e : N.join g u = N.join h v) :
    (g = h ∧ u = v) ∨ ∃ a, u = inl a ∧ v = inl a := by
  cases u <;> cases v <;> simp [join, old] at e ⊢
  · exact Or.inr (by simpa [eq_comm] using e)
  · exact e

end WideNet

-- uses: gateChainLift
theorem splitAllocation (N : WideNet) {t : ℚ} (h : N.feasible t) :
    ∃ q, N.splitNet.attains q t := by
  obtain ⟨c, f, hchoice, hc, hf, hunique, hdisj, hm⟩ := h
  choose r hinj hstep hslot using fun g =>
    gateChainLift (· ∈ N.choices g) (c g) (hchoice g)
  let pick : Fin (N.G * (N.M+1)) → N.NewGood := fun j =>
    let s := N.nodeIdx.symm j
    N.join s.1 (r s.1 s.2)
  have atNode (g i) : pick (N.nodeIdx (g,i)) = N.join g (r g i) := by simp [pick]
  have hgate : Function.Injective pick := by
    intro j k e
    obtain ⟨⟨g,i⟩, rfl⟩ := N.nodeIdx.surjective j
    obtain ⟨⟨g',i'⟩, rfl⟩ := N.nodeIdx.surjective k
    rw [atNode, atNode] at e
    rcases N.join_collision _ _ _ _ e with ⟨rfl, he⟩ | ⟨a, h₁, h₂⟩
    · rw [hinj g he]
    · obtain ⟨hi, ha⟩ := (hslot g i a).mp h₁
      obtain ⟨hi', ha'⟩ := (hslot g' i' a).mp h₂
      rw [hi, hi', hc (ha.symm.trans ha')]
  have crossed (j : Fin (N.G * (N.M+1))) (s : N.Slot) :
      N.place s (f s) ≠ inl (pick j) := by
    obtain ⟨⟨g,i⟩, rfl⟩ := N.nodeIdx.surjective j
    rw [atNode]
    cases h : f s with
    | none => simp [WideNet.place]
    | some a =>
      intro e
      have h₁ := (N.join_old g (r g i) a).mp (Sum.inl.inj e).symm
      exact hdisj g s (h.trans (congrArg some ((hslot g i a).mp h₁).2))
  let q : N.splitNet.Route :=
    Sum.elim (fun j => inl (pick j)) (fun s => N.place s (f s))
  have hq (s : N.Slot) : q (inr s) = N.place s (f s) := rfl
  refine ⟨q, ?_, ?_, ?_⟩
  · rintro (j | s)
    · obtain ⟨⟨g,i⟩, rfl⟩ := N.nodeIdx.surjective j
      change pick (N.nodeIdx (g,i)) ∈
        N.row (N.nodeIdx.symm (N.nodeIdx (g,i))).1 (N.nodeIdx.symm (N.nodeIdx (g,i))).2
      rw [atNode, Equiv.symm_apply_apply]
      exact (N.row_mem g i _).mpr ⟨r g i, hstep g i, rfl⟩
    · rw [hq]
      cases hs : f s with
      | none => exact (rfl : s.1 = s.1)
      | some a =>
        change N.splitNet.gift s.1 s.2 = some (N.old a)
        rw [N.gift_map, hf s a hs]
        rfl
  · intro a j k hj hk
    cases j with
    | inl j =>
      cases k with
      | inl k => exact congrArg inl (hgate (Sum.inl.inj (hj.trans hk.symm)))
      | inr s => exact (crossed j s (hk.trans hj.symm)).elim
    | inr s =>
      cases k with
      | inl k => exact (crossed k s (hj.trans hk.symm)).elim
      | inr t =>
        rw [hq] at hj hk
        cases hs : f s with
        | none => simp [hs, WideNet.place] at hj
        | some b =>
          cases ht : f t with
          | none => simp [ht, WideNet.place] at hk
          | some b' =>
            rw [hs] at hj
            rw [ht] at hk
            have he : N.old b = N.old b' := Sum.inl.inj (hj.trans hk.symm)
            have eb : b = b' := Sum.inl.inj (N.goodIdx.injective he)
            subst b'
            exact congrArg inr (hunique s t b hs ht)
  · intro i hi
    rw [N.place_mass f q hq]
    apply hm
    exact (N.place_none i 0 _).mp hi

-- uses: gateChainContract
theorem contractAllocation (N : WideNet) {t : ℚ} (q : N.splitNet.Route)
    (h : N.splitNet.attains q t) : N.feasible t := by
  obtain ⟨hf, he, hm⟩ := h
  have step (g : Fin N.G) (i : N.Good) :
      ∃ u, chainStep (· ∈ N.choices g) i u ∧
        q (inl (N.nodeIdx (g,i))) = inl (N.join g u) := by
    have hj := hf (inl (N.nodeIdx (g,i)))
    cases e : q (inl (N.nodeIdx (g,i))) with
    | inl a =>
      rw [e] at hj
      change a ∈ N.row (N.nodeIdx.symm (N.nodeIdx (g,i))).1
        (N.nodeIdx.symm (N.nodeIdx (g,i))).2 at hj
      rw [Equiv.symm_apply_apply] at hj
      obtain ⟨u, hu, rfl⟩ := (N.row_mem g i a).mp hj
      exact ⟨u, hu, rfl⟩
    | inr k =>
      rw [e] at hj
      exact False.elim hj
  choose r hr hq using step
  have hinj (g) : Function.Injective (r g) := by
    intro i k e
    have h₁ := hq g i
    rw [e] at h₁
    have h₂ := he _ _ _ h₁ (hq g k)
    exact congrArg Prod.snd (N.nodeIdx.injective (Sum.inl.inj h₂))
  choose c hchoice hc using fun g =>
    gateChainContract (· ∈ N.choices g) (r g) (hinj g) (hr g)
  have selected (g) : q (inl (N.nodeIdx (g,c g))) = inl (N.old (c g)) := by
    rw [hq, hc]
    rfl
  obtain ⟨f, hv, hp⟩ := N.choose_place q hf
  have taken (s a) (h : f s = some a) : q (inr s) = inl (N.old a) := by
    rw [hp, h]
    rfl
  refine ⟨c, f, hchoice, ?_, hv, ?_, ?_, ?_⟩
  · intro g k e
    have hg := selected g
    rw [e] at hg
    have e' := he _ _ _ hg (selected k)
    exact congrArg Prod.fst (N.nodeIdx.injective (Sum.inl.inj e'))
  · intro s t a hs ht
    exact Sum.inr.inj (he _ _ _ (taken s a hs) (taken t a ht))
  · intro g s h
    have h' := he _ _ _ (selected g) (taken s _ h)
    contradiction
  · intro i hi
    rw [← N.place_mass f q hp i]
    exact hm i ((hp (i,0)).trans ((N.place_none i 0 _).mpr hi))

-- uses: splitAllocation contractAllocation allocationToSchedule scheduleToAllocation scheduleGadgetTimes scheduleGadgetRoot
theorem unsplitScheduleGap (N : WideNet) (A : ℕ) (hA : 0 < A) :
    let x := N.splitNet.table
    twoTimes x ∧ (∀ j i p, x.duration j i = some p → p = 1 ∨ p = 1 / (N.D : ℚ)) ∧
      (N.feasible 1 → (∃ a, eligible x a ∧ makespan x a = 1) ∧
        ∀ a, eligible x a → 1 ≤ makespan x a) ∧
      (¬ N.feasible (1 / (A : ℚ)) → ∀ a, eligible x a → 2 - 1 / (A : ℚ) < makespan x a) := by
  obtain ⟨h₂, hp⟩ := scheduleGadgetTimes N.splitNet
  refine ⟨h₂, hp, ?_, ?_⟩
  · intro h
    obtain ⟨q, hq⟩ := splitAllocation N h
    exact ⟨⟨_, allocationToSchedule N.splitNet q hq⟩, scheduleGadgetRoot N.splitNet⟩
  · intro hn a ha
    by_contra! h
    exact hn (contractAllocation N _ (scheduleToAllocation N.splitNet a ha _
      (by positivity) h))

end SantaClaus
