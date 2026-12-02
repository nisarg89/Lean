import FairDivision.Finite.OrderedPrefix
import Mathlib.Order.Prod.Lex.Basic
import FairDivision.Cake.Model

/-! # Rank split for the deterministic Even–Paz fallback -/

set_option autoImplicit false

noncomputable section

namespace FairDivision.Cake.Fallback

open Set

def Meets (kind : Kind) (target actual : ℝ) : Prop :=
  match kind with
  | .cake => target ≤ actual
  | .burntCake => actual ≤ target

def RankedSplit {α β : Type*} [LE β] (kind : Kind) (mark : α → β)
    (left right : Finset α) (x : β) : Prop :=
  (∃ i ∈ left, x = mark i) ∧
    (∀ i ∈ left, match kind with
      | .cake => mark i ≤ x
      | .burntCake => x ≤ mark i) ∧
    (∀ i ∈ right, match kind with
      | .cake => x ≤ mark i
      | .burntCake => mark i ≤ x)

private theorem exists_rankedPrefix {α β : Type*} [DecidableEq α] [LinearOrder β]
    (agents : Finset α) (score : α → β) (k : ℕ) (hk : 0 < k) (hks : k ≤ agents.card) :
    ∃ left a, left ⊆ agents ∧ left.card = k ∧ a ∈ left ∧
      (∀ i ∈ left, score i ≤ score a) ∧
      ∀ i ∈ agents \ left, score a ≤ score i := by
  classical
  -- Use a roster index to order equal scores without removing tied agents.
  let index := Fintype.equivFin ↥agents
  let key (a : agents) : β ×ₗ Fin (Fintype.card ↥agents) := toLex (score a, index a)
  have key_inj : Function.Injective key := fun _ _ h ↦
    index.injective (congrArg (fun p : β ×ₗ Fin (Fintype.card ↥agents) ↦ (ofLex p).2) h)
  let _ : LinearOrder ↥agents := LinearOrder.lift' key key_inj
  have score_mono : Monotone (fun a : agents ↦ score a) :=
    fun _ _ h ↦ Prod.Lex.monotone_fst _ _ h
  let S := agents.attach
  have hS : k ≤ S.card := by simpa [S] using hks
  let T := FairDivision.Finite.orderedPrefix S k hS
  have hT := FairDivision.Finite.orderedPrefix_spec S k hS
  let e := S.orderEmbOfFin rfl
  have he (j : Fin S.card) : e j ∈ T ↔ (j : ℕ) < k := by
    simp only [T, FairDivision.Finite.orderedPrefix, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      have h := congrArg Fin.val (e.injective (show e (Fin.castLE hS i) = e j from hi))
      exact h ▸ i.isLt
    · intro hj
      exact ⟨⟨j, hj⟩, rfl⟩
  let p : Fin S.card := ⟨k - 1, by omega⟩
  let proj : agents ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let left := T.map proj
  have hleft (a : agents) : (a : α) ∈ left ↔ a ∈ T := Finset.mem_map' proj
  have rep (a : agents) : ∃ j, e j = a := by
    change a ∈ Set.range (S.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  refine ⟨left, e p, ?_, (Finset.card_map _).trans hT.2, (hleft _).2 ((he p).2 (by
    change k - 1 < k
    omega)), ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  · intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, rfl⟩ := rep a
    have hj := (he j).1 ha
    exact score_mono (e.monotone (show (j : ℕ) ≤ k - 1 by omega))
  · intro i hi
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨j, hj⟩ := rep ⟨i, hi⟩
    have hjk : ¬ (j : ℕ) < k := fun h ↦ hn ((hleft _).2 (hj ▸ (he j).2 h))
    have hpj : p ≤ j := by
      change k - 1 ≤ (j : ℕ)
      omega
    have h := score_mono (e.monotone hpj)
    rwa [hj] at h

/-- Choose the left half by increasing (cake) or decreasing (burnt cake) mark.
The pivot is the last selected mark, so ties obey weak inequalities on both sides. -/
theorem rankedSplit_exists {α β : Type*} [DecidableEq α] [LinearOrder β] (kind : Kind)
    (agents : Finset α) (mark : α → β) (hm : 2 ≤ agents.card) :
    ∃ left right x, Disjoint left right ∧ left ∪ right = agents ∧
      left.card = agents.card / 2 ∧ right.card = agents.card - agents.card / 2 ∧
      RankedSplit kind mark left right x := by
  have hk : 0 < agents.card / 2 := by omega
  have hks : agents.card / 2 ≤ agents.card := by omega
  suffices ∃ left a, left ⊆ agents ∧ left.card = agents.card / 2 ∧
      RankedSplit kind mark left (agents \ left) (mark a) by
    obtain ⟨left, a, hsub, hcard, hrank⟩ := this
    exact ⟨left, agents \ left, mark a, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub,
      hcard, (Finset.card_sdiff_of_subset hsub).trans (by rw [hcard]), hrank⟩
  cases kind with
  | cake =>
      obtain ⟨left, a, hsub, hcard, ha, hl, hr⟩ := exists_rankedPrefix agents mark _ hk hks
      exact ⟨left, a, hsub, hcard, ⟨a, ha, rfl⟩, hl, hr⟩
  | burntCake =>
      obtain ⟨left, a, hsub, hcard, ha, hl, hr⟩ :=
        exists_rankedPrefix agents (fun i ↦ OrderDual.toDual (mark i)) _ hk hks
      exact ⟨left, a, hsub, hcard, ⟨a, ha, rfl⟩, hl, hr⟩

/-- The same weak comparison covers zero mass: the mark is then at the left endpoint. -/
theorem rankedSplit_weak {α β : Type*} [Preorder β] (kind : Kind) (left right : Finset α)
    (mass suffix : α → ℝ) (mark : α → β) (cumulative : α → β → ℝ) (a b x : β) (m k : ℕ)
    (hk : 0 < k) (hkm : k < m) (hx : x ∈ Icc a b)
    (hmarks : ∀ i, i ∈ left ∨ i ∈ right → mark i ∈ Icc a b)
    (hmono : ∀ i, MonotoneOn (cumulative i) (Icc a b))
    (hzero : ∀ i, cumulative i a = 0)
    (hmarkMass : ∀ i, i ∈ left ∨ i ∈ right →
      if mass i = 0 then mark i = a else cumulative i (mark i) = (k : ℝ) / m * mass i)
    (hadd : ∀ i, cumulative i x + suffix i = mass i)
    (hrank : RankedSplit kind mark left right x) :
    (∀ i ∈ left, Meets kind ((k : ℝ) / m * mass i) (cumulative i x)) ∧
    (∀ i ∈ right, Meets kind (((m - k : ℕ) : ℝ) / m * mass i) (suffix i)) := by
  have mark_value (i : α) (hi : i ∈ left ∨ i ∈ right) :
      cumulative i (mark i) = (k : ℝ) / m * mass i := by
    have hiMass := hmarkMass i hi
    by_cases h : mass i = 0
    · rw [ite_eq_left h] at hiMass
      rw [hiMass, hzero, h, mul_zero]
    · simpa only [ite_eq_right h] using hiMass
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (hk.trans hkm).ne'
  have share (i : α) : ((m - k : ℕ) : ℝ) / m * mass i = mass i - (k : ℝ) / m * mass i := by
    rw [Nat.cast_sub hkm.le, sub_div, div_self hm, sub_mul, one_mul]
  obtain ⟨_, hleft, hright⟩ := hrank
  constructor
  · intro i hi
    have hmemb := hmarks i (Or.inl hi)
    have hv := mark_value i (Or.inl hi)
    cases kind with
    | cake => simpa only [Meets, hv] using hmono i hmemb hx (hleft i hi)
    | burntCake => simpa only [Meets, hv] using hmono i hx hmemb (hleft i hi)
  · intro i hi
    have hmemb := hmarks i (Or.inr hi)
    have hv := mark_value i (Or.inr hi)
    rw [share]
    cases kind with
    | cake =>
        have h := hmono i hx hmemb (hright i hi)
        change mass i - (k : ℝ) / m * mass i ≤ suffix i
        linarith [hadd i]
    | burntCake =>
        have h := hmono i hmemb hx (hright i hi)
        change suffix i ≤ mass i - (k : ℝ) / m * mass i
        linarith [hadd i]

theorem halfRosterFits {m d : ℕ} (hm : 2 ≤ m) (hdepth : m ≤ 2 ^ (d + 1)) :
    let k := m / 2
    0 < k ∧ 0 < m - k ∧ k ≤ 2 ^ d ∧ m - k ≤ 2 ^ d := by
  rw [pow_succ] at hdepth
  dsimp only
  omega

end FairDivision.Cake.Fallback
