import SantaClaus.Applications.Subdivision

/-! Scaling a weighted gap, deciding it by integer comparisons, and measuring
the resulting unit-cost input by its vertices or by its terminals. -/
noncomputable section
namespace SantaClaus
open Relation

/-- Include exactly one weight for each reached nonroot vertex. -/
def reachedWeight {V : Type} [Finite V] (root : V) (R : V → V → Prop) (w : V → ℕ) : ℕ :=
  ∑ y ∈ ({v | ReflTransGen R root v ∧ v ≠ root} : Set V).toFinite.toFinset, w y

def SteinerTree {V : Type} (G : PricedDAG V) (R : V → V → Prop) : Prop :=
  (∀ x y, R x y → G.edge x y) ∧ (∀ x y z, R x z → R y z → x = y) ∧
    (∀ t ∈ G.terminal, ReflTransGen R G.root t)

def rootFactor (r : ℕ) : ℝ := (16384 : ℝ) ^ ((r : ℝ) / 32)

/-- The only test needed by the decision procedure. -/
def dstTest (cost Λ r : ℕ) : Bool := decide (cost ^ 32 < Λ ^ 32 * 16384 ^ r)

structure UnitGap (I : DSTInput) (yes : Prop) (Λ J r : ℕ) : Prop where
  positive : 0 < Λ
  complete : yes → ∃ a, spans I a ∧ a.card ≤ Λ * (J+2)
  sound : ¬yes → ∀ a, spans I a → Λ ^ 32 * 16384 ^ r ≤ a.card ^ 32

theorem dstTest_iff (cost Λ r : ℕ) :
    dstTest cost Λ r = true ↔ (cost : ℝ) < (Λ : ℝ) * rootFactor r := by
  have h₃₂ : (rootFactor r) ^ 32 = (16384 : ℝ) ^ r := by
    unfold rootFactor
    rw [← Real.rpow_mul_natCast (by norm_num)]
    rw [show (r : ℝ) / 32 * (↑(32 : ℕ) : ℝ) = r by norm_num, Real.rpow_natCast]
  have hpos : 0 ≤ rootFactor r := by unfold rootFactor; positivity
  rw [dstTest, decide_eq_true_eq, ← pow_lt_pow_iff_left₀
    (show (0 : ℝ) ≤ cost by positivity) (show 0 ≤ (Λ : ℝ) * rootFactor r by positivity)
    (show (32 : ℕ) ≠ 0 by decide), mul_pow, h₃₂]
  norm_cast

-- uses: dstTest_iff
theorem dstTest_decides {I : DSTInput} {yes : Prop} {Λ J r : ℕ} (h : UnitGap I yes Λ J r)
    (a : ArcSet I) (ha : spans I a) (α : ℝ) (hα : 0 ≤ α)
    (hsmall : α < rootFactor r / ((J : ℝ)+2))
    (alg : ∀ b, spans I b → (a.card : ℝ) ≤ α * b.card) :
    dstTest a.card Λ r = true ↔ yes := by
  constructor
  · intro htest
    by_contra hn
    have hlt : a.card ^ 32 < Λ ^ 32 * 16384 ^ r := of_decide_eq_true htest
    exact hlt.not_ge (h.sound hn a ha)
  · intro hy
    obtain ⟨b, hb, hc⟩ := h.complete hy
    have hΛ : (0 : ℝ) < Λ := by exact_mod_cast h.positive
    apply (dstTest_iff _ _ _).mpr
    calc
      _ ≤ α * b.card := alg b hb
      _ ≤ α * (Λ * ((J : ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hα
      _ = Λ * (α * ((J : ℝ)+2)) := by ring
      _ < _ := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp hsmall) hΛ

theorem dstSizeWindow (I : DSTInput) (u : DSTSize) {L U : ℝ}
    (hl : L ≤ I.terminals.card) (hu : (I.M : ℝ) ≤ U) :
    L ≤ dstSize u I ∧ (dstSize u I : ℝ) ≤ U := by
  have hm : (I.terminals.card : ℝ) ≤ I.M := by
    exact_mod_cast (show I.terminals.card ≤ I.M by simpa using Finset.card_le_univ I.terminals)
  cases u with
  | vertices => exact ⟨hl.trans hm, hu⟩
  | terminals => exact ⟨hl, hm.trans hu⟩

variable {V : Type} [Finite V] (G : PricedDAG V) {M : ℕ} (label : G.Vertex ≃ Fin M)

/-- All input weights have a common denominator L. Each scaled price
excludes the extra unit arc already included by the subdivision. -/
structure TreeGap (yes : Prop) (w : V → ℕ) (L J r : ℕ) : Prop where
  positive : 0 < L
  scaled : ∀ x y, G.edge x y → G.price x y = (G.arcs.card + 1) * w y
  bounded : ∀ y, w y ≤ L
  complete : yes → ∃ R, SteinerTree G R ∧ reachedWeight G.root R w ≤ L * (J+1)
  sound : ¬yes → ∀ R, SteinerTree G R →
    (L : ℝ) * rootFactor r ≤ (reachedWeight G.root R w : ℝ)

-- uses: subdivisionSize
theorem subdivisionBound {yes : Prop} {w : V → ℕ} {L J r : ℕ}
    (h : TreeGap G yes w L J r) :
    M ≤ Nat.card V + G.arcs.card * ((G.arcs.card+1) * L) ∧
    (G.unitInput label).terminals.card = G.terminal.ncard := by
  obtain ⟨hv, ht⟩ := subdivisionSize G label
  refine ⟨?_, ht⟩
  change M = _ at hv
  rw [hv]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _e ∈ G.arcs, (G.arcs.card+1) * L := by
      apply Finset.sum_le_sum
      intro e _
      unfold PricedDAG.cost
      rw [h.scaled _ _ e.property]
      exact Nat.mul_le_mul_left _ (h.bounded _)
    _ = _ := by simp

-- uses: subdivisionTreeLift subdivisionBranching dstTest_iff
theorem transferTreeGap {yes : Prop} {w : V → ℕ} {L J r : ℕ}
    (h : TreeGap G yes w L J r) :
    UnitGap (G.unitInput label) yes ((G.arcs.card + 1)*L) J r := by
  let E := G.arcs.card
  let price (v : V) := (E+1) * w v
  have scaled (R : V → V → Prop) :
      (∑ y ∈ ({v | ReflTransGen R G.root v ∧ v ≠ G.root} : Set V).toFinite.toFinset,
        price y) = (E+1) * reachedWeight G.root R w := by
    unfold reachedWeight
    rw [Finset.mul_sum]
  have hL : 0 < L := h.positive
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hL, ?_, ?_⟩
  · intro hy
    obtain ⟨R, ht, hc⟩ := h.complete hy
    obtain ⟨B, hB, hcost⟩ := subdivisionTreeLift G label R ht.1 ht.2.1 ht.2.2 price h.scaled
    rw [scaled] at hcost
    have eBound : E ≤ (E+1)*L := (Nat.le_succ E).trans (Nat.le_mul_of_pos_right _ hL)
    refine ⟨B, hB, hcost.trans ?_⟩
    calc
      _ ≤ (E+1)*L + (E+1)*(L*(J+1)) := Nat.add_le_add eBound (Nat.mul_le_mul_left _ hc)
      _ = (E+1)*L*(J+2) := by ring
  · intro hn B hB
    obtain ⟨R, hsub, hinj, reaches, _, hcost⟩ := subdivisionBranching G label B hB price h.scaled
    rw [scaled] at hcost
    have hbound := h.sound hn R ⟨hsub, hinj, reaches⟩
    apply le_of_not_gt
    intro hlt
    have hreal := (dstTest_iff B.card ((E+1)*L) r).mp (decide_eq_true hlt)
    apply hreal.not_ge
    rw [Nat.cast_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (by exact_mod_cast hcost)

end SantaClaus
