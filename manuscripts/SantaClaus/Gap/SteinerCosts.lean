import SantaClaus.Gap.Completeness
import SantaClaus.Gap.Traces
import SantaClaus.Applications.SteinerBounds

/-! Price each reached choice vertex and each reached final state. Prices are
integer numerators with the common denominator D^(2J). -/
noncomputable section
namespace SantaClaus.QueryNetwork
open Relation

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

local instance vertexFinite : Finite G.Vertex := by
  let _ : Finite G.Token := inferInstance
  let _ : Finite G.History := inferInstance
  let _ : Finite G.Digits := inferInstance
  let _ : Finite G.Station := by unfold Station; infer_instance
  let _ : Finite G.Gate := by unfold Gate; infer_instance
  let _ : Finite G.Leaf := by unfold Leaf; infer_instance
  unfold Vertex
  infer_instance

variable [NeZero J]

def choiceWeight (i : Fin J) : ℕ := G.D ^ (2*J - (2*i.val+1))

private theorem price_decomposition (v : G.Vertex) :
    G.weight v = (if G.level v = 3*J then 1 else 0) +
      ∑ i : Fin J, if G.level v = 3*i.val+2 then G.choiceWeight i else 0 := by
  have omitChoices (k : ℕ) (h : ∀ i : Fin J, k ≠ 3*i.val+2) :
      (∑ i : Fin J, if k = 3*i.val+2 then G.choiceWeight i else 0) = 0 := by
    apply Finset.sum_eq_zero
    exact fun i _ => ite_eq_right (h i)
  rcases v with o | g | z
  · rcases o with ⟨i,u⟩ | ⟨i,u,a,x⟩ | ⟨i,u,t⟩
    · simp only [weight, level]
      erw [ite_eq_right (by omega), omitChoices _ (by intro j; omega)]
    · simp only [weight, level]
      erw [ite_eq_right (by omega), zero_add, Finset.sum_eq_single i]
      · simp [choiceWeight]
      · intro j _ hj
        exact ite_eq_right (by omega)
      · simp
    · simp only [weight, level]
      erw [omitChoices _ (by intro j; omega)]
      simp
  · rcases g with ⟨i,u,a⟩ | ⟨u,t⟩ <;> simp only [weight, level] <;>
      erw [ite_eq_right (by have := NeZero.ne J; omega), omitChoices _ (by intro j; omega)]
  · simp only [weight, level]
    erw [ite_eq_right (by omega), omitChoices _ (by intro j; omega)]

private theorem layerSum (R : G.Vertex → G.Vertex → Prop) (k w : ℕ) (hk : 0 < k) :
    (∑ v ∈ ({v | ReflTransGen R G.root v ∧ v ≠ G.root} : Set G.Vertex).toFinite.toFinset,
      if G.level v = k then w else 0) = (G.reached R k).ncard * w := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card]
  congr 2
  ext v
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, reached, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => by
    have he := h.2
    rw [e] at he
    exact hk.ne (show 0 = k from he)⟩, h.2⟩⟩

theorem reachedWeight_eq (R : G.Vertex → G.Vertex → Prop) :
    reachedWeight G.root R G.weight = (G.reached R (3*J)).ncard +
      ∑ i : Fin J, (G.reached R (3*i.val+2)).ncard * G.choiceWeight i := by
  unfold reachedWeight
  simp_rw [G.price_decomposition]
  rw [Finset.sum_add_distrib, G.layerSum R (3*J) 1 (by have := NeZero.ne J; omega),
    Nat.mul_one, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => G.layerSum R _ _ (by omega))

-- uses: reachedWeight_eq QueryNetwork.routeCounts
theorem routePrice (R : G.Vertex → G.Vertex → Prop) (h : G.Route R G.D) :
    reachedWeight G.root R G.weight = G.D ^ (2*J) * (J+1) := by
  obtain ⟨choices, finals, _⟩ := G.routeCounts R G.D h
  have hc (i : Fin J) : (G.reached R (3*i.val+2)).ncard * G.choiceWeight i = G.D ^ (2*J) := by
    rw [choices, choiceWeight, ← pow_add, Nat.add_sub_of_le (show 2*i.val+1 ≤ 2*J by omega)]
  rw [G.reachedWeight_eq, finals]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

-- uses: reachedWeight_eq tokenCount
theorem relativePrice (R : G.Vertex → G.Vertex → Prop) :
    (reachedWeight G.root R G.weight : ℝ) / (G.D : ℝ) ^ (2*J) =
      (G.reached R (3*J)).ncard / (G.D : ℝ) ^ (2*J) +
        ∑ i : Fin J, ((G.reached R (3*i.val+2)).ncard : ℝ) / G.D ^ (2*i.val+1) := by
  have hd : 0 < (G.D : ℝ) := by rw [G.tokenCount]; positivity
  rw [G.reachedWeight_eq]
  push_cast
  rw [add_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (G.D : ℝ) ^ (2*J) =
      (G.D : ℝ) ^ (2*i.val+1) * (G.D : ℝ) ^ (2*J-(2*i.val+1)) := by
    rw [← pow_add, Nat.add_sub_of_le (show 2*i.val+1 ≤ 2*J by omega)]
  rw [choiceWeight, Nat.cast_pow, he]
  exact mul_div_mul_right _ _ (by positivity)

-- uses: relativePrice tokenCount leafCount graphBound
theorem spanningPrice (hp : p.Good) (hn : NoSelection G)
    (R : G.Vertex → G.Vertex → Prop) (ht : G.InTree R)
    (hall : ∀ z : G.Leaf, ReflTransGen R G.root (G.leaf z)) :
    ((G.D ^ (2*J) : ℕ) : ℝ) * rootFactor p.r ≤
      (reachedWeight G.root R G.weight : ℝ) := by
  have hd : 0 < (G.D : ℝ) := by rw [G.tokenCount]; positivity
  have span : G.leaf '' Set.univ ⊆ G.reached R (4*J+1) := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨hall z, rfl⟩
  have count := Set.ncard_le_ncard span
  have inj : Function.Injective G.leaf := by
    intro a b h
    exact Sum.inr.inj (Sum.inr.inj h)
  rw [Set.ncard_image_of_injective _ inj, Set.ncard_univ, G.leafCount] at count
  have full : (1 : ℝ) ≤
      ((G.reached R (4*J+1)).ncard : ℝ) / (G.D : ℝ) ^ (3*J) := by
    apply (one_le_div (by positivity)).mpr
    exact_mod_cast count
  have cmp : (16384 : ℝ) ^ (-(2 : ℝ) * p.r) ≤ (rootFactor p.r)⁻¹ := by
    unfold rootFactor
    rw [← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) p.r])
  have hf : 0 < rootFactor p.r := by unfold rootFactor; positivity
  rw [Nat.cast_pow, mul_comm]
  apply (le_div_iff₀ (by positivity)).mp
  rw [G.relativePrice]
  apply (one_le_div hf).mp
  rw [div_eq_inv_mul, mul_add]
  apply (full.trans (G.graphBound hp hn R ht)).trans
  apply add_le_add
  · unfold rootFactor
    rw [neg_div, Real.rpow_neg (by norm_num), mul_div_assoc]
  · exact mul_le_mul_of_nonneg_right cmp (Finset.sum_nonneg fun _ _ => by positivity)

/-- What the query network tests before any subdivision or pruning. -/
def hasZero : Prop :=
  ∃ a : ∀ i, Fin (G.count i), ∑ i, G.globalX i (a i) = 0

def accessible : Prop := ∀ z : G.Leaf, ReflTransGen G.edge G.root (G.leaf z)

def edgeCount : ℕ := Nat.card {a : G.Vertex × G.Vertex // G.edge a.1 a.2}

abbrev priced (h : G.accessible) : PricedDAG G.Vertex where
  root := G.root
  edge := G.edge
  level := G.level
  rises := by
    intro x y hxy
    rw [G.edge_level hxy]
    exact Nat.lt_succ_self _
  terminal := Set.range G.leaf
  positive := by
    exact ⟨_, Set.mem_range_self ((0,0,0) : G.Leaf)⟩
  reachable := by
    rintro _ ⟨z,rfl⟩
    exact h z
  price _ y := (G.edgeCount+1) * G.weight y

-- uses: truthfulRoute
theorem unreachableReject (hp : p.Good) (h : ¬ G.accessible) : ¬ G.hasZero := by
  rintro ⟨a, ha⟩
  obtain ⟨R, ht, hr⟩ := G.truthfulRoute hp a ha
  apply h
  intro z
  have path (x) (hx : ReflTransGen R G.root x) : ReflTransGen G.edge G.root x := by
    induction hx with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (ht.1.1 _ _ e)
  exact path _ (hr z)

theorem pricedCard (h : G.accessible) : (G.priced h).arcs.card = G.edgeCount := by
  unfold PricedDAG.arcs
  rw [← Set.ncard_eq_toFinset_card, Set.ncard_univ]
  rfl

omit [NeZero J] in
-- uses: tokenCount
theorem boundedWeight (v : G.Vertex) : G.weight v ≤ G.D ^ (2*J) := by
  have hd : 1 ≤ G.D := by
    rw [G.tokenCount]
    exact Nat.one_le_pow _ _ (by decide)
  rcases v with o | g | z
  · rcases o with ⟨i,u⟩ | ⟨i,u,a,x⟩ | ⟨i,u,t⟩
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hd (Nat.sub_le _ _)
    · simp only [weight]
      split
      · exact Nat.one_le_pow _ _ hd
      · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

-- uses: truthfulRoute routePrice spanningPrice tokenCount pricedCard boundedWeight
theorem weightedSteinerGap (hp : p.Good) (h : G.accessible) :
    TreeGap (G.priced h) G.hasZero G.weight (G.D ^ (2*J)) J p.r := by
  refine ⟨?_, ?_, G.boundedWeight, ?_, ?_⟩
  · rw [G.tokenCount]
    positivity
  · intro x y _
    rw [G.pricedCard]
  · rintro ⟨a, ha⟩
    obtain ⟨R, ht, hr⟩ := G.truthfulRoute hp a ha
    refine ⟨R, ⟨ht.1.1, ht.1.2, ?_⟩, (G.routePrice R ht).le⟩
    rintro _ ⟨z,rfl⟩
    exact hr z
  · intro hn R ht
    have no : NoSelection G := fun a ha => hn ⟨a, ha⟩
    exact G.spanningPrice hp no R ⟨ht.1, ht.2.1⟩ (fun z => ht.2.2 _ (Set.mem_range_self z))

-- uses: weightedSteinerGap transferTreeGap pricedCard
theorem unitSteinerGap (hp : p.Good) (h : G.accessible) {M : ℕ}
    (label : (G.priced h).Vertex ≃ Fin M) :
    UnitGap ((G.priced h).unitInput label) G.hasZero
      ((G.edgeCount+1) * G.D ^ (2*J)) J p.r := by
  have hgap := transferTreeGap (G.priced h) label (G.weightedSteinerGap hp h)
  rw [G.pricedCard] at hgap
  exact hgap

-- uses: weightedSteinerGap subdivisionBound pricedCard leafCount tokenCount
theorem unitSteinerSize (hp : p.Good) (h : G.accessible) {M : ℕ}
    (label : (G.priced h).Vertex ≃ Fin M) :
    ((G.priced h).unitInput label).terminals.card = G.D ^ (3*J) ∧
      M ≤ 3 * Nat.card G.Vertex ^ 5 := by
  obtain ⟨hm, ht⟩ := subdivisionBound (G.priced h) label (G.weightedSteinerGap hp h)
  have inj : Function.Injective G.leaf := by
    intro a b he
    exact Sum.inr.inj (Sum.inr.inj he)
  constructor
  · rw [ht]
    change (Set.range G.leaf).ncard = _
    rw [Set.ncard_range_of_injective inj, G.leafCount]
  rw [G.pricedCard] at hm
  let n := Nat.card G.Vertex
  have hd : 0 < G.D := by rw [G.tokenCount]; positivity
  have hL : G.D ^ (2*J) ≤ n := by
    calc
      _ ≤ G.D ^ (3*J) := Nat.pow_le_pow_right hd (by omega)
      _ = Nat.card G.Leaf := G.leafCount.symm
      _ ≤ n := Nat.card_le_card_of_injective G.leaf inj
  have hn : 0 < n := (by positivity : 0 < G.D ^ (2*J)).trans_le hL
  have he : G.edgeCount ≤ n^2 := by
    unfold edgeCount
    apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    rw [Nat.card_prod, pow_two]
  have hn₅ : n ≤ n ^ 5 := by
    simpa using (Nat.pow_le_pow_right hn (show 1 ≤ 5 by decide))
  calc
    _ ≤ _ := hm
    _ ≤ n^5 + n^2 * ((n^2 + n^2) * n) :=
      Nat.add_le_add hn₅ (Nat.mul_le_mul he (Nat.mul_le_mul
        (Nat.add_le_add he (Nat.one_le_pow _ _ hn)) hL))
    _ = 3 * n ^ 5 := by ring

end SantaClaus.QueryNetwork
