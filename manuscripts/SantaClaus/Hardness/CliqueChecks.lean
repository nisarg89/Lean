import Algorithms.SC.Sources
import SantaClaus.Hardness.Equality

/-! Clique with position domains. Diagonal block pairs check single blocks.
Off-diagonal pairs check all edges between and within the two blocks. -/
noncomputable section
namespace SantaClaus

structure CliqueRules (k V : ℕ) where
  allow : Fin k → Fin V → Prop
  edge : Fin V → Fin V → Prop

def ordinaryRules (g : CliqueInput) : CliqueRules g.k g.V where
  allow _ _ := True
  edge i j := i < j → g.edge i j = true

def rowRules (k : ℕ) (e : Fin (k*k) → Fin (k*k) → Bool) : CliqueRules k (k*k) where
  allow i x := x.val / k = i.val
  edge x y := e x y = true

variable {k V t : ℕ} (R : CliqueRules k V)

def CliqueRules.validOn (S : Finset (Fin k)) (f : Fin k → Fin V) : Prop :=
  (∀ i ∈ S, R.allow i (f i)) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i ≠ f j ∧ R.edge (f i) (f j)

def CliqueRules.feasible : Prop := ∃ f, R.validOn Finset.univ f

def vertexLabel (x : Fin V) (j : Fin V.size) : Bool := x.val.testBit j.val

abbrev BlockPair (t : ℕ) := {p : Fin t × Fin t // p.1 ≤ p.2}

def blockIndices (n t : ℕ) (i : Fin t) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.val % t = i.val

def pairedBlock (k : ℕ) (p : BlockPair t) : Finset (Fin k) :=
  blockIndices k t p.val.1 ∪ blockIndices k t p.val.2

variable (order : Fin (Fintype.card (BlockPair t)) ≃ BlockPair t)

def CliqueRules.groups : LocalChecks (Fin k × Fin V.size) (Fintype.card (BlockPair t)) where
  support j := pairedBlock k (order j) ×ˢ Finset.univ
  accept j a := ∃ f, R.validOn (pairedBlock k (order j)) f ∧
    ∀ i ∈ pairedBlock k (order j), ∀ b, a (i,b) = vertexLabel (f i) b
  locality := by
    intro j a b hab
    have he (i : Fin k) (hi : i ∈ pairedBlock k (order j)) (l : Fin V.size) :
        a (i,l) = b (i,l) := hab (i,l) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
    constructor
    · rintro ⟨f, hf, h⟩
      exact ⟨f, hf, fun i hi l => (he i hi l).symm.trans (h i hi l)⟩
    · rintro ⟨f, hf, h⟩
      exact ⟨f, hf, fun i hi l => (he i hi l).trans (h i hi l)⟩

-- uses:
theorem ordinaryRules_iff (g : CliqueInput) : (ordinaryRules g).feasible ↔ IsCliqueYes g := by
  constructor
  · rintro ⟨f, _, h⟩
    have hf : Function.Injective f := by
      intro i j he
      by_contra hn
      exact (h i (Finset.mem_univ _) j (Finset.mem_univ _) hn).1 he
    refine ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf]; simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (h i hi j hj (fun e => hxy.ne (congrArg f e))).2 hxy
  · rintro ⟨S, hc, h⟩
    let e := (Finset.equivFinOfCardEq hc).symm
    refine ⟨fun i => (e i).val, fun _ _ => trivial, ?_⟩
    intro i _ j _ hij
    exact ⟨fun he => hij (e.injective (Subtype.ext he)), h _ (e i).property _ (e j).property⟩

-- uses:
theorem rowRules_iff (n : ℕ) (e : Fin (n*n) → Fin (n*n) → Bool) :
    (rowRules n e).feasible ↔ (Source.grid n e).yes := by
  constructor
  · rintro ⟨f, h, he⟩
    exact ⟨f, fun i => h i (Finset.mem_univ _),
      fun i j hij => (he i (Finset.mem_univ _) j (Finset.mem_univ _) hij).2⟩
  · rintro ⟨f, h, he⟩
    refine ⟨f, fun i _ => h i, ?_⟩
    intro i _ j _ hij
    refine ⟨?_, he i j hij⟩
    intro hxy
    apply hij
    apply Fin.ext
    rw [← h i, ← h j, hxy]

-- uses:
theorem vertexLabel_injective : Function.Injective (vertexLabel (V := V)) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < V.size
  · exact congrFun h ⟨i,hi⟩
  · have hv := Nat.size_le.mp (Nat.le_of_not_lt hi)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans hv),
      Nat.testBit_eq_false_of_lt (y.isLt.trans hv)]

-- uses:
theorem blockIndices_card (n t : ℕ) (i : Fin t) :
    (blockIndices n t i).card ≤ n / t + 1 := by
  let f : (blockIndices n t i) → Fin (n / t + 1) := fun j =>
    ⟨j.val.val/t, Nat.lt_succ_of_le (Nat.div_le_div_right j.val.isLt.le)⟩
  have h (j : blockIndices n t i) : j.val.val = i.val + t*(f j).val := by
    have he := (Finset.mem_filter.mp j.property).2
    change j.val.val % t = i.val at he
    simpa only [he, f] using (Nat.mod_add_div j.val.val t).symm
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    rw [h i, h j, hij]
  simpa using Fintype.card_le_of_injective f hinj

-- uses:
theorem blockPair_count (ht : 1 ≤ t) :
    1 ≤ Fintype.card (BlockPair t) ∧ Fintype.card (BlockPair t) ≤ t^2 := by
  constructor
  · let i : Fin t := ⟨0,ht⟩
    exact Fintype.card_pos_iff.mpr ⟨⟨(i,i), le_rfl⟩⟩
  · apply le_trans (Fintype.card_subtype_le _)
    simp [pow_two]

-- uses:
theorem pairedBlock_covers (ht : 1 ≤ t) (i j : Fin k) :
    ∃ l, i ∈ pairedBlock k (order l) ∧ j ∈ pairedBlock k (order l) := by
  let a : Fin t := ⟨i.val % t, Nat.mod_lt _ ht⟩
  let b : Fin t := ⟨j.val % t, Nat.mod_lt _ ht⟩
  have hi : i ∈ blockIndices k t a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hj : j ∈ blockIndices k t b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rcases le_total a b with h | h
  · obtain ⟨l, hl⟩ := order.surjective ⟨(a,b), h⟩
    refine ⟨l, ?_⟩
    rw [hl]
    exact ⟨Finset.mem_union_left _ hi, Finset.mem_union_right _ hj⟩
  · obtain ⟨l, hl⟩ := order.surjective ⟨(b,a), h⟩
    refine ⟨l, ?_⟩
    rw [hl]
    exact ⟨Finset.mem_union_right _ hi, Finset.mem_union_left _ hj⟩

-- uses: vertexLabel_injective pairedBlock_covers
theorem CliqueRules.groups_iff (ht : 1 ≤ t) : (R.groups order).sat ↔ R.feasible := by
  constructor
  · rintro ⟨a, ha⟩
    have hlocal (l : Fin (Fintype.card (BlockPair t))) :
        ∃ f, R.validOn (pairedBlock k (order l)) f ∧
          ∀ i ∈ pairedBlock k (order l), ∀ b, a (i,b) = vertexLabel (f i) b :=
      ha l
    choose f hf using hlocal
    have cover (i : Fin k) : ∃ l, i ∈ pairedBlock k (order l) := by
      obtain ⟨l, hl, _⟩ := pairedBlock_covers order ht i i
      exact ⟨l, hl⟩
    choose group hgroup using cover
    let g := fun i => f (group i) i
    have same (l : Fin (Fintype.card (BlockPair t))) (i : Fin k)
        (hi : i ∈ pairedBlock k (order l)) : g i = f l i := by
      apply vertexLabel_injective
      funext b
      exact ((hf (group i)).2 i (hgroup i) b).symm.trans ((hf l).2 i hi b)
    refine ⟨g, fun i _ => (hf (group i)).1.1 i (hgroup i), ?_⟩
    intro i _ j _ hij
    obtain ⟨l, hi, hj⟩ := pairedBlock_covers order ht i j
    rw [same l i hi, same l j hj]
    exact (hf l).1.2 i hi j hj hij
  · rintro ⟨f, hdom, hedges⟩
    refine ⟨fun p => vertexLabel (f p.1) p.2, fun _ => ⟨f, ?_, fun _ _ _ => rfl⟩⟩
    exact ⟨fun i _ => hdom i (Finset.mem_univ _),
      fun i _ j _ => hedges i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

-- uses: blockIndices_card
theorem CliqueRules.groups_size (ht : 1 ≤ t) (htk : t ≤ k) {H : ℕ}
    (hb : 8*k*V.size ≤ H*t) (l : Fin (Fintype.card (BlockPair t))) :
    2 * ((R.groups order).support l).card ≤ H := by
  have hc : (pairedBlock k (order l)).card ≤ 2 * (k/t+1) := by
    apply (Finset.card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (blockIndices_card _ _ _) (blockIndices_card _ _ _)
  change 2 * (pairedBlock k (order l) ×ˢ (Finset.univ : Finset (Fin V.size))).card ≤ H
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right V.size hc)).trans
  apply Nat.le_of_mul_le_mul_right (c := t) _ ht
  have h : (k/t+1)*t ≤ 2*k := by
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self k t
    omega
  calc
    _ = 4*((k/t+1)*t)*V.size := by ring
    _ ≤ 4*(2*k)*V.size := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = 8*k*V.size := by ring
    _ ≤ _ := hb

end SantaClaus
