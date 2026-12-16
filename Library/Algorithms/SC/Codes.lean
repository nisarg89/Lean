import Algorithms.SC.Bit

/-! Multiplicative code pairs and the information-set test. -/
noncomputable section
namespace SantaClaus

abbrev CodeField := GaloisField 2 14
abbrev Symbols (r : ℕ) := Fin r → CodeField

structure CodePair where
  r : ℕ
  k : ℕ
  l : ℕ
  left : Fin k → Symbols r
  right : Fin l → Symbols r

def CodePair.C (p : CodePair) := Submodule.span CodeField (Set.range p.left)
def CodePair.W (p : CodePair) := Submodule.span CodeField (Set.range p.right)

def CodePair.Good (p : CodePair) : Prop :=
  LinearIndependent CodeField p.left ∧ LinearIndependent CodeField p.right ∧
  p.r ≤ 16 * p.k ∧ p.C ^ 3 ≤ p.W ∧
  ∀ w ∈ p.W, w ≠ 0 → 3 * p.r ≤ 4 * (Function.support w).ncard

def codeBits (e : CodeField ≃ Fin 16384) (p : CodePair) : Word :=
  let row := fun w : Symbols p.r => tab fun i => natBits (e (w i)).val
  pack [natBits p.r, natBits p.k, natBits p.l, tab (row ∘ p.left), tab (row ∘ p.right)]

/-- The successive tower levels. A single machine must compute both bases at each level. -/
def towerLength (j : ℕ) : ℕ := 16256 * 128 ^ j

abbrev Query (p : CodePair) (P : ℕ) := (Fin P → ↥p.C) × (Fin P → ↥p.C)

def bilinear {p : CodePair} {P : ℕ} (X : Fin P → Fin P → Symbols p.r)
    (a : Query p P) : Symbols p.r :=
  fun t => ∑ i, ∑ j, (a.1 i).val t * X i j t * (a.2 j).val t

private theorem supportWeight (p : CodePair) (hp : p.Good) (x : Symbols p.r)
    (hx : x ∈ p.C) (hne : x ≠ 0) :
    3 * p.r ≤ 4 * (Function.support x).ncard := by
  have hm : x ^ 3 ∈ p.W := by
    apply hp.2.2.2.1
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hx hx) hx
  have hs : Function.support (x ^ 3) = Function.support x := by
    ext t
    simp [Function.mem_support]
  rw [← hs]
  apply hp.2.2.2.2 _ hm
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
  exact Function.ne_iff.mpr ⟨t, by simpa using pow_ne_zero 3 (show x t ≠ 0 from ht)⟩

/-- Evaluate on a basis of the dual chosen inside the support. The construction
follows TauCeti's `exists_isInformationSet` with the support restriction built in. -/
private theorem infoPositions (p : CodePair) (hp : p.Good) (x : Symbols p.r)
    (hx : x ∈ p.C) (hne : x ≠ 0) :
    ∃ s : Set (Fin p.r), s ⊆ Function.support x ∧ s.ncard = p.k ∧
      Function.Injective (fun y : ↥p.C => fun i : s => y.val i) := by
  classical
  let v : Fin p.r → Module.Dual CodeField p.C := fun i =>
    (LinearMap.proj (φ := fun _ : Fin p.r => CodeField) (R := CodeField) i).comp p.C.subtype
  have hv : Submodule.span CodeField (v '' Function.support x) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro y hy
    by_contra! h
    have c : Function.support y.val ⊆ (Function.support x)ᶜ := by
      intro i hi hix
      exact hi (h (v i) (Set.mem_image_of_mem v hix))
    have ex := supportWeight p hp x hx hne
    have ey := supportWeight p hp y.val y.property (fun h0 => hy (Subtype.ext h0))
    have es := Set.ncard_le_ncard c
    have ek := Set.ncard_add_ncard_compl (Function.support x)
    rw [Nat.card_fin] at ek
    obtain ⟨i, _⟩ := Function.ne_iff.mp hne
    have := i.isLt
    omega
  obtain ⟨s, hs, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty CodeField v) (Set.empty_subset (Function.support x))
  have htop : ⊤ ≤ Submodule.span CodeField (Set.range fun t : s => v t) := by
    rw [← Set.image_eq_range, ← hv]
    exact Submodule.span_le.mpr hspan
  let b : Module.Basis s CodeField (Module.Dual CodeField p.C) := Module.Basis.mk hli htop
  let e := (Module.evalEquiv CodeField p.C).trans b.dualBasis.equivFun
  refine ⟨s, hs, ?_, ?_⟩
  · have hd := e.finrank_eq
    rw [Module.finrank_pi] at hd
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← hd]
    exact (finrank_span_eq_card hp.1).trans (Fintype.card_fin p.k)
  · intro y z h
    apply e.injective
    funext i
    simp only [e, LinearEquiv.trans_apply, Module.Basis.dualBasis_equivFun,
      Module.evalEquiv_apply, Module.Dual.eval_apply]
    have hb : b i = v i := Module.Basis.mk_apply hli htop i
    rw [hb]
    exact congrFun h i

private abbrev SymbolQuery (P : ℕ) := Symbols P × Symbols P

private def vanishing {P : ℕ} (M : Matrix (Fin P) (Fin P) CodeField) : Set (SymbolQuery P) :=
  {a | dotProduct a.1 (M.mulVec a.2) = 0}

private theorem countSymbol {P : ℕ} (M : Matrix (Fin P) (Fin P) CodeField)
    (i j : Fin P) (hn : M i j ≠ 0) :
    ((vanishing M).ncard : ℝ) ≤ (16384 : ℝ) ^ (-(1/2 : ℝ)) * Nat.card (SymbolQuery P) := by
  classical
  let pivot := Pi.single (M := fun _ : Fin P => CodeField)
  let A : Set (SymbolQuery P) := {a | M.mulVec a.2 i = 0}
  let B : Set (SymbolQuery P) := {a | M.mulVec a.2 i ≠ 0 ∧ dotProduct a.1 (M.mulVec a.2) = 0}
  have hq : Nat.card CodeField = 16384 := GaloisField.card 2 14 (by decide)
  -- Adding a free scalar to the pivot column reveals it in the i-th row.
  have hA : A.ncard * 16384 ≤ Nat.card (SymbolQuery P) := by
    rw [← hq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    apply Nat.card_le_card_of_injective
      (fun z : A × CodeField => (z.1.val.1, z.1.val.2 + pivot j z.2))
    rintro ⟨⟨⟨x,y⟩,hy⟩,u⟩ ⟨⟨⟨x',y'⟩,hy'⟩,u'⟩ h
    change M i ⬝ᵥ y = 0 at hy
    change M i ⬝ᵥ y' = 0 at hy'
    change (x, y + pivot j u) = (x', y' + pivot j u') at h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    dsimp only [pivot] at he
    have hm := congrArg (dotProduct (M i)) he
    rw [dotProduct_add, dotProduct_add, hy, hy', dotProduct_single, dotProduct_single,
      zero_add, zero_add] at hm
    obtain rfl := mul_left_cancel₀ hn hm
    obtain rfl := add_right_cancel he
    rfl
  -- Otherwise shifting the pivot row reveals the scalar in the bilinear output.
  have hB : B.ncard * 16384 ≤ Nat.card (SymbolQuery P) := by
    rw [← hq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
    apply Nat.card_le_card_of_injective
      (fun z : B × CodeField => (z.1.val.1 + pivot i z.2, z.1.val.2))
    rintro ⟨⟨⟨x,y⟩,hx⟩,u⟩ ⟨⟨⟨x',y'⟩,hx'⟩,u'⟩ h
    change (x + pivot i u, y) = (x' + pivot i u', y') at h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    change M.mulVec y i ≠ 0 ∧ dotProduct x (M.mulVec y) = 0 at hx
    change M.mulVec y i ≠ 0 ∧ dotProduct x' (M.mulVec y) = 0 at hx'
    dsimp only [pivot] at he
    have hm := congrArg (fun z => dotProduct z (M.mulVec y)) he
    rw [add_dotProduct, add_dotProduct, hx.2, hx'.2, single_dotProduct, single_dotProduct,
      zero_add, zero_add] at hm
    obtain rfl := mul_right_cancel₀ hx.1 hm
    obtain rfl := add_right_cancel he
    rfl
  have hc : vanishing M ⊆ A ∪ B := by
    intro z hz
    exact (eq_or_ne (M.mulVec z.2 i) 0).imp id (fun h => ⟨h,hz⟩)
  have e := (Set.ncard_le_ncard hc).trans (Set.ncard_union_le A B)
  have hs : Real.sqrt 16384 = 128 := by norm_num
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, hs, inv_mul_eq_div]
  apply (le_div_iff₀ (by norm_num)).mpr
  exact_mod_cast (show (vanishing M).ncard * 128 ≤ Nat.card (SymbolQuery P) by omega)

/-- X is the sum of the chosen global arrays. Uniform queries are counted exactly. -/
theorem queryTest (p : CodePair) (hp : p.Good) (P : ℕ)
    (X : Fin P → Fin P → Symbols p.r) (h : ∀ i j, X i j ∈ p.C) (hne : X ≠ 0) :
    (({a : Query p P | bilinear X a = 0} : Set (Query p P)).ncard : ℝ) ≤
      (16384 : ℝ) ^ (-(p.r : ℝ) / 32) * Nat.card (Query p P) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  obtain ⟨s, hs, hk, hinj⟩ := infoPositions p hp (X i j) (h i j) hj
  have hk' : Fintype.card s = p.k := by
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hk
  let M (t : s) : Matrix (Fin P) (Fin P) CodeField := Matrix.of (fun a b => X a b t)
  let Q := {a : Query p P | bilinear X a = 0}
  let eval (a : Query p P) (t : s) : SymbolQuery P :=
    (fun k => (a.1 k).val t, fun k => (a.2 k).val t)
  have hev (a : Q) (t : s) : eval a t ∈ vanishing (M t) := by
    change dotProduct (eval a t).1 ((M t).mulVec (eval a t).2) = 0
    have eq : bilinear X a.val t = 0 := congrFun a.property t
    simpa only [bilinear, dotProduct, Matrix.mulVec, Matrix.of_apply, M, eval,
      Finset.mul_sum, mul_assoc] using eq
  have e : Q.ncard ≤ Nat.card (∀ t : s, ↥(vanishing (M t))) := by
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_le_card_of_injective (fun a : Q => fun t => ⟨eval a t, hev a t⟩)
    intro a b hab
    have hh (t : s) : eval a t = eval b t := congrArg Subtype.val (congrFun hab t)
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext k
      exact hinj (funext fun t => congrFun (congrArg Prod.fst (hh t)) k)
    · funext k
      exact hinj (funext fun t => congrFun (congrArg Prod.snd (hh t)) k)
  have hc : Nat.card (Query p P) = Nat.card (SymbolQuery P) ^ p.k := by
    have hdim : Module.finrank CodeField p.C = p.k :=
      (finrank_span_eq_card hp.1).trans (Fintype.card_fin p.k)
    unfold Query SymbolQuery Symbols
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
      Module.natCard_eq_pow_finrank (K := CodeField) (V := ↥p.C), hdim, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm p.k]
  apply (Nat.cast_le.mpr e).trans
  rw [Nat.card_pi, Nat.cast_prod, hc, Nat.cast_pow]
  calc
    _ ≤ ∏ _ : s, ((16384 : ℝ) ^ (-(1/2 : ℝ)) * Nat.card (SymbolQuery P)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro t _
      rw [Nat.card_coe_set_eq]
      exact countSymbol (M t) i j (hs t.property)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, hk', mul_pow,
        ← Real.rpow_mul_natCast (by norm_num)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hr : (p.r : ℝ) ≤ 16 * p.k := by exact_mod_cast hp.2.2.1
      linarith

end SantaClaus
