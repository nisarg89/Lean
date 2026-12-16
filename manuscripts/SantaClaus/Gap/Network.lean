import SantaClaus.Gap.Charges

/-! A path representation of the trimmed rooted tree. Pruning branches that reach
no terminal preserves the numerator and can only decrease the two cost counts. -/
noncomputable section
namespace SantaClaus

structure QueryNetwork (p : CodePair) (J s P : ℕ) where
  count : Fin J → ℕ
  localX : ∀ i, Fin (count i) → LocalArray p.r s
  globalX : ∀ i, Fin (count i) → Fin P → Fin P → Symbols p.r
  u : Query p P → Fin J → Fin p.r → Symbols (s+1)
  v : Query p P → Fin J → Fin p.r → Symbols (s+1)
  first : ∀ a i t, v a i t 0 = 1
  coded : ∀ i j a b, globalX i j a b ∈ p.C
  compatible : ∀ i j a t, dotProduct (u a i t) ((localX i j t).mulVec (v a i t)) =
    bilinear (globalX i j) a t
  tag : (Fin J → Seed p.r s) → Query p P
  balanced : ∀ a b, {z | tag z = a}.ncard = {z | tag z = b}.ncard

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

structure GapPath where
  choice : ∀ i, Fin (G.count i)
  copyIdx : Fin J → Seed p.r s
  seed : Fin J → Seed p.r s
  digits : Fin J → Seed p.r s
  claim : Fin J → Symbols p.r
  allowed : ∀ i, claim i ∈ p.W
  consistent : ∑ i, claim i = 0

def pathState (a : GapPath G) (k : ℕ) :=
  fun i : Fin J => if i.val < k then
    some (a.copyIdx i, a.seed i, recordY (G.localX i (a.choice i)) (a.seed i)) else none

def pathTerminal (a : GapPath G) :=
  (a.digits, a.copyIdx, fun i => projectRecord (G.u (G.tag a.digits) i)
    (G.v (G.tag a.digits) i) (a.claim i) (a.seed i)
    (recordY (G.localX i (a.choice i)) (a.seed i)))

/-- No state in the tree has two distinct choice histories. -/
def UniqueHistory (T : Set (GapPath G)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ k : ℕ, pathState G a k = pathState G b k →
    ∀ i : Fin J, i.val < k → a.choice i = b.choice i

def stageCount (T : Set (GapPath G)) (i : Fin J) : ℕ :=
  ((fun a => (pathState G a i.val, a.copyIdx i, a.choice i)) '' T).ncard

def NoSelection : Prop :=
  ∀ a : ∀ i, Fin (G.count i), (∑ i, G.globalX i (a i)) ≠ 0

/-- Pick one complete path per distinct value of an observed vertex label. -/
private theorem representatives {α β : Type} [Finite β] (f : α → β) (T : Set α) :
    ∃ g : Fin (f '' T).ncard → α, (∀ j, g j ∈ T) ∧
      ∀ a ∈ T, ∃ j, f (g j) = f a := by
  classical
  let e : ↥(f '' T) ≃ Fin (f '' T).ncard :=
    (Finite.equivFin _).trans (finCongr (Nat.card_coe_set_eq _))
  choose v hv he using (fun y : ↥(f '' T) => show ∃ a ∈ T, f a = y.val from y.property)
  refine ⟨fun j => v (e.symm j), fun j => hv _, ?_⟩
  intro a ha
  let z : ↥(f '' T) := ⟨f a, Set.mem_image_of_mem f ha⟩
  exact ⟨e z, (he _).trans (congrArg Subtype.val (e.symm_apply_apply z))⟩

/-- A balanced map pulls a small set of queries back to the same fraction of the tags. -/
private theorem balancedBound {α β γ : Type} [Finite α] [Finite β] [Finite γ] [Nonempty β]
    (f : α → β) (e : γ ≃ α)
    (h : ∀ a b, {x | f x = a}.ncard = {x | f x = b}.ncard)
    (S : Set β) (U : Set γ) (hU : ∀ z ∈ U, f (e z) ∈ S) (b : ℝ)
    (hs : (S.ncard : ℝ) ≤ b * Nat.card β) : (U.ncard : ℝ) ≤ b * Nat.card α := by
  classical
  let := Fintype.ofFinite β
  let m := {x | f x = Classical.arbitrary β}.ncard
  have htotal : Nat.card α = Nat.card β * m := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    have he (a : β) : Nat.card {x // f x = a} = m :=
      (Nat.card_coe_set_eq {x | f x = a}).trans (h _ _)
    simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hcount : U.ncard ≤ S.ncard * m := by
    have hc : e '' U ⊆ ⋃ a : S, {x | f x = a.val} := by
      rintro _ ⟨z,hz,rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨f (e z), hU z hz⟩, rfl⟩
    have hl := (Set.ncard_le_ncard hc).trans (Set.ncard_iUnion_le_of_fintype _)
    rw [Set.ncard_image_of_injective _ e.injective] at hl
    apply hl.trans_eq
    rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
    exact (Finset.sum_congr rfl (fun a _ => h a.val (Classical.arbitrary β))).trans
      (by simp [m])
  rw [htotal, Nat.cast_mul, ← mul_assoc]
  apply (Nat.cast_le.mpr hcount).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

private def arrays (a : GapPath G) := ∑ i, G.globalX i (a.choice i)

private def answer (a : GapPath G) (q : Query p P) (i : Fin J) :=
  bilinear (G.globalX i (a.choice i)) q

private theorem sumAnswers (a : GapPath G) (q : Query p P) :
    bilinear (arrays G a) q = ∑ i, answer G a q i := by
  funext t
  simp only [answer, arrays, bilinear, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem answerAllowed (hp : p.Good) (a : GapPath G) (q : Query p P) (i : Fin J) :
    answer G a q i ∈ p.W := by
  have eq : answer G a q i = ∑ j, ∑ k,
      (q.1 j).val * G.globalX i (a.choice i) j k * (q.2 k).val := by
    funext t
    simp only [answer, bilinear, Finset.sum_apply, Pi.mul_apply]
  rw [eq]
  apply hp.2.2.2.1
  rw [pow_succ, pow_succ, pow_one]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (q.1 j).property (G.coded i _ j k))
    (q.2 k).property

private theorem prefix_eq {T : Set (GapPath G)} (ht : UniqueHistory G T)
    {a b : GapPath G} (ha : a ∈ T) (hb : b ∈ T) {k : ℕ}
    (h : pathState G a k = pathState G b k) (i : Fin J) (hi : i.val < k) :
    a.choice i = b.choice i ∧ a.copyIdx i = b.copyIdx i ∧ a.seed i = b.seed i := by
  have e := congrFun h i
  simp only [pathState, ite_eq_left hi, Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨ht a ha b hb k h i hi, e.1, e.2.1⟩

-- uses: queryTest projection
theorem pathCharges (hp : p.Good) (hn : NoSelection G) (T : Set (GapPath G))
    (ht : UniqueHistory G T) :
    ∃ A : TreeCharges J (Nat.card (Seed p.r s)) p.r, A.u = stageCount G T ∧
      A.finCount = ((fun a => pathState G a J) '' T).ncard ∧
      A.reached.card = (pathTerminal G '' T).ncard := by
  classical
  let _ : Finite (Seed p.r s) := inferInstance
  let D := Nat.card (Seed p.r s)
  let E : Seed p.r s ≃ Fin D := Finite.equivFin _
  let V : (Fin J → Seed p.r s) ≃ Tag J D := Equiv.arrowCongr (Equiv.refl _) E
  let L := Equiv.prodCongr V (Equiv.prodCongr V V)
  let target := L '' (pathTerminal G '' T)
  let q (t : Tag J D) := G.tag (V.symm t)
  let localOut (a : GapPath G) (t : Tag J D) (i : Fin J) (c : Symbols p.r) (z : Seed p.r s) :=
    projectRecord (G.u (q t) i) (G.v (q t) i) c z (recordY (G.localX i (a.choice i)) z)
  let output (a : GapPath G) (t : Tag J D) (i : Fin J) :=
    E (localOut a t i (answer G a (q t) i) (a.seed i))
  have outEq (a b : GapPath G) (i : Fin J) (hc : b.choice i = a.choice i)
      (hz : b.seed i = a.seed i) (ha : a.claim i = answer G a (G.tag a.digits) i) :
      (L (pathTerminal G a)).2.2 i = output b (V a.digits) i := by
    change E (projectRecord _ _ (a.claim i) _ _) = _
    simp only [output, q, V.symm_apply_apply, localOut, answer, hc, hz, ha]
    rfl
  -- Each final state and each stage choice vertex has a representative complete history.
  obtain ⟨F,hF,eF⟩ := representatives (fun a => pathState G a J) T
  choose R hR eR using (fun i : Fin J => representatives
    (fun a => (pathState G a i.val, a.copyIdx i, a.choice i)) T)
  let truth := fun j (t : Tag J D) =>
    if bilinear (arrays G (F j)) (q t) = 0 then
      some (t, V (F j).copyIdx, output (F j) t) else none
  let ranges (i : Fin J) (j : Fin (stageCount G T i)) (t : Tag J D) (c : Symbols p.r) :=
    if c ∈ p.W ∧ c ≠ answer G (R i j) (q t) i then
      (Set.Finite.toFinset (Set.toFinite (E '' Set.range (localOut (R i j) t i c))))
    else ∅
  refine ⟨⟨stageCount G T, _, (Set.toFinite target).toFinset, truth,
    fun i j t => (V (R i j).copyIdx, output (R i j) t), ranges, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro j
    have coded : ∀ x y, arrays G (F j) x y ∈ p.C := by
      intro x y
      simp only [arrays, Finset.sum_apply]
      exact p.C.sum_mem fun i _ => G.coded i _ x y
    have bound := queryTest p hp P (arrays G (F j)) coded (hn (F j).choice)
    have e := balancedBound G.tag V.symm G.balanced _
      {t | truth j t ≠ none} (by
        intro t ht
        change bilinear (arrays G (F j)) (q t) = 0
        by_contra h
        exact ht (ite_eq_right h)) _ bound
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow] at e
    exact e
  · intro i j t c
    dsimp only [ranges]
    split
    · next hc =>
      have h := (projection p hp s (G.localX i ((R i j).choice i)) (G.u (q t) i)
        (G.v (q t) i) (G.first (q t) i) _ (answerAllowed G hp (R i j) (q t) i)
        (fun k => (G.compatible i _ (q t) k).symm)).2 c hc.1 hc.2
      rw [← Set.ncard_eq_toFinset_card, Set.ncard_image_of_injective _ E.injective]
      exact h
    · simp
  · intro z hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hz
    by_cases htall : ∀ i, a.claim i = answer G a (G.tag a.digits) i
    · left
      obtain ⟨j, hj⟩ := eF a ha
      have e (i : Fin J) := prefix_eq G ht (hF j) ha hj i i.isLt
      have ok : bilinear (arrays G (F j)) (q (V a.digits)) = 0 := by
        rw [sumAnswers, ← a.consistent]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [htall i]
        simp only [q, V.symm_apply_apply, answer, (e i).1]
      refine ⟨j, ?_⟩
      change truth j (V a.digits) = some (L (pathTerminal G a))
      rw [show truth j (V a.digits) =
        some (V a.digits, V (F j).copyIdx, output (F j) (V a.digits)) from ite_eq_left ok]
      refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
      · exact congrArg V (funext fun i => (e i).2.1)
      · exact funext fun i => (outEq a (F j) i (e i).1 (e i).2.2 (htall i)).symm
    · right
      push Not at htall
      obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min
        {i | a.claim i ≠ answer G a (G.tag a.digits) i} htall
      obtain ⟨j,hj⟩ := eR i a ha
      obtain ⟨hprior,hidx,hchoice⟩ := And.intro (Prod.mk.inj hj).1
        (Prod.mk.inj (Prod.mk.inj hj).2)
      have e (k : Fin J) (hk : k < i) := prefix_eq G ht (hR i j) ha hprior k hk
      refine ⟨i,j,a.claim i,?_,?_,?_⟩
      · have hc : a.claim i ∈ p.W ∧ a.claim i ≠ answer G (R i j) (q (V a.digits)) i := by
          refine ⟨a.allowed i,?_⟩
          simp only [answer, q, V.symm_apply_apply, hchoice]
          exact hi
        change (L (pathTerminal G a)).2.2 i ∈ ranges i j (V a.digits) (a.claim i)
        simp only [ranges, ite_eq_left hc, Set.Finite.mem_toFinset]
        refine ⟨_, ⟨a.seed i,rfl⟩,?_⟩
        simp only [localOut, q, V.symm_apply_apply, hchoice]
        rfl
      · intro k hk
        rcases hk.eq_or_lt with rfl | hk'
        · exact congrArg E hidx.symm
        · exact congrArg E (e k hk').2.1.symm
      · intro k hk
        exact outEq a (R i j) k (e k hk).1 (e k hk).2.2
          (Classical.byContradiction fun h => hmin k h hk)
  · exact (Set.ncard_eq_toFinset_card target).symm.trans
      (Set.ncard_image_of_injective _ L.injective)

-- uses: pathCharges terminalCount
theorem rootedTreeBound (hp : p.Good) (hn : NoSelection G) (T : Set (GapPath G))
    (ht : UniqueHistory G T) :
    let D : ℝ := Nat.card (Seed p.r s)
    ((pathTerminal G '' T).ncard : ℝ) / D ^ (3*J) ≤
      (16384 : ℝ) ^ (-(p.r : ℝ) / 32) * ((fun a => pathState G a J) '' T).ncard / D ^ (2*J) +
      (16384 : ℝ) ^ (-(2 : ℝ) * p.r) *
        ∑ i : Fin J, (stageCount G T i : ℝ) / D ^ (2*i.val+1) := by
  obtain ⟨A,hu,hf,hr⟩ := pathCharges G hp hn T ht
  have h := terminalCount A Nat.card_pos
  rw [hu, hf, hr] at h
  exact h

end SantaClaus
