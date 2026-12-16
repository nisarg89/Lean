import Algorithms.SC.Output
import FairDivision.SC.Model

/-! Proposition 2. The sampler returns both requests and a partial allocation. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

abbrev Requested (I : Inst) := Fin I.n → Finset (Fin I.m)

/-- Explicit support lists allow repeated bundles. Their masses are added. -/
structure RequestLaw (I : Inst) where
  rows : Fin I.n → List (Finset (Fin I.m) × ℚ)
  pos : ∀ i, ∀ x ∈ rows i, 0 ≤ x.2
  total : ∀ i, ((rows i).map Prod.snd).sum = 1

def RequestLaw.prob {I : Inst} (D : RequestLaw I) (i : Fin I.n)
    (P : Finset (Fin I.m) → Prop) : ℚ := by
  classical
  exact ((D.rows i).map fun x => if P x.1 then x.2 else 0).sum

def RequestLaw.fits {I : Inst} (D : RequestLaw I) : Prop :=
  ∀ g : Fin I.m, (∑ i, D.prob i (g ∈ ·)) ≤ 1

def bundleBits {m : ℕ} (B : Finset (Fin m)) : Word :=
  List.ofFn fun g : Fin m => decide (g ∈ B)

def requestLawBits (I : Inst) (D : RequestLaw I) : Word :=
  pack [encode I, tab fun i => pack ((D.rows i).map fun x => pack [bundleBits x.1, ratBits x.2])]

def received (I : Inst) (a : Alloc I) (i : Fin I.n) : Finset (Fin I.m) :=
  Finset.univ.filter fun g => a g = some i

def requestEvent (M : RandomMachine) (I : Inst) (D : RequestLaw I)
    (P : Requested I → Alloc I → Prop) : ℝ :=
  Mass M (requestLawBits I D) fun w => ∃ (B : Requested I) (a : Alloc I),
    w = pack [tab (fun i => bundleBits (B i)), out I a] ∧ (∀ i, received I a i ⊆ B i) ∧ P B a

/-- The conditional identities are multiplied through by the request probability. -/
def ReflectsRequests (M : RandomMachine) (I : Inst) (D : RequestLaw I) : Prop :=
  (∀ B : Requested I, requestEvent M I D (fun R _ => R = B) =
    ∏ i, (D.prob i (· = B i) : ℝ)) ∧
  ∀ i B, 0 < D.prob i (· = B) → ∀ S : Finset (Fin I.m), S ⊆ B →
    requestEvent M I D (fun R a => R i = B ∧ received I a i = S) =
    requestEvent M I D (fun R a => R i = B ∧ received I a i = B \ S)

def EfficientReflection (M : RandomMachine) : Prop :=
  ∃ C d : ℕ, ∀ I (D : RequestLaw I), D.fits →
    MeanTime M (requestLawBits I D) ≤ (C : ℝ≥0∞) * ((requestLawBits I D).length + 1 : ℝ≥0∞)^d ∧
    ReflectsRequests M I D

theorem requestRowTotal {I : Inst} (D : RequestLaw I) (i : Fin I.n) :
    (∑ B : Finset (Fin I.m), (D.prob i (· = B) : ℝ)) = 1 := by
  classical
  have hsum (l : List (Finset (Fin I.m) × ℚ)) :
      (∑ B : Finset (Fin I.m), (l.map fun x => if x.1 = B then x.2 else 0).sum) =
        (l.map Prod.snd).sum := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      rw [ih]
      simp
  have h : (∑ B : Finset (Fin I.m), D.prob i (· = B)) = 1 := by
    unfold RequestLaw.prob
    convert (hsum (D.rows i)).trans (D.total i) using 1
    congr! 8
  exact_mod_cast h

-- uses: requestRowTotal
theorem requestMarginal {I : Inst} (D : RequestLaw I) (i : Fin I.n) (B : Finset (Fin I.m)) :
    (∑ R : Requested I, if R i = B then ∏ j, (D.prob j (· = R j) : ℝ) else 0) =
      (D.prob i (· = B) : ℝ) := by
  let f := fun j S => if j = i then (if S = B then (D.prob j (· = S) : ℝ) else 0)
    else (D.prob j (· = S) : ℝ)
  calc
    _ = ∑ R : Requested I, ∏ j, f j (R j) := by
      apply Finset.sum_congr rfl
      intro R _
      by_cases h : R i = B
      · simp only [h, ↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · simp [f, hj, h]
        · simp [f, hj]
      · simp only [h, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, h])).symm
    _ = ∏ j, ∑ S, f j S := (Fintype.prod_sum (κ := fun _ => Finset (Fin I.m)) f).symm
    _ = ∏ j, if j = i then (D.prob j (· = B) : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [f, hj]
      · simp [f, hj, requestRowTotal]
    _ = _ := by simp

-- uses: natBits_injective tab_injective pack_injective
theorem requestEncoding_injective {I : Inst} {R S : Requested I} {a b : Alloc I}
    (e : pack [tab (fun i => bundleBits (R i)), out I a] =
      pack [tab (fun i => bundleBits (S i)), out I b]) : R = S ∧ a = b := by
  obtain ⟨he, ht⟩ := List.cons.inj (pack_injective e)
  have hout := (List.cons.inj ht).1
  constructor
  · funext i
    ext g
    have hg := congrFun (List.ofFn_injective (congrFun (tab_injective he) i)) g
    simpa using hg
  · funext g
    have hg := natBits_injective (congrFun (tab_injective hout) g)
    cases ha : a g <;> cases hb : b g <;> simp [ha, hb, Option.elim] at hg ⊢
    exact Fin.ext hg

-- uses: requestEncoding_injective mass_partition
theorem requestPartition {I : Inst} (M : RandomMachine) (D : RequestLaw I)
    {α : Type} (s : Finset α) (P : Requested I → Alloc I → Prop)
    (Q : α → Requested I → Alloc I → Prop)
    (hp : ∀ R a, (∀ i, received I a i ⊆ R i) → (P R a ↔ ∃ k ∈ s, Q k R a))
    (hd : ∀ R a k l, Q k R a → Q l R a → k = l) :
    requestEvent M I D P = ∑ k ∈ s, requestEvent M I D (Q k) := by
  let E := fun (k : α) (w : Word) => ∃ (R : Requested I) (a : Alloc I),
    w = pack [tab (fun i => bundleBits (R i)), out I a] ∧ (∀ i, received I a i ⊆ R i) ∧ Q k R a
  have he : (fun w => ∃ (R : Requested I) (a : Alloc I),
      w = pack [tab (fun i => bundleBits (R i)), out I a] ∧ (∀ i, received I a i ⊆ R i) ∧ P R a) =
      (fun w => ∃ k ∈ s, E k w) := by
    funext w
    apply propext
    constructor
    · rintro ⟨R, a, hr, hv, h⟩
      obtain ⟨k, hk, hQ⟩ := (hp R a hv).mp h
      exact ⟨k, hk, R, a, hr, hv, hQ⟩
    · rintro ⟨k, hk, R, a, hr, hv, hQ⟩
      exact ⟨R, a, hr, hv, (hp R a hv).mpr ⟨k, hk, hQ⟩⟩
  unfold requestEvent
  rw [he]
  apply mass_partition M _ s E
  rintro k _ l _ w ⟨R, a, hr, _, hQ⟩ ⟨S, b, hs, _, hQ'⟩
  obtain ⟨rfl, rfl⟩ := requestEncoding_injective (hr.symm.trans hs)
  exact hd _ _ _ _ hQ hQ'

theorem complementaryHalf {α : Type} [DecidableEq α] (B : Finset α) (v : α → ℚ)
    (W : Finset α → ℝ) (hn : ∀ S, 0 ≤ W S) (hs : ∀ S ⊆ B, W S = W (B \ S)) :
    (∑ S ∈ B.powerset, W S) / 2 ≤
      ∑ S ∈ B.powerset with (∑ g ∈ B, v g) ≤ 2 * ∑ g ∈ S, v g, W S := by
  let good (S : Finset α) := (∑ g ∈ B, v g) ≤ 2 * ∑ g ∈ S, v g
  let f (S : Finset α) := if (∑ g ∈ B, v g) ≤ 2 * ∑ g ∈ S, v g then W S else 0
  have pos (S : Finset α) : 0 ≤ f S := by unfold f; split <;> simp [hn]
  have flip (S : Finset α) (_ : S ∈ B.powerset) : B \ S ∈ B.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  have inv (S : Finset α) (h : S ∈ B.powerset) : B \ (B \ S) = S :=
    Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h)
  have swap : (∑ S ∈ B.powerset, f (B \ S)) = ∑ S ∈ B.powerset, f S :=
    Finset.sum_nbij' (B \ ·) (B \ ·) flip flip inv inv (by intros; rfl)
  rw [Finset.sum_filter]
  change _ ≤ ∑ S ∈ B.powerset, f S
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_two]
  nth_rw 2 [← swap]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S hS
  have sub := Finset.mem_powerset.mp hS
  by_cases hg : good S
  · have hfg : f S = W S := by simp [f, show (∑ g ∈ B, v g) ≤ 2 * ∑ g ∈ S, v g from hg]
    rw [hfg]
    exact le_add_of_nonneg_right (pos _)
  · have hcut := Finset.sum_sdiff (f := v) sub
    unfold good at hg
    have hcg : (∑ g ∈ B, v g) ≤ 2 * ∑ g ∈ B \ S, v g := by linarith
    have hfg : f (B \ S) = W (B \ S) := by simp [f, hcg]
    rw [hfg, ← hs S sub]
    exact le_add_of_nonneg_left (pos _)

-- uses: requestMarginal complementaryHalf requestPartition
theorem reflectedHalf {I : Inst} {M : RandomMachine} {D : RequestLaw I}
    (h : ReflectsRequests M I D) (i : Fin I.n) (B : Finset (Fin I.m)) (hB : 0 < D.prob i (· = B)) :
    (D.prob i (· = B) : ℝ) / 2 ≤ requestEvent M I D (fun R a =>
      R i = B ∧ (∑ g ∈ B, I.v i g) ≤ 2 * util I a i) := by
  let Q := fun S (R : Requested I) (a : Alloc I) => R i = B ∧ received I a i = S
  let W := fun S => requestEvent M I D (Q S)
  have hd : ∀ R a k l, Q k R a → Q l R a → k = l :=
    fun _ _ _ _ u v => u.2.symm.trans v.2
  have hR : requestEvent M I D (fun R _ => R i = B) = (D.prob i (· = B) : ℝ) := by
    rw [requestPartition M D (Finset.univ.filter fun R : Requested I => R i = B)
      _ (fun k R _ => R = k) (by intros; simp) (by
        intro R _ k l u v
        exact u.symm.trans v)]
    simp_rw [h.1]
    rw [Finset.sum_filter, requestMarginal]
  have hW : requestEvent M I D (fun R _ => R i = B) = ∑ S ∈ B.powerset, W S := by
    apply requestPartition M D B.powerset _ Q _ hd
    intro R a hv
    constructor
    · intro hr
      exact ⟨received I a i, Finset.mem_powerset.mpr (hr ▸ hv i), hr, rfl⟩
    · rintro ⟨S, _, hq⟩
      exact hq.1
  have hu (a : Alloc I) : util I a i = ∑ g ∈ received I a i, I.v i g := by
    rw [received, Finset.sum_filter]
    rfl
  rw [← hR, hW]
  refine (complementaryHalf B (I.v i) W (fun _ => ENNReal.toReal_nonneg) (h.2 i B hB)).trans_eq ?_
  symm
  apply requestPartition M D _ _ Q _ hd
  intro R a hv
  rw [hu]
  constructor
  · rintro ⟨hr, hg⟩
    exact ⟨received I a i, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hr ▸ hv i), hg⟩, hr, rfl⟩
  · rintro ⟨S, hS, hr, he⟩
    rw [he]
    exact ⟨hr, (Finset.mem_filter.mp hS).2⟩

end
end SantaClaus
