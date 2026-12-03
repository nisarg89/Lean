import ArithmeticPrograms.Arithmetic
import EF1FPO.FixedAgents.Reconstruction

/-! Monadic scans for unit bids, pairwise thresholds, the exact Raise test,
merge and expansion, and readout of the greatest scales. -/

set_option autoImplicit false

open scoped BigOperators

namespace EF1FPO.FixedAgents

open ArithmeticPrograms

namespace BlockOperations

variable {R : Type} {M : Type → Type} [Monad M] {n m k : ℕ}

def TableMatches {d e : ℕ} (s : Script.Memory) (r : Fin d → Fin e → Register)
    (q : Fin d → Fin e → ℚ) : Prop := ∀ i g, s.HasValue (r i g) (q i g)

def BlocksMatch (s : Script.Memory) (r : BlockData Register n k)
    (q : BlockData ℚ n k) : Prop := r.block = q.block ∧ ∀ i, s.HasValue (r.coeff i) (q.coeff i)

def every {α : Type} (xs : List α) (test : α → M Bool) : M Bool :=
  xs.foldlM (fun acc x => do
    let pass ← test x
    return acc && pass) true

def scanSum (ops : Arithmetic R M) (test : Fin m → M Bool) (v : Fin m → R) : M R :=
  (List.finRange m).foldlM (fun acc g => do
    if ← test g then ops.add acc (v g) else return acc) ops.zero

def blockMaximum (ops : Arithmetic R M) (label : Fin n → Fin k) (B : Fin k)
    (v : Fin n → R) : M R :=
  (List.finRange n).foldlM (fun a i => if label i = B then ops.maximum a (v i) else pure a) ops.zero

def unitBids (ops : Arithmetic R M) (v : Fin n → Fin m → R)
    (P : BlockData R n k) : M (Fin n → Fin m → R) :=
  Arithmetic.tabulate fun i => Arithmetic.tabulate fun g => ops.mul (P.coeff i) (v i g)

def blockValues (ops : Arithmetic R M) (P : BlockData R n k)
    (u : Fin n → Fin m → R) : M (Fin k → Fin m → R) :=
  Arithmetic.tabulate fun B => Arithmetic.tabulate fun g =>
    blockMaximum ops P.block B (fun i => u i g)

def thresholds (ops : Arithmetic R M) (u v : Fin m → R) : M (List R) :=
  (List.finRange m).foldlM (fun rs g => do
    let up ← ops.lt ops.zero (u g)
    let vp ← ops.lt ops.zero (v g)
    if up && vp then
      let ρ ← ops.div (v g) (u g)
      return ρ :: rs
    else return rs) []

def pairComparison (ops : Arithmetic R M) (u v : Fin m → R) (lower : Option R) :
    M (Fin m → Bool) :=
  Arithmetic.tabulate fun g => do
    let up ← ops.lt ops.zero (u g)
    let vp ← ops.lt ops.zero (v g)
    if up && vp then
      match lower with
      | none => return true
      | some p =>
          let ρ ← ops.div (v g) (u g)
          ops.lt p ρ
    else return !up && vp

private def factors (ops : Arithmetic R M) (ρ : R) : M (R × R) := do
  let d ← ops.add ops.one ρ
  let a ← ops.div ρ d
  let b ← ops.div ops.one d
  return (a, b)

private def selectFactor (ops : Arithmetic R M) (A B : Fin (k + 2)) (f : R × R)
    (C : Fin (k + 2)) : R :=
  if C = A then f.1 else if C = B then f.2 else ops.one

def mergeAlg (ops : Arithmetic R M) (P : BlockData R n (k + 2))
    (A B : Fin (k + 2)) (hne : A ≠ B) (ρ : R) : M (BlockData R n (k + 1)) := do
  let f ← factors ops ρ
  let coeff ← Arithmetic.tabulate fun i => ops.mul (selectFactor ops A B f (P.block i)) (P.coeff i)
  return ⟨BlockData.mergeBlock A B hne ∘ P.block, coeff⟩

def expandAlg (ops : Arithmetic R M) (A B : Fin (k + 2)) (hne : A ≠ B) (ρ : R)
    (h : Fin (k + 1) → R) : M (Fin (k + 2) → R) := do
  let f ← factors ops ρ
  Arithmetic.tabulate fun C => ops.mul (selectFactor ops A B f C) (h (BlockData.mergeBlock A B hne C))

def subsets {ι : Type} [DecidableEq ι] : List ι → List (Finset ι)
  | [] => [∅]
  | x :: xs => let tail := subsets xs; tail ++ tail.map (insert x)

def restricted (ops : Arithmetic R M) (P : BlockData R n k)
    (bid : Fin n → Fin m → R) (T : Finset (Fin k)) (i : Fin n) : M R :=
  scanSum ops (fun g => every (List.finRange n) (fun j =>
      if j = i then pure true else
        if P.block j ∈ T then ops.lt (bid j g) (bid i g) else ops.le (bid j g) (bid i g))) (bid i)

def canRaise (ops : Arithmetic R M) (P : BlockData R n k)
    (bid : Fin n → Fin m → R) (T : Finset (Fin k)) : M Bool :=
  every (List.finRange n) fun i =>
    if P.block i ∈ T then do
      let spent ← restricted ops P bid T i
      ops.lt spent ops.one
    else pure true

def riseAlg (ops : Arithmetic R M) (v : Fin n → Fin m → R) (P : BlockData R n k)
    (h : Fin k → R) : M (Finset (Fin k)) := do
  let w ← Arithmetic.tabulate fun i => ops.mul (P.coeff i) (h (P.block i))
  let bid ← Arithmetic.tabulate fun i => Arithmetic.tabulate fun g => ops.mul (w i) (v i g)
  (subsets (List.finRange k)).foldlM (fun acc T => do
    if ← canRaise ops P bid T then return acc ∪ T else return acc) ∅

def contribution (ops : Arithmetic R M) (P : BlockData R n k)
    (u : Fin n → Fin m → R) (before : Fin k → Fin k → Fin m → Bool) (i : Fin n) : M R :=
  scanSum ops (fun g =>
    if (List.finRange k).all (fun B => B == P.block i || before B (P.block i) g) then
      every (List.finRange n) (fun j =>
        if j ≠ i ∧ P.block j = P.block i then ops.lt (u j g) (u i g) else pure true)
    else pure false) (u i)

def recoverAlg (ops : Arithmetic R M) (P : BlockData R n k) (u : Fin n → Fin m → R)
    (before : Fin k → Fin k → Fin m → Bool) : M (Fin k → R) := do
  let c ← Arithmetic.tabulate (contribution ops P u before)
  Arithmetic.tabulate fun B => do
    let top ← blockMaximum ops P.block B c
    ops.div ops.one top

theorem every_value {α : Type} (xs : List α) (test : α → Counted Bool) :
    (every xs test).value = true ↔ ∀ x ∈ xs, (test x).value = true := by
  let step := fun acc x => do
    let pass ← test x
    return acc && pass
  have aux (l : List α) (a : Bool) : (l.foldlM step a).value = true ↔
      a = true ∧ ∀ x ∈ l, (test x).value = true := by
    induction l generalizing a with
    | nil => simp [step]
    | cons x l ih =>
        rw [List.foldlM_cons, Counted.value_bind, ih]
        simp [step, and_assoc]
  exact (aux xs true).trans (by simp)

theorem scanSum_value (test : Fin m → Counted Bool) (v : Fin m → ℚ) :
    (scanSum Arithmetic.counted test v).value = ∑ g, if (test g).value then v g else 0 := by
  let step := fun a g => do
    if ← test g then Arithmetic.counted.add a (v g) else pure a
  let term := fun g => if (test g).value then v g else 0
  have aux (l : List (Fin m)) (a : ℚ) :
      (l.foldlM step a).value = a + (l.map term).sum := by
    induction l generalizing a with
    | nil => simp
    | cons g l ih =>
        simp only [List.foldlM_cons, Counted.value_bind, List.map_cons, List.sum_cons, ih]
        cases h : (test g).value <;> simp [step, term, h, Arithmetic.counted, add_assoc]
  change ((List.finRange m).foldlM step 0).value = ∑ g, term g
  rw [aux, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem blockMaximum_value (hn : 0 < n) (label : Fin n → Fin k) (B : Fin k)
    (v : Fin n → ℚ) (hv : ∀ i, 0 ≤ v i) : (blockMaximum Arithmetic.counted label B v).value =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => if label i = B then v i else 0) := by
  let step := fun a i =>
    if label i = B then Arithmetic.counted.maximum a (v i) else pure a
  have aux (l : List (Fin n)) (a b : ℚ) : (l.foldlM step a).value ≤ b ↔
      a ≤ b ∧ ∀ i ∈ l, label i = B → v i ≤ b := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih =>
        simp only [List.foldlM_cons, Counted.value_bind, ih, List.mem_cons, forall_eq_or_imp]
        by_cases hi : label i = B
        · have hm : (step a i).value = max a (v i) := by
            by_cases hl : a ≤ v i
            · simp [step, hi, Arithmetic.maximum, Arithmetic.counted, hl, max_eq_right hl]
            · simp [step, hi, Arithmetic.maximum, Arithmetic.counted, hl, max_eq_left (le_of_not_ge hl)]
          simp [hm, hi, max_le_iff, and_assoc]
        · simp [step, hi]
  let b := (blockMaximum Arithmetic.counted label B v).value
  have hb := aux (List.finRange n) 0 b
  have hb' : 0 ≤ b ∧ ∀ i, label i = B → v i ≤ b := by
    simpa using hb.mp (le_refl b)
  apply le_antisymm
  · refine (aux (List.finRange n) 0 _).mpr ⟨?_, ?_⟩
    · let i : Fin n := ⟨0, hn⟩
      have hi : 0 ≤ (if label i = B then v i else 0) := by split <;> simp [hv]
      exact hi.trans (Finset.le_sup' (fun j => if label j = B then v j else 0) (Finset.mem_univ i))
    · intro i _ hi
      simpa [hi] using Finset.le_sup' (fun i => if label i = B then v i else 0) (Finset.mem_univ i)
  · apply Finset.sup'_le
    intro i _
    split
    · exact hb'.2 i ‹label i = B›
    · exact hb'.1

theorem unitBids_value (I : Instance) (P : BlockData ℚ I.n k) :
    (unitBids Arithmetic.counted I.v P).value = P.unitBid I := by
  funext i g
  simp [unitBids, Arithmetic.tabulate_value, Arithmetic.counted, BlockData.unitBid]

theorem blockValues_value (I : Instance) (P : BlockData ℚ I.n k) (hP : P.Valid) :
    (blockValues Arithmetic.counted P (P.unitBid I)).value = P.blockValue I := by
  funext B g
  simp only [blockValues, Arithmetic.tabulate_value]
  exact blockMaximum_value I.hn _ _ _ (fun i => mul_nonneg (hP.coeff_pos i).le (I.nonneg i g))

theorem thresholds_membership (u v : Fin m → ℚ) (ρ : ℚ) :
    ρ ∈ (thresholds Arithmetic.counted u v).value ↔
      ∃ g, 0 < u g ∧ 0 < v g ∧ ρ = v g / u g := by
  let step := fun rs g => do
    let up ← Arithmetic.counted.lt 0 (u g)
    let vp ← Arithmetic.counted.lt 0 (v g)
    if up && vp then
      let ρ ← Arithmetic.counted.div (v g) (u g)
      return ρ :: rs
    else return rs
  have aux (l : List (Fin m)) (rs : List ℚ) : ρ ∈ (l.foldlM step rs).value ↔
      ρ ∈ rs ∨ ∃ g ∈ l, 0 < u g ∧ 0 < v g ∧ ρ = v g / u g := by
    induction l generalizing rs with
    | nil => simp
    | cons g l ih =>
        simp only [List.foldlM_cons, Counted.value_bind, ih]
        by_cases hu : 0 < u g <;> by_cases hv : 0 < v g <;>
          simp [step, Arithmetic.counted, hu, hv, List.mem_cons, exists_eq_or_imp] <;> aesop
  simpa [thresholds, step, Arithmetic.counted] using aux (List.finRange m) []

theorem thresholds_length (u v : Fin m → ℚ) :
    (thresholds Arithmetic.counted u v).value.length ≤ m := by
  let step := fun rs g => do
    let up ← Arithmetic.counted.lt 0 (u g)
    let vp ← Arithmetic.counted.lt 0 (v g)
    if up && vp then
      let ρ ← Arithmetic.counted.div (v g) (u g)
      return ρ :: rs
    else return rs
  have aux (l : List (Fin m)) (rs : List ℚ) :
      (l.foldlM step rs).value.length ≤ l.length + rs.length := by
    induction l generalizing rs with
    | nil => simp
    | cons g l ih =>
        simp only [List.foldlM_cons, Counted.value_bind]
        have hm : (step rs g).value.length ≤ rs.length + 1 := by
          simp only [step, Counted.value_bind, Arithmetic.counted]
          split <;> simp
        have hh := ih (step rs g).value
        simp only [List.length_cons] at *
        omega
  simpa [thresholds, step, Arithmetic.counted] using aux (List.finRange m) []

theorem pairComparison_correct (u v : Fin m → ℚ) (a b : ℝ) (apos : 0 < a) (bpos : 0 < b)
    (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) (lower : Option ℚ)
    (cut : ∀ ρ ∈ (thresholds Arithmetic.counted u v).value,
      (ρ : ℝ) ≠ a / b ∧ ((ρ : ℝ) < a / b ↔ ∃ p ∈ lower, ρ ≤ p)) :
    ∀ g, (pairComparison Arithmetic.counted u v lower).value g = true ↔
      a * (u g : ℝ) < b * (v g : ℝ) := by
  intro g
  simp only [pairComparison, Arithmetic.tabulate_value, Counted.value_bind, Arithmetic.counted]
  by_cases up : 0 < u g <;> by_cases vp : 0 < v g
  · let ρ := v g / u g
    have hρ := cut ρ ((thresholds_membership u v ρ).mpr ⟨g, up, vp, rfl⟩)
    have hc : a * (u g : ℝ) < b * (v g : ℝ) ↔ a / b < (ρ : ℝ) := by
      rw [show ρ = v g / u g by rfl, Rat.cast_div, div_lt_div_iff₀ bpos (Rat.cast_pos.mpr up), mul_comm b]
    rw [hc]
    cases lower with
    | none =>
        have hbefore : a / b < (ρ : ℝ) := by
          have hnb : ¬ (ρ : ℝ) < a / b := fun h => by simpa using hρ.2.mp h
          exact lt_of_le_of_ne (le_of_not_gt hnb) (Ne.symm hρ.1)
        simp [up, vp, hbefore]
    | some p =>
        have hh : (ρ : ℝ) < a / b ↔ ρ ≤ p := by simpa using hρ.2
        have hcmp : p < ρ ↔ a / b < (ρ : ℝ) := by
          rw [lt_iff_not_ge, ← hh]
          exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hρ.1), not_lt_of_ge ∘ le_of_lt⟩
        simpa [up, vp, ρ] using hcmp
  · have hv0 : v g = 0 := le_antisymm (le_of_not_gt vp) (hv g)
    have hh := mul_pos apos (Rat.cast_pos.mpr up)
    simp [up, hv0, not_lt_of_ge hh.le]
  · have hu0 : u g = 0 := le_antisymm (le_of_not_gt up) (hu g)
    have hh := mul_pos bpos (Rat.cast_pos.mpr vp)
    simp [hu0, vp, hh]
  · have hu0 : u g = 0 := le_antisymm (le_of_not_gt up) (hu g)
    have hv0 : v g = 0 := le_antisymm (le_of_not_gt vp) (hv g)
    simp [hu0, hv0]

theorem merge_value (P : BlockData ℚ n (k + 2)) (A B : Fin (k + 2))
    (hne : A ≠ B) (ρ : ℚ) :
    (mergeAlg Arithmetic.counted P A B hne ρ).value = P.merge A B hne ρ := by
  simp [mergeAlg, factors, selectFactor, Arithmetic.counted, BlockData.merge]
  refine ⟨rfl, ?_⟩
  funext i
  simp [Arithmetic.tabulate_value, Arithmetic.counted, BlockData.mergeFactor]

theorem expand_value (A B : Fin (k + 2)) (hne : A ≠ B) (ρ : ℚ) (h : Fin (k + 1) → ℚ) :
    (expandAlg Arithmetic.counted A B hne ρ h).value = BlockData.expand A B hne ρ h := by
  funext C
  simp [expandAlg, factors, selectFactor, Arithmetic.counted, Arithmetic.tabulate_value,
    BlockData.expand, BlockData.mergeFactor]

private theorem subsets_complete {α : Type} [DecidableEq α] (xs : List α) (T : Finset α)
    (hT : ∀ x ∈ T, x ∈ xs) : T ∈ subsets xs := by
  induction xs generalizing T with
  | nil =>
    have hempty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hT x hx)
    simp [subsets, hempty]
  | cons x xs ih =>
    rw [subsets, List.mem_append]
    by_cases hx : x ∈ T
    · refine Or.inr (List.mem_map.mpr ⟨T.erase x, ih _ ?_, Finset.insert_erase hx⟩)
      intro y hy
      obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
      exact (List.mem_cons.mp (hT y hyT)).resolve_left hyx
    · refine Or.inl (ih T (fun y hy => ?_))
      exact (List.mem_cons.mp (hT y hy)).resolve_left (fun e => hx (e ▸ hy))

private theorem union_raisable (I : Instance) (P : BlockData ℚ I.n k) (hP : P.Valid)
    (hcol : PositiveColumns I) {h : Fin k → ℝ} (hfeas : P.Feasible I h)
    (hpos : ∀ B, 0 < h B) {S T : Finset (Fin k)}
    (hS : P.Raisable I h S) (hT : P.Raisable I h T) :
    P.Raisable I h (S ∪ T) := by
  apply (BlockData.raisable_iff I P hP hcol hfeas hpos _).mpr
  intro i hi
  rcases Finset.mem_union.mp hi with hs | ht
  · exact (BlockData.restrictedSpend_antitone I P hP hpos Finset.subset_union_left i).trans_lt
      ((BlockData.raisable_iff I P hP hcol hfeas hpos S).mp hS i hs)
  · exact (BlockData.restrictedSpend_antitone I P hP hpos Finset.subset_union_right i).trans_lt
      ((BlockData.raisable_iff I P hP hcol hfeas hpos T).mp hT i ht)

private theorem foldRaisable {α : Type} [DecidableEq α] (passes : Finset α → Counted Bool)
    (valid : Finset α → Prop) (hvalid : ∀ T, (passes T).value = true ↔ valid T)
    (hunion : ∀ S T, valid S → valid T → valid (S ∪ T))
    (xs : List (Finset α)) (acc : Finset α) (hacc : valid acc) :
    let out := (xs.foldlM (fun acc T => do
      if ← passes T then return acc ∪ T else return acc) acc).value
    valid out ∧ acc ⊆ out ∧ ∀ T ∈ xs, valid T → T ⊆ out := by
  induction xs generalizing acc with
  | nil => exact ⟨hacc, Finset.Subset.refl _, by simp⟩
  | cons T xs ih =>
    simp only [List.foldlM_cons, Counted.value_bind]
    by_cases ht : (passes T).value = true
    · simp only [ht, ite_true, Counted.value_pure]
      obtain ⟨hout, hsub, hrest⟩ := ih (acc ∪ T) (hunion _ _ hacc ((hvalid T).mp ht))
      refine ⟨hout, Finset.subset_union_left.trans hsub, fun S hS hSvalid => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS
      · exact Finset.subset_union_right.trans hsub
      · exact hrest S hS hSvalid
    · simp only [ht]
      obtain ⟨hout, hsub, hrest⟩ := ih acc hacc
      refine ⟨hout, hsub, fun S hS hSvalid => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS
      · exact (ht ((hvalid S).mpr hSvalid)).elim
      · exact hrest S hS hSvalid

private theorem restricted_predicate (I : Instance) (P : BlockData ℚ I.n k)
    (h : Fin k → ℝ) (T : Finset (Fin k)) (i : I.Agent) (g : I.Good)
    (bid : I.Agent → I.Good → ℚ)
    (hbid : ∀ j f, (bid j f : ℝ) = I.bid (P.weights h) j f) :
    (∀ j, if j = i then True else
      if P.block j ∈ T then bid j g < bid i g else bid j g ≤ bid i g) ↔
      g ∈ P.restrictedGoods I h T i := by
  classical
  simp only [BlockData.restrictedGoods, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt (j : I.Agent) : bid j g < bid i g ↔
      I.bid (P.weights h) j g < I.bid (P.weights h) i g := by rw [← hbid j g, ← hbid i g, Rat.cast_lt]
  have hle (j : I.Agent) : bid j g ≤ bid i g ↔
      I.bid (P.weights h) j g ≤ I.bid (P.weights h) i g := by rw [← hbid j g, ← hbid i g, Rat.cast_le]
  constructor
  · intro hr
    refine ⟨fun j => ?_, fun j hj hTj => ?_⟩
    · by_cases hj : j = i
      · simp [hj]
      · by_cases hTj : P.block j ∈ T
        · exact ((hlt j).mp (by simpa [hj, hTj] using hr j)).le
        · exact (hle j).mp (by simpa [hj, hTj] using hr j)
    · exact (hlt j).mp (by simpa [hj, hTj] using hr j)
  · rintro ⟨hhighest, hunique⟩ j
    by_cases hj : j = i <;> by_cases hTj : P.block j ∈ T
    · simp [hj]
    · simp [hj]
    · simp [hj, hTj, (hlt j).mpr (hunique j hj hTj)]
    · simp [hj, hTj, (hle j).mpr (hhighest j)]

private theorem restricted_value (I : Instance) (P : BlockData ℚ I.n k)
    (h : Fin k → ℝ) (T : Finset (Fin k)) (i : I.Agent)
    (bid : I.Agent → I.Good → ℚ)
    (hbid : ∀ j f, (bid j f : ℝ) = I.bid (P.weights h) j f) :
    ((restricted Arithmetic.counted P bid T i).value : ℝ) = P.restrictedSpend I h T i := by
  classical
  let included (g : I.Good) := every (List.finRange I.n) (fun j =>
    if j = i then pure true else
      if P.block j ∈ T then Arithmetic.counted.lt (bid j g) (bid i g)
      else Arithmetic.counted.le (bid j g) (bid i g))
  have hInc (g : I.Good) :
      (included g).value = true ↔ g ∈ P.restrictedGoods I h T i := by
    rw [← restricted_predicate I P h T i g bid hbid]
    simp only [included, every_value, List.mem_finRange, true_implies]
    constructor <;> intro H j <;> specialize H j <;> by_cases hj : j = i <;>
      by_cases hT : P.block j ∈ T <;> simpa [hj, hT, Arithmetic.counted] using H
  have hfilter : (Finset.univ.filter (fun g => (included g).value = true)) =
      P.restrictedGoods I h T i := by
    ext g
    simp [hInc g]
  change ((scanSum Arithmetic.counted included (bid i)).value : ℝ) = _
  rw [scanSum_value, Rat.cast_sum, BlockData.restrictedSpend, ← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : (included g).value = true <;> simp [hg, hbid]

private theorem canRaise_value (I : Instance) (P : BlockData ℚ I.n k) (hP : P.Valid)
    (hcol : PositiveColumns I) (h : Fin k → ℝ) (hfeas : P.Feasible I h)
    (hpos : ∀ B, 0 < h B) (bid : I.Agent → I.Good → ℚ)
    (hbid : ∀ j g, (bid j g : ℝ) = I.bid (P.weights h) j g) (T : Finset (Fin k)) :
    (canRaise Arithmetic.counted P bid T).value = true ↔ P.Raisable I h T := by
  rw [BlockData.raisable_iff I P hP hcol hfeas hpos T]
  simp only [canRaise, every_value, List.mem_finRange, true_implies]
  have hrow (i : I.Agent) : (restricted Arithmetic.counted P bid T i).value < 1 ↔
      P.restrictedSpend I h T i < 1 := by
    rw [← restricted_value I P h T i bid hbid]
    norm_cast
  constructor
  · intro H i hi
    exact (hrow i).mp (by simpa [hi, Arithmetic.counted] using H i)
  · intro H i
    by_cases hi : P.block i ∈ T
    · simpa [hi, Arithmetic.counted] using (hrow i).mpr (H i hi)
    · simp [hi]

theorem rise_correct (I : Instance) (P : BlockData ℚ I.n k) (hP : P.Valid)
    (hcol : PositiveColumns I) (h : Fin k → ℚ)
    (hfeas : P.Feasible I (fun B => (h B : ℝ))) (hpos : ∀ B, 0 < h B) :
    IsGreatest {T | P.Raisable I (fun B => (h B : ℝ)) T}
      (riseAlg Arithmetic.counted I.v P h).value := by
  classical
  let hr (B : Fin k) : ℝ := (h B : ℝ)
  have hpr (B : Fin k) : 0 < hr B := by
    change 0 < (h B : ℝ)
    exact_mod_cast hpos B
  let w (i : I.Agent) := P.coeff i * h (P.block i)
  let bid (i : I.Agent) (g : I.Good) := w i * I.v i g
  have hw : (Arithmetic.tabulate (fun i => Arithmetic.counted.mul (P.coeff i) (h (P.block i)))).value = w := by
    funext i
    simp [Arithmetic.tabulate_value, Arithmetic.counted, w]
  have hb : (Arithmetic.tabulate (fun i => Arithmetic.tabulate
      (fun g => Arithmetic.counted.mul (w i) (I.v i g)))).value = bid := by
    funext i g
    simp [Arithmetic.tabulate_value, Arithmetic.counted, bid]
  have hcast (i : I.Agent) (g : I.Good) :
      (bid i g : ℝ) = I.bid (P.weights hr) i g := by
    simp [bid, w, hr, Instance.bid, BlockData.weights]
  let valid T := P.Raisable I hr T
  have he : valid ∅ := (BlockData.raisable_iff I P hP hcol hfeas hpr ∅).mpr (by simp)
  have hu (S T : Finset (Fin k)) : valid S → valid T → valid (S ∪ T) :=
    union_raisable I P hP hcol hfeas hpr
  obtain ⟨hvalid, _, hgreat⟩ := foldRaisable
    (canRaise Arithmetic.counted P bid) valid
    (canRaise_value I P hP hcol hr hfeas hpr bid hcast) hu (subsets (List.finRange k)) ∅ he
  simp only [riseAlg, Counted.value_bind, hw, hb]
  exact ⟨hvalid, fun S hS => hgreat S (subsets_complete _ S (by simp)) hS⟩

private theorem contribution_value (I : Instance) (P : BlockData ℚ I.n k)
    (before : Fin k → Fin k → I.Good → Bool) (i : I.Agent) :
    (contribution Arithmetic.counted P (P.unitBid I) before i).value =
      P.rowContribution I (P.decodedGoods I fun A B g => before A B g = true) i := by
  classical
  let included (g : I.Good) :=
    if (List.finRange k).all (fun B => B == P.block i || before B (P.block i) g) then
      every (List.finRange I.n) (fun j =>
        if j ≠ i ∧ P.block j = P.block i then
          Arithmetic.counted.lt (P.unitBid I j g) (P.unitBid I i g) else pure true)
    else pure false
  have hInc (g : I.Good) :
      (included g).value = true ↔ g ∈ P.decodedGoods I (fun A B g => before A B g = true) i := by
    have hbetween :
        ((List.finRange k).all (fun B => B == P.block i || before B (P.block i) g)) = true ↔
          ∀ B, B ≠ P.block i → before B (P.block i) g = true := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
      exact ⟨fun h B hB => (h B).resolve_left hB,
        fun h B => if hB : B = P.block i then Or.inl hB else Or.inr (h B hB)⟩
    have hwithin :
        (every (List.finRange I.n) (fun j => if j ≠ i ∧ P.block j = P.block i then
            Arithmetic.counted.lt (P.unitBid I j g) (P.unitBid I i g)
          else pure true)).value = true ↔
          ∀ j, j ≠ i → P.block j = P.block i → P.unitBid I j g < P.unitBid I i g := by
      simp only [every_value, List.mem_finRange, true_implies]
      constructor
      · intro H j hj hB
        simpa [hj, hB, Arithmetic.counted] using H j
      · intro H j
        by_cases hj : j ≠ i ∧ P.block j = P.block i
        · simpa [hj, Arithmetic.counted] using H j hj.1 hj.2
        · simp [hj]
    simp only [BlockData.decodedGoods, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : (List.finRange k).all (fun B => B == P.block i || before B (P.block i) g) = true
    · simp only [included, ite_eq_left ht, hwithin]
      exact ⟨fun hh => ⟨hbetween.mp ht, hh⟩, And.right⟩
    · simp only [included, ite_eq_right ht, Counted.value_pure, Bool.false_eq_true]
      exact ⟨False.elim, fun hh => ht (hbetween.mpr hh.1)⟩
  have hFilter : (Finset.univ.filter (fun g => (included g).value = true)) =
      P.decodedGoods I (fun A B g => before A B g = true) i := by
    ext g
    simp [hInc g]
  change (scanSum Arithmetic.counted included (P.unitBid I i)).value = _
  rw [scanSum_value, BlockData.rowContribution, Finset.mul_sum, ← hFilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  simp [BlockData.unitBid]

theorem recover_value (I : Instance) (P : BlockData ℚ I.n k) (hP : P.Valid)
    (before : Fin k → Fin k → I.Good → Bool) :
    (recoverAlg Arithmetic.counted P (P.unitBid I) before).value =
      P.recover I (P.decodedGoods I fun A B g => before A B g = true) := by
  funext B
  let goods := P.decodedGoods I fun A B g => before A B g = true
  have hc : (Arithmetic.tabulate (contribution Arithmetic.counted P (P.unitBid I) before)).value =
      P.rowContribution I goods := by
    funext i
    rw [Arithmetic.tabulate_value, contribution_value]
  have hn (i : I.Agent) : 0 ≤ P.rowContribution I goods i :=
    mul_nonneg (hP.coeff_pos i).le (Finset.sum_nonneg (fun g _ => I.nonneg i g))
  simp only [recoverAlg, Counted.value_bind, hc, Arithmetic.tabulate_value]
  change 1 / (blockMaximum Arithmetic.counted P.block B (P.rowContribution I goods)).value = _
  rw [blockMaximum_value I.hn P.block B _ hn, BlockData.recover]
  exact one_div _

private theorem tabulate_cost_le {α : Type} {d C : ℕ} (f : Fin d → Counted α)
    (h : ∀ i, (f i).cost ≤ C) : (Arithmetic.tabulate f).cost ≤ d * C := by
  rw [Arithmetic.tabulate_cost]
  calc
    (∑ i : Fin d, (f i).cost) ≤ ∑ _ : Fin d, C := Finset.sum_le_sum (fun i _ => h i)
    _ = d * C := by simp

private theorem every_cost_le {α : Type} (xs : List α) (test : α → Counted Bool) (C : ℕ)
    (h : ∀ x ∈ xs, (test x).cost ≤ C) : (every xs test).cost ≤ xs.length * C := by
  unfold every
  exact Counted.foldlM_cost_le (fun a x hx => by simpa using h x hx) true

private theorem scanSum_cost_le (test : Fin m → Counted Bool) (v : Fin m → ℚ) (C : ℕ)
    (h : ∀ x, (test x).cost ≤ C) : (scanSum Arithmetic.counted test v).cost ≤ m * (C + 1) := by
  unfold scanSum
  have hfold := Counted.foldlM_cost_le (C := C + 1)
    (xs := List.finRange m) (f := fun a g => do
      if ← test g then Arithmetic.counted.add a (v g) else pure a) (fun a g _ => by
        simp only [Counted.cost_bind]
        split <;> simp [Arithmetic.counted] <;> have := h g <;> omega) (0 : ℚ)
  simpa [Arithmetic.counted] using hfold

private theorem blockMaximum_cost (label : Fin n → Fin k) (B : Fin k) (v : Fin n → ℚ) :
    (blockMaximum Arithmetic.counted label B v).cost ≤ n := by
  unfold blockMaximum
  have h := Counted.foldlM_cost_le (C := 1) (xs := List.finRange n)
    (f := fun a i => if label i = B then Arithmetic.counted.maximum a (v i) else pure a)
    (fun a i _ => by
      split
      · simp only [Arithmetic.maximum, Counted.cost_bind, Arithmetic.counted]
        split <;> simp
      · simp) (0 : ℚ)
  simpa [Arithmetic.counted] using h

private theorem subsets_length {α : Type} [DecidableEq α] (xs : List α) :
    (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subsets, ih, Nat.pow_succ, Nat.mul_two]

theorem unitBids_cost (v : Fin n → Fin m → ℚ) (P : BlockData ℚ n k) :
    (unitBids Arithmetic.counted v P).cost ≤ n * m := by
  apply tabulate_cost_le
  intro i
  simpa using tabulate_cost_le (fun g => Arithmetic.counted.mul (P.coeff i) (v i g))
    (C := 1) (fun _ => le_rfl)

theorem blockValues_cost (P : BlockData ℚ n k) (u : Fin n → Fin m → ℚ) :
    (blockValues Arithmetic.counted P u).cost ≤ k * (m * n) := by
  apply tabulate_cost_le
  intro B
  exact tabulate_cost_le _ (fun g => blockMaximum_cost P.block B (fun i => u i g))

theorem thresholds_cost (x y : Fin m → ℚ) :
    (thresholds Arithmetic.counted x y).cost ≤ m * 3 := by
  unfold thresholds
  refine (Counted.foldlM_cost_le (C := 3) ?_ []).trans (by simp)
  intro acc g _
  simp only [Counted.cost_bind, Counted.cost_map, Arithmetic.counted]
  split <;> simp

theorem pairComparison_cost (x y : Fin m → ℚ) (lower : Option ℚ) :
    (pairComparison Arithmetic.counted x y lower).cost ≤ m * 4 := by
  apply tabulate_cost_le
  intro g
  simp only [Counted.cost_bind, Arithmetic.counted]
  split
  · cases lower <;> simp
  · simp

private theorem restricted_cost (P : BlockData ℚ n k) (bid : Fin n → Fin m → ℚ)
    (T : Finset (Fin k)) (i : Fin n) :
    (restricted Arithmetic.counted P bid T i).cost ≤ m * (n + 1) := by
  apply scanSum_cost_le
  intro g
  refine (every_cost_le _ _ 1 ?_).trans (by simp)
  intro j _
  split
  · simp
  · split <;> simp [Arithmetic.counted]

private theorem canRaise_cost (P : BlockData ℚ n k) (bid : Fin n → Fin m → ℚ)
    (T : Finset (Fin k)) :
    (canRaise Arithmetic.counted P bid T).cost ≤ n * (m * (n + 1) + 1) := by
  unfold canRaise
  refine (every_cost_le _ _ (m * (n + 1) + 1) ?_).trans (by simp)
  intro i _
  split
  · exact Nat.add_le_add_right (restricted_cost P bid T i) 1
  · simp

theorem rise_cost (v : Fin n → Fin m → ℚ) (P : BlockData ℚ n k) (h : Fin k → ℚ) :
    (riseAlg Arithmetic.counted v P h).cost ≤ n + n * m + 2 ^ k * (n * (m * (n + 1) + 1)) := by
  simp only [riseAlg, Counted.cost_bind, Arithmetic.tabulate_cost]
  calc
    _ ≤ n + (n * m + (subsets (List.finRange k)).length * (n * (m * (n + 1) + 1))) := by
      gcongr
      · simp [Arithmetic.counted]
      · simp [Arithmetic.counted]
      · refine Counted.foldlM_cost_le (C := n * (m * (n + 1) + 1)) ?_ _
        intro acc T _
        simpa only [Counted.cost_bind, apply_ite Counted.cost, Counted.cost_pure, ite_self, Nat.add_zero]
          using canRaise_cost _ _ T
    _ = _ := by rw [subsets_length, List.length_finRange, Nat.add_assoc]

private theorem contribution_cost (P : BlockData ℚ n k) (u : Fin n → Fin m → ℚ)
    (before : Fin k → Fin k → Fin m → Bool) (i : Fin n) :
    (contribution Arithmetic.counted P u before i).cost ≤ m * (n + 1) := by
  apply scanSum_cost_le
  intro g
  split
  · refine (every_cost_le _ _ 1 ?_).trans (by simp)
    intro j _
    split <;> simp [Arithmetic.counted]
  · simp

theorem recover_cost (P : BlockData ℚ n k) (u : Fin n → Fin m → ℚ)
    (before : Fin k → Fin k → Fin m → Bool) :
    (recoverAlg Arithmetic.counted P u before).cost ≤ n * (m * (n + 1)) + k * (n + 1) := by
  simp only [recoverAlg, Counted.cost_bind]
  refine Nat.add_le_add (tabulate_cost_le _ (contribution_cost P u before)) ?_
  apply tabulate_cost_le
  intro B
  exact Nat.add_le_add_right (blockMaximum_cost _ B _) 1

/-- At fixed row count, each scan takes linear scalar work; the number of blocks
is bounded by the row count. The per-query bound includes both merge and expansion. -/
theorem linear_cost (n : ℕ) : ∃ C : ℕ, ∀ (m k : ℕ), k + 1 ≤ n →
    ∀ (v : Fin n → Fin m → ℚ) (P : BlockData ℚ n (k + 1)) (u : Fin n → Fin m → ℚ)
      (x y : Fin m → ℚ) (h : Fin (k + 1) → ℚ) (lower : Option ℚ)
      (before : Fin (k + 1) → Fin (k + 1) → Fin m → Bool),
      (unitBids Arithmetic.counted v P).cost ≤ C * (m + 1) ∧
      (blockValues Arithmetic.counted P u).cost ≤ C * (m + 1) ∧
      (thresholds Arithmetic.counted x y).cost ≤ C * (m + 1) ∧
      (pairComparison Arithmetic.counted x y lower).cost ≤ C * (m + 1) ∧
      (riseAlg Arithmetic.counted v P h).cost ≤ C * (m + 1) ∧
      (recoverAlg Arithmetic.counted P u before).cost ≤ C * (m + 1) := by
  let R := n + 2 ^ n * (n + 1) ^ 2
  let C := n + n * n + 3 + 4 + R + (n + 1) ^ 2
  refine ⟨C, ?_⟩
  intro m k hk v P u x y h lower before
  have H (tc : ℕ) (h : tc ≤ C) : tc * (m + 1) ≤ C * (m + 1) := Nat.mul_le_mul_right _ h
  have hpow : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hk
  refine ⟨(unitBids_cost v P).trans ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
    (H n (by dsimp [C]; omega))), ?_, ?_, ?_, ?_, ?_⟩
  · apply (blockValues_cost P u).trans
    have hb : (k + 1) * (m * n) ≤ (n * n) * (m + 1) := by
      calc
        _ ≤ n * ((m + 1) * n) := by gcongr; exact Nat.le_succ m
        _ = _ := by ring
    exact hb.trans (H _ (by dsimp [C]; omega))
  · have hb : m * 3 ≤ 3 * (m + 1) := by omega
    exact (thresholds_cost x y).trans (hb.trans (H _ (by dsimp [C]; omega)))
  · have hb : m * 4 ≤ 4 * (m + 1) := by omega
    exact (pairComparison_cost x y lower).trans (hb.trans (H _ (by dsimp [C]; omega)))
  · apply (rise_cost v P h).trans
    apply Nat.le_trans _ (H R (by dsimp [C]; omega))
    have hc : n * (m * (n + 1) + 1) ≤ (n + 1) ^ 2 * (m + 1) := by
      calc
        _ ≤ (n + 1) * (m * (n + 1) + (n + 1)) := by gcongr <;> omega
        _ = _ := by ring
    calc
      _ ≤ n + n * m + 2 ^ n * ((n + 1) ^ 2 * (m + 1)) := by gcongr
      _ = R * (m + 1) := by dsimp [R]; ring
  · apply (recover_cost P u before).trans
    apply Nat.le_trans _ (H ((n + 1) ^ 2) (by dsimp [C]; omega))
    calc
      _ ≤ (n + 1) * (m * (n + 1)) + (n + 1) * (n + 1) := by gcongr <;> omega
      _ = _ := by ring

theorem merge_expand_cost (n : ℕ) : ∃ C : ℕ, ∀ (k : ℕ), k + 2 ≤ n →
    ∀ (P : BlockData ℚ n (k + 2)) (A B : Fin (k + 2)) (hne : A ≠ B) (ρ : ℚ)
      (h : Fin (k + 1) → ℚ), (mergeAlg Arithmetic.counted P A B hne ρ).cost +
        (expandAlg Arithmetic.counted A B hne ρ h).cost ≤ C := by
  refine ⟨2 * n + 6, ?_⟩
  intro k hk P A B hne ρ h
  simp [mergeAlg, expandAlg, factors, Arithmetic.counted, Arithmetic.tabulate_cost]
  omega

private theorem zero_matches (s : Script.Memory) : s.HasValue .zero 0 := by
  simp [Script.Memory.HasValue, Script.Memory.get]

private theorem one_matches (s : Script.Memory) : s.HasValue .one 1 := by
  simp [Script.Memory.HasValue, Script.Memory.get]

private theorem table_extends {s t : Script.Memory} {d e : ℕ} (ht : s.Extends t)
    {r : Fin d → Fin e → Register} {q : Fin d → Fin e → ℚ}
    (h : TableMatches s r q) : TableMatches t r q :=
  fun i g => (h i g).of_extends ht

private theorem blockMaximum_refines (s : Script.Memory) (label : Fin n → Fin k) (B : Fin k)
    (r : Fin n → Register) (q : Fin n → ℚ) (h : ∀ i, s.HasValue (r i) (q i)) :
    Script.Refines Script.Memory.HasValue s (blockMaximum Script.operations label B r)
      (blockMaximum Arithmetic.counted label B q) := by
  unfold blockMaximum
  refine Script.foldlM_refines (zero_matches s) ?_
  intro t ht a b i _ hab
  split
  · unfold Arithmetic.maximum
    refine (Script.compare_refines .le hab ((h i).of_extends ht)).bind ?_
    intro u x y hu hxy
    subst y
    split
    · exact Script.Refines.pure ((h i).of_extends (ht.trans hu))
    · exact Script.Refines.pure (hab.of_extends hu)
  · exact Script.Refines.pure hab

theorem unitBids_refines (s : Script.Memory) (r : Fin n → Fin m → Register)
    (q : Fin n → Fin m → ℚ) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (h : TableMatches s r q) (hP : BlocksMatch s P Q) :
    Script.Refines TableMatches s (unitBids Script.operations r P)
      (unitBids Arithmetic.counted q Q) := by
  unfold unitBids
  apply Script.tabulate_refines (P := fun t (a : Fin m → Register) (b : Fin m → ℚ) =>
    ∀ g, t.HasValue (a g) (b g))
  · exact fun t u a b hu hab g => (hab g).of_extends hu
  intro t ht i
  apply Script.tabulate_refines (P := Script.Memory.HasValue)
  · exact fun t u a b hu hab => hab.of_extends hu
  intro u hu g
  exact Script.arithmetic_refines .mul ((hP.2 i).of_extends (ht.trans hu)) ((h i g).of_extends (ht.trans hu))

theorem blockValues_refines (s : Script.Memory) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (hblock : P.block = Q.block) (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ)
    (h : TableMatches s r q) :
    Script.Refines TableMatches s (blockValues Script.operations P r)
      (blockValues Arithmetic.counted Q q) := by
  unfold blockValues
  simp only [hblock]
  apply Script.tabulate_refines (P := fun t (a : Fin m → Register) (b : Fin m → ℚ) =>
    ∀ g, t.HasValue (a g) (b g))
  · exact fun t u a b hu hab g => (hab g).of_extends hu
  intro t ht B
  apply Script.tabulate_refines (P := Script.Memory.HasValue)
  · exact fun t u a b hu hab => hab.of_extends hu
  intro u hu g
  exact blockMaximum_refines u Q.block B _ _ (fun i => (h i g).of_extends (ht.trans hu))

theorem thresholds_refines (s : Script.Memory) (xr yr : Fin m → Register) (xq yq : Fin m → ℚ)
    (hx : ∀ g, s.HasValue (xr g) (xq g)) (hy : ∀ g, s.HasValue (yr g) (yq g)) :
    Script.Refines (fun t => List.Forall₂ t.HasValue) s (thresholds Script.operations xr yr)
      (thresholds Arithmetic.counted xq yq) := by
  unfold thresholds
  refine Script.foldlM_refines List.Forall₂.nil ?_
  intro t ht a b g _ hab
  refine (Script.compare_refines .lt (zero_matches t) ((hx g).of_extends ht)).bind ?_
  intro u ur uq hu he
  subst uq
  refine (Script.compare_refines .lt (zero_matches u) ((hy g).of_extends (ht.trans hu))).bind ?_
  intro w vr vq hw he
  subst vq
  split
  · refine (Script.arithmetic_refines .div
      ((hy g).of_extends (ht.trans (hu.trans hw)))
      ((hx g).of_extends (ht.trans (hu.trans hw)))).bind ?_
    intro z ρr ρq hz hρ
    exact Script.Refines.pure (List.Forall₂.cons hρ
      (List.Forall₂.imp (fun _ _ h => h.of_extends (hu.trans (hw.trans hz))) hab))
  · exact Script.Refines.pure (List.Forall₂.imp (fun _ _ h => h.of_extends (hu.trans hw)) hab)

theorem pairComparison_refines (s : Script.Memory) (xr yr : Fin m → Register) (xq yq : Fin m → ℚ)
    (hx : ∀ g, s.HasValue (xr g) (xq g)) (hy : ∀ g, s.HasValue (yr g) (yq g))
    (lr : Option Register) (lq : Option ℚ)
    (hl : match lr, lq with | none, none => True | some r, some q => s.HasValue r q | _, _ => False) :
    Script.Refines (fun _ a b => a = b) s (pairComparison Script.operations xr yr lr)
      (pairComparison Arithmetic.counted xq yq lq) := by
  apply Script.Refines.mono (P := fun _ a b => ∀ g, a g = b g)
  · apply Script.tabulate_refines (P := fun _ a b => a = b)
    · exact fun t u a b hu hab => hab
    intro t ht g
    refine (Script.compare_refines .lt (zero_matches t) ((hx g).of_extends ht)).bind ?_
    intro u ur uq hu he
    subst uq
    refine (Script.compare_refines .lt (zero_matches u) ((hy g).of_extends (ht.trans hu))).bind ?_
    intro w vr vq hw he
    subst vq
    split
    · cases lr with
      | none =>
          cases lq with
          | none => exact Script.Refines.pure rfl
          | some q => exact False.elim hl
      | some r =>
          cases lq with
          | none => exact False.elim hl
          | some q =>
              refine (Script.arithmetic_refines .div
                ((hy g).of_extends (ht.trans (hu.trans hw)))
                ((hx g).of_extends (ht.trans (hu.trans hw)))).bind ?_
              intro z ρr ρq hz hρ
              exact Script.compare_refines .lt
                (Script.Memory.HasValue.of_extends hl (ht.trans (hu.trans (hw.trans hz)))) hρ
    · exact Script.Refines.pure rfl
  · exact fun _ _ _ h => funext h

private theorem factors_refines (s : Script.Memory) (ρr : Register) (ρq : ℚ)
    (hρ : s.HasValue ρr ρq) :
    Script.Refines (fun t r q => t.HasValue r.1 q.1 ∧ t.HasValue r.2 q.2) s
      (factors Script.operations ρr) (factors Arithmetic.counted ρq) := by
  refine (Script.arithmetic_refines .add (one_matches s) hρ).bind ?_
  intro t dr dq ht hd
  refine (Script.arithmetic_refines .div (hρ.of_extends ht) hd).bind ?_
  intro u ar aq hu ha
  refine (Script.arithmetic_refines .div (one_matches u) (hd.of_extends hu)).bind ?_
  intro w br bq hw hb
  exact Script.Refines.pure ⟨ha.of_extends hw, hb⟩

private theorem selectFactor_refines (s : Script.Memory) (A B : Fin (k + 2))
    (r : Register × Register) (q : ℚ × ℚ) (C : Fin (k + 2))
    (h : s.HasValue r.1 q.1 ∧ s.HasValue r.2 q.2) :
    s.HasValue (selectFactor Script.operations A B r C)
      (selectFactor Arithmetic.counted A B q C) := by
  unfold selectFactor
  split
  · exact h.1
  · split
    · exact h.2
    · exact one_matches s

theorem merge_refines (s : Script.Memory) (P : BlockData Register n (k + 2))
    (Q : BlockData ℚ n (k + 2)) (hP : BlocksMatch s P Q)
    (A B : Fin (k + 2)) (hne : A ≠ B) (ρr : Register) (ρq : ℚ) (hρ : s.HasValue ρr ρq) :
    Script.Refines BlocksMatch s (mergeAlg Script.operations P A B hne ρr)
      (mergeAlg Arithmetic.counted Q A B hne ρq) := by
  unfold mergeAlg
  refine (factors_refines s ρr ρq hρ).bind ?_
  intro t r q ht hr
  refine (Script.tabulate_refines (P := Script.Memory.HasValue)
    (fun t u a b hu h => h.of_extends hu) ?_).bind ?_
  · intro u hu i
    rw [hP.1]
    exact Script.arithmetic_refines .mul
      (selectFactor_refines u A B r q (Q.block i) ⟨hr.1.of_extends hu, hr.2.of_extends hu⟩)
      ((hP.2 i).of_extends (ht.trans hu))
  · intro u ar aq hu ha
    exact Script.Refines.pure ⟨by rw [hP.1], ha⟩

theorem expand_refines (s : Script.Memory) (A B : Fin (k + 2)) (hne : A ≠ B)
    (ρr : Register) (ρq : ℚ) (hρ : s.HasValue ρr ρq)
    (r : Fin (k + 1) → Register) (q : Fin (k + 1) → ℚ) (h : ∀ i, s.HasValue (r i) (q i)) :
    Script.Refines (fun t x y => ∀ i, t.HasValue (x i) (y i)) s
      (expandAlg Script.operations A B hne ρr r) (expandAlg Arithmetic.counted A B hne ρq q) := by
  unfold expandAlg
  refine (factors_refines s ρr ρq hρ).bind ?_
  intro t fr fq ht hf
  apply Script.tabulate_refines (P := Script.Memory.HasValue)
  · exact fun t u a b hu hab => hab.of_extends hu
  intro u hu C
  exact Script.arithmetic_refines .mul
    (selectFactor_refines u A B fr fq C ⟨hf.1.of_extends hu, hf.2.of_extends hu⟩)
    ((h _).of_extends (ht.trans hu))

private theorem every_refines {α : Type} (s : Script.Memory) (xs : List α)
    (r : α → Script Bool) (q : α → Counted Bool)
    (h : ∀ t, s.Extends t → ∀ i ∈ xs, Script.Refines (fun _ a b => a = b) t (r i) (q i)) :
    Script.Refines (fun _ a b => a = b) s (every xs r) (every xs q) := by
  unfold every
  refine Script.foldlM_refines rfl ?_
  intro t ht a b i hi hab
  subst b
  refine (h t ht i hi).bind ?_
  intro u x y hu he
  subst y
  exact Script.Refines.pure rfl

private theorem scanSum_refines (s : Script.Memory) (r : Fin m → Script Bool) (q : Fin m → Counted Bool)
    (h : ∀ t, s.Extends t → ∀ i, Script.Refines (fun _ a b => a = b) t (r i) (q i))
    (vr : Fin m → Register) (vq : Fin m → ℚ) (hv : ∀ i, s.HasValue (vr i) (vq i)) :
    Script.Refines Script.Memory.HasValue s (scanSum Script.operations r vr) (scanSum Arithmetic.counted q vq) := by
  unfold scanSum
  refine Script.foldlM_refines (zero_matches s) ?_
  intro t ht a b i hm hab
  refine (h t ht i).bind ?_
  intro u x y hu he
  subst y
  split
  · exact Script.arithmetic_refines .add (hab.of_extends hu) ((hv i).of_extends (ht.trans hu))
  · exact Script.Refines.pure (hab.of_extends hu)

private theorem restricted_refines (s : Script.Memory) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (hl : P.block = Q.block) (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ)
    (h : TableMatches s r q) (T : Finset (Fin k)) (i : Fin n) :
    Script.Refines Script.Memory.HasValue s (restricted Script.operations P r T i)
      (restricted Arithmetic.counted Q q T i) := by
  unfold restricted
  simp only [hl]
  refine scanSum_refines s _ _ ?_ _ _ (h i)
  intro t ht g
  refine every_refines t _ _ _ ?_
  intro u hu j _
  split
  · exact Script.Refines.pure rfl
  · have hj := (h j g).of_extends (ht.trans hu)
    have hi := (h i g).of_extends (ht.trans hu)
    split
    · exact Script.compare_refines .lt hj hi
    · exact Script.compare_refines .le hj hi

private theorem canRaise_refines (s : Script.Memory) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (hl : P.block = Q.block) (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ)
    (h : TableMatches s r q) (T : Finset (Fin k)) :
    Script.Refines (fun _ a b => a = b) s (canRaise Script.operations P r T)
      (canRaise Arithmetic.counted Q q T) := by
  unfold canRaise
  simp only [hl]
  refine every_refines s _ _ _ ?_
  intro t ht i _
  split
  · refine (restricted_refines t P Q hl r q (table_extends ht h) T i).bind ?_
    intro u a b hu hab
    exact Script.compare_refines .lt hab (one_matches u)
  · exact Script.Refines.pure rfl

theorem rise_refines (s : Script.Memory) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (hP : BlocksMatch s P Q) (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ)
    (h : TableMatches s r q) (wr : Fin k → Register) (wq : Fin k → ℚ)
    (hw : ∀ i, s.HasValue (wr i) (wq i)) :
    Script.Refines (fun _ a b => a = b) s (riseAlg Script.operations r P wr)
      (riseAlg Arithmetic.counted q Q wq) := by
  unfold riseAlg
  refine (Script.tabulate_refines (P := Script.Memory.HasValue)
    (fun t u a b hu h => h.of_extends hu) ?_).bind ?_
  · intro t ht i
    rw [hP.1]
    exact Script.arithmetic_refines .mul ((hP.2 i).of_extends ht) ((hw _).of_extends ht)
  · intro t vr vq ht hv
    refine (Script.tabulate_refines (P := fun t (r : Fin m → Register) (q : Fin m → ℚ) =>
      ∀ g, t.HasValue (r g) (q g))
      (fun t u a b hu h g => (h g).of_extends hu) ?_).bind ?_
    · intro u hu i
      apply Script.tabulate_refines (P := Script.Memory.HasValue)
      · exact fun t u a b hu h => h.of_extends hu
      intro w hw g
      exact Script.arithmetic_refines .mul ((hv i).of_extends (hu.trans hw))
        ((h i g).of_extends (ht.trans (hu.trans hw)))
    · intro u ar aq hu ha
      refine Script.foldlM_refines (P := fun _ (a b : Finset (Fin k)) => a = b) rfl ?_
      intro w hw ar' aq' T hT he
      subst aq'
      refine (canRaise_refines w P Q hP.1 ar aq (table_extends hw ha) T).bind ?_
      intro z rr rq hz hr
      subst rq
      split <;> exact Script.Refines.pure rfl

private theorem contribution_refines (s : Script.Memory)
    (P : BlockData Register n k) (Q : BlockData ℚ n k) (hl : P.block = Q.block)
    (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ) (h : TableMatches s r q)
    (before : Fin k → Fin k → Fin m → Bool) (i : Fin n) :
    Script.Refines Script.Memory.HasValue s (contribution Script.operations P r before i)
      (contribution Arithmetic.counted Q q before i) := by
  unfold contribution
  simp only [hl]
  refine scanSum_refines s _ _ ?_ _ _ (h i)
  intro t ht g
  split
  · refine every_refines t _ _ _ ?_
    intro u hu j _
    split
    · exact Script.compare_refines .lt ((h j g).of_extends (ht.trans hu))
        ((h i g).of_extends (ht.trans hu))
    · exact Script.Refines.pure rfl
  · exact Script.Refines.pure rfl

theorem recover_refines (s : Script.Memory) (P : BlockData Register n k) (Q : BlockData ℚ n k)
    (hl : P.block = Q.block) (r : Fin n → Fin m → Register) (q : Fin n → Fin m → ℚ)
    (h : TableMatches s r q) (before : Fin k → Fin k → Fin m → Bool) :
    Script.Refines (fun t x y => ∀ i, t.HasValue (x i) (y i)) s
      (recoverAlg Script.operations P r before) (recoverAlg Arithmetic.counted Q q before) := by
  unfold recoverAlg
  refine (Script.tabulate_refines (P := Script.Memory.HasValue)
    (fun t u a b hu h => h.of_extends hu) ?_).bind ?_
  · intro t ht i
    exact contribution_refines t P Q hl r q (table_extends ht h) before i
  · intro t a b ht hab
    apply Script.tabulate_refines (P := Script.Memory.HasValue)
    · exact fun t u a b hu h => h.of_extends hu
    intro u hu B
    simp only [hl]
    refine (blockMaximum_refines u Q.block B a b (fun i => (hab i).of_extends hu)).bind ?_
    intro w cr cq hw hc
    exact Script.arithmetic_refines .div (one_matches w) hc

end BlockOperations

end EF1FPO.FixedAgents
