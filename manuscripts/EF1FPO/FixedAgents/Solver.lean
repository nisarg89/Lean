import EF1FPO.FixedAgents.BlockOperations
import EF1FPO.FixedAgents.ThresholdSearch

/-! Recursive greatest-scale computation. The number of blocks is `k+1`.
Merging two blocks decreases `k` exactly once at each recursive query. -/

set_option autoImplicit false

open scoped BigOperators

namespace EF1FPO.FixedAgents

open ArithmeticPrograms
open BlockOperations

private structure BlockPair (k : ℕ) where
  left : Fin k
  right : Fin k
  distinct : left ≠ right

private def blockPairs (k : ℕ) : List (BlockPair k) :=
  (List.finRange k).flatMap fun a =>
    (List.finRange k).filterMap fun b => if h : a ≠ b then some ⟨a, b, h⟩ else none

private def probe {R : Type} {M : Type → Type} [Monad M] {n m k : ℕ} (ops : Arithmetic R M)
    (v : Fin n → Fin m → R) (P : BlockData R n (k + 2))
    (solveMerged : BlockData R n (k + 1) → M (Fin (k + 1) → R))
    (pair : BlockPair (k + 2)) (ρ : R) : M (Sum (Fin (k + 2) → R) Bool) := do
  let merged ← mergeAlg ops P pair.left pair.right pair.distinct ρ
  let z ← solveMerged merged
  let h ← expandAlg ops pair.left pair.right pair.distinct ρ z
  let T ← riseAlg ops v P h
  if T = ∅ then return .inl h else return .inr (decide (pair.left ∈ T))

private def searchPairs {R : Type} {M : Type → Type} [Monad M] {m k : ℕ} (ops : Arithmetic R M)
    (bids : Fin k → Fin m → R) (query : BlockPair k → R → M (Sum (Fin k → R) Bool)) :
    List (BlockPair k) → M (Sum (Fin k → R) (Fin k → Fin k → Fin m → Bool))
  | [] => pure (.inr (fun _ _ _ => false))
  | pair :: pairs => do
      let ts ← thresholds ops (bids pair.left) (bids pair.right)
      let sorted ← ThresholdSearch.sort ops.le ts
      match ← ThresholdSearch.locate (query pair) sorted with
      | .inl h => return .inl h
      | .inr cut =>
          let before ← pairComparison ops (bids pair.left) (bids pair.right) cut
          match ← searchPairs ops bids query pairs with
          | .inl h => return .inl h
          | .inr prior =>
              return .inr (fun a b g => if a = pair.left ∧ b = pair.right then before g else prior a b g)

def solveAlg {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (v : Fin n → Fin m → R) :
    {k : ℕ} → BlockData R n (k + 1) → M (Fin (k + 1) → R)
  | 0, P => do
      let u ← unitBids ops v P
      recoverAlg ops P u (fun _ _ _ => false)
  | k + 1, P => do
      let u ← unitBids ops v P
      let b ← blockValues ops P u
      match ← searchPairs ops b (probe ops v P (solveAlg ops v (k := k))) (blockPairs (k + 2)) with
      | .inl solution => return solution
      | .inr before => recoverAlg ops P u before

def solveSingletonAlg {R : Type} {M : Type → Type} [Monad M] {n m : ℕ}
    (ops : Arithmetic R M) (hn : 0 < n) (v : Fin n → Fin m → R) : M (Fin n → R) :=
  let solve : (d : ℕ) → 0 < d → (Fin d → Fin m → R) → M (Fin d → R)
    | 0, h, _ => False.elim ((Nat.lt_irrefl 0) h)
    | k + 1, _, w => solveAlg ops w (k := k) ⟨id, fun _ => ops.one⟩
  solve n hn v

private theorem blockPairs_complete {k : ℕ} (p : BlockPair k) : p ∈ blockPairs k := by
  simp only [blockPairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨p.left, p.right, by simp [p.distinct]⟩

private def pairResolved {k m : ℕ} (bids : Fin k → Fin m → ℚ) (q : Fin k → ℝ)
    (before : Fin k → Fin k → Fin m → Bool) (p : BlockPair k) : Prop :=
  (∀ g, before p.left p.right g = true ↔
    q p.left * (bids p.left g : ℝ) < q p.right * (bids p.right g : ℝ)) ∧
  (∀ g, 0 < bids p.left g → 0 < bids p.right g →
    q p.left / q p.right ≠ ((bids p.right g / bids p.left g : ℚ) : ℝ))

private theorem searchPairs_correct {k m : ℕ} (bids : Fin k → Fin m → ℚ) (q : Fin k → ℝ)
    (hbid : ∀ B g, 0 ≤ bids B g) (hpos : ∀ B, 0 < q B) (valid : (Fin k → ℚ) → Prop)
    (query : BlockPair k → ℚ → Counted (Sum (Fin k → ℚ) Bool))
    (hquery : ∀ p ρ, 0 < ρ →
      match (query p ρ).value with
      | .inl out => valid out
      | .inr b => (ρ : ℝ) ≠ q p.left / q p.right ∧ (b = true ↔ (ρ : ℝ) < q p.left / q p.right))
    (pairs : List (BlockPair k)) :
    match (searchPairs Arithmetic.counted bids query pairs).value with
    | .inl out => valid out
    | .inr before => ∀ p ∈ pairs, pairResolved bids q before p := by
  induction pairs with
  | nil => simp [searchPairs]
  | cons p ps ih =>
      let ts := (thresholds Arithmetic.counted (bids p.left) (bids p.right)).value
      let sorted := (ThresholdSearch.sort Arithmetic.counted.le ts).value
      have hsort := ThresholdSearch.sort_correct ts
      have htest (ρ : ℚ) (hρ : ρ ∈ sorted) :
          match (query p ρ).value with
          | .inl out => valid out
          | .inr b => (ρ : ℝ) ≠ q p.left / q p.right ∧
              (b = true ↔ (ρ : ℝ) < q p.left / q p.right) := by
        have ht : ρ ∈ ts := hsort.2.mem_iff.mp hρ
        obtain ⟨g, hl, hr, rfl⟩ := (thresholds_membership (bids p.left) (bids p.right) ρ).mp ht
        exact hquery p _ (div_pos hr hl)
      have hh := ThresholdSearch.locate_correct (query p) valid (q p.left / q p.right) sorted none
        hsort.1 (by simp) (by simp) (by
          intro x hx
          have h := htest x hx
          cases he : (query p x).value <;> simpa only [he] using h)
      simp only [searchPairs, Counted.value_bind]
      have hsorted : (ThresholdSearch.sort Arithmetic.counted.le
          (thresholds Arithmetic.counted (bids p.left) (bids p.right)).value).value = sorted := rfl
      rw [hsorted]
      cases hz : (ThresholdSearch.locate (query p) sorted).value with
      | inl out => simpa [hz] using hh
      | inr cut =>
          simp only [hz] at hh
          have hcut ρ (hρ : ρ ∈ ts) := hh.2 ρ (hsort.2.mem_iff.mpr hρ)
          let bit := (pairComparison Arithmetic.counted (bids p.left) (bids p.right) cut).value
          have hb := pairComparison_correct (bids p.left) (bids p.right) (q p.left) (q p.right)
            (hpos _) (hpos _) (hbid _) (hbid _) cut hcut
          have hsep (g : Fin m) (hl : 0 < bids p.left g) (hr : 0 < bids p.right g) :=
            Ne.symm ((hcut _ ((thresholds_membership (bids p.left) (bids p.right) _).mpr
              ⟨g, hl, hr, rfl⟩)).1)
          simp only [Counted.value_bind]
          cases hr : (searchPairs Arithmetic.counted bids query ps).value with
          | inl out => simpa [hr] using ih
          | inr prior =>
              simp only [hr] at ih
              intro d hd
              by_cases he : d.left = p.left ∧ d.right = p.right
              · exact ⟨fun g => by simpa [he.1, he.2, bit] using hb g,
                  fun g hl hr => by simpa [he.1, he.2] using hsep g (he.1 ▸ hl) (he.2 ▸ hr)⟩
              · have hdne : d ≠ p := fun e => he (e ▸ ⟨rfl, rfl⟩)
                obtain ⟨hbefore, hseparation⟩ := ih d ((List.mem_cons.mp hd).resolve_left hdne)
                exact ⟨fun g => by simpa [he] using hbefore g, hseparation⟩

private theorem probe_correct (I : Instance) (hp : HasPrivateGoods I) (hcol : PositiveColumns I)
    {k : ℕ} (P : BlockData ℚ I.n (k + 2)) (hP : P.Valid) (q : Fin (k + 2) → ℝ)
    (hq : P.IsGreatestScale I q)
    (recursive : BlockData ℚ I.n (k + 1) → Counted (Fin (k + 1) → ℚ))
    (hrec : ∀ Z : BlockData ℚ I.n (k + 1), Z.Valid →
      Z.IsGreatestScale I (fun B => ((recursive Z).value B : ℝ)))
    (p : BlockPair (k + 2)) (ρ : ℚ) (hρ : 0 < ρ) :
    match (probe Arithmetic.counted I.v P recursive p ρ).value with
    | .inl out => P.IsGreatestScale I (fun B => (out B : ℝ))
    | .inr b => (ρ : ℝ) ≠ q p.left / q p.right ∧ (b = true ↔ (ρ : ℝ) < q p.left / q p.right) := by
  let Z := P.merge p.left p.right p.distinct ρ
  let z := (recursive Z).value
  let h := BlockData.expand p.left p.right p.distinct ρ z
  have hZ : Z.Valid := BlockData.merge_valid hP p.left p.right p.distinct hρ
  have hz := hrec Z hZ
  have hzp := BlockData.greatestScale_positive hZ hz
  have hs := BlockData.expand_greatest_slice p.left p.right p.distinct hρ hz
  rw [← BlockData.cast_expand] at hs
  have hhp : ∀ B, 0 < h B := by
    intro B
    have hh : 0 < z (BlockData.mergeBlock p.left p.right p.distinct B) := Rat.cast_pos.mp (hzp _)
    apply mul_pos _ hh
    simp only [BlockData.mergeFactor]
    split_ifs <;> positivity
  have hrise := rise_correct I P hP hcol h hs.1.1 hhp
  have htest := BlockData.exact_side_test I P hP p.distinct (Rat.cast_pos.mpr hρ) hq hs
    (fun B => Rat.cast_pos.mpr (hhp B)) hrise
  simp only [probe, Counted.value_bind, merge_value, expand_value]
  change (match (if (riseAlg Arithmetic.counted I.v P h).value = ∅ then pure (.inl h) else
      pure (.inr (decide (p.left ∈ (riseAlg Arithmetic.counted I.v P h).value))) :
      Counted (Sum (Fin (k + 2) → ℚ) Bool)).value with
    | .inl out => P.IsGreatestScale I (fun B => (out B : ℝ))
    | .inr b => (ρ : ℝ) ≠ q p.left / q p.right ∧ (b = true ↔ (ρ : ℝ) < q p.left / q p.right))
  by_cases hT : (riseAlg Arithmetic.counted I.v P h).value = ∅
  · simp only [ite_eq_left hT, Counted.value_pure]
    rw [htest.1.mp hT]
    exact hq
  · simp only [ite_eq_right hT, Counted.value_pure]
    exact ⟨fun hEq => hT (htest.1.mpr (htest.2.1.mpr hEq.symm)),
      by simpa only [decide_eq_true_eq] using htest.2.2.1⟩

theorem solve_correct (I : Instance) (hp : HasPrivateGoods I) (hcol : PositiveColumns I)
    {k : ℕ} (P : BlockData ℚ I.n (k + 1)) (hP : P.Valid) :
    P.IsGreatestScale I (fun B => ((solveAlg Arithmetic.counted I.v P).value B : ℝ)) := by
  induction k with
  | zero =>
      let before : Fin 1 → Fin 1 → I.Good → Bool := fun _ _ _ => false
      let q : Fin 1 → ℝ := fun _ => 1
      have hsingle (A B : Fin (0+1)) : A = B := Fin.ext (by have hA := A.isLt; have hB := B.isLt; omega)
      have hsep : P.Separated I q := fun A B hAB _ _ _ => (hAB (hsingle A B)).elim
      have hcomp : ∀ A B, A ≠ B → ∀ g,
          (before A B g = true) ↔ q A * (P.blockValue I A g : ℝ) < q B * (P.blockValue I B g : ℝ) :=
        fun A B hAB _ => (hAB (hsingle A B)).elim
      have hg := P.decodedGoods_eq I hP (q := q) (fun _ => zero_lt_one) hcol
        (before := fun A B g => before A B g = true) hcomp hsep
      simpa only [solveAlg, Counted.value_bind, unitBids_value, recover_value I P hP] using
        P.recover_one_block I hP hp hcol hg
  | succ k ih =>
      obtain ⟨q, hq⟩ := BlockData.greatestScale_exists hP hp
      have hpos := BlockData.greatestScale_positive hP hq
      have hbid (B : Fin (k + 2)) (g : I.Good) : 0 ≤ P.blockValue I B g := by
        let i : I.Agent := ⟨0, I.hn⟩
        have hni : 0 ≤ (if P.block i = B then P.unitBid I i g else 0) := by
          split
          · exact mul_nonneg (hP.coeff_pos i).le (I.nonneg i g)
          · exact le_rfl
        exact hni.trans (Finset.le_sup' (fun j : I.Agent =>
          if P.block j = B then P.unitBid I j g else 0) (Finset.mem_univ i))
      let query := probe Arithmetic.counted I.v P (solveAlg Arithmetic.counted I.v (k := k))
      have frame := searchPairs_correct (P.blockValue I) q hbid hpos
        (fun out => P.IsGreatestScale I (fun B => (out B : ℝ))) query
        (fun p ρ hρ => by
          have h := probe_correct I hp hcol P hP q hq _ ih p ρ hρ
          cases he : (query p ρ).value <;> {
            simp only [query] at he
            simpa only [he] using h
          })
        (blockPairs (k + 2))
      simp only [solveAlg, Counted.value_bind, unitBids_value, blockValues_value I P hP]
      have heQuery : probe Arithmetic.counted I.v P (solveAlg Arithmetic.counted I.v (k := k)) =
          query := rfl
      rw [heQuery]
      cases hr : (searchPairs Arithmetic.counted (P.blockValue I) query (blockPairs (k + 2))).value with
      | inl solution =>
          rw [hr] at frame
          exact frame
      | inr before =>
          rw [hr] at frame
          have hcmp (A B : Fin (k + 2)) (hab : A ≠ B) (g : I.Good) :
              before A B g = true ↔
                q A * (P.blockValue I A g : ℝ) < q B * (P.blockValue I B g : ℝ) :=
            (frame ⟨A, B, hab⟩ (blockPairs_complete ⟨A, B, hab⟩)).1 g
          have hsep : P.Separated I q := fun A B hab =>
            (frame ⟨A, B, hab⟩ (blockPairs_complete ⟨A, B, hab⟩)).2
          have hg := P.decodedGoods_eq I hP hpos hcol
            (before := fun A B g => before A B g = true) hcmp hsep
          simp only [recover_value I P hP]
          have he := funext (P.recover_greatest I hP hp hcol hq hsep hg)
          rwa [he]

theorem solveSingleton_correct (I : Instance) (hp : HasPrivateGoods I) (hcol : PositiveColumns I) :
    (BlockData.singletonBlocks I.n).IsGreatestScale I
      (fun i => ((solveSingletonAlg Arithmetic.counted I.hn I.v).value i : ℝ)) := by
  cases I with
  | mk n m hn v hnon =>
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ k =>
      exact solve_correct _ hp hcol _ (BlockData.singletonBlocks_valid _)

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (C : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ C) : (xs.flatMap f).length ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      exact (Nat.add_le_add (h a (by simp)) (ih (fun w hw => h w (by simp [hw])))).trans (by omega)

private theorem blockPairs_length (k : ℕ) : (blockPairs k).length ≤ k * k := by
  unfold blockPairs
  refine (flatMap_length_le _ _ k ?_).trans (by simp)
  intro x _
  exact (List.length_filterMap_le _ _).trans (by simp)

private theorem searchPairs_cost {k m : ℕ} (b : Fin k → Fin m → ℚ)
    (q : BlockPair k → ℚ → Counted (Sum (Fin k → ℚ) Bool)) (Q : ℕ)
    (hq : ∀ p ρ, (q p ρ).cost ≤ Q) (pairs : List (BlockPair k)) :
    (searchPairs Arithmetic.counted b q pairs).cost ≤
      pairs.length * (logAllowance m * (Q + 8 * (m + 1))) := by
  let L := logAllowance m
  have hL : 1 ≤ L := logAllowance_pos m
  let allowance := L * (Q + 8 * (m + 1))
  induction pairs with
  | nil => simp [searchPairs]
  | cons p ps ih =>
      let ts := (thresholds Arithmetic.counted (b p.left) (b p.right)).value
      let sorted := (ThresholdSearch.sort Arithmetic.counted.le ts).value
      have hlen : sorted.length ≤ m := (ThresholdSearch.sort_correct ts).2.length_eq.le.trans
        (thresholds_length (b p.left) (b p.right))
      have ht := thresholds_cost (b p.left) (b p.right)
      have hs : (ThresholdSearch.sort Arithmetic.counted.le ts).cost ≤ m * L := by
        apply (ThresholdSearch.sort_cost ts).trans
        have hts := thresholds_length (b p.left) (b p.right)
        exact Nat.mul_le_mul hts ((Nat.clog_mono_right 2 (hts.trans (Nat.le_succ _))).trans
          (clog_le_logAllowance m))
      have hl : (ThresholdSearch.locate (q p) sorted).cost ≤ L * Q := by
        apply (ThresholdSearch.locate_cost sorted none Q (fun ρ _ => hq p ρ)).trans
        exact Nat.mul_le_mul_right _ ((Nat.clog_mono_right 2 (Nat.add_le_add_right hlen 1)).trans
          (clog_le_logAllowance m))
      have hsummed : m * 3 + (m * L + (L * Q + m * 4)) ≤ allowance := by
        calc
          _ ≤ L * (m * 3) + (m * L + (L * Q + L * (m * 4))) := by
            have ha := Nat.mul_le_mul_right (m * 3) hL
            have hb := Nat.mul_le_mul_right (m * 4) hL
            omega
          _ = L * (Q + 8 * m) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      have hrest : (searchPairs Arithmetic.counted b q ps).cost ≤ ps.length * allowance := ih
      dsimp only [ts] at hs
      simp only [searchPairs, Counted.cost_bind]
      change _ + (_ + ((ThresholdSearch.locate (q p) sorted).cost + _)) ≤ (p :: ps).length * allowance
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      cases hz : (ThresholdSearch.locate (q p) sorted).value with
      | inl out =>
          simp only [Counted.cost_pure]
          omega
      | inr cut =>
          simp only [Counted.cost_bind]
          have hc := pairComparison_cost (b p.left) (b p.right) cut
          cases hr : (searchPairs Arithmetic.counted b q ps).value <;> simp only [Counted.cost_pure] <;> omega

private def recursiveConstant (n C D : ℕ) : ℕ → ℕ
  | 0 => 2 * C
  | k + 1 => 3 * C + n * n * (recursiveConstant n C D k + D + C + 8)

/-- Numerical solution of the recurrence with the precise exponent measured
from the first (one-block, linear-cost) call. -/
theorem solve_cost (n : ℕ) : ∃ C : ℕ, ∀ (m k : ℕ), k + 1 ≤ n →
    ∀ (v : Fin n → Fin m → ℚ) (P : BlockData ℚ n (k + 1)),
      (solveAlg Arithmetic.counted v P).cost ≤ C * (m + 1) * logAllowance m ^ k := by
  obtain ⟨C, hC⟩ := linear_cost n
  obtain ⟨D, hD⟩ := merge_expand_cost n
  let coeff := recursiveConstant n C D
  let total := ∑ j ∈ Finset.range (n + 1), coeff j
  refine ⟨total, fun m k hk v P => ?_⟩
  suffices aux : (solveAlg Arithmetic.counted v P).cost ≤ coeff k * (m + 1) * logAllowance m ^ k by
    have hc : coeff k ≤ total := Finset.single_le_sum (fun j _ => Nat.zero_le _) (by simp; omega)
    exact aux.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  let L := logAllowance m
  have hL : 1 ≤ L := logAllowance_pos m
  induction k with
  | zero =>
      let u := (unitBids Arithmetic.counted v P).value
      have h := hC m 0 hk v P u (fun _ => 0) (fun _ => 0) (fun _ => 0) none (fun _ _ _ => false)
      simp only [solveAlg, Counted.cost_bind, coeff, recursiveConstant, pow_zero, Nat.mul_one]
      calc
        _ ≤ C * (m + 1) + C * (m + 1) := Nat.add_le_add h.1 h.2.2.2.2.2
        _ = _ := by ring
  | succ k ih =>
      let F := (m + 1) * L ^ k
      let u := (unitBids Arithmetic.counted v P).value
      let b := (blockValues Arithmetic.counted P u).value
      let q := probe Arithmetic.counted v P (solveAlg Arithmetic.counted v (k := k))
      have hF : m + 1 ≤ F := by
        have hp : 1 ≤ L ^ k := Nat.pow_pos (by omega)
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m + 1) hp
      have h (before : Fin (k + 2) → Fin (k + 2) → Fin m → Bool) :=
        hC m (k + 1) hk v P u (fun _ => 0) (fun _ => 0) (fun _ => 0) none before
      have hprobe (p : BlockPair (k + 2)) (ρ : ℚ) : (q p ρ).cost ≤ (coeff k + D + C) * F := by
        let P' := (mergeAlg Arithmetic.counted P p.left p.right p.distinct ρ).value
        let z := (solveAlg Arithmetic.counted v P').value
        let ext := (expandAlg Arithmetic.counted p.left p.right p.distinct ρ z).value
        have hd := hD k hk P p.left p.right p.distinct ρ z
        have hc := (hC m (k + 1) hk v P u (fun _ => 0) (fun _ => 0) ext none (fun _ _ _ => false)).2.2.2.2.1
        have hrec := ih (by omega) P'
        have hcF := hc.trans (Nat.mul_le_mul_left C hF)
        have hdF : D ≤ D * F := by
          have hfp : 1 ≤ F := by omega
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hfp
        have hrecF : (solveAlg Arithmetic.counted v P').cost ≤ coeff k * F := by
          simpa [F, L, Nat.mul_assoc] using hrec
        dsimp only [ext, z, P'] at hrecF hd hcF
        simp only [q, probe, Counted.cost_bind, apply_ite Counted.cost, Counted.cost_pure,
          ite_self, Nat.add_zero]
        calc
          _ ≤ coeff k * F + D * F + C * F := by omega
          _ = _ := by ring
      have hs := searchPairs_cost b q ((coeff k + D + C) * F) hprobe (blockPairs (k + 2))
      have hcount : (blockPairs (k + 2)).length ≤ n * n :=
        (blockPairs_length _).trans (Nat.mul_le_mul hk hk)
      have hs' : (searchPairs Arithmetic.counted b q (blockPairs (k + 2))).cost ≤
          n * n * (L * ((coeff k + D + C + 8) * F)) := by
        refine hs.trans (Nat.mul_le_mul hcount (Nat.mul_le_mul_left L ?_))
        calc
          _ ≤ (coeff k + D + C) * F + 8 * F := Nat.add_le_add_left (Nat.mul_le_mul_left 8 hF) _
          _ = _ := by ring
      have hfront : (unitBids Arithmetic.counted v P).cost + (blockValues Arithmetic.counted P u).cost ≤
          2 * C * (m + 1) := by
        have h0 := h (fun _ _ _ => false)
        calc
          _ ≤ C * (m + 1) + C * (m + 1) := Nat.add_le_add h0.1 h0.2.1
          _ = _ := by ring
      have htotal : 3 * C * (m + 1) + n * n * (L * ((coeff k + D + C + 8) * F)) ≤
          coeff (k + 1) * (m + 1) * L ^ (k + 1) := by
        have hlF : (m + 1) ≤ L * F := by
          exact hF.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right F hL)
        calc
          _ ≤ 3 * C * (L * F) + n * n * (L * ((coeff k + D + C + 8) * F)) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hlF) _
          _ = _ := by
            change _ = recursiveConstant n C D (k + 1) * (m + 1) * L ^ (k + 1)
            rw [recursiveConstant, Nat.pow_succ]
            dsimp [F, coeff]
            ring
      simp only [solveAlg, Counted.cost_bind]
      apply Nat.le_trans _ htotal
      rw [show 3 * C * (m + 1) = 2 * C * (m + 1) + C * (m + 1) by ring]
      change _ + (_ + ((searchPairs Arithmetic.counted b q (blockPairs (k + 2))).cost + _)) ≤ _
      dsimp only [u] at hfront
      cases hz : (searchPairs Arithmetic.counted b q (blockPairs (k + 2))).value with
      | inl sol => simp only [Counted.cost_pure]; omega
      | inr before =>
          have hrec := (h before).2.2.2.2.2
          dsimp only [u] at hrec
          dsimp only
          omega

theorem solveSingleton_cost (n : ℕ) : ∃ C : ℕ, ∀ (m : ℕ) (hn : 0 < n)
    (v : Fin n → Fin m → ℚ),
    (solveSingletonAlg Arithmetic.counted hn v).cost ≤ C * (m + 1) * logAllowance m ^ (n - 1) := by
  obtain ⟨C, hC⟩ := solve_cost n
  refine ⟨C, ?_⟩
  cases n with
  | zero => intro _ h; omega
  | succ k =>
      intro m hn v
      change (solveAlg Arithmetic.counted v ⟨id, fun _ => (1 : ℚ)⟩).cost ≤ _
      exact hC m k (Nat.le_refl _) v ⟨id, fun _ => (1 : ℚ)⟩

private def ScalesMatch {k : ℕ} (s : Script.Memory) (r : Fin k → Register) (q : Fin k → ℚ) : Prop :=
  ∀ i, s.HasValue (r i) (q i)

private def ResultsMatch {k : ℕ} {α : Type} (s : Script.Memory) :
    Sum (Fin k → Register) α → Sum (Fin k → ℚ) α → Prop
  | .inl r, .inl q => ScalesMatch s r q
  | .inr r, .inr q => r = q
  | _, _ => False

private theorem probe_refines {n m k : ℕ} (s : Script.Memory)
    (vr : Fin n → Fin m → Register) (vq : Fin n → Fin m → ℚ)
    (pr : BlockData Register n (k + 2)) (pq : BlockData ℚ n (k + 2))
    (hv : TableMatches s vr vq) (hp : BlocksMatch s pr pq)
    (recR : BlockData Register n (k + 1) → Script (Fin (k + 1) → Register))
    (recQ : BlockData ℚ n (k + 1) → Counted (Fin (k + 1) → ℚ))
    (ih : ∀ t, s.Extends t → ∀ r q, BlocksMatch t r q →
      Script.Refines ScalesMatch t (recR r) (recQ q))
    (p : BlockPair (k + 2)) (ρr : Register) (ρq : ℚ) (hρ : s.HasValue ρr ρq) :
    Script.Refines ResultsMatch s (probe Script.operations vr pr recR p ρr)
      (probe Arithmetic.counted vq pq recQ p ρq) := by
  unfold probe
  refine (merge_refines s pr pq hp p.left p.right p.distinct ρr ρq hρ).bind ?_
  intro t xr xq ht hx
  refine (ih t ht xr xq hx).bind ?_
  intro u zr zq hu hz
  refine (expand_refines u p.left p.right p.distinct ρr ρq (hρ.of_extends (ht.trans hu)) zr zq hz).bind ?_
  intro w hr hq hw hh
  have he := ht.trans (hu.trans hw)
  refine (rise_refines w pr pq ⟨hp.1, fun i => (hp.2 i).of_extends he⟩ vr vq
    (fun i g => (hv i g).of_extends he) hr hq hh).bind ?_
  intro z tr tq hz htq
  subst tq
  split
  · exact Script.Refines.pure (fun i => (hh i).of_extends hz)
  · exact Script.Refines.pure rfl

private theorem searchPairs_refines {k m : ℕ} (s : Script.Memory)
    (br : Fin k → Fin m → Register) (bq : Fin k → Fin m → ℚ)
    (hb : TableMatches s br bq)
    (qr : BlockPair k → Register → Script (Sum (Fin k → Register) Bool))
    (qq : BlockPair k → ℚ → Counted (Sum (Fin k → ℚ) Bool))
    (hquery : ∀ t, s.Extends t → ∀ p r q, t.HasValue r q → Script.Refines ResultsMatch t (qr p r) (qq p q))
    (pairs : List (BlockPair k)) :
    Script.Refines ResultsMatch s (searchPairs Script.operations br qr pairs)
      (searchPairs Arithmetic.counted bq qq pairs) := by
  induction pairs generalizing s with
  | nil => exact Script.Refines.pure rfl
  | cons p ps ih =>
      simp only [searchPairs]
      refine (thresholds_refines s (br p.left) (br p.right) (bq p.left) (bq p.right)
        (hb p.left) (hb p.right)).bind ?_
      intro t tr tq ht hT
      refine (ThresholdSearch.sort_refines t tr tq hT).bind ?_
      intro u sr sq hu hS
      refine (ThresholdSearch.locate_refines u ScalesMatch (qr p) (qq p) sr sq none none trivial
        hS (fun z hz r q h => (hquery z (ht.trans (hu.trans hz)) p r q h).mono
          (fun _ a b hab => by cases a <;> cases b <;> exact hab))).bind ?_
      intro w a b hw hab
      cases a with
      | inl ar =>
          cases b with
          | inl aq => exact Script.Refines.pure hab
          | inr aq => exact False.elim hab
      | inr ar =>
          cases b with
          | inl aq => exact False.elim hab
          | inr aq =>
              have he := ht.trans (hu.trans hw)
              refine (pairComparison_refines w (br p.left) (br p.right) (bq p.left) (bq p.right)
                (fun i => (hb p.left i).of_extends he) (fun i => (hb p.right i).of_extends he)
                ar aq hab).bind ?_
              intro z cr cq hz hc
              subst cq
              have hf := he.trans hz
              refine (ih z (fun i g => (hb i g).of_extends hf)
                (fun v hv p r q h => hquery v (hf.trans hv) p r q h)).bind ?_
              intro v rr rq hv hr
              cases rr with
              | inl rr =>
                  cases rq with
                  | inl rq => exact Script.Refines.pure hr
                  | inr rq => exact False.elim hr
              | inr rr =>
                  cases rq with
                  | inl rq => exact False.elim hr
                  | inr rq =>
                      have hEq : rr = rq := hr
                      subst rq
                      exact Script.Refines.pure rfl

private theorem solveAlg_refines {n m k : ℕ} (s : Script.Memory)
    (vr : Fin n → Fin m → Register) (vq : Fin n → Fin m → ℚ)
    (hv : TableMatches s vr vq) (pr : BlockData Register n (k + 1)) (pq : BlockData ℚ n (k + 1))
    (hp : BlocksMatch s pr pq) :
    Script.Refines ScalesMatch s (solveAlg Script.operations vr pr) (solveAlg Arithmetic.counted vq pq) := by
  induction k generalizing s with
  | zero =>
      simp only [solveAlg]
      refine (unitBids_refines s vr vq pr pq hv hp).bind ?_
      intro t r q ht hq
      exact recover_refines t pr pq hp.1 r q hq (fun _ _ _ => false)
  | succ k ih =>
      simp only [solveAlg]
      refine (unitBids_refines s vr vq pr pq hv hp).bind ?_
      intro t ur uq ht hU
      refine (blockValues_refines t pr pq hp.1 ur uq hU).bind ?_
      intro u br bq hu hB
      have he := ht.trans hu
      refine (searchPairs_refines u br bq hB _ _ ?_ _).bind ?_
      · intro w hw p ρr ρq hρ
        have hz := he.trans hw
        exact probe_refines w vr vq pr pq
          (fun i g => (hv i g).of_extends hz) ⟨hp.1, fun i => (hp.2 i).of_extends hz⟩ _ _
          (fun z hZ r q h => ih z (fun i g => (hv i g).of_extends (hz.trans hZ)) r q h)
          p ρr ρq hρ
      · intro w xr xq hw hx
        cases xr with
        | inl xr =>
            cases xq with
            | inl xq => exact Script.Refines.pure hx
            | inr xq => exact False.elim hx
        | inr xr =>
            cases xq with
            | inl xq => exact False.elim hx
            | inr xq =>
                have heq : xr = xq := hx
                subst xq
                exact recover_refines w pr pq hp.1 ur uq (fun i g => (hU i g).of_extends (hu.trans hw)) xr

theorem solveSingleton_refines {n m : ℕ} (hn : 0 < n) (s : Script.Memory)
    (vr : Fin n → Fin m → Register) (vq : Fin n → Fin m → ℚ)
    (hv : ∀ i g, s.HasValue (vr i g) (vq i g)) :
    Script.Refines (fun t r q => ∀ i, t.HasValue (r i) (q i)) s
      (solveSingletonAlg Script.operations hn vr) (solveSingletonAlg Arithmetic.counted hn vq) := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
  | succ k =>
      let pr : BlockData Register (k + 1) (k + 1) := ⟨id, fun _ => .one⟩
      let pq : BlockData ℚ (k + 1) (k + 1) := ⟨id, fun _ => 1⟩
      change Script.Refines ScalesMatch s (solveAlg Script.operations vr pr) (solveAlg Arithmetic.counted vq pq)
      exact solveAlg_refines s vr vq hv pr pq ⟨rfl, fun _ => by simp [pr, pq, Script.Memory.HasValue, Script.Memory.get]⟩

end EF1FPO.FixedAgents
