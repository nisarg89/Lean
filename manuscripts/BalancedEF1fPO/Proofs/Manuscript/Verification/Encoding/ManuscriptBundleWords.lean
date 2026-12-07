import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.LabelBundle
import Algorithms.Complexity.Kuhn.CircuitWitnesses.KuhnInversionCounter
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.ComputableRationalFairness

/-! The manuscript's exact balanced residual, including its short-bundle zeros. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.LabelBundle
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP UniformLaxProgramFP

theorem utility_exact {n m : ℕ} (z : W) (v : Fin n → Fin m → ℚ) (A : Allocation n m) (w : Fin n → ℚ) (d : ℚ)
    (sp : LabelSource.Spells z v A w d) (i j : Fin n) :
    utility (query z i j)=rat (LabelValues.value v A i j) := by
  classical
  let value (g : ℕ) : ℚ := if h : g < m then if A ⟨g,h⟩ = j then v i ⟨g,h⟩ else 0 else 0
  have atCount : count (query z i j) = m := by simp only [count,base,query,child,pairFst_pair,sp.hm]
  have word (g : ℕ) (hg : g < count (query z i j)) : term false (child (query z i j) g) = rat (value g) := by
    rw [atCount] at hg
    let item : Fin m := ⟨g,hg⟩
    simp only [term,base,idx,query,child,pairFst_pair,pairSnd_pair,List.length_replicate,sp.hm]
    rw [show LabelSource.owner z g = (A item).val from sp.ha item,
      show LabelSource.val z i g = rat (v i item) from sp.hv i item]
    simp [value, item, hg, Fin.ext_iff]
    split_ifs <;> rfl
  rw [utility,RationalWordSumFP.sum_exact _ value word,atCount,←Fin.sum_univ_eq_sum_range]
  congr 1
  simp [value, LabelValues.value, bundle, Finset.sum_filter]

end FairDivision.FE.MixedManna.Interval.LabelBundle

namespace FairDivision.FE.MixedManna.ManuscriptBundleWords
open FairDivision.Optimization Complexity Complexity.Tactic.PolyTime RationalWordOpsFP
open UniformLaxProgramFP (child)
open FairDivision.FE.MixedManna.Interval
open FairDivision.FE.MixedManna.Interval.LabelBundle (W idx base query count own utility)

noncomputable def owns (t : W) : Prop :=
  LabelSource.owner (base (pairFst t)) (idx t) = idx (pairFst t)
noncomputable def first (u : W) : ℕ := by
  classical
  exact BoundedCandidateSearchFP.index count owns u
noncomputable def size (u : W) : ℕ := by
  classical
  exact KuhnInversionCounter.total count (fun t => if owns t then 1 else 0) u
noncomputable def short (u : W) : Prop :=
  count u % LabelSource.N (base u) ≠ 0 ∧ size u = count u / LabelSource.N (base u)
noncomputable def entry (t : W) : W := by
  classical
  exact LabelSource.val (base (pairFst t)) (idx (pairFst (pairFst t)))
    (if owns t then idx t else first (pairFst t))
noncomputable def bound (largest : Bool) := RationalWordExtremumFP.extreme largest count entry

noncomputable def choose (largest : Bool) (a b : W) : W := by
  classical
  exact if RationalWordOrderFP.le a b then (if largest then b else a)
    else (if largest then a else b)

noncomputable def comparison (largest : Bool) (u : W) : W := by
  classical
  exact if short u then choose largest (bound largest u) (rat 0) else bound largest u

noncomputable def envy (u : W) : W := run .sub (utility u) (utility (own u))
noncomputable def residual (u : W) : W :=
  choose false (envy u)
    (run .sub (run .add (envy u) (comparison false (own u))) (comparison true u))

theorem physical : residual ∈ FP := by
  classical
  have fst := Cobham.fstBlock_mem_FP
  have baseFP : base ∈ FP := mem_FP_comp fst fst
  have items : UnaryFn count := LabelSource.fields.2.1.comp baseFP
  have agents : UnaryFn (fun u => LabelSource.N (base u)) := LabelSource.fields.1.comp baseFP
  have contextFP := mem_FP_comp fst baseFP
  have reader := LabelSource.reads contextFP (UnaryFn.index.comp (mem_FP_comp fst fst)) UnaryFn.index
  have owner : FPPred owns := FPPred.eq reader.1 (UnaryFn.index.comp fst)
  have firstFP : UnaryFn first := items.find owner
  have ball : UnaryFn size := KuhnInversionCounter.total_unary items
    (UnaryFn.ite owner (UnaryFn.const 1) (UnaryFn.const 0))
  have shortFP : FPPred short :=
    (FPPred.eq (items.mod agents) (UnaryFn.const 0)).not.and (FPPred.eq ball (items.div agents))
  have chosen : UnaryFn (fun t => if owns t then idx t else first (pairFst t)) :=
    UnaryFn.ite owner UnaryFn.index (firstFP.comp fst)
  have entries : entry ∈ FP :=
    (LabelSource.reads contextFP (UnaryFn.index.comp (mem_FP_comp fst fst)) chosen).2.2
  have zero : (fun _ : W => rat 0) ∈ FP := constFn_mem_FP _
  have pick (b : Bool) {a c : W → W} (ha : a ∈ FP) (hc : c ∈ FP) :
      (fun u => choose b (a u) (c u)) ∈ FP := by
    cases b
    · exact (RationalWordOrderFP.le_pred ha hc).ite_mem_FP ha hc
    · exact (RationalWordOrderFP.le_pred ha hc).ite_mem_FP hc ha
  have cmp (b : Bool) : comparison b ∈ FP := by
    have ext : bound b ∈ FP := RationalWordExtremumFP.extreme_fp b items entries
    exact shortFP.ite_mem_FP (pick b ext zero) ext
  have ownFP : own ∈ FP := mem_FP_pair fst (UnaryFn.index.comp fst).mem_FP
  have e : envy ∈ FP := run_mem_FP .sub LabelBundle.bits.1 (mem_FP_comp ownFP LabelBundle.bits.1)
  exact pick false e
    (run_mem_FP .sub (run_mem_FP .add e (mem_FP_comp ownFP (cmp false))) (cmp true))


theorem exact_residual {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (z : W)
    (v : Fin n → Fin m → ℚ) (A : BalancedAllocation n m) (w : Fin n → ℚ) (d : ℚ)
    (sp : LabelSource.Spells z v A.1 w d) (i j : Fin n) :
    residual (query z i j) = rat (rationalFairnessResidual hn hm v A i j) := by
  classical
  let u := query z i j
  have ownWord : own u = query z i i := by simp [u, own, idx, query, child]
  have mpos : 0 < m := hn.trans_le hm
  have countWord (t : Fin n) : count (query z i t) = m := by
    simp only [count, base, query, child, pairFst_pair, sp.hm]
  have ownerWord (t : Fin n) (g : Fin m) : owns (child (query z i t) g) ↔ A.1 g = t := by
    simp only [owns, base, idx, query, child, pairFst_pair, pairSnd_pair, List.length_replicate, sp.ha]
    exact Fin.ext_iff.symm
  have shortWord (t : Fin n) : short (query z i t) ↔
      m % n ≠ 0 ∧ (bundle A.1 t).card = m / n := by
    have countOwners : size (query z i t) = (bundle A.1 t).card := by
      rw [size, KuhnInversionCounter.total, countWord, ← Fin.sum_univ_eq_sum_range,
        Finset.card_eq_sum_ones, bundle, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun g _ => if_congr (ownerWord t g) rfl rfl)
    have agentsWord : LabelSource.N (base (query z i t)) = n := by
      simp only [base, query, child, pairFst_pair, sp.hn]
    simp only [short, countWord, countOwners, agentsWord]
  have raw (largest : Bool) (t : Fin n) :
      bound largest (query z i t) = rat (if largest then
        (bundle A.1 t).sup' (balanced_bundle_nonempty hn hm A.1 A.2 t) (v i)
      else (bundle A.1 t).inf' (balanced_bundle_nonempty hn hm A.1 A.2 t) (v i)) := by
    let u := query z i t
    have hcount : count u = m := countWord t
    let has (k : ℕ) := decide (owns (child u k))
    have hne := balanced_bundle_nonempty hn hm A.1 A.2 t
    obtain ⟨g, belongs⟩ := hne
    have ownsThere : A.1 g = t := by simpa [bundle] using belongs
    have existsOwned : ∃ k ∈ List.range m, has k := ⟨g.val, List.mem_range.mpr g.isLt,
      by simp [has, u, ownerWord, ownsThere]⟩
    have hit : (List.range m).findIdx has < (List.range m).length :=
      List.findIdx_lt_length_of_exists existsOwned
    let g0 : Fin m := ⟨(List.range m).findIdx has, by simpa using hit⟩
    have firstG : first u = g0.val := by simp only [first, BoundedCandidateSearchFP.index, hcount, g0, has]
    have ownG : A.1 g0 = t := (ownerWord t g0).mp (by simpa [has, g0, u] using List.findIdx_getElem (w := hit))
    let realItem (k : Fin m) : Fin m := if A.1 k = t then k else g0
    have ownItem (k : Fin m) : realItem k ∈ bundle A.1 t := by
      by_cases h : A.1 k = t <;> simp [bundle, realItem, h, ownG]
    have hitAll (g : Fin m) (hg : g ∈ bundle A.1 t) : realItem g = g := by
      have own : A.1 g = t := by simpa [bundle] using hg
      simp [realItem, own]
    have row (k : Fin m) : entry (child u k) = rat (v i (realItem k)) := by
      have field : (if owns (child u k) then k.val else first u) = (realItem k).val := by
        simp only [u, ownerWord, firstG]; split_ifs <;> simp_all [realItem]
      have prep : entry (child u k) = LabelSource.val z i
          (if owns (child u k) then k.val else first u) := by
        simp only [entry, base, idx, u, query, child, pairFst_pair, pairSnd_pair, List.length_replicate]
      rw [prep, field]
      exact sp.hv i (realItem k)
    obtain ⟨best, _, eq, optimum⟩ := RationalWordExtremumFP.correct largest (k := count)
      (entry := entry) u hcount mpos (fun k => v i (realItem k)) row
    rw [bound, eq]
    apply congrArg rat
    cases largest
    · simp only [Bool.false_eq_true, ↓reduceIte] at optimum ⊢
      apply le_antisymm
      · apply Finset.le_inf'
        intro g hg
        simpa only [hitAll g hg] using optimum g
      · exact Finset.inf'_le _ (ownItem best)
    · simp only [↓reduceIte] at optimum ⊢
      apply le_antisymm
      · exact Finset.le_sup' _ (ownItem best)
      · apply Finset.sup'_le
        intro g hg
        simpa only [hitAll g hg] using optimum g
  have exactChoose (b : Bool) (a c : ℚ) :
      choose b (rat a) (rat c) = rat (if b then max a c else min a c) := by
    by_cases h : a ≤ c
    · cases b <;> simp [choose, RationalWordOrderFP.le_exact, h, min_eq_left h, max_eq_right h]
    · have hc : c ≤ a := le_of_not_ge h
      cases b <;> simp [choose, RationalWordOrderFP.le_exact, h, min_eq_right hc, max_eq_left hc]
  have ownMin : comparison false (query z i i) = rat (rationalComparisonMin hn hm (v i) A i) := by
    simp only [comparison, shortWord, raw, Bool.false_eq_true, ↓reduceIte, exactChoose, rationalComparisonMin]
    split_ifs <;> rfl
  have otherMax : comparison true u = rat (rationalComparisonMax hn hm (v i) A j) := by
    simp only [u, comparison, shortWord, raw, ↓reduceIte, exactChoose, rationalComparisonMax]
    split_ifs <;> rfl
  have rawEnvy : envy u = rat (rationalRawEnvy v A.1 i j) := by
    rw [envy, ownWord, show u = query z i j from rfl,
      LabelBundle.utility_exact z v A.1 w d sp, LabelBundle.utility_exact z v A.1 w d sp, run_rat]
    rfl
  rw [residual, ownWord, rawEnvy, ownMin, otherMax, run_rat, run_rat, exactChoose]
  rfl


end FairDivision.FE.MixedManna.ManuscriptBundleWords
