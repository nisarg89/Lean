import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Allocation.HardnessExpandedPhysicalArrayWorkspaceRAM
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.SourceData.HardnessExpandedCategoryListIndex
import BalancedEF1fPO.Proofs.Shared.Hardness.ExpandedMarkets.Budget.HardnessExpandedRationalGrid
import BalancedEF1fPO.Proofs.Shared.Hardness.MarketTransfer.HardnessRationalMatrixRows
import Lax109476Proofs.RamEncoding
import Lax109476Proofs.RamRational
import Mathlib.Tactic

/-!
# Canonical rational expanded-value table from the existing physical arrays

Use the shared category and common-grid numerator arrays at one physical
copy per good. Category zero emits zero, category two emits one, and the
middle category emits its row numerator divided by 2T. The imported
normalizer reduces each fraction before the existing rational writer
emits it. The target is the unshifted rational market used by common-dual
and recovery calculations.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.ExpandedRationalValueWriterRAM

open Lax109476.RationalEncoding
open Lax109476Proofs.RamRational
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open ExpandedPhysicalArrayContract

/-- The three-way category retains the exact within-row rational value. -/
theorem value_eq_category_grid {n k T d : ℕ} (hT : 0 < T)
    (u : Fin n → Fin n → ℚ)
    (hSource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (i g : Fin (expandedAgentCount n k T)) :
    expandedSquareValueRatExplicit (d := d) u i g =
      if expandedEntryCategory (expandedSquareValueRatExplicit (d := d) u i g) = 0 then 0
      else if expandedEntryCategory (expandedSquareValueRatExplicit (d := d) u i g) = 2 then 1
      else ((expandedGridMiddleIndex hT ((expandedAgentCode n k T).symm i)).val : ℚ) /
        (2 * T : ℕ) := by
  have h := expandedValueRat_commonGrid hT u hSource
    ((expandedAgentCode n k T).symm i) ((expandedGoodCode n k T d).symm g)
  change expandedSquareValueRatExplicit (d := d) u i g = 0 ∨
    expandedSquareValueRatExplicit (d := d) u i g =
      ((expandedGridMiddleIndex hT ((expandedAgentCode n k T).symm i)).val : ℚ) / (2 * T : ℕ) ∨
    expandedSquareValueRatExplicit (d := d) u i g = 1 at h
  unfold expandedEntryCategory
  split_ifs <;> simp_all

/-- One physical category per unreplicated expanded cell. -/
theorem tags_eq_flat {n k T d : ℕ} (hT : 0 < T) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ)
    (hSource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1) :
    numericCopiedTags (k := k) (T := T) (d := d) (Q := 1) hT u =
      (RationalMatrixRows.flat
        (expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u)).map expandedEntryCategory := by
  rw [numericCopiedTags, expandedNumericPhysicalCategoryList_eq_goodsTags hT hk (by decide) u hSource]
  simp [copiedGoodsCategoryList, expandedCopiedEntryCategory, RationalMatrixRows.flat,
    copiedCellIndices_eq_ofFn, List.map_ofFn, finProdFinEquiv]
  funext i
  simp only [Function.comp_apply]
  apply congrArg expandedEntryCategory
  apply congrArg₂ (expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u)
  all_goals apply Fin.ext <;> simp [Fin.divNat, Fin.modNat]

/-- The row numerator is repeated across all columns of its row. -/
theorem rows_eq_flat {n k T d : ℕ} (hT : 0 < T) :
    numericCopiedRows (n := n) (k := k) (T := T) (d := d) (Q := 1) hT =
      List.ofFn (fun t : Fin (expandedAgentCount n k T * expandedAgentCount n k T) =>
        (expandedGridMiddleIndex hT
          ((expandedAgentCode n k T).symm (finProdFinEquiv.symm t).1)).val) := by
  simp only [numericCopiedRows, Nat.mul_one, copiedCellIndices_eq_ofFn, List.map_ofFn]
  congr 1
  funext t
  simpa using expandedNumericRowIndex_named hT
    ((expandedAgentCode n k T).symm (finProdFinEquiv.symm t).1)

def numerator (T tag row : ℕ) := if tag = 0 then 0 else if tag = 2 then 2 * T else row

def fraction (T tag row : ℕ) : ℚ := (numerator T tag row : ℚ) / (2 * T : ℕ)

def prefixWords (T : ℕ) (tags rows : List ℕ) (i : ℕ) :=
  ((List.zip tags rows).take i).flatMap (fun tr => encodeRational (fraction T tr.1 tr.2))

def prepareFraction : Com :=
  .seq (.assign "copy.tag" (.get "copy.tags" (.var "copy.rational.i")))
  (.seq (.assign "copy.r" (.get "copy.rows" (.var "copy.rational.i")))
  (.seq (.assign "rat.s" (.lit 0))
  (.seq (.assign "rat.d" (.mul (.lit 2) (.var "copy.T")))
    (.ite (.eq (.var "copy.tag") (.lit 0)) (.assign "rat.n" (.lit 0))
      (.ite (.eq (.var "copy.tag") (.lit 2))
        (.assign "rat.n" (.var "rat.d")) (.assign "rat.n" (.var "copy.r")))))))

def body : Com :=
  .seq prepareFraction (.seq Lax109476Proofs.RamArithmetic.normalizeFraction
    (.seq Lax109476Proofs.RamEncoding.writeReducedFraction
      (.assign "copy.rational.i" (.add (.var "copy.rational.i") (.lit 1)))))

def bodyCost (T : ℕ) := 36 * (2 * T).size + 90

def program : Com :=
  .seq (.write (.var "table.rows"))
    (.seq (.assign "copy.rational.i" (.lit 0))
      (.while (.lt (.var "copy.rational.i") (.var "copy.count")) body))

def Invariant (T N : ℕ) (tags rows initial : List ℕ) (σ : Env) : Prop :=
  σ.arrs "copy.tags" = tags ∧ σ.arrs "copy.rows" = rows ∧
  σ.vars "copy.T" = T ∧ σ.vars "copy.count" = N ∧
  σ.vars "copy.rational.i" ≤ N ∧
  σ.out = initial ++ prefixWords T tags rows (σ.vars "copy.rational.i")

theorem body_spec (B T N : ℕ) (hT : 0 < T) (hCap : 8 * T + 3 < B) (hNB : N < B)
    (tags rows initial : List ℕ) (hTagsLen : N ≤ tags.length) (hRowsLen : N ≤ rows.length)
    (hTags : ∀ t ∈ tags, t ≤ 2) (hRows : ∀ r ∈ rows, r ≤ 2 * T) :
    Spec B (fun σ => Invariant T N tags rows initial σ ∧ σ.vars "copy.rational.i" < N)
      body (fun σ τ => Invariant T N tags rows initial τ ∧
        τ.vars "copy.rational.i" = σ.vars "copy.rational.i" + 1) (bodyCost T) := by
  intro σ ⟨⟨hTagsσ, hRowsσ, hTσ, hNσ, hLe, hOut⟩, hLt⟩
  let i := σ.vars "copy.rational.i"
  have hiTags : i < tags.length := hLt.trans_le hTagsLen
  have hiRows : i < rows.length := hLt.trans_le hRowsLen
  let t := tags[i]
  let r := rows[i]
  let num := numerator T t r
  have ht : t ≤ 2 := hTags t (List.getElem_mem hiTags)
  have hr : r ≤ 2 * T := hRows r (List.getElem_mem hiRows)
  have hNum : num ≤ 2 * T := by dsimp [num, numerator]; split_ifs <;> omega
  have hPrep : Spec B (fun θ => θ.arrs "copy.tags" = tags ∧ θ.arrs "copy.rows" = rows ∧
      θ.vars "copy.T" = T ∧ θ.vars "copy.rational.i" = i) prepareFraction
      (fun _ υ => υ.vars "rat.n" = num ∧ υ.vars "rat.d" = 2 * T ∧ υ.vars "rat.s" = 0) 35 := by
    intro θ ⟨hTagsθ, hRowsθ, hTθ, hiθ⟩
    have hiB : i < B := hLt.trans hNB
    have htRead : (θ.arrs "copy.tags")[i]? = some t := by
      rw [hTagsθ, List.getElem?_eq_getElem hiTags]
    have hrRead : (θ.arrs "copy.rows")[i]? = some r := by
      rw [hRowsθ, List.getElem?_eq_getElem hiRows]
    have hiEval : (Expr.var "copy.rational.i").evalB B θ = some i := by
      simpa only [hiθ] using (evalB_var (B := B) (σ := θ) (x := "copy.rational.i") (hiθ ▸ hiB))
    let θ₁ := θ.setVar "copy.tag" t
    have hLoadTag : Run B (.assign "copy.tag" (.get "copy.tags" (.var "copy.rational.i"))) θ θ₁ 3 :=
      Run.assign (evalB_get hiEval htRead (by omega))
    have hiEval₁ : (Expr.var "copy.rational.i").evalB B θ₁ = some i := by
      simpa [θ₁] using hiEval
    let θ₂ := θ₁.setVar "copy.r" r
    have hLoadRow : Run B (.assign "copy.r" (.get "copy.rows" (.var "copy.rational.i"))) θ₁ θ₂ 3 :=
      Run.assign (evalB_get hiEval₁ hrRead (by omega))
    let θ₃ := θ₂.setVar "rat.s" 0
    have hSign : Run B (.assign "rat.s" (.lit 0)) θ₂ θ₃ 2 :=
      Run.assign (evalB_lit (by omega : 0 < B))
    have hRunT : θ₃.vars "copy.T" = T := by simpa [θ₃, θ₂, θ₁] using hTθ
    have hTEval : (Expr.var "copy.T").evalB B θ₃ = some T := by
      simpa only [hRunT] using (evalB_var (B := B) (σ := θ₃) (x := "copy.T")
        (by rw [hRunT]; omega))
    let θ₄ := θ₃.setVar "rat.d" (2 * T)
    have hDen : Run B (.assign "rat.d" (.mul (.lit 2) (.var "copy.T"))) θ₃ θ₄ 4 :=
      Run.assign (evalB_bin (op := .mul) (evalB_lit (by omega : 2 < B)) hTEval (by change 2 * T < B; omega))
    have hTagEval : (Expr.var "copy.tag").evalB B θ₄ = some t := by
      have hTag : θ₄.vars "copy.tag" = t := by simp [θ₄, θ₃, θ₂, θ₁]
      simpa only [hTag] using
        (evalB_var (B := B) (σ := θ₄) (x := "copy.tag") (by rw [hTag]; omega))
    have hZero := evalB_condEq hTagEval (evalB_lit (by omega : 0 < B))
    have hTwo := evalB_condEq hTagEval (evalB_lit (by omega : 2 < B))
    have hSelect : ∃ ψ, Run B
        (.ite (.eq (.var "copy.tag") (.lit 0)) (.assign "rat.n" (.lit 0))
          (.ite (.eq (.var "copy.tag") (.lit 2))
            (.assign "rat.n" (.var "rat.d")) (.assign "rat.n" (.var "copy.r"))))
        θ₄ ψ 12 ∧ ψ.vars "rat.n" = num := by
      by_cases hz : t = 0
      · let ψ := θ₄.setVar "rat.n" 0
        have hTest : (Cond.eq (.var "copy.tag") (.lit 0)).evalB B θ₄ = some true := by
          simpa [hz] using hZero
        have hWrite : Run B (.assign "rat.n" (.lit 0)) θ₄ ψ 2 :=
          Run.assign (evalB_lit (by omega : 0 < B))
        exact ⟨ψ, (Run.ite_true hTest hWrite).mono (by decide), by simp [ψ, num, numerator, hz]⟩
      · have hTest : (Cond.eq (.var "copy.tag") (.lit 0)).evalB B θ₄ = some false := by
          simpa [hz] using hZero
        by_cases ht' : t = 2
        · let ψ := θ₄.setVar "rat.n" (2 * T)
          have hTestTwo : (Cond.eq (.var "copy.tag") (.lit 2)).evalB B θ₄ = some true := by
            simpa [ht'] using hTwo
          have hWrite : Run B (.assign "rat.n" (.var "rat.d")) θ₄ ψ 2 := by
            simpa [ψ, θ₄] using Run.assign
              (evalB_var (B := B) (σ := θ₄) (x := "rat.d") (by simp [θ₄]; omega))
          exact ⟨ψ, (Run.ite_false hTest (Run.ite_true hTestTwo hWrite)).mono (by decide),
            by simp [ψ, num, numerator, ht']⟩
        · let ψ := θ₄.setVar "rat.n" r
          have hTestTwo : (Cond.eq (.var "copy.tag") (.lit 2)).evalB B θ₄ = some false := by
            simpa [ht'] using hTwo
          have hWrite : Run B (.assign "rat.n" (.var "copy.r")) θ₄ ψ 2 := by
            simpa [ψ, θ₄, θ₃, θ₂] using Run.assign
              (evalB_var (B := B) (σ := θ₄) (x := "copy.r") (by simp [θ₄, θ₃, θ₂]; omega))
          exact ⟨ψ, (Run.ite_false hTest (Run.ite_false hTestTwo hWrite)).mono (by decide),
            by simp [ψ, num, numerator, hz, ht']⟩
    obtain ⟨ψ, hSelect, hNumψ⟩ := hSelect
    have hRun := hLoadTag.seq (hLoadRow.seq (hSign.seq (hDen.seq hSelect)))
    refine ⟨ψ, hRun.mono (by decide), hNumψ, ?_, ?_⟩
    · rw [hSelect.frame_var "rat.d" (by decide)]
      simp [θ₄]
    · rw [hSelect.frame_var "rat.s" (by decide)]
      simp [θ₄, θ₃]
  obtain ⟨υ, hSetup, hNumυ, hDenυ, hSignυ⟩ := hPrep σ ⟨hTagsσ, hRowsσ, hTσ, rfl⟩
  obtain ⟨η, hNormalize, hFractionη⟩ :=
    (normalizeFraction_output_spec B 0 num (2 * T) (by omega) (by omega) (by omega) (by omega))
      υ ⟨hNumυ, hDenυ, hSignυ⟩
  have hValue : fractionValue 0 num (2 * T) = fraction T t r := by simp [fractionValue, fraction, num]
  have hND := fractionValue_num_den 0 num (2 * T) (by omega)
  have hQNum : (fraction T t r).num.natAbs < B := by
    rw [← hValue, hND.1]
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have hQDen : (fraction T t r).den < B := by
    rw [← hValue, hND.2]
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  obtain ⟨ξ, hWrite, hOutξ⟩ :=
    (Lax109476Proofs.RamEncoding.writeReducedFraction_spec B (fraction T t r)
      (by omega) hQNum hQDen) η (by simpa [hValue] using hFractionη)
  have hIndexξ : ξ.vars "copy.rational.i" = i :=
    ((hSetup.seq (hNormalize.seq hWrite)).frame_var _ (by decide)).trans rfl
  let τ := ξ.setVar "copy.rational.i" (i + 1)
  have hInc : Run B (.assign "copy.rational.i" (.add (.var "copy.rational.i") (.lit 1))) ξ τ 4 := by
    have hNextB : i + 1 < B := lt_of_le_of_lt hLt hNB
    have hCur : (Expr.var "copy.rational.i").evalB B ξ = some i := by
      simpa only [hIndexξ] using
        (evalB_var (B := B) (σ := ξ) (x := "copy.rational.i") (by rw [hIndexξ]; omega))
    have hOne := evalB_lit (B := B) (σ := ξ) (by omega : 1 < B)
    exact Run.assign (evalB_bin (op := .add) hCur hOne hNextB)
  have hRun : Run B body σ τ (bodyCost T) := by
    have hExact := hSetup.seq (hNormalize.seq (hWrite.seq hInc))
    exact hExact.mono (by unfold bodyCost; omega)
  have hZip : i < (List.zip tags rows).length := by simp; omega
  have hPrefix : prefixWords T tags rows (i + 1) = prefixWords T tags rows i ++
      encodeRational (fraction T t r) := by
    simp [prefixWords, List.take_succ_eq_append_getElem hZip,
      List.getElem_zip, List.flatMap_append, t, r]
  refine ⟨τ, hRun, ?_, by simp [τ, i]⟩
  refine ⟨(hRun.frame_arr _ (by decide)).trans hTagsσ,
    (hRun.frame_arr _ (by decide)).trans hRowsσ,
    (hRun.frame_var _ (by decide)).trans hTσ,
    (hRun.frame_var _ (by decide)).trans hNσ, by simp [τ]; omega, ?_⟩
  change ξ.out = initial ++ prefixWords T tags rows (i + 1)
  rw [hPrefix, hOutξ, hNormalize.out_eq (by decide), hSetup.out_eq (by decide), hOut]
  simp [i, List.append_assoc]

/-- Canonical square table words from the actual two computed physical arrays. -/
theorem program_spec {n k T d : ℕ} (hT : 0 < T) (hk : 0 < k)
    (u : Fin n → Fin n → ℚ)
    (hSource : ∀ i g, u i g = 0 ∨ u i g = 1 / 2 ∨ u i g = 1)
    (B : ℕ) (hCap : 8 * T + 3 < B)
    (hAB : expandedAgentCount n k T < B)
    (hCount : expandedAgentCount n k T * expandedAgentCount n k T < B) :
    Spec B (fun σ => σ.arrs "copy.tags" = numericCopiedTags
        (k := k) (T := T) (d := d) (Q := 1) hT u ∧
      σ.arrs "copy.rows" = numericCopiedRows (n := n) (k := k) (T := T) (d := d) (Q := 1) hT ∧
      σ.vars "copy.T" = T ∧ σ.vars "copy.count" = expandedAgentCount n k T * expandedAgentCount n k T ∧
      σ.vars "table.rows" = expandedAgentCount n k T)
      program (fun σ τ => τ.out = σ.out ++ expandedAgentCount n k T ::
        Lax109476Proofs.WordDecoding.encodeRows
          (expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u))
      (2 + (bodyCost T + 4) * (expandedAgentCount n k T * expandedAgentCount n k T) + 6) := by
  let A := expandedAgentCount n k T
  let w := expandedSquareValueRatExplicit (k := k) (T := T) (d := d) u
  let tags := numericCopiedTags (k := k) (T := T) (d := d) (Q := 1) hT u
  let rows := numericCopiedRows (n := n) (k := k) (T := T) (d := d) (Q := 1) hT
  have hTagsFlat : tags = (RationalMatrixRows.flat w).map expandedEntryCategory :=
    tags_eq_flat (d := d) hT hk u hSource
  have hRowsFlat := rows_eq_flat (n := n) (k := k) (T := T) (d := d) hT
  have hTagsLen : tags.length = A * A := by
    simp [tags, A, numericCopiedTags, expandedNumericPhysicalCategoryList_length]
  have hRowsLen : rows.length = A * A := by simp [rows, numericCopiedRows, A, copiedCellIndices_length]
  have hTags : ∀ t ∈ tags, t ≤ 2 := by
    rw [hTagsFlat]
    intro t ht
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
    exact expandedEntryCategory_le_two q
  have hRows : ∀ r ∈ rows, r ≤ 2 * T := by
    change ∀ r ∈ numericCopiedRows (n := n) (k := k) (T := T) (d := d) (Q := 1) hT, r ≤ 2 * T
    rw [hRowsFlat]
    intro r hr
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    have h := (expandedGridMiddleIndex hT ((expandedAgentCode n k T).symm
      (finProdFinEquiv.symm t).1)).isLt
    omega
  intro σ ⟨hTagsσ, hRowsσ, hTσ, hCountσ, hAσ⟩
  let υ := {σ with out := σ.out ++ [A]}
  have hHeader : Run B (.write (.var "table.rows")) σ υ 2 := by
    simpa [υ, hAσ, A, Expr.size] using Run.write
      (evalB_var (B := B) (σ := σ) (x := "table.rows") (hAσ ▸ hAB))
  have hLoop := Spec.forRangeZero "copy.rational.i" "copy.count"
    (Invariant T (A * A) tags rows (σ.out ++ [A])) (A * A) (bodyCost T) hCount
    (fun θ h => h.2.2.2.2.1) (fun θ h => h.2.2.2.1)
    (body_spec B T (A * A) hT hCap hCount tags rows (σ.out ++ [A])
      hTagsLen.ge hRowsLen.ge hTags hRows)
  obtain ⟨τ, hRun, hInv, hDone⟩ := hLoop υ
    ⟨hTagsσ, hRowsσ, hTσ, hCountσ, by simp [υ, prefixWords]⟩
  refine ⟨τ, by simpa [program, A, Nat.add_assoc] using hHeader.seq hRun, ?_⟩
  change τ.out = σ.out ++ A :: Lax109476Proofs.WordDecoding.encodeRows w
  rw [hInv.2.2.2.2.2, hDone]
  have hValues : (List.zip tags rows).map (fun tr => fraction T tr.1 tr.2) = RationalMatrixRows.flat w := by
    rw [hTagsFlat]
    dsimp only [rows]
    rw [hRowsFlat]
    apply List.ext_getElem
    · simp [RationalMatrixRows.flat]
    · intro j hj hj'
      have hjA : j < A * A := by simpa [RationalMatrixRows.flat, A] using hj'
      let t : Fin (A * A) := ⟨j, hjA⟩
      simp only [RationalMatrixRows.flat, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      have h := value_eq_category_grid (d := d) hT u hSource
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
      have hDen : (2 * (T : ℚ)) ≠ 0 := by positivity
      unfold fraction numerator
      dsimp only [w, t] at h ⊢
      split_ifs at h ⊢ <;> simpa [hDen] using h.symm
  rw [prefixWords, List.take_of_length_le (by simp [hTagsLen, hRowsLen]),
    ← List.flatMap_map, hValues, RationalMatrixRows.flat_encodeRows]
  simp [List.append_assoc]

end FairDivision.FE.Hardness.ExpandedRationalValueWriterRAM
