import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreBankScanRAM
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreRAM
import Lax109476Proofs.RamMatrixStorage
import Mathlib.Tactic

/-!
# Concrete indexed production of one exact recipient score

For item g and agent i, the source bank contains the perturbed value,
welfare weight and anchored potential. This fixed command loads those
three exact rationals, computes beta_i*w_ig-zeta_i with the imported
rational arithmetic routines, and stores its canonical reduced value
in the item-major score bank used by the recipient challenger scan.


-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientScoreEntryRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamRationalScalars
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamScalarFrame
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamMatrixStorage

/-- Immutable array and index inputs for one item/agent score. -/
def Data {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (g : Fin m) (i : Fin n) (σ : Env) : Prop :=
  Represents "recipient.values" (flatten w) σ ∧
  Represents "recipient.beta" (List.ofFn β) σ ∧
  Represents "recipient.zeta" (List.ofFn ζ) σ ∧
  σ.vars "recipient.g" = g.val ∧
  σ.vars "recipient.i" = i.val ∧
  σ.vars "recipient.n" = n ∧ σ.vars "recipient.m" = m

private theorem data_frame
    {n m B K : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    {c : Com} {σ τ : Env}
    (h : Data w β ζ g i σ) (hr : Run B c σ τ K)
    (hArr : ∀ source ∈ ["recipient.values", "recipient.beta", "recipient.zeta"],
      ∀ s ∈ [".s", ".n", ".d"], source ++ s ∉ c.warrs)
    (hVar : ∀ x ∈ ["recipient.g", "recipient.i", "recipient.n", "recipient.m"],
      x ∉ c.wvars) :
    Data w β ζ g i τ := by
  rcases h with ⟨hW, hβ, hζ, hG, hI, hN, hM⟩
  exact ⟨Lax109476Proofs.RamReadBody.represents_frame _ _ hW hr
      (hArr _ (by simp)),
    Lax109476Proofs.RamReadBody.represents_frame _ _ hβ hr
      (hArr _ (by simp)),
    Lax109476Proofs.RamReadBody.represents_frame _ _ hζ hr
      (hArr _ (by simp)),
    (hr.frame_var _ (hVar _ (by simp))).trans hG,
    (hr.frame_var _ (hVar _ (by simp))).trans hI,
    (hr.frame_var _ (hVar _ (by simp))).trans hN,
    (hr.frame_var _ (hVar _ (by simp))).trans hM⟩

/-- Save the canonical potential loaded on the left to the dedicated
scalar bank retained by the exact multiply/subtract routine. -/
def saveLeftPotential : Com :=
  .seq (.assign "score.zeta.s" (.var "left.s"))
    (.seq (.assign "score.zeta.n" (.var "left.n"))
      (.assign "score.zeta.d" (.var "left.d")))

private theorem saveLeftPotential_spec
    (q : ℚ) (B : ℕ) (hOne : 1 < B)
    (hNum : q.num.natAbs < B) (hDen : q.den < B) :
    Spec B (LeftOutput q) saveLeftPotential
      (fun _ τ => Value "score.zeta" q τ) 6 := by
  intro σ ⟨hS, hN, hD⟩
  have hSignBit := rationalSign_le_one q
  have hSign := hSignBit.trans_lt hOne
  run_vcg
  all_goals
    simp_all [saveLeftPotential, Value, canonical_fractionValue]

/-- Prepare beta, w and zeta in exactly the arithmetic leaf's ports. -/
def prepare : Com :=
  .seq (.assign "vec.i" (.var "recipient.i"))
  (.seq (loadLeft "recipient.zeta")
  (.seq saveLeftPotential
  (.seq (loadLeft "recipient.beta")
  (.seq (.assign "vec.i"
    (.add (.mul (.var "recipient.i") (.var "recipient.m"))
      (.var "recipient.g")))
    (loadRight "recipient.values")))))

def program : Com :=
  .seq prepare
  (.seq ComparisonRecipientScoreRAM.computeScore
  (.seq (.assign "vec.i"
    (.add (.mul (.var "recipient.g") (.var "recipient.n"))
      (.var "recipient.i")))
    (storeReduced "recipient.scores")))

/-- The exact score arithmetic cost, shared by every bank entry. -/
def scoreArithmeticCost (M : ℕ) : ℕ :=
  (72 * M.size + 64) + 6 + 6 + (72 * (M * M).size + 100)

private theorem prepare_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (B M : ℕ) (hOne : 1 < B)
    (hnB : n < B) (hmB : m < B) (hValuationB : n * m < B)
    (hMB : M < B)
    (hw : Height (w i g) M) (hβ : Height (β i) M)
    (hζ : Height (ζ i) M) :
    Spec B (Data w β ζ g i) prepare
      (fun _ τ => Data w β ζ g i τ ∧
        LeftValue (β i) τ ∧ RightValue (w i g) τ ∧
        Value "score.zeta" (ζ i) τ) 41 := by
  have hiB : i.val < B := i.isLt.trans hnB
  have hgB : g.val < B := g.isLt.trans hmB
  have hValIndex : i.val * m + g.val < n * m := by
    nlinarith [i.isLt, g.isLt]
  have hValIndexB : i.val * m + g.val < B := hValIndex.trans hValuationB
  have hValProductB : i.val * m < B := by omega
  have hZetaLoad := loadLeft_spec B "recipient.zeta" (List.ofFn ζ)
    i.val (by simpa using i.isLt) hOne hiB
    (by simpa using hζ.1.trans_lt hMB)
    (by simpa using hζ.2.trans_lt hMB)
  have hBetaLoad := loadLeft_spec B "recipient.beta" (List.ofFn β)
    i.val (by simpa using i.isLt) hOne hiB
    (by simpa using hβ.1.trans_lt hMB)
    (by simpa using hβ.2.trans_lt hMB)
  have hFlatIndex : i.val * m + g.val < (flatten w).length :=
    hValIndex.trans_eq
      (Lax109476Proofs.RamMatrixStorage.flatten_length (m := n) (n := m) w).symm
  have hEntry : (flatten w)[i.val * m + g.val]'hFlatIndex = w i g :=
    Lax109476Proofs.RamMatrixStorage.flatten_entry (m := n) (n := m) w i g
  have hValLoad := loadRight_spec B "recipient.values" (flatten w)
    (i.val * m + g.val) hFlatIndex hOne hValIndexB
    (by simpa only [hEntry] using hw.1.trans_lt hMB)
    (by simpa only [hEntry] using hw.2.trans_lt hMB)
  intro σ hData
  let υ := σ.setVar "vec.i" i.val
  have hrIndex : Run B (.assign "vec.i" (.var "recipient.i")) σ υ 2 := by
    simpa only [υ, Expr.size, hData.2.2.2.2.1] using
      (Run.assign (x := "vec.i")
        (evalB_var (B := B) (σ := σ) (x := "recipient.i")
          (by simpa only [hData.2.2.2.2.1] using hiB)))
  have hDataυ : Data w β ζ g i υ := by
    simpa [υ, Data, Represents] using hData
  obtain ⟨ρ, hrZeta, hZetaρ⟩ :=
    hZetaLoad υ ⟨hDataυ.2.2.1, by simp [υ]⟩
  obtain ⟨η, hrSave, hZetaη⟩ :=
    (saveLeftPotential_spec (ζ i) B hOne
      (hζ.1.trans_lt hMB) (hζ.2.trans_lt hMB))
      ρ (by simpa using hZetaρ)
  have hrToSave := hrIndex.seq (hrZeta.seq hrSave)
  have hDataη := data_frame w β ζ g i hData hrToSave
    (by
      intro source _ s _
      change source ++ s ∉ ([] : List String)
      simp)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
  have hIndexη : η.vars "vec.i" = i.val := by
    rw [hrSave.frame_var _ (by decide),
      hrZeta.frame_var _ (by decide)]
    simp [υ]
  obtain ⟨θ, hrBeta, hBetaθ⟩ := hBetaLoad η ⟨hDataη.2.1, hIndexη⟩
  have hZetaθ : Value "score.zeta" (ζ i) θ :=
    value_frame hrBeta _ _ hZetaη (by decide) (by decide) (by decide)
  have hDataθ := data_frame w β ζ g i hDataη hrBeta
    (by
      intro source _ s _
      change source ++ s ∉ ([] : List String)
      simp)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
  let κ := θ.setVar "vec.i" (i.val * m + g.val)
  have hrValIndex : Run B
      (.assign "vec.i"
        (.add (.mul (.var "recipient.i") (.var "recipient.m"))
          (.var "recipient.g"))) θ κ 6 := by
    have hMul : (Expr.mul (.var "recipient.i") (.var "recipient.m")).evalB B θ =
        some (i.val * m) := by
      simpa only [hDataθ.2.2.2.2.1, hDataθ.2.2.2.2.2.2, Bop.apply_mul] using
        (evalB_bin (op := .mul)
          (evalB_var (B := B) (σ := θ) (x := "recipient.i")
            (by simpa only [hDataθ.2.2.2.2.1] using hiB))
          (evalB_var (B := B) (σ := θ) (x := "recipient.m")
            (by simpa only [hDataθ.2.2.2.2.2.2] using hmB))
          (by simpa only [hDataθ.2.2.2.2.1, hDataθ.2.2.2.2.2.2, Bop.apply_mul] using hValProductB))
    have hAdd : (Expr.add (.mul (.var "recipient.i") (.var "recipient.m"))
        (.var "recipient.g")).evalB B θ = some (i.val * m + g.val) := by
      simpa only [hDataθ.2.2.2.1, Bop.apply_add] using
        (evalB_bin (op := .add) hMul
          (evalB_var (B := B) (σ := θ) (x := "recipient.g")
            (by simpa only [hDataθ.2.2.2.1] using hgB))
          (by simpa only [hDataθ.2.2.2.1, Bop.apply_add] using hValIndexB))
    simpa [κ, Expr.size] using Run.assign (x := "vec.i") hAdd
  obtain ⟨τ, hrVal, hValueτ⟩ :=
    hValLoad κ ⟨by simpa [κ, Represents] using hDataθ.1, by simp [κ]⟩
  have hrAll : Run B prepare σ τ 41 := by
    simpa only [prepare, Nat.add_assoc] using
      hrIndex.seq (hrZeta.seq (hrSave.seq
        (hrBeta.seq (hrValIndex.seq hrVal))))
  have hBetaκ : LeftValue (β i) κ := by
    simpa [κ, LeftValue] using leftValue_of_output (β i) θ
      (by simpa using hBetaθ)
  have hZetaκ : Value "score.zeta" (ζ i) κ := by
    simpa [κ, Value] using hZetaθ
  refine ⟨τ, hrAll,
    data_frame w β ζ g i hData hrAll
      (by
        intro source _ s _
        change source ++ s ∉ ([] : List String)
        simp)
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide),
    left_frame hrVal _ hBetaκ (by decide) (by decide) (by decide),
    rightValue_of_output _ τ (by simpa only [hEntry] using hValueτ),
    value_frame hrVal _ _ hZetaκ (by decide) (by decide) (by decide)⟩

/-- One exact reduced score is stored; all source arrays and item/
agent coordinates survive for the next outer-loop iteration. -/
theorem program_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (current : List ℚ) (hCurrent : current.length = m * n)
    (B M : ℕ) (hM : 1 ≤ M) (hMB : M < B)
    (hnB : n < B) (hmB : m < B)
    (hValuationB : n * m < B) (hScoreCountB : m * n < B)
    (hProductB : M * M < B)
    (hMulB : 2 * M ^ 2 + 3 < B)
    (hSubB : 2 * (M * M) ^ 2 + 3 < B)
    (hScoreB : 2 * M ^ 3 < B)
    (hw : ∀ a g, Height (w a g) M)
    (hβ : ∀ a, Height (β a) M)
    (hζ : ∀ a, Height (ζ a) M) :
    Spec B
      (fun σ => Data w β ζ g i σ ∧
        Represents "recipient.scores" current σ)
      program
      (fun _ τ => Data w β ζ g i τ ∧
        Represents "recipient.scores"
          (current.set (g.val * n + i.val)
            (comparisonFaceAdjustedScore w β ζ g i)) τ)
      (60 + scoreArithmeticCost M) := by
  have hOne : 1 < B := by nlinarith
  have hIndex : g.val * n + i.val < current.length := by
    rw [hCurrent]
    nlinarith [g.isLt, i.isLt]
  have hIndexB : g.val * n + i.val < B := by
    rw [hCurrent] at hIndex
    exact hIndex.trans hScoreCountB
  have hProductIndexB : g.val * n < B := by omega
  have hScoreHeight := comparisonFaceAdjustedScore_height
    w β ζ g i M (hw i g) (hβ i) (hζ i)
  intro σ ⟨hData, hScores⟩
  obtain ⟨υ, hrPrepare, hDataυ, hLeft, hRight, hZeta⟩ :=
    (prepare_spec w β ζ g i B M hOne hnB hmB hValuationB
      hMB (hw i g) (hβ i) (hζ i)) σ hData
  obtain ⟨ρ, hrScore, hScore⟩ :=
    (ComparisonRecipientScoreRAM.computeScore_spec w β ζ g i B M
      hM hMB hProductB hMulB hSubB (hw i g) (hβ i) (hζ i))
      υ ⟨hLeft, hRight, hZeta⟩
  have hrBefore := hrPrepare.seq hrScore
  have hDataρ := data_frame w β ζ g i hData hrBefore
    (by
      intro source _ s _
      change source ++ s ∉ ([] : List String)
      simp)
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
  let η := ρ.setVar "vec.i" (g.val * n + i.val)
  have hrIndex : Run B
      (.assign "vec.i"
        (.add (.mul (.var "recipient.g") (.var "recipient.n"))
          (.var "recipient.i"))) ρ η 6 := by
    have hMul : (Expr.mul (.var "recipient.g") (.var "recipient.n")).evalB B ρ =
        some (g.val * n) := by
      simpa only [hDataρ.2.2.2.1, hDataρ.2.2.2.2.2.1, Bop.apply_mul] using
        (evalB_bin (op := .mul)
          (evalB_var (B := B) (σ := ρ) (x := "recipient.g")
            (by simpa only [hDataρ.2.2.2.1] using (g.isLt.trans hmB)))
          (evalB_var (B := B) (σ := ρ) (x := "recipient.n")
            (by simpa only [hDataρ.2.2.2.2.2.1] using hnB))
          (by simpa only [hDataρ.2.2.2.1, hDataρ.2.2.2.2.2.1, Bop.apply_mul] using hProductIndexB))
    have hAdd : (Expr.add (.mul (.var "recipient.g") (.var "recipient.n"))
        (.var "recipient.i")).evalB B ρ = some (g.val * n + i.val) := by
      simpa only [hDataρ.2.2.2.2.1, Bop.apply_add] using
        (evalB_bin (op := .add) hMul
          (evalB_var (B := B) (σ := ρ) (x := "recipient.i")
            (by simpa only [hDataρ.2.2.2.2.1] using (i.isLt.trans hnB)))
          (by simpa only [hDataρ.2.2.2.2.1, Bop.apply_add] using hIndexB))
    simpa [η, Expr.size] using Run.assign (x := "vec.i") hAdd
  have hScoresη : Represents "recipient.scores" current η :=
    Lax109476Proofs.RamReadBody.represents_frame _ _ hScores
      (hrBefore.seq hrIndex)
      (by
        intro s _
        change "recipient.scores" ++ s ∉ ([] : List String)
        simp)
  have hScoreη : Lax109476Proofs.RamRational.FractionOutput
      (comparisonFaceAdjustedScore w β ζ g i) η := by
    simpa [η, Lax109476Proofs.RamRational.FractionOutput] using hScore
  obtain ⟨τ, hrStore, hStored⟩ :=
    (storeReduced_spec B "recipient.scores" current
      (comparisonFaceAdjustedScore w β ζ g i) (g.val * n + i.val)
      hIndex hOne hIndexB
      (hScoreHeight.1.trans_lt hScoreB)
      (hScoreHeight.2.trans_lt hScoreB))
      η ⟨hScoresη, by simp [η], hScoreη⟩
  have hrAll : Run B program σ τ (60 + scoreArithmeticCost M) := by
    have hRun : Run B program σ τ
        (41 + (scoreArithmeticCost M + (6 + 13))) := by
      simpa only [program, scoreArithmeticCost] using
        hrPrepare.seq (hrScore.seq (hrIndex.seq hrStore))
    have hCost : 41 + (scoreArithmeticCost M + (6 + 13)) =
        60 + scoreArithmeticCost M := by omega
    simpa only [hCost] using hRun
  exact ⟨τ, hrAll,
    data_frame w β ζ g i hData hrAll
      (by
        intro source hs s ht
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl | rfl <;>
          rcases ht with rfl | rfl | rfl <;> decide)
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide),
    hStored⟩

end FairDivision.FE.ComparisonRecipientScoreEntryRAM
