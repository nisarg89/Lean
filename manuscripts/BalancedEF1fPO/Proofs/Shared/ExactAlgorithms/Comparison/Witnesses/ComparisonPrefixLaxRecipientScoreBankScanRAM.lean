import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientChallengerLoop
import Lax109476Proofs.RamRationalArrays
import Lax109476Proofs.RamMatrixStorage
import Lax109476Proofs.RamScalarFrame
import Lax109476Proofs.RamReadBody
import Lax808846Proofs.Tactic
import Mathlib.Tactic

/-!
# Concrete challenger scan from the exact adjusted-score bank

Once the exact score for each item/agent pair is stored item-major,
one proposed recipient is tested by a fixed indexed-load/comparison
body. This file supplies that actual body and instantiates the earlier
n-challenger loop interface. The score bank is immutable, exact ties
remain eligible, and a failed challenger permanently clears the flag.


-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientScoreBankScanRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamFractionInterface
open Lax109476Proofs.RamScalarFrame
open Lax109476Proofs.RationalArithmeticBounds
open ComparisonRecipientChallengerLoop
open ComparisonRecipientFlagAccumulatorRAM

/-- Item-major, agent-minor score bank, matching the dense mask. -/
def scoreBank {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) : List ℚ :=
  List.ofFn fun k : Fin (m * n) =>
    comparisonFaceAdjustedScore w β ζ k.divNat k.modNat

theorem scoreBank_length {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) :
    (scoreBank w β ζ).length = m * n := by
  simp [scoreBank]

theorem scoreBank_get {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (g : Fin m) (i : Fin n) :
    (scoreBank w β ζ)[g.val * n + i.val]'(by
      rw [scoreBank_length]
      exact Lax109476Proofs.RamMatrixStorage.row_index_lt g i) =
      comparisonFaceAdjustedScore w β ζ g i := by
  simpa [scoreBank, Lax109476Proofs.RamMatrixStorage.flatten] using
    Lax109476Proofs.RamMatrixStorage.flatten_entry
      (fun g i => comparisonFaceAdjustedScore w β ζ g i) g i

/-- All immutable indexed inputs to one proposed-recipient scan. -/
def Data {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (g : Fin m) (i : Fin n) (σ : Env) : Prop :=
  Represents "recipient.scores" (scoreBank w β ζ) σ ∧
  σ.vars "recipient.g" = g.val ∧
  σ.vars "recipient.i" = i.val ∧
  σ.vars "recipient.n" = n

/-- Load the challenger on the left and proposed recipient on the
right, using exactly the source score-bank layout. -/
def loadScores : Com :=
  .seq (.assign "vec.i"
    (.add (.mul (.var "recipient.g") (.var "recipient.n"))
      (.var "recipient.j")))
  (.seq (loadLeft "recipient.scores")
  (.seq (.assign "vec.i"
    (.add (.mul (.var "recipient.g") (.var "recipient.n"))
      (.var "recipient.i")))
    (loadRight "recipient.scores")))

def body : Com :=
  .seq loadScores
    (.seq compareAndAccumulate
      (.assign "recipient.j"
        (.add (.var "recipient.j") (.lit 1))))

private theorem data_frame
    {n m B K : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    {c : Com} {σ τ : Env}
    (h : Data w β ζ g i σ) (hr : Run B c σ τ K)
    (hArrays : ∀ s ∈ [".s", ".n", ".d"],
      "recipient.scores" ++ s ∉ c.warrs)
    (hG : "recipient.g" ∉ c.wvars)
    (hI : "recipient.i" ∉ c.wvars)
    (hN : "recipient.n" ∉ c.wvars) :
    Data w β ζ g i τ := by
  exact ⟨Lax109476Proofs.RamReadBody.represents_frame
      "recipient.scores" _ h.1 hr hArrays,
    (hr.frame_var _ hG).trans h.2.1,
    (hr.frame_var _ hI).trans h.2.2.1,
    (hr.frame_var _ hN).trans h.2.2.2⟩

/-- Exact successor rule for the mathematical conjunction invariant. -/
theorem prefixFlag_succ
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (k : ℕ) (hk : k < n) :
    prefixFlag w β ζ g i (k + 1) =
      prefixFlag w β ζ g i k *
        (if comparisonFaceAdjustedScore w β ζ g ⟨k, hk⟩ ≤
          comparisonFaceAdjustedScore w β ζ g i then 1 else 0) := by
  have hSplit :
      (∀ j : Fin n, j.val < k + 1 →
        comparisonFaceAdjustedScore w β ζ g j ≤
          comparisonFaceAdjustedScore w β ζ g i) ↔
      (∀ j : Fin n, j.val < k →
        comparisonFaceAdjustedScore w β ζ g j ≤
          comparisonFaceAdjustedScore w β ζ g i) ∧
      comparisonFaceAdjustedScore w β ζ g ⟨k, hk⟩ ≤
        comparisonFaceAdjustedScore w β ζ g i := by
    constructor
    · intro h
      exact ⟨fun j hj => h j (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
    · rintro ⟨hBefore, hAt⟩ j hj
      by_cases hPrior : j.val < k
      · exact hBefore j hPrior
      · have hEq : j = ⟨k, hk⟩ := by ext; simp; omega
        simpa [hEq] using hAt
  unfold prefixFlag
  simp only [hSplit]
  split_ifs <;> simp_all

/-- Exact indexed scores are physically loaded without changing the
current conjunction flag or challenger cursor. -/
theorem loadScores_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i j : Fin n)
    (B S : ℕ) (hOne : 1 < B) (hnB : n < B)
    (hBankB : m * n < B)
    (hHeight : ∀ g i,
      Height (comparisonFaceAdjustedScore w β ζ g i) S)
    (hSB : S < B) :
    Spec B
      (fun σ => Data w β ζ g i σ ∧
        σ.vars "recipient.j" = j.val)
      loadScores
      (fun σ τ =>
        Data w β ζ g i τ ∧
        LeftValue (comparisonFaceAdjustedScore w β ζ g j) τ ∧
        RightValue (comparisonFaceAdjustedScore w β ζ g i) τ ∧
        τ.vars "recipient.flag" = σ.vars "recipient.flag" ∧
        τ.vars "recipient.j" = j.val)
      30 := by
  have hJIndex : g.val * n + j.val < m * n := by
    nlinarith [g.isLt, j.isLt]
  have hIIndex : g.val * n + i.val < m * n := by
    nlinarith [g.isLt, i.isLt]
  have hG : g.val < B := by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    have hGN : g.val ≤ g.val * n := by nlinarith
    omega
  have hJB : j.val < B := j.isLt.trans hnB
  have hIB : i.val < B := i.isLt.trans hnB
  have hProductB : g.val * n < B := by omega
  have hJIndexB : g.val * n + j.val < B := hJIndex.trans hBankB
  have hIIndexB : g.val * n + i.val < B := hIIndex.trans hBankB
  have hJHeight := hHeight g j
  have hIHeight := hHeight g i
  have hLeft := loadLeft_spec B "recipient.scores"
    (scoreBank w β ζ) (g.val * n + j.val)
    (by simpa [scoreBank_length] using hJIndex) hOne hJIndexB
    (by simpa [scoreBank_get] using hJHeight.1.trans_lt hSB)
    (by simpa [scoreBank_get] using hJHeight.2.trans_lt hSB)
  have hRight := loadRight_spec B "recipient.scores"
    (scoreBank w β ζ) (g.val * n + i.val)
    (by simpa [scoreBank_length] using hIIndex) hOne hIIndexB
    (by simpa [scoreBank_get] using hIHeight.1.trans_lt hSB)
    (by simpa [scoreBank_get] using hIHeight.2.trans_lt hSB)
  intro σ ⟨hData, hJ⟩
  let υ := σ.setVar "vec.i" (g.val * n + j.val)
  have hSetJ : Run B
      (.assign "vec.i"
        (.add (.mul (.var "recipient.g") (.var "recipient.n"))
          (.var "recipient.j"))) σ υ 6 := by
    have hMul : (Expr.mul (.var "recipient.g") (.var "recipient.n")).evalB B σ =
        some (g.val * n) := by
      simpa only [hData.2.1, hData.2.2.2, Bop.apply_mul] using
        (evalB_bin (op := .mul)
          (evalB_var (B := B) (σ := σ) (x := "recipient.g")
            (by simpa only [hData.2.1] using hG))
          (evalB_var (B := B) (σ := σ) (x := "recipient.n")
            (by simpa only [hData.2.2.2] using hnB))
          (by simpa only [hData.2.1, hData.2.2.2, Bop.apply_mul] using hProductB))
    have hAdd : (Expr.add
        (.mul (.var "recipient.g") (.var "recipient.n"))
        (.var "recipient.j")).evalB B σ = some (g.val * n + j.val) := by
      simpa only [hJ, Bop.apply_add] using
        (evalB_bin (op := .add) hMul
          (evalB_var (B := B) (σ := σ) (x := "recipient.j")
            (by simpa only [hJ] using hJB))
          (by simpa only [hJ, Bop.apply_add] using hJIndexB))
    simpa [υ, Expr.size] using Run.assign (x := "vec.i") hAdd
  obtain ⟨ρ, hrLeft, hLeftValue⟩ :=
    hLeft υ ⟨by simpa [υ, Represents] using hData.1, by simp [υ]⟩
  have hDataρ : Data w β ζ g i ρ := data_frame w β ζ g i
    (by simpa [υ, Data, Represents] using hData) hrLeft
    (by
      intro s _
      change "recipient.scores" ++ s ∉ ([] : List String)
      simp)
    (by decide) (by decide) (by decide)
  let η := ρ.setVar "vec.i" (g.val * n + i.val)
  have hSetI : Run B
      (.assign "vec.i"
        (.add (.mul (.var "recipient.g") (.var "recipient.n"))
          (.var "recipient.i"))) ρ η 6 := by
    have hMul : (Expr.mul (.var "recipient.g") (.var "recipient.n")).evalB B ρ =
        some (g.val * n) := by
      simpa only [hDataρ.2.1, hDataρ.2.2.2, Bop.apply_mul] using
        (evalB_bin (op := .mul)
          (evalB_var (B := B) (σ := ρ) (x := "recipient.g")
            (by simpa only [hDataρ.2.1] using hG))
          (evalB_var (B := B) (σ := ρ) (x := "recipient.n")
            (by simpa only [hDataρ.2.2.2] using hnB))
          (by simpa only [hDataρ.2.1, hDataρ.2.2.2, Bop.apply_mul] using hProductB))
    have hAdd : (Expr.add
        (.mul (.var "recipient.g") (.var "recipient.n"))
        (.var "recipient.i")).evalB B ρ = some (g.val * n + i.val) := by
      simpa only [hDataρ.2.2.1, Bop.apply_add] using
        (evalB_bin (op := .add) hMul
          (evalB_var (B := B) (σ := ρ) (x := "recipient.i")
            (by simpa only [hDataρ.2.2.1] using hIB))
          (by simpa only [hDataρ.2.2.1, Bop.apply_add] using hIIndexB))
    simpa [η, Expr.size] using Run.assign (x := "vec.i") hAdd
  obtain ⟨τ, hrRight, hRightValue⟩ :=
    hRight η ⟨by simpa [η, Represents] using hDataρ.1, by simp [η]⟩
  have hrAll : Run B loadScores σ τ 30 := by
    simpa [loadScores] using hSetJ.seq
      (hrLeft.seq (hSetI.seq hrRight))
  have hLeftρ : LeftValue
      (comparisonFaceAdjustedScore w β ζ g j) ρ := by
    exact leftValue_of_output _ ρ (by simpa [scoreBank_get] using hLeftValue)
  have hLeftη : LeftValue
      (comparisonFaceAdjustedScore w β ζ g j) η := by
    simpa [η, LeftValue] using hLeftρ
  refine ⟨τ, hrAll,
    data_frame w β ζ g i hData hrAll
      (by
        intro s _
        change "recipient.scores" ++ s ∉ ([] : List String)
        simp)
      (by decide) (by decide) (by decide),
    left_frame hrRight _ hLeftη (by decide) (by decide) (by decide),
    rightValue_of_output _ τ (by simpa [scoreBank_get] using hRightValue),
    hrAll.frame_var _ (by decide),
    (hrAll.frame_var _ (by decide)).trans hJ⟩

/-- Actual challenger body, including its cursor increment. -/
theorem body_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (B M : ℕ)
    (hB : 2 * (2 * M ^ 3) ^ 2 + 3 < B)
    (hnB : n < B) (hBankB : m * n < B)
    (hw : ∀ a g, Height (w a g) M)
    (hβ : ∀ a, Height (β a) M)
    (hζ : ∀ a, Height (ζ a) M) :
    Spec B
      (fun σ => Invariant (Data w β ζ g i) w β ζ g i σ ∧
        σ.vars "recipient.j" < n)
      body
      (fun σ τ => Invariant (Data w β ζ g i) w β ζ g i τ ∧
        τ.vars "recipient.j" = σ.vars "recipient.j" + 1)
      78 := by
  have hOne : 1 < B := by nlinarith
  have hScoreB : 2 * M ^ 3 < B := by nlinarith
  have hHeight : ∀ g i,
      Height (comparisonFaceAdjustedScore w β ζ g i) (2 * M ^ 3) := by
    intro g i
    exact comparisonFaceAdjustedScore_height w β ζ g i M
      (hw i g) (hβ i) (hζ i)
  intro σ ⟨⟨hData, hnσ, hLe, hFlag⟩, hLt⟩
  let k := σ.vars "recipient.j"
  let j : Fin n := ⟨k, hLt⟩
  have hPrefixLe : prefixFlag w β ζ g i k ≤ 1 := by
    unfold prefixFlag
    split_ifs <;> omega
  obtain ⟨υ, hrLoad, hDataυ, hLeft, hRight,
    hFlagυ, hJυ⟩ :=
    (loadScores_spec w β ζ g i j B (2 * M ^ 3)
      hOne hnB hBankB hHeight hScoreB)
      σ ⟨hData, rfl⟩
  obtain ⟨ρ, hrCompare, hBitBound, hBit⟩ :=
    (compareAndAccumulate_spec w β ζ g j i B M
      (prefixFlag w β ζ g i k) hB hPrefixLe
      (fun a => hw a g) hβ hζ)
      υ ⟨hLeft, hRight, hFlagυ.trans hFlag⟩
  have hDataρ : Data w β ζ g i ρ := data_frame w β ζ g i
    hDataυ hrCompare
    (by
      intro s _
      change "recipient.scores" ++ s ∉ ([] : List String)
      simp)
    (by decide) (by decide) (by decide)
  have hJρ : ρ.vars "recipient.j" = k :=
    (hrCompare.frame_var _ (by decide)).trans hJυ
  have hNewFlag : ρ.vars "recipient.flag" =
      prefixFlag w β ζ g i (k + 1) := by
    rw [prefixFlag_succ w β ζ g i k hLt]
    by_cases hP : prefixFlag w β ζ g i k = 1
    all_goals
      by_cases hS : comparisonFaceAdjustedScore w β ζ g j ≤
          comparisonFaceAdjustedScore w β ζ g i
      all_goals
        have h := hBit
        simp [j, hP, hS] at h ⊢
        omega
  have hInc : Spec B
      (fun η => η.vars "recipient.j" = k)
      (.assign "recipient.j" (.add (.var "recipient.j") (.lit 1)))
      (fun η τ => τ.vars "recipient.j" = k + 1) 4 := by
    intro η hJη
    run_vcg
    all_goals simp_all [Bop.apply_add]
    all_goals omega
  obtain ⟨τ, hrInc, hJτ⟩ := hInc ρ hJρ
  have hDataτ := data_frame w β ζ g i hDataρ hrInc
    (by
      intro s _
      change "recipient.scores" ++ s ∉ ([] : List String)
      simp)
    (by decide) (by decide) (by decide)
  refine ⟨τ, by simpa [body] using hrLoad.seq (hrCompare.seq hrInc),
    ⟨hDataτ, hDataτ.2.2.2, by omega, ?_⟩, hJτ⟩
  rw [hrInc.frame_var _ (by decide), hJτ]
  exact hNewFlag

/-- The earlier generic challenger-loop interface is now instantiated
by an explicit indexed-load body, with no body-Spec premise. -/
theorem scan_spec
    {n m : ℕ} (w : Fin n → Fin m → ℚ)
    (β ζ : Fin n → ℚ) (g : Fin m) (i : Fin n)
    (B M : ℕ)
    (hB : 2 * (2 * M ^ 3) ^ 2 + 3 < B)
    (hnB : n < B) (hBankB : m * n < B)
    (hw : ∀ a g, Height (w a g) M)
    (hβ : ∀ a, Height (β a) M)
    (hζ : ∀ a, Height (ζ a) M) :
    Spec B
      (fun σ => Invariant (Data w β ζ g i) w β ζ g i
        (σ.setVar "recipient.j" 0))
      (scan body)
      (fun _ τ => Data w β ζ g i τ ∧
        τ.vars "recipient.flag" = comparisonFaceRecipientFlag w β ζ g i ∧
        τ.vars "recipient.j" = n)
      ((78 + 4) * n + 6) := by
  exact scan_spec_of_body w β ζ g i (Data w β ζ g i)
    B 78 body hnB
    (body_spec w β ζ g i B M hB hnB hBankB hw hβ hζ)

end FairDivision.FE.ComparisonRecipientScoreBankScanRAM
