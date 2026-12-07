import FairDivision.Computation.Optimization.Convexity.IMPRemainder
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Witnesses.ComparisonPrefixLaxRecipientScoreEntryRAM
import Lax109476Proofs.RamZeroArray
import Mathlib.Tactic

/-!
# Complete exact adjusted-score bank for an accepted comparison face

One flat counted loop visits item-major agent/item pairs. Each body
uses the concrete indexed rational multiply/subtract/store command.
The invariant records the exact computed score prefix and canonical
zero suffix. Initialization and every arithmetic instruction are
included in the displayed source budget.


-/

set_option autoImplicit false

namespace FairDivision.FE.ComparisonRecipientScoreBankRAM

open FairDivision.FE
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds
open Lax109476Proofs.RamMatrixStorage
open ComparisonRecipientScoreBankScanRAM

/-- Immutable exact values, weights, potentials and dimension registers. -/
def SourceData {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) (σ : Env) : Prop :=
  Represents "recipient.values" (flatten w) σ ∧
  Represents "recipient.beta" (List.ofFn β) σ ∧
  Represents "recipient.zeta" (List.ofFn ζ) σ ∧
  σ.vars "recipient.n" = n ∧ σ.vars "recipient.m" = m ∧
  σ.vars "recipient.count" = m * n

def prefixBank {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) (k : ℕ) : List ℚ :=
  (scoreBank w β ζ).take k ++ List.replicate (m * n - k) 0

private theorem prefixBank_length {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (k : ℕ) (hk : k ≤ m * n) :
    (prefixBank w β ζ k).length = m * n := by
  simp [prefixBank, scoreBank_length, Nat.min_eq_left hk]
  omega

private theorem prefixBank_set {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (k : ℕ) (hk : k < m * n) :
    (prefixBank w β ζ k).set k
      ((scoreBank w β ζ)[k]'(hk.trans_eq
        (scoreBank_length (n := n) (m := m) w β ζ).symm)) =
      prefixBank w β ζ (k + 1) := by
  have hIndex : k < (scoreBank w β ζ).length :=
    hk.trans_eq (scoreBank_length (n := n) (m := m) w β ζ).symm
  have hTakeLength : ((scoreBank w β ζ).take k).length = k := by
    simp [List.length_take, scoreBank_length,
      Nat.min_eq_left hk.le]
  have hRemaining : m * n - k = (m * n - (k + 1)) + 1 := by omega
  unfold prefixBank
  rw [hRemaining, List.replicate_succ,
    List.set_append_right k _ hTakeLength.le]
  simp only [hTakeLength, Nat.sub_self, List.set_cons_zero]
  simp only [List.take_succ_eq_append_getElem hIndex, List.append_assoc,
    List.cons_append, List.nil_append]

def Invariant {n m : ℕ}
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ) (σ : Env) : Prop :=
  SourceData w β ζ σ ∧ σ.vars "recipient.k" ≤ m * n ∧
    Represents "recipient.scores"
      (prefixBank w β ζ (σ.vars "recipient.k")) σ

/-- Decode the flat cursor by division/remainder, produce one exact
score and advance the flat cursor. -/
def body : Com :=
  .seq (.assign "recipient.g"
    (.div (.var "recipient.k") (.var "recipient.n")))
  (.seq (.assign "recipient.i"
    (.remainder (.var "recipient.k") (.var "recipient.n")))
  (.seq ComparisonRecipientScoreEntryRAM.program
    (.assign "recipient.k"
      (.add (.var "recipient.k") (.lit 1)))))

def fillBank : Com :=
  .seq (.assign "recipient.k" (.lit 0))
    (.while (.lt (.var "recipient.k") (.var "recipient.count")) body)

/-- Concrete prefix-preserving score-bank body. -/
theorem body_spec
    {n m : ℕ} (hn : 0 < n)
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (B M : ℕ) (hM : 1 ≤ M) (hMB : M < B)
    (hnB : n < B) (hmB : m < B) (hCountB : m * n < B)
    (hProductB : M * M < B)
    (hMulB : 2 * M ^ 2 + 3 < B)
    (hSubB : 2 * (M * M) ^ 2 + 3 < B)
    (hScoreB : 2 * M ^ 3 < B)
    (hw : ∀ a g, Height (w a g) M)
    (hβ : ∀ a, Height (β a) M)
    (hζ : ∀ a, Height (ζ a) M) :
    Spec B
      (fun σ => Invariant w β ζ σ ∧ σ.vars "recipient.k" < m * n)
      body
      (fun σ τ => Invariant w β ζ τ ∧
        τ.vars "recipient.k" = σ.vars "recipient.k" + 1)
      (76 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost M) := by
  have hOne : 1 < B := by nlinarith
  intro σ ⟨⟨hData, hLe, hPrefix⟩, hLt⟩
  let k := σ.vars "recipient.k"
  let flat : Fin (m * n) := ⟨k, hLt⟩
  let g : Fin m := flat.divNat
  let i : Fin n := flat.modNat
  have hkB : k < B := hLt.trans hCountB
  have hgB : g.val < B := g.isLt.trans hmB
  have hiB : i.val < B := i.isLt.trans hnB
  have hIndex : g.val * n + i.val = k := by
    simpa [g, i, flat, Fin.divNat, Fin.modNat, Nat.mul_comm] using
      Nat.div_add_mod k n
  have hScoreIndex : k < (scoreBank w β ζ).length :=
    hLt.trans_eq (scoreBank_length (n := n) (m := m) w β ζ).symm
  have hValue : comparisonFaceAdjustedScore w β ζ g i =
      (scoreBank w β ζ)[k]'hScoreIndex := by
    simp only [scoreBank, List.getElem_ofFn, flat, g, i]
  have hDivProductB : k / n * n < B :=
    (Nat.div_mul_le_self k n).trans_lt hkB
  have hSetup : Spec B
      (fun ρ => SourceData w β ζ ρ ∧ ρ.vars "recipient.k" = k)
      (.seq (.assign "recipient.g"
        (.div (.var "recipient.k") (.var "recipient.n")))
        (.assign "recipient.i"
          (.remainder (.var "recipient.k") (.var "recipient.n"))))
      (fun ρ τ => ComparisonRecipientScoreEntryRAM.Data w β ζ g i τ ∧
        τ.arrs = ρ.arrs ∧ τ.vars "recipient.k" = ρ.vars "recipient.k" ∧
        τ.vars "recipient.count" = ρ.vars "recipient.count") 12 := by
    intro ρ ⟨hSource, hCursor⟩
    run_vcg
    all_goals
      simp_all [SourceData, ComparisonRecipientScoreEntryRAM.Data,
        Lax109476Proofs.RamRationalArrays.Represents, Env.setVar,
        g, i, flat, Fin.divNat, Fin.modNat,
        Bop.apply_div, Bop.apply_sub, Bop.apply_mul, ← Nat.mod_eq_sub_div_mul]
  obtain ⟨υ, hrSetup, hEntryData, hArraysυ, hKυ, hCountυ⟩ :=
    hSetup σ ⟨hData, rfl⟩
  have hPrefixυ : Represents "recipient.scores" (prefixBank w β ζ k) υ := by
    simpa [Represents, hArraysυ, k] using hPrefix
  obtain ⟨ρ, hrEntry, hEntryDataρ, hStored⟩ :=
    (ComparisonRecipientScoreEntryRAM.program_spec w β ζ g i
      (prefixBank w β ζ k) (prefixBank_length w β ζ k hLe)
      B M hM hMB hnB hmB (by simpa [Nat.mul_comm] using hCountB)
      hCountB hProductB hMulB hSubB hScoreB hw hβ hζ)
      υ ⟨hEntryData, hPrefixυ⟩
  have hKρ : ρ.vars "recipient.k" = k :=
    (hrEntry.frame_var _ (by decide)).trans hKυ
  have hCountρ : ρ.vars "recipient.count" = m * n :=
    (hrEntry.frame_var _ (by decide)).trans (hCountυ.trans hData.2.2.2.2.2)
  have hNextPrefix : Represents "recipient.scores"
      (prefixBank w β ζ (k + 1)) ρ := by
    simpa [hIndex, hValue, prefixBank_set w β ζ k hLt] using hStored
  let τ := ρ.setVar "recipient.k" (k + 1)
  have hrInc : Run B
      (.assign "recipient.k" (.add (.var "recipient.k") (.lit 1)))
      ρ τ 4 := by
    have hNextB : k + 1 < B := by
      have hk : k < m * n := hLt
      omega
    have hReadK : (Expr.var "recipient.k").evalB B ρ = some k := by
      simpa only [hKρ] using
        (evalB_var (B := B) (σ := ρ) (x := "recipient.k")
          (by simpa only [hKρ] using hkB))
    have hAdd : (Expr.add (.var "recipient.k") (.lit 1)).evalB B ρ =
        some (k + 1) :=
      evalB_bin (op := .add) hReadK (evalB_lit hOne) hNextB
    simpa only [τ, Expr.size] using (Run.assign (x := "recipient.k") hAdd)
  have hDataτ : SourceData w β ζ τ := by
    rcases hEntryDataρ with ⟨hW, hβρ, hζρ, _, _, hN, hMρ⟩
    exact ⟨by simpa [τ, Represents] using hW,
      by simpa [τ, Represents] using hβρ,
      by simpa [τ, Represents] using hζρ,
      by simpa [τ] using hN, by simpa [τ] using hMρ,
      by simpa [τ] using hCountρ⟩
  refine ⟨τ, ?_, ⟨hDataτ, by simp [τ]; omega, ?_⟩, by simp [τ, k]⟩
  · dsimp only [body]
    obtain ⟨kSetup, hkSetup, hSetupStep⟩ := hrSetup
    obtain ⟨kEntry, hkEntry, hEntryStep⟩ := hrEntry
    obtain ⟨kInc, hkInc, hIncStep⟩ := hrInc
    cases hSetupStep with
    | seq hGStep hIStep =>
        refine ⟨_, ?_, .seq hGStep (.seq hIStep (.seq hEntryStep hIncStep))⟩
        omega
  · simpa [τ, Represents] using hNextPrefix

/-- Actual complete exact-score loop from a canonical zero bank. -/
theorem fillBank_spec
    {n m : ℕ} (hn : 0 < n)
    (w : Fin n → Fin m → ℚ) (β ζ : Fin n → ℚ)
    (B M : ℕ) (hM : 1 ≤ M) (hMB : M < B)
    (hnB : n < B) (hmB : m < B) (hCountB : m * n < B)
    (hProductB : M * M < B)
    (hMulB : 2 * M ^ 2 + 3 < B)
    (hSubB : 2 * (M * M) ^ 2 + 3 < B)
    (hScoreB : 2 * M ^ 3 < B)
    (hw : ∀ a g, Height (w a g) M)
    (hβ : ∀ a, Height (β a) M)
    (hζ : ∀ a, Height (ζ a) M) :
    Spec B
      (fun σ => SourceData w β ζ σ ∧
        Represents "recipient.scores" (List.replicate (m * n) 0) σ)
      fillBank
      (fun _ τ => SourceData w β ζ τ ∧
        Represents "recipient.scores" (scoreBank w β ζ) τ)
      ((80 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost M) *
        (m * n) + 6) := by
  have hBody := body_spec hn w β ζ B M hM hMB hnB hmB hCountB
    hProductB hMulB hSubB hScoreB hw hβ hζ
  have hLoop := Spec.forRangeZero "recipient.k" "recipient.count"
    (Invariant w β ζ) (m * n)
    (76 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost M)
    hCountB (fun _ h => h.2.1)
    (fun _ h => h.1.2.2.2.2.2) hBody
  intro σ ⟨hData, hZero⟩
  have hPre : Invariant w β ζ (σ.setVar "recipient.k" 0) := by
    exact ⟨by simpa [SourceData, Represents] using hData,
      by simp, by simpa [prefixBank, Represents] using hZero⟩
  obtain ⟨τ, hr, hInv, hK⟩ := hLoop σ hPre
  have hClock : (76 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost M) + 4 =
      80 + ComparisonRecipientScoreEntryRAM.scoreArithmeticCost M := by omega
  refine ⟨τ, by simpa only [fillBank, hClock] using hr, hInv.1, ?_⟩
  have hTake : (scoreBank w β ζ).take (m * n) = scoreBank w β ζ :=
    List.take_of_length_le (scoreBank_length (n := n) (m := m) w β ζ).le
  simpa only [hK, prefixBank, Nat.sub_self, List.replicate_zero,
    List.append_nil, hTake] using hInv.2.2

end FairDivision.FE.ComparisonRecipientScoreBankRAM
