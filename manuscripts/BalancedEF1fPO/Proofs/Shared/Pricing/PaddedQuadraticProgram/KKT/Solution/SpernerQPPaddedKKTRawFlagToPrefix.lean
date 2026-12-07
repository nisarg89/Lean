import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadTotalRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryPrefix
import ArithmeticPrograms.LinearProgramming.LaxRawRowsExistence
import ArithmeticPrograms.LinearProgramming.LaxRawVectorFlagGrammar
import ArithmeticPrograms.LinearProgramming.LaxRawRationalFlagGrammar

/-!
# A successful total RAM flag yields a pure FE prefix parse

The total reader's nested rational flags cannot report success unless every
one of the eight fields parses. The first flat vector is converted back to
manuscript row-major valuations, and the resulting values assemble the
query returned by the pure prefix grammar. This direction rules out false
acceptance of malformed raw words.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTRawFlagToPrefix

open Lax109476Proofs.RamReadArray
open Lax109476Proofs.WordDecoding
open FairDivision.FE
open FairDivision.Optimization
open SpernerQPPaddedKKTRawPayloadTotalRAM

theorem prefix_exists_of_flag_one
    (n m D C : ℕ) (xs : List ℕ)
    (hdim : n ≤ xs.length ∧ m ≤ xs.length ∧
      n * m ≤ xs.length)
    (hflag : flagAll xs n m 1 = 1) :
    ∃ (q : SpernerQPPaddedKKTQuery) (rest : List ℕ),
      readSpernerQPPaddedKKTQueryPrefix
        ([n, m, D, C] ++ xs) = some (q, rest) := by
  let s₁ := xs.drop (3 * (n * m))
  let s₂ := s₁.drop 3
  let s₃ := s₂.drop 3
  let s₄ := s₃.drop 3
  let s₅ := s₄.drop (3 * n)
  let s₆ := s₅.drop (3 * n)
  let s₇ := s₆.drop (3 * m)
  let s₈ := s₇.drop (3 * n)
  let f₁ := flag xs 1 (n * m)
  let f₂ := flag s₁ f₁ 1
  let f₃ := flag s₂ f₂ 1
  let f₄ := flag s₃ f₃ 1
  let f₅ := flag s₄ f₄ n
  let f₆ := flag s₅ f₅ n
  let f₇ := flag s₆ f₆ m
  let f₈ := flag s₇ f₇ n
  have h₁ : f₁ ≤ 1 := flag_le_one xs 1 (n * m) (by decide)
  have h₂ : f₂ ≤ 1 := flag_le_one s₁ f₁ 1 h₁
  have h₃ : f₃ ≤ 1 := flag_le_one s₂ f₂ 1 h₂
  have h₄ : f₄ ≤ 1 := flag_le_one s₃ f₃ 1 h₃
  have h₅ : f₅ ≤ 1 := flag_le_one s₄ f₄ n h₄
  have h₆ : f₆ ≤ 1 := flag_le_one s₅ f₅ n h₅
  have h₇ : f₇ ≤ 1 := flag_le_one s₆ f₆ m h₆
  have hf₈ : f₈ = 1 := by
    change flagAll xs n m 1 = 1
    exact hflag
  obtain ⟨hf₇, positiveXi, hPositive⟩ :=
    (rawVector_flag_one_iff n s₇ f₇ h₇).mp hf₈
  obtain ⟨hf₆, price, hPrice⟩ :=
    (rawVector_flag_one_iff m s₆ f₆ h₆).mp hf₇
  obtain ⟨hf₅, xi, hXi⟩ :=
    (rawVector_flag_one_iff n s₅ f₅ h₅).mp hf₆
  obtain ⟨hf₄, w, hW⟩ :=
    (rawVector_flag_one_iff n s₄ f₄ h₄).mp hf₅
  obtain ⟨hf₃, lam, hLam⟩ :=
    (rawRational_flag_one_iff s₃ f₃ h₃).mp hf₄
  obtain ⟨hf₂, M₀, hM0⟩ :=
    (rawRational_flag_one_iff s₂ f₂ h₂).mp hf₃
  obtain ⟨hf₁, rho, hRho⟩ :=
    (rawRational_flag_one_iff s₁ f₁ h₁).mp hf₂
  obtain ⟨_, flat, hFlat⟩ :=
    (rawVector_flag_one_iff (n * m) xs 1 (by decide)).mp hf₁
  obtain ⟨v, hRows⟩ :=
    (readRows_exists_iff_flatVector m n xs s₁).mpr
      ⟨flat, by simpa [s₁] using hFlat⟩
  change readRational s₁ = some (rho, s₂) at hRho
  change readRational s₂ = some (M₀, s₃) at hM0
  change readRational s₃ = some (lam, s₄) at hLam
  change readVector n s₄ = some (w, s₅) at hW
  change readVector n s₅ = some (xi, s₆) at hXi
  change readVector m s₆ = some (price, s₇) at hPrice
  change readVector n s₇ = some (positiveXi, s₈) at hPositive
  let q : SpernerQPPaddedKKTQuery :=
    { n := n
      m := m
      v := v
      rho := rho
      M₀ := M₀
      lam := lam
      w := w
      x :=
        { xi := xi
          price := price
          positiveXi := positiveXi }
      D := D
      C := C }
  refine ⟨q, s₈, ?_⟩
  simp only [readSpernerQPPaddedKKTQueryPrefix,
    List.cons_append, List.nil_append,
    if_neg (not_not.mpr hdim), hRows, hRho, hM0, hLam,
    hW, hXi, hPrice, hPositive, Option.bind_eq_bind', Option.bind_some, q]

end FairDivision.FE.SpernerQPPaddedKKTRawFlagToPrefix
