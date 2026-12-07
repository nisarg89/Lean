import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawFlagToPrefix
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadExtraction

/-!
# A successful pure FE prefix parse sets the total RAM flag

The raw decoder witness provides every successive rational/vector parse.
The imported flag-correctness theorems then show that the fixed RAM scan
ends with validity one, even if some accepted triples are unreduced.
This is the converse of `SpernerQPPaddedKKTRawFlagToPrefix`.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerQPPaddedKKTPrefixToRawFlag

open Lax109476Proofs.RamReadArray
open Lax109476Proofs.WordDecoding
open FairDivision.FE
open FairDivision.Optimization
open SpernerQPPaddedKKTRawPayloadTotalRAM

theorem flag_one_of_prefix
    (n m D C : ℕ) (xs reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hparse : readSpernerQPPaddedKKTQueryPrefix
      ([n, m, D, C] ++ xs) = some (q, reply)) :
    flagAll xs n m 1 = 1 := by
  obtain ⟨hn, hm, _, _, ⟨h⟩⟩ :=
    spernerQPPaddedKKTRawPayloadWitness_of_prefix
      n m D C xs q reply hparse
  subst n
  subst m
  let n := q.n
  let m := q.m
  obtain ⟨hVdrop, hRhoDrop, hM0Drop, hLamDrop,
    hWDrop, hXiDrop, hPriceDrop, hPositiveDrop⟩ := h.drop_formulas
  let s₁ := xs.drop (3 * (n * m))
  let s₂ := s₁.drop 3
  let s₃ := s₂.drop 3
  let s₄ := s₃.drop 3
  let s₅ := s₄.drop (3 * n)
  let s₆ := s₅.drop (3 * n)
  let s₇ := s₆.drop (3 * m)
  have hRows : readRows m n xs = some (q.v, s₁) := by
    simpa only [n,m,s₁,hVdrop] using h.hV
  have hRho : readRational s₁ = some (q.rho, s₂) := by
    simpa only [s₁, s₂, hVdrop, hRhoDrop, n, m] using h.hRho
  have hM0 : readRational s₂ = some (q.M₀, s₃) := by
    simpa only [s₁, s₂, s₃, hVdrop, hRhoDrop,
      hM0Drop, n, m] using h.hM0
  have hLam : readRational s₃ = some (q.lam, s₄) := by
    simpa only [s₁, s₂, s₃, s₄, hVdrop, hRhoDrop,
      hM0Drop, hLamDrop, n, m] using h.hLam
  have hW : readVector n s₄ = some (q.w, s₅) := by
    simpa only [s₁, s₂, s₃, s₄, s₅, hVdrop,
      hRhoDrop, hM0Drop, hLamDrop, hWDrop,
      n, m] using h.hW
  have hXi : readVector n s₅ = some (q.x.xi, s₆) := by
    simpa only [s₁, s₂, s₃, s₄, s₅, s₆, hVdrop,
      hRhoDrop, hM0Drop, hLamDrop, hWDrop,
      hXiDrop, n, m] using h.hXi
  have hPrice : readVector m s₆ = some (q.x.price, s₇) := by
    simpa only [s₁, s₂, s₃, s₄, s₅, s₆, s₇,
      hVdrop, hRhoDrop, hM0Drop, hLamDrop,
      hWDrop, hXiDrop, hPriceDrop, n, m] using h.hPrice
  have hPositive : readVector n s₇ =
      some (q.x.positiveXi, s₇.drop (3 * n)) := by
    simpa only [s₁, s₂, s₃, s₄, s₅, s₆, s₇,
      hVdrop, hRhoDrop, hM0Drop, hLamDrop,
      hWDrop, hXiDrop, hPriceDrop, hPositiveDrop, n, m]
      using h.hPositive
  have hFlat := readRows_as_flatVector m n xs s₁ q.v hRows
  have hf₁ : flag xs 1 (n * m) = 1 :=
    (readVector_correct (n * m) xs
      (fun k : Fin (n * m) => q.v k.divNat k.modNat)
      s₁ hFlat).1
  have hf₂ : flag s₁ (flag xs 1 (n * m)) 1 = 1 := by
    rw [hf₁]
    exact (rawRational_flag_one_iff s₁ 1 (by decide)).mpr
      ⟨rfl, q.rho, by simpa only [s₂] using hRho⟩
  have hf₃ : flag s₂ (flag s₁ (flag xs 1 (n * m)) 1) 1 = 1 := by
    rw [hf₂]
    exact (rawRational_flag_one_iff s₂ 1 (by decide)).mpr
      ⟨rfl, q.M₀, by simpa only [s₃] using hM0⟩
  have hf₄ : flag s₃
      (flag s₂ (flag s₁ (flag xs 1 (n * m)) 1) 1) 1 = 1 := by
    rw [hf₃]
    exact (rawRational_flag_one_iff s₃ 1 (by decide)).mpr
      ⟨rfl, q.lam, by simpa only [s₄] using hLam⟩
  have hf₅ : flag s₄
      (flag s₃ (flag s₂
        (flag s₁ (flag xs 1 (n * m)) 1) 1) 1) n = 1 := by
    rw [hf₄]
    exact (rawVector_flag_one_iff n s₄ 1 (by decide)).mpr
      ⟨rfl, q.w, by simpa only [s₅] using hW⟩
  have hf₆ : flag s₅
      (flag s₄ (flag s₃ (flag s₂
        (flag s₁ (flag xs 1 (n * m)) 1) 1) 1) n) n = 1 := by
    rw [hf₅]
    exact (rawVector_flag_one_iff n s₅ 1 (by decide)).mpr
      ⟨rfl, q.x.xi, by simpa only [s₆] using hXi⟩
  have hf₇ : flag s₆
      (flag s₅ (flag s₄ (flag s₃ (flag s₂
        (flag s₁ (flag xs 1 (n * m)) 1) 1) 1) n) n) m = 1 := by
    rw [hf₆]
    exact (rawVector_flag_one_iff m s₆ 1 (by decide)).mpr
      ⟨rfl, q.x.price, by simpa only [s₇] using hPrice⟩
  have hf₈ : flag s₇
      (flag s₆ (flag s₅ (flag s₄ (flag s₃ (flag s₂
        (flag s₁ (flag xs 1 (n * m)) 1) 1) 1) n) n) m) n = 1 := by
    rw [hf₇]
    exact (rawVector_flag_one_iff n s₇ 1 (by decide)).mpr
      ⟨rfl, q.x.positiveXi, hPositive⟩
  dsimp only [flagAll, flagWXi, flagScalars, flagV,
    afterWXi, afterScalars, afterV,
    s₁, s₂, s₃, s₄, s₅, s₆, s₇] at hf₈ ⊢
  simp only [List.drop_drop] at hf₈ ⊢
  convert hf₈ using 1 <;> congr! 15 <;> omega

end FairDivision.FE.SpernerQPPaddedKKTPrefixToRawFlag
