import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.KKT.SpernerRationalQPKKTSound
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTQueryWords

/-!
# Decode the selected FE QP word result as a complete rational point

The costed QP recovery machine emits only the selected potential and price
vectors. The manuscript's auxiliary positive-part vector is uniquely forced
at every optimum. Thus a two-vector answer has a canonical, exact, full QP
point decoder, suitable for the downstream flow query. Malformed words give
`none`.


-/

set_option autoImplicit false

namespace FairDivision.FE

open Lax109476.RationalEncoding
open Lax109476Proofs.WordDecoding

/-- Complete the two selected coordinate vectors by the exact positive part. -/
def spernerQPCanonicalSelectedPoint {n m : ℕ}
    (xi : Fin n → ℚ) (price : Fin m → ℚ) :
    SpernerRationalQPPoint n m :=
  ⟨xi, price, fun i => max (xi i) 0⟩

/-- A total parser for the two-vector selected answer. -/
def decodeSpernerQPSelectedPointWords (n m : ℕ)
    (words : List ℕ) : Option (SpernerRationalQPPoint n m) := do
  let (xi, rest) ← readVector n words
  let (price, rest) ← readVector m rest
  if rest.isEmpty then
    some (spernerQPCanonicalSelectedPoint xi price)
  else none

/-- The exact two-vector output has the intended canonical full point. -/
theorem decodeSpernerQPSelectedPointWords_encode
    {n m : ℕ} (xi : Fin n → ℚ) (price : Fin m → ℚ) :
    decodeSpernerQPSelectedPointWords n m
      (encodeVector xi ++ encodeVector price) =
        some (spernerQPCanonicalSelectedPoint xi price) := by
  have hprice : readVector m (encodeVector price) =
      some (price, []) := by
    simpa only [List.append_nil] using (readVector_encode m price [])
  simp [decodeSpernerQPSelectedPointWords, readVector_encode, hprice]

/-- Every exact QP optimum has this canonical auxiliary vector. -/
theorem spernerQPCanonicalSelectedPoint_eq_optimum
    {n m : ℕ} (v : Fin n → Fin m → ℚ)
    (weight : Fin n → ℚ) (M₀ lam : ℚ) (hM₀ : 0 ≤ M₀)
    (y : SpernerRationalQPPoint n m)
    (hy : IsSpernerRationalQPOptimum v weight M₀ lam y) :
    spernerQPCanonicalSelectedPoint y.xi y.price = y := by
  cases y with
  | mk xi price positiveXi =>
      have hu : (fun i : Fin n => max (xi i) 0) = positiveXi := by
        funext i
        exact (spernerRationalQPOptimum_positivePart
          v weight M₀ lam hM₀
          ⟨xi, price, positiveXi⟩ hy i).symm
      cases hu
      rfl

end FairDivision.FE
