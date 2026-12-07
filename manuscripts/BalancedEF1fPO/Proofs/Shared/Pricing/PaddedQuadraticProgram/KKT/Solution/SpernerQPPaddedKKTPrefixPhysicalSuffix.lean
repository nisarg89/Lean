import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadExtraction
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRawPayloadTotalRAM

/-!
# A successful FE prefix parse has one fixed physical suffix

Every rational field consumes exactly three words per coordinate, regardless
of whether its incoming triple is reduced. Thus the pure prefix decoder's
remaining tape equals the fixed nested drop used in the total RAM reader.


-/

set_option autoImplicit false

namespace FairDivision.FE

open SpernerQPPaddedKKTRawPayloadTotalRAM

theorem spernerQPPaddedKKTPrefix_physical_suffix
    (n m D C : ℕ) (xs reply : List ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (h : readSpernerQPPaddedKKTQueryPrefix
      ([n, m, D, C] ++ xs) = some (q, reply)) :
    reply = afterAll xs n m := by
  obtain ⟨hn, hm, _, _, ⟨witness⟩⟩ :=
    spernerQPPaddedKKTRawPayloadWitness_of_prefix
      n m D C xs q reply h
  obtain ⟨hV, hRho, hM0, hLam, hW, hXi,
    hPrice, hPositive⟩ := witness.drop_formulas
  simp [afterAll, afterWXi, afterScalars, afterV,
    hPositive, hPrice, hXi, hW, hLam,
    hM0, hRho, hV, hn, hm, List.drop_drop]

end FairDivision.FE
