import Mathlib.Data.List.GetD
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTRepeatableDatumRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Construction.SpernerQPPaddedKKTBuildWriteRAM
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericDatum
import Mathlib.Tactic

/-!
# Concrete RAM writer for the exact padded-KKT LP

The repeatable datum selector fills every entry of the canonical flat
Lax program array. This theorem discharges the generic builder's
selector and frame premises, leaving only explicit input-height and
word-cap premises for the later total runtime composition.


-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace FairDivision.FE.SpernerQPPaddedKKTConcreteBuildRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476.LinearProgram
open Lax109476Proofs.RamRational
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamEllipsoidStep
open Lax109476Proofs.RationalArithmeticBounds
open FairDivision.Optimization
open FairDivision.FE

private def R (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTRowCount q.n q.m
private def S (q : SpernerQPPaddedKKTQuery) :=
  spernerQPPaddedKKTSplitCount q.n q.m
private def L (q : SpernerQPPaddedKKTQuery) :=
  R q * S q + R q + S q
private def P (q : SpernerQPPaddedKKTQuery) :
    Program ℚ (R q) (S q) :=
  spernerQPPaddedKKTProgram q.v q.rho q.M₀ q.lam q.w
    (spernerQPPaddedDetectedMask q.v q.rho q.M₀ q.w
      q.x q.D q.C)

theorem concrete_flat_length (q : SpernerQPPaddedKKTQuery) :
    (flatProgramData (P q)).length = L q := by
  simp [P, L, R, S, flatProgramData_length]

/-- Exact datum conversion from the numeric machine contract to the
indexed list expected by the generic rational-array builder. -/
theorem numericDatum_eq_flat_get
    (q : SpernerQPPaddedKKTQuery)
    (i : Fin (flatProgramData (P q)).length) :
    q.numericDatum i.val = (flatProgramData (P q)).get i := by
  have hi : i.val < L q := by
    rw [← concrete_flat_length q]
    exact i.isLt
  let j : Fin (L q) := ⟨i.val, hi⟩
  have h := q.numericDatum_eq_flat_getD j
  have hget : (flatProgramData (P q)).getD i.val 0 =
      (flatProgramData (P q)).get i := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    simp
  simpa only [j, P] using h.trans hget

/-- A concrete writer with no abstract per-entry selector hypothesis. -/
theorem buildAndWriteConcrete_spec (B H M : ℕ)
    (q : SpernerQPPaddedKKTQuery)
    (hH : 1 ≤ H) (hn : q.n ≤ H) (hm : q.m ≤ H)
    (hρ : Height q.rho H)
    (hw : ∀ j, Height (q.w j) H)
    (hv : ∀ j g, Height (q.v j g) H)
    (hM₀ : Height q.M₀ H)
    (hlam : Height q.lam (4 * H ^ 5))
    (hFlatB : L q < B) (h7 : 7 < B)
    (hCountGuard : 100 * (H + 4) ^ 2 < B)
    (hWord : 2 * (4 * H ^ 5) ^ 2 + 3 < B)
    (hEntry : ∀ r : Fin (spernerQPRowCount q.n q.m),
      q.n + q.m +
        SpernerQPBaseRowKindRAM.baseLocal q.n q.m r.val < B)
    (hMB : M < B)
    (hheight : ∀ a ∈ flatProgramData (P q), Height a M) :
    Spec B
      (fun σ =>
        SpernerQPPaddedKKTMaskFlatDataBuilder.MaskedInvariant q σ ∧
        Extents "fe.lp" (flatProgramData (P q)).length σ ∧
        σ.vars "build.count" = (flatProgramData (P q)).length)
      (.seq
        (Lax109476Proofs.RamBuildVector.build "fe.lp"
          SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum)
        (writeProgramFromFlatArray "fe.lp" (R q) (S q)))
      (fun σ τ => τ.out = σ.out ++
        Lax109476.RationalEncoding.encodeProgram (P q))
      ((SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H + 91) *
        (flatProgramData (P q)).length + 38) := by
  have hframe :=
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum_frame
  apply SpernerQPPaddedKKTBuildWriteRAM.buildAndWrite_spec
    q (P q) B M
    (SpernerQPPaddedKKTRepeatableDatumRAM.repeatableCost H)
    SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum
    (by omega) (by simpa only [concrete_flat_length] using hFlatB)
    hMB hheight
  · intro i
    have hi : i.val < L q := by
      rw [← concrete_flat_length q]
      exact i.isLt
    let j : Fin (L q) := ⟨i.val, hi⟩
    intro σ ⟨hmask, hindex, hcount⟩
    obtain ⟨τ, hr, hmaskτ, hout⟩ :=
      (SpernerQPPaddedKKTRepeatableDatumRAM.selectRepeatableDatum_spec
        B H q j hH hn hm hρ hw hv hM₀ hlam
        hFlatB h7 hCountGuard hWord hEntry)
        σ ⟨hmask, hindex,
          by simpa only [concrete_flat_length] using! hcount⟩
    refine ⟨τ, hr, hmaskτ, ?_⟩
    simpa only [j, numericDatum_eq_flat_get q i] using hout
  · exact hframe.1
  · exact hframe.2.1
  · exact hframe.2.2.1
  · exact hframe.2.2.2

end FairDivision.FE.SpernerQPPaddedKKTConcreteBuildRAM
