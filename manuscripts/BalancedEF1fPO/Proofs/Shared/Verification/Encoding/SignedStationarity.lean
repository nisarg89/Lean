import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.PriceKKTData
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Solution.SpernerQPPaddedKKTProgram
import BalancedEF1fPO.Proofs.Shared.Pricing.PaddedQuadraticProgram.KKT.Rows.SpernerQPPaddedKKTNumericLayout
import BalancedEF1fPO.Proofs.Shared.Pricing.QuadraticProgram.Rows.SpernerQPVarNumericDecode

/-! Change the two consecutive stationarity blocks of the already constructed original-mask LP. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.SignedStationarity

def select {α : Type*} (n m row : ℕ) (base negLo negOne negDif posLo posOne posDif : α) : α :=
  let s := 2*spernerQPRowCount n m
  let u := s+n+m+n
  if row<s then base else if row<s+n then negLo else if row<s+n+m then negOne
  else if row<u then negDif else if row<u+n then posLo else if row<u+n+m then posOne
  else if row<u+n+m+n then posDif else base

theorem rhs {n m : ℕ} (v : Fin n → Fin m → ℚ) (lo hi rho M lam : ℚ) (w : Fin n → ℚ)
    (mask : SpernerQPRow n m → Bool) (i : Fin (spernerQPPaddedKKTRowCount n m)) :
    select n m i.val ((spernerQPPaddedKKTProgram v rho M lam w mask).b i)
      (-lo) (-1) (-(hi-lo)) lo 1 (hi-lo)=(PriceKKTData.program v lo hi rho M lam w mask).b i := by
  let e := spernerQPPaddedKKTRowFinEquiv n m
  let R := spernerQPRowCount n m
  let V := n+(m+n)
  let b := (spernerQPPaddedKKTProgram v rho M lam w mask).b
  let b' := (PriceKKTData.program v lo hi rho M lam w mask).b
  have old (r) : b (e r) = -paddedKKTRhs spernerQPLinear (PriceKKT.rhs v rho M w) mask r := by
    simp [b,e,spernerQPPaddedKKTProgram,spernerQPPaddedKKTNonnegativeLP,paddedKKTNonnegativeLP,LaxFiniteLP.toLaxProgram]
    rfl
  have new (r) : b' (e r) = -paddedKKTRhs (PriceKKT.linear lo hi) (PriceKKT.rhs v rho M w) mask r := by
    simp [b',e,PriceKKTData.program,paddedKKTNonnegativeLP,LaxFiniteLP.toLaxProgram]
  obtain ⟨r,rfl⟩ := e.surjective i
  change select n m (e r).val (b (e r)) _ _ _ _ _ _=b' (e r)
  rw [old,new]
  let o := 2*R
  have before (u : ℕ) (h : u<o) (b c d e f g i : ℚ) : select n m u b c d e f g i=b := by
    simp only [select]; exact if_pos h
  have after (u : ℕ) (h : o+2*V ≤ u) (b c d e f g i : ℚ) : select n m u b c d e f g i=b := by
    dsimp [select]; dsimp [o,R,V] at h; split_ifs <;> first | rfl | omega
  have lower (j : SpernerQPVar n m) : (e (.stationarityLower j)).val=o+((spernerQPVarFinEquiv n m) j).val := padded_stationarityLower_row_index j
  have upper (j : SpernerQPVar n m) : (e (.stationarityUpper j)).val=o+V+((spernerQPVarFinEquiv n m) j).val := padded_stationarityUpper_row_index j
  have hpos (i : Fin n) : ((spernerQPVarFinEquiv n m) (.positiveXi i)).val=n+m+i.val := spernerQPVar_positiveXi_index i
  cases r with
  | primal r =>
    apply before
    have h : (e (.primal r)).val=((spernerQPRowFinEquiv n m) r).val := padded_primal_row_index r
    have b : ((spernerQPRowFinEquiv n m) r).val<R := ((spernerQPRowFinEquiv n m) r).isLt
    dsimp [o]; omega
  | multiplier r =>
    apply before
    have h : (e (.multiplier r)).val=R+((spernerQPRowFinEquiv n m) r).val := padded_multiplier_row_index r
    have b : ((spernerQPRowFinEquiv n m) r).val<R := ((spernerQPRowFinEquiv n m) r).isLt
    dsimp [o]; omega
  | tightUpper r =>
    apply after
    have h : (e (.tightUpper r)).val=o+2*V+((spernerQPRowFinEquiv n m) r).val := padded_tightUpper_row_index r
    omega
  | inactiveZero r =>
    apply after
    have h : (e (.inactiveZero r)).val=3*R+2*V+((spernerQPRowFinEquiv n m) r).val := padded_inactiveZero_row_index r
    dsimp [o]; omega
  | stationarityLower j =>
    rw [lower]
    cases j <;> (first | rw [spernerQPVar_xi_index] | rw [spernerQPVar_price_index] | rw [hpos]) <;>
      dsimp [o,R,V,select,paddedKKTRhs,PriceKKT.linear] <;> split_ifs <;> first | rfl | omega | simp
  | stationarityUpper j =>
    rw [upper]
    cases j <;> (first | rw [spernerQPVar_xi_index] | rw [spernerQPVar_price_index] | rw [hpos]) <;>
      dsimp [o,R,V,select,paddedKKTRhs,PriceKKT.linear] <;> split_ifs <;> first | rfl | omega | simp

end FairDivision.FE.MixedManna.Interval.SignedStationarity
