import AdditamentCore.Proofs.Computation.AssembleRAM
import AdditamentCore.Proofs.Computation.SearchKernel
import AdditamentCore.Proofs.Computation.PreparationPassRAM
import AdditamentCore.Proofs.Computation.GridRAM
import AdditamentCore.Proofs.Computation.PreparationFuelWidth
import AdditamentCore.Proofs.Computation.GridArithmetic

/-! Close the uniform search from the quantified deletion arithmetic and instruction bounds. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize
open scoped BigOperators

noncomputable def kernelDeletionBudget {n m : ℕ} (E : RationalElection n m) (C D : ℕ) : ℕ := by
  classical
  exact if E.unitCosts then RAM.polyBound C D (n+m)
    else RAM.polyBound C D (E.inputBits+E.budget)

def kernelPriceHeight {n m : ℕ} (E : RationalElection n m) : ℕ :=
  5*E.inputBits+2*m+1

/-- The remaining exact deletion obligation uses fixed program fragments under
the single scalar predicate shared with the rest of the RAM execution. -/
def UniformDeletionBranch (operationC operationD sizeC sizeD : ℕ) : Prop :=
  ∀ {n m : ℕ} (E : RationalElection n m) (bp fuel : ℕ) (S : RationalSearchState n m),
    (BudgetThreshold.compute E.budget E.costList).ret = some bp →
    let q := shiftedRate n E.budget bp
    let δ : ℚ := 1 / ((E.budget : ℚ)*m)
    let passes := kernelPassFuel n m E.budget
    let grid := kernelGrid n m E.budget
    let outer := kernelOuterFuel n m E.budget
    let B := rationalSearchMoveBound n m E.inputBits (kernelPriceHeight E) passes grid
    KernelStateInvariant E q outer fuel B S →
    DeleteBranch (searchScalarBound E sizeC sizeD) E q δ passes grid
      (kernelDeletionBudget E operationC operationD) S

theorem searchLoopVerified_of_uniformDeletion {operationC operationD sizeC sizeD : ℕ}
    (hSizeC : 11000000 ≤ sizeC) (hSizeD : 15 ≤ sizeD)
    (hDelete : UniformDeletionBranch operationC operationD sizeC sizeD) : SearchLoopVerified := by
  classical
  refine ⟨21+26*(operationC+300),max operationD 3+4,sizeC,sizeD,?_⟩
  intro n m E bp hbp s
  let q := shiftedRate n E.budget bp
  let δ : ℚ := 1/((E.budget : ℚ)*m)
  let passes := kernelPassFuel n m E.budget
  let grid := kernelGrid n m E.budget
  let outer := kernelOuterFuel n m E.budget
  let H := kernelPriceHeight E
  let B := rationalSearchMoveBound n m E.inputBits H passes grid
  let cost := kernelDeletionBudget E operationC operationD
  let P := searchScalarBound E sizeC sizeD
  dsimp only
  intro hEntry hEnc _ _
  have hB : E.budget < E.costList.sum := by
    by_contra! h
    have hf := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).2 h
    rw [hbp] at hf
    contradiction
  have hBP : bp ≤ E.costList.sum :=
    ((BudgetThreshold.compute_eq_some_iff E.budget bp E.costList).mp hbp).2.2 _
      hB ⟨E.costList,List.Sublist.refl _,rfl⟩
  have hPrice (c : Fin m) : Height H (q * E.cost c) := by
    have hh := (E.shiftedRate_height hBP).mul (E.cost_height c)
    exact hh.mono (by unfold H kernelPriceHeight; omega)
  have hDimensions := E.counts_le_inputBits
  have hBudgetUnit (hUnit : E.unitCosts) : E.budget ≤ m := by
    rw [E.unitCosts_costList_sum hUnit] at hB
    omega
  have hPmono (X : ℕ) : RAM.polyBound 11000000 15 X ≤
      RAM.polyBound (2051+sizeC) (max 1 sizeD) X := by
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hBoth {x : ℚ} (hh : ∀ X, E.inputBits ≤ X → E.budget ≤ X →
      RAM.ratBits x ≤ RAM.polyBound 11000000 15 X) : P x := by
    refine ⟨(hh _ (by omega) (by omega)).trans (hPmono _),?_⟩
    intro hUnit
    exact (hh _ le_rfl ((hBudgetUnit hUnit).trans (by omega))).trans (hPmono _)
  have hWidth (X : ℕ) (hX : E.inputBits ≤ X) (hb : E.budget ≤ X) :
      3+8*(outer*B) ≤ RAM.polyBound 10000000 15 X := by
    have hh := searchInputWidth_poly E hX hb
    have hPass : 1+4*n*m*(4*n*E.budget*m)*E.budget*m = passes := by
      unfold passes kernelPassFuel
      ring
    change 3+8*(outer*rationalSearchMoveBound n m E.inputBits H
      (1+4*n*m*(4*n*E.budget*m)*E.budget*m) grid) ≤ RAM.polyBound 10000000 15 X at hh
    rwa [hPass] at hh
  have hOwn (rem X : ℕ) (hX : E.inputBits ≤ X) (hb : E.budget ≤ X) :
      let a := kernelAmountExponent outer rem B
      let Z := X+1
      ordinaryScanBits n m E.inputBits a a H ≤ RAM.polyBound 11000000 15 X ∧
      selectionBits n m H a a ≤ RAM.polyBound 11000000 15 X ∧
      insertionClipBits n m E.inputBits a a ≤ RAM.polyBound 11000000 15 X := by
    intro a Z
    have hHor : H ≤ 8*Z := by dsimp [H,kernelPriceHeight,Z]; omega
    have lit := kernelOwnBits_bound n m E.inputBits H a a X (by omega) (by omega) hX hHor
    have ha : a ≤ outer*(2*B) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have hSum : 3+2*(a+a) ≤ 3+8*(outer*B) := by
      have hMul : outer*(2*B) = 2*(outer*B) := by ring
      rw [hMul] at ha
      omega
    have hw := hWidth X hX hb
    change 3+8*(outer*B) ≤ 10000000*Z^15 at hw
    have hZ : 1 ≤ Z := by omega
    have hZ3 : Z^3 ≤ Z^15 := Nat.pow_le_pow_right hZ (by decide)
    have hBig : 3+2*(a+a)+200*Z^3 ≤ RAM.polyBound 11000000 15 X := by
      change _ ≤ 11000000*Z^15
      omega
    exact ⟨lit.1.trans hBig,lit.2.1.trans hBig,lit.2.2.trans hBig⟩
  have hRun (r : ℕ) (hr : r ∈ runFuelValues n m E.budget) : P (r : ℚ) := by
    apply hBoth
    intro X hX hb
    have hh := runFuelValues_ratBits n m E.budget X (by omega) (by omega) hb hr
    have h0 : 1 ≤ (X+1)^15 := Nat.one_le_pow _ _ (by omega)
    have h7 : (X+1)^7 ≤ (X+1)^15 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold RAM.polyBound
    omega
  have hCountdown (r : ℕ) (hr : r ≤ outer) : P (r : ℚ) := by
    apply hBoth
    intro X hX hb
    have hh := outerCounter_ratBits n m E.budget X r (by omega) (by omega) hb hr
    have h0 : 1 ≤ (X+1)^15 := Nat.one_le_pow _ _ (by omega)
    have h4 : (X+1)^4 ≤ (X+1)^15 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold RAM.polyBound
    omega
  let I (fuel : ℕ) (S : RationalSearchState n m) := KernelStateInvariant E q outer fuel B S
  have hStart : I outer (initialSearchState E q) := kernelStateInvariant_init E bp B
  have hSafe (fuel : ℕ) (S : RationalSearchState n m) (hI : I (fuel+1) S) :
      SearchIterationSafe P E q δ passes grid cost S := by
    let a := kernelAmountExponent outer (fuel+1) B
    obtain ⟨D,hDP,hDG,hDE⟩ := hI.envelope
    have hD := hDelete E bp (fuel+1) S hbp hI
    refine SearchIterationSafe.of_envelope passes grid cost hDP hDG hDE hPrice ?_ ?_ ?_ hD
    · intro x hx
      exact hBoth (fun X hX hb => hx.trans (hOwn (fuel+1) X hX hb).1)
    · intro x hx
      exact hBoth (fun X hX hb => hx.trans (hOwn (fuel+1) X hX hb).2.1)
    · intro x hx
      exact hBoth (fun X hX hb => hx.trans (hOwn (fuel+1) X hX hb).2.2)
  have hNext (fuel : ℕ) (S T : RationalSearchState n m) (hI : I (fuel+1) S)
      (hStep : rationalSearchIteration E q δ passes grid S = some (false,T)) : I fuel T :=
    kernelStateInvariant_step E bp fuel hbp S T hPrice hI hStep
  have hs : s.AllData P := fun a => frontEndScalarBound_searchScalarBound E sizeC sizeD _ (hEntry a)
  obtain ⟨out,S,k,hk,he,hEncoded,hReturned⟩ :=
    searchLoop_of_safe E bp cost hbp P s I hs hEnc hRun hCountdown hStart hSafe hNext
  refine ⟨k,out,S,he,hEncoded,hReturned,?_,?_⟩
  · let X := E.inputBits+E.budget
    have hD : cost ≤ RAM.polyBound operationC operationD X := by
      unfold cost kernelDeletionBudget
      split
      · unfold RAM.polyBound
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      · rfl
    exact hk.trans (searchLoop_count_bound n m E.budget X cost operationC operationD
      (by omega) (by omega) (by omega) hD)
  · intro hUnit
    have hD : cost ≤ RAM.polyBound operationC operationD (n+m) := by
      simp only [cost,kernelDeletionBudget,ite_eq_left hUnit,Nat.le_refl]
    exact hk.trans (searchLoop_count_bound n m E.budget (n+m) cost operationC operationD
      (by omega) (by omega) ((hBudgetUnit hUnit).trans (by omega)) hD)

/-- Instruction counts in the proved preparation and grid-removal branches. -/
def deletionInstructionCount (n m b : ℕ) : ℕ :=
  (kernelPassFuel n m b*(256*(n+1)*(m+1)^2+8)+2) +
  (kernelGrid n m b*(m*(m*(n*(m*(16*m+120)+140)+50)+
    n*(m*(16*m+120)+140)+100)+30)+n*(m*(16*m+80)+80)+40)

theorem deletionInstructionCount_poly (n m b X : ℕ)
    (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X) :
    deletionInstructionCount n m b ≤ RAM.polyBound 50000 10 X := by
  let Z := X+1
  have hn' : n ≤ Z := by omega
  have hm' : m ≤ Z := by omega
  have hp := (kernelFuel_bounds n m b X hn hm hb).2.1
  have hg := (kernelFuel_bounds n m b X hn hm hb).2.2
  have hZ : 1 ≤ Z := by omega
  have pow (i : ℕ) (hi : i ≤ 10) : Z^i ≤ Z^10 := Nat.pow_le_pow_right hZ hi
  have h0 := pow 0 (by decide)
  have h1 := pow 1 (by decide)
  have h2 := pow 2 (by decide)
  have h3 := pow 3 (by decide)
  have h4 := pow 4 (by decide)
  have h5 := pow 5 (by decide)
  have h6 := pow 6 (by decide)
  have h7 := pow 7 (by decide)
  have h8 := pow 8 (by decide)
  have h9 := pow 9 (by decide)
  simp only [pow_zero] at h0
  simp only [pow_one] at h1
  unfold deletionInstructionCount RAM.polyBound
  calc
    _ ≤ (17*Z^7*(256*(Z+1)*(Z+1)^2+8)+2) +
        (8*Z^4*(Z*(Z*(Z*(Z*(16*Z+120)+140)+50)+Z*(Z*(16*Z+120)+140)+100)+30)+
          Z*(Z*(16*Z+80)+80)+40) := by gcongr
    _ = 42 + 80*Z + 80*Z^2 + 16*Z^3 + 240*Z^4 + 800*Z^5 + 1520*Z^6 +
      6568*Z^7 + 14144*Z^8 + 13184*Z^9 + 4352*Z^10 := by ring
    _ ≤ 50000*Z^10 := by omega

theorem deletionInstructionCount_le_budget {n m : ℕ} (E : RationalElection n m) (bp : ℕ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp) :
    deletionInstructionCount n m E.budget ≤ kernelDeletionBudget E 50000 10 := by
  classical
  unfold kernelDeletionBudget
  split
  · rename_i h
    have hNonfit : E.budget < E.costList.sum := by
      by_contra! he
      have hf := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).2 he
      rw [hbp] at hf
      contradiction
    rw [E.unitCosts_costList_sum h] at hNonfit
    exact deletionInstructionCount_poly n m E.budget (n+m) (by omega) (by omega) (by omega)
  · have h := E.counts_le_inputBits
    exact deletionInstructionCount_poly n m E.budget (E.inputBits+E.budget)
      (by omega) (by omega) (by omega)

/-- Compose the two numerical branches using their exact encoded-state and register frames. -/
theorem DeleteBranch.of_arithmetic {n m : ℕ} (E : RationalElection n m) (q δ : ℚ)
    (passes grid : ℕ) (S : RationalSearchState n m) (P : ℚ → Prop)
    (hWidths : ∀ j ≤ passes, P (j : ℚ))
    (hPrep : (n : ℚ) < ∑ c ∈ S.selected, q * E.cost c →
      PreparationFuelArithmetic P E q δ passes S)
    (hGrid : ∀ d T, rationalPrepare E q δ passes S = some (d,T) →
      RemoveGridSafe P E q T d grid) :
    ∀ cost, (passes*(256*(n+1)*(m+1)^2+8)+2) +
      (grid*(m*(m*(n*(m*(16*m+120)+140)+50)+
        n*(m*(16*m+120)+140)+100)+30)+n*(m*(16*m+80)+80)+40) ≤ cost →
      DeleteBranch P E q δ passes grid cost S := by
  intro cost hCost s d T hS hs hPass hJ hGap hResult
  obtain ⟨z,k,hk,ez,hZ,hChoice,hKeep⟩ :=
    prepareBlock_correct P E q δ passes S T d s hs hS hPass hWidths (hPrep hGap) hResult
  have hJz : z.data Scalar.grid = (grid : ℚ) := (hKeep _ (Or.inl rfl)).trans hJ
  obtain ⟨out,j,hj,ev,hOut,hGrid',hPass',hOuter'⟩ :=
    removeGridBlock_correct P E q δ T z d grid hZ ez.safe_end hChoice.target hChoice.mask
      hJz (hGrid d T hResult)
  refine ⟨out,k+j,(Nat.add_le_add hk hj).trans hCost,ez.seq ev,hOut,?_⟩
  intro a ha
  rcases ha with rfl | rfl | rfl
  · exact hGrid'.trans (hKeep _ (Or.inl rfl))
  · exact hPass'.trans (hKeep _ (Or.inr (Or.inl rfl)))
  · exact hOuter'.trans (hKeep _ (Or.inr (Or.inr rfl)))

private theorem deletionLocal_width (n m L H passes grid a Z : ℕ)
    (hZ : 1 ≤ Z) (hn : n ≤ Z) (hm : m ≤ Z) (hL : L+1 ≤ Z) (hH : H ≤ 8*Z)
    (hPass : passes ≤ 17*Z^7) (hGrid : grid ≤ 8*Z^4) :
    let W := preparationStepHeight n m (L+1) H
    let a' := a+passes*n*W
    preparationScalarBits n m (L+1) H passes a a ≤ 3+4*a+14000*Z^11 ∧
    gridRatBits n m L grid a' a' H ≤ 6+8*a+33000*Z^11 := by
  intro W a'
  have hL' : L ≤ Z := by omega
  have pow (i j : ℕ) (h : i ≤ j) : Z^i ≤ Z^j := Nat.pow_le_pow_right hZ h
  have one (j : ℕ) : 1 ≤ Z^j := Nat.one_le_pow j Z hZ
  have p13 : Z ≤ Z^3 := by simpa only [pow_one] using pow 1 3 (by decide)
  have p14 : Z ≤ Z^4 := by simpa only [pow_one] using pow 1 4 (by decide)
  have p15 : Z ≤ Z^5 := by simpa only [pow_one] using pow 1 5 (by decide)
  have p18 : Z ≤ Z^8 := by simpa only [pow_one] using pow 1 8 (by decide)
  have p111 : Z ≤ Z^11 := by simpa only [pow_one] using pow 1 11 (by decide)
  have p23 := pow 2 3 (by decide)
  have p45 := pow 4 5 (by decide)
  have p411 := pow 4 11 (by decide)
  have p511 := pow 5 11 (by decide)
  have p1011 := pow 10 11 (by decide)
  have hW : W ≤ 180*Z^3 := by
    unfold W preparationStepHeight clippingCoefficientHeight
    calc
      _ ≤ 10*(Z+(Z*(Z+1)+Z)+1 + 8*Z+Z*Z*Z+Z+Z+Z+1) := by gcongr
      _ = 10*Z^3+10*Z^2+140*Z+20 := by ring
      _ ≤ 180*Z^3 := by have := one 3; omega
  have hpN : passes*n ≤ 17*Z^8 := by
    calc
      _ ≤ (17*Z^7)*Z := Nat.mul_le_mul hPass hn
      _ = 17*Z^8 := by ring
  have hPrep : preparationScalarBits n m (L+1) H passes a a ≤ 3+4*a+14000*Z^11 := by
    have hF : 2*passes*n+n+3 ≤ 38*Z^8 := by
      have hh : 2*passes*n=2*(passes*n) := by ring
      have := one 8
      omega
    unfold preparationScalarBits
    change 3+2*(a+a+(2*passes*n+n+3)*W) ≤ _
    calc
      _ ≤ 3+2*(a+a+(38*Z^8)*(180*Z^3)) := by gcongr
      _ = 3+4*a+13680*Z^11 := by ring
      _ ≤ _ := by omega
  refine ⟨hPrep,?_⟩
  have ha' : a' ≤ a+3060*Z^11 := by
    calc
      _ ≤ a+(17*Z^8)*(180*Z^3) := by unfold a'; gcongr
      _ = _ := by ring
  let R := gridReserveHeight L grid
  let C := clippingCoefficientHeight m R
  have hR : R ≤ 24*Z^4 := by
    unfold R gridReserveHeight
    calc
      _ ≤ (Z+1)+(2*(8*Z^4+1)+Z)+1+Z+1 := by gcongr
      _ = 16*Z^4+3*Z+5 := by ring
      _ ≤ _ := by have := one 4; omega
  have hC : C ≤ 74*Z^5 := by
    unfold C clippingCoefficientHeight
    calc
      _ ≤ 24*Z^4+((24*Z^4)*(Z+1)+Z)+1 := by gcongr
      _ = 24*Z^5+48*Z^4+Z+1 := by ring
      _ ≤ _ := by have := one 5; omega
  have hGC : grid*m+1 ≤ 9*Z^5 := by
    calc
      _ ≤ (8*Z^4)*Z+1 := by gcongr
      _ = 8*Z^5+1 := by ring
      _ ≤ _ := by have := one 5; omega
  let G' := a'+(grid*m+1)*(n*(C+L))
  let A' := a'+(grid*m+1)*(C+m+1)
  have hG' : G' ≤ a+4000*Z^11 := by
    have hCL : C+L ≤ 75*Z^5 := by omega
    unfold G'
    calc
      _ ≤ (a+3060*Z^11)+(9*Z^5)*(Z*(75*Z^5)) := by gcongr
      _ = a+3735*Z^11 := by ring
      _ ≤ _ := by omega
  have hA' : A' ≤ a+4000*Z^11 := by
    have hCL : C+m+1 ≤ 76*Z^5 := by have := one 5; omega
    unfold A'
    calc
      _ ≤ (a+3060*Z^11)+(9*Z^5)*(76*Z^5) := by gcongr
      _ = a+3060*Z^11+684*Z^10 := by ring
      _ ≤ _ := by omega
  have hmR : m*R ≤ 24*Z^5 := by
    calc
      _ ≤ Z*(24*Z^4) := Nat.mul_le_mul hm hR
      _ = _ := by ring
  unfold gridRatBits clipRowBits
  change 3+2*(G'+A'+m*R+4*R+2*C+m+2)+(3+2*(G'+A'+n+H)) ≤ _
  have huz : 1 ≤ Z^11 := one 11
  omega

theorem deletionWidth_poly {n m : ℕ} (E : RationalElection n m) (fuel X : ℕ)
    (hX : E.inputBits ≤ X) (hb : E.budget ≤ X) :
    let L := E.inputBits
    let H := kernelPriceHeight E
    let passes := kernelPassFuel n m E.budget
    let grid := kernelGrid n m E.budget
    let outer := kernelOuterFuel n m E.budget
    let B := rationalSearchMoveBound n m L H passes grid
    let a := kernelAmountExponent outer fuel B
    let a' := a+passes*n*preparationStepHeight n m (L+1) H
    preparationScalarBits n m (L+1) H passes a a ≤ RAM.polyBound 30000000 15 X ∧
    gridRatBits n m L grid a' a' H ≤ RAM.polyBound 30000000 15 X := by
  intro L H passes grid outer B a a'
  let Z := X+1
  have hDim := E.counts_le_inputBits
  have hP := (kernelFuel_bounds n m E.budget X (by omega) (by omega) hb).2
  have hHor : H ≤ 8*Z := by dsimp [H,kernelPriceHeight,Z]; omega
  have hZ : 1 ≤ Z := by omega
  have hL : L+1 ≤ Z := by dsimp [L,Z]; omega
  have hLoc := deletionLocal_width n m L H passes grid a Z hZ (by omega) (by omega)
    hL hHor hP.1 hP.2
  have hW := searchInputWidth_poly E hX hb
  have hPass : 1+4*n*m*(4*n*E.budget*m)*E.budget*m = passes := by
    unfold passes kernelPassFuel
    ring
  change 3+8*(outer*rationalSearchMoveBound n m L H
    (1+4*n*m*(4*n*E.budget*m)*E.budget*m) grid) ≤ 10000000*Z^15 at hW
  rw [hPass] at hW
  change 3+8*(outer*B) ≤ 10000000*Z^15 at hW
  have ha : a ≤ 2*(outer*B) := by
    calc
      _ ≤ outer*(2*B) := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ = _ := by ring
  have hp : Z^11 ≤ Z^15 := Nat.pow_le_pow_right hZ (by decide)
  have hPr : 3+4*a+14000*Z^11 ≤ 30000000*Z^15 := by omega
  have hGr : 6+8*a+33000*Z^11 ≤ 30000000*Z^15 := by omega
  exact ⟨hLoc.1.trans hPr,hLoc.2.trans hGr⟩

theorem deletionScalarBound_of_width {n m : ℕ} (E : RationalElection n m)
    (bp : ℕ) (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp)
    {x : ℚ} (hx : ∀ X, E.inputBits ≤ X → E.budget ≤ X →
      RAM.ratBits x ≤ RAM.polyBound 30000000 15 X) : searchScalarBound E 30000000 15 x := by
  have hNonfit : E.budget < E.costList.sum := by
    by_contra! h
    have he := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).2 h
    rw [hbp] at he
    contradiction
  have hb (hUnit : E.unitCosts) : E.budget ≤ E.inputBits := by
    rw [E.unitCosts_costList_sum hUnit] at hNonfit
    have hm := E.counts_le_inputBits
    omega
  have hMono (X : ℕ) :
      RAM.polyBound 30000000 15 X ≤ RAM.polyBound (2051+30000000) (max 1 15) X := by
    unfold RAM.polyBound
    exact Nat.mul_le_mul_right _ (by decide)
  exact ⟨(hx _ (by omega) (by omega)).trans (hMono _),
    fun hu => (hx _ le_rfl (hb hu)).trans (hMono _)⟩

theorem preparationCounter_width {n m : ℕ} (E : RationalElection n m)
    (X j : ℕ) (hX : E.inputBits ≤ X) (hb : E.budget ≤ X)
    (hj : j ≤ kernelPassFuel n m E.budget) :
    RAM.ratBits (j : ℚ) ≤ RAM.polyBound 30000000 15 X := by
  have hDim := E.counts_le_inputBits
  have hP := (kernelFuel_bounds n m E.budget X (by omega) (by omega) hb).2.1
  have hJ : RAM.ratBits (j : ℚ) = 3+j.log2 := by simp [RAM.ratBits]
  have h0 : 1 ≤ (X+1)^15 := Nat.one_le_pow _ _ (by omega)
  have h7 : (X+1)^7 ≤ (X+1)^15 := Nat.pow_le_pow_right (by omega) (by decide)
  have hLog := Nat.log2_le_self j
  rw [hJ]
  unfold RAM.polyBound
  omega

theorem uniformDeletionBranch_verified : UniformDeletionBranch 50000 10 30000000 15 := by
  intro n m E bp fuel S hbp q δ passes grid outer B hState
  let L := E.inputBits
  let H := kernelPriceHeight E
  let a := kernelAmountExponent outer fuel B
  let P := searchScalarBound E 30000000 15
  have hN : E.budget < E.costList.sum := by
    by_contra! h
    have hn := (BudgetThreshold.compute_eq_none_iff E.budget E.costList).2 h
    rw [hbp] at hn
    contradiction
  have hBP : bp ≤ E.costList.sum :=
    ((BudgetThreshold.compute_eq_some_iff E.budget bp E.costList).mp hbp).2.2 _
      hN ⟨E.costList,List.Sublist.refl _,rfl⟩
  have hPrice (c : Fin m) : Height H (q * E.cost c) := by
    exact ((E.shiftedRate_height hBP).mul (E.cost_height c)).mono
      (by unfold H kernelPriceHeight; omega)
  have hDelta : Height H δ := E.margin_height.mono (by unfold H kernelPriceHeight; omega)
  have hCounter (j : ℕ) (hj : j ≤ passes) : P (j : ℚ) :=
    deletionScalarBound_of_width E bp hbp fun X hX hb =>
      preparationCounter_width E X j hX hb hj
  obtain ⟨D,hD,hDG,hE⟩ := hState.envelope
  have hPrep (hGap : (n : ℚ) < S.capCost E q) :=
    preparationFuelArithmetic_of_envelope E q δ S passes
      (L := L+1) (D := D) (G := a) (A := a) (priceHeight := H)
      le_rfl hD hDG hE hState.eligible.preparedAmounts hGap hPrice hDelta
  have hArith (hGap : (n : ℚ) < S.capCost E q) :
      PreparationFuelArithmetic P E q δ passes S :=
    preparationFuelArithmetic_mono (hPrep hGap).1 fun _ hx => deletionScalarBound_of_width E bp hbp fun X hX hb =>
      hx.trans (deletionWidth_poly E fuel X hX hb).1
  intro s d T hEncoded hs hPass hGrid hGap hReturned
  have hGridSafe (c : Fin m) (U : RationalSearchState n m)
      (hResult : rationalPrepare E q δ passes S = some (c,U)) :
      RemoveGridSafe P E q U c grid := by
    obtain ⟨D',hD',hDG',hE'⟩ := (hPrep hGap).2 c U hResult
    apply (RemoveGridSafe.of_envelope E q U c grid hD' hDG' hE' hPrice).weaken
    intro x hx
    exact deletionScalarBound_of_width E bp hbp fun X hX hb =>
      hx.trans (deletionWidth_poly E fuel X hX hb).2
  exact DeleteBranch.of_arithmetic E q δ passes grid S P hCounter hArith hGridSafe
    _ (deletionInstructionCount_le_budget E bp hbp) s d T hEncoded hs hPass hGrid hGap hReturned

end AdditamentPB.SearchRAM

namespace AdditamentPB

theorem computes_simultaneous_quotas : ComputesSimultaneousQuotas :=
  SearchRAM.computes_of_nonfit_loop
    (SearchRAM.searchLoopVerified_of_uniformDeletion (by decide) (by decide)
      SearchRAM.uniformDeletionBranch_verified)

end AdditamentPB
