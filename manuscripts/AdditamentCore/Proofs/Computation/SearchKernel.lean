import AdditamentCore.Proofs.Computation.OrdinaryArithmeticRAM
import AdditamentCore.Proofs.Computation.SelectionRAM
import Algorithms.RAMFrame

/-! Combine the numerical branch proofs with the exact outer-loop instructions. -/

set_option autoImplicit false

namespace AdditamentPB.SearchRAM

open OAI.Optimization.LinearProgramming
open scoped BigOperators

variable {n m : ℕ}

/-- A checked preparation and deletion branch supplies this continuation. -/
def DeleteBranch (P : ℚ → Prop) (E : RationalElection n m)
    (q δ : ℚ) (passes grid cost : ℕ) (S : RationalSearchState n m) : Prop :=
  ∀ (s : RAM.Memory ℚ) (d : Fin m) (T : RationalSearchState n m),
    EncodedSearchState E q δ S s → s.AllData P →
    s.data Scalar.passFuel = (passes : ℚ) → s.data Scalar.grid = (grid : ℚ) →
    (n : ℚ) < ∑ c ∈ S.selected, q * E.cost c →
    rationalPrepare E q δ passes S = some (d,T) →
    ∃ out k, k ≤ cost ∧ RAM.Block.Eval (RAM.Memory.AllData P)
        (.seq prepareBlock removeGridBlock) s k out ∧
      EncodedSearchState E q δ (rationalRemoveOnGrid E q d grid T) out ∧
      ∀ a, SearchControl a → out.data a = s.data a

structure SearchIterationSafe (P : ℚ → Prop) (E : RationalElection n m)
    (q δ : ℚ) (passes grid cost : ℕ) (S : RationalSearchState n m) : Prop where
  ordinary : OrdinaryScanSafe P E q S
  selectedCost : ∀ j ≤ m, P (selectedCostPrefix E q S j)
  clip : ∀ c : Fin m, equalityCandidate E q S = some c →
    let A : RationalSearchState n m :=
      ⟨insert c S.selected, fun i d => if d = c then rationalOffer E S i c else S.amount i d⟩
    ∀ i, ClippingRowSafe P A.selected (E.utility i) (A.amount i) (E.reserveSize A.selected i)
  deletion : DeleteBranch P E q δ passes grid cost S

def searchIterationCost (n m cost : ℕ) : ℕ :=
  m*(n*(28*m+27)+20)+5 + (n*(m*(16*m+86)+63)+9) + (11*m+5) + cost + 6

theorem searchIteration_correct {E : RationalElection n m} {q δ : ℚ}
    {S T : RationalSearchState n m} (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (passes grid cost fuel : ℕ) (finished : Bool)
    (hS : EncodedSearchState E q δ S s) (hs : s.AllData P)
    (hA : SearchIterationSafe P E q δ passes grid cost S)
    (hf : s.data Scalar.outerRemaining = ((fuel+1 : ℕ) : ℚ)) (hFuel : P (fuel : ℚ))
    (hPass : s.data Scalar.passFuel = (passes : ℚ)) (hGrid : s.data Scalar.grid = (grid : ℚ))
    (hStep : rationalSearchIteration E q δ passes grid S = some (finished,T)) :
    ∃ out k, k ≤ searchIterationCost n m cost ∧ RAM.Block.Eval (RAM.Memory.AllData P)
        searchIterationBlock s k out ∧ EncodedSearchState E q δ T out ∧
      out.data Scalar.outerRemaining = (if finished then 0 else (fuel : ℚ)) ∧
      out.data Scalar.passFuel = (passes : ℚ) ∧ out.data Scalar.grid = (grid : ℚ) := by
  let z := s.putData Scalar.outerRemaining (fuel : ℚ)
  have hz : z.AllData P := hs.putData _ hFuel
  have hsub : s.data Scalar.outerRemaining - s.data Scalar.one = fuel := by
    rw [hf,hS.one]
    push_cast
    ring
  have e0 : RAM.Block.Eval (RAM.Memory.AllData P)
      (.op (.sub Scalar.outerRemaining Scalar.outerRemaining Scalar.one)) s 1 z := by
    have h : (s.putData Scalar.outerRemaining (s.data Scalar.outerRemaining-s.data Scalar.one)).AllData P := by
      rw [hsub]
      exact hz
    simpa only [hsub] using RAM.Block.Eval.op_sub s _ _ _ hs h
  have hZE := hS.frame (t := z) (fun a ha => RAM.Memory.putData_ne _ (by
    rcases ha with ha | ha
    · simp [encodedScalars] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · change a ≠ 103
      omega) _) (fun _ _ => rfl)
  have hZfuel : z.data Scalar.outerRemaining = fuel := RAM.Memory.putData_same ..
  have hZpass : z.data Scalar.passFuel = (passes : ℚ) := by simp [z,hPass]
  have hZgrid : z.data Scalar.grid = (grid : ℚ) := by simp [z,hGrid]
  obtain ⟨w,k,hk,ew,hWE,hEq,hWCtrl⟩ := ordinaryFind_with_control P z hZE hz hA.ordinary
  have hWfuel := (hWCtrl Scalar.outerRemaining (Or.inr (Or.inr rfl))).trans hZfuel
  have hWpass := (hWCtrl Scalar.passFuel (Or.inr (Or.inl rfl))).trans hZpass
  have hWgrid := (hWCtrl Scalar.grid (Or.inl rfl)).trans hZgrid
  have hStepEq : rationalSearchIteration E q δ passes grid S =
      (match equalityCandidate E q S with
      | some c => some (false,rationalAdd E S c)
      | none =>
        if (∑ c ∈ S.selected, q * E.cost c) ≤ n then some (true,S)
        else do
          let (d,U) ← rationalPrepare E q δ passes S
          some (false,rationalRemoveOnGrid E q d grid U)) := rfl
  rw [hStepEq] at hStep
  cases hChoice : equalityCandidate E q S with
  | some c =>
    rw [hChoice] at hStep hEq
    obtain ⟨hfinished,hTarget⟩ := Prod.mk.inj (Option.some.inj hStep)
    subst finished
    subst T
    have hSelected : c ∉ S.selected := by
      unfold equalityCandidate at hChoice
      have hPred := (List.find?_eq_some_iff_getElem.mp hChoice).1
      exact (of_decide_eq_true hPred).1
    obtain ⟨out,l,hl,eo,hOut,hCtrl⟩ :=
      insertOrdinary_with_control P w c hWE ew.safe_end hA.ordinary hSelected hEq (hA.clip c hChoice)
    have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.found).test w = true := by
      have h : w.data Scalar.found = 1 := hEq.1
      simp [RAM.Cond.test,hWE.zero,h]
    refine ⟨out,1+(k+(1+l+1)),?_,e0.seq (ew.seq (.branchTrue hb eo)),hOut,?_,?_,?_⟩
    · unfold searchIterationCost
      omega
    · exact (hCtrl _ (Or.inr (Or.inr rfl))).trans hWfuel
    · exact (hCtrl _ (Or.inr (Or.inl rfl))).trans hWpass
    · exact (hCtrl _ (Or.inl rfl)).trans hWgrid
  | none =>
    rw [hChoice] at hStep hEq
    have hb : (RAM.Cond.scalarLT Scalar.zero Scalar.found).test w = false := by
      have h : w.data Scalar.found = 0 := hEq
      simp [RAM.Cond.test,hWE.zero,h]
    obtain ⟨v,l,hl,ev,hcap,hVE,_⟩ := selectedCostBlock_correct P E q δ S w ew.safe_end hWE
      hA.ordinary.zero hA.ordinary.caps hA.selectedCost
    have hvCtrl (a : ℕ) (ha : SearchControl a) : v.data a = w.data a := by
      apply ev.avoidsScalar_data
      rcases ha with rfl | rfl | rfl <;> decide
    have hv := ev.safe_end
    by_cases hFit : (∑ c ∈ S.selected, q * E.cost c) ≤ n
    · simp only [ite_eq_left hFit] at hStep
      obtain ⟨hfinished,hTarget⟩ := Prod.mk.inj (Option.some.inj hStep)
      subst finished
      subst T
      have hb' : (RAM.Cond.scalarLT Scalar.voters Scalar.capCost).test v = false := by
        simp [RAM.Cond.test,hVE.votersScalar,hcap,not_lt_of_ge hFit]
      let t := v.putData Scalar.outerRemaining 0
      have ht : t.AllData P := hv.putData _ hA.ordinary.zero
      have e1 := RAM.Block.Eval.op_const v Scalar.outerRemaining 0 hv ht
      have hT : EncodedSearchState E q δ S t := hVE.frame (fun a ha => RAM.Memory.putData_ne _ (by
        rcases ha with ha | ha
        · simp [encodedScalars] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · change a ≠ 103
          omega) _) (fun _ _ => rfl)
      refine ⟨t,1+(k+(1+(l+(1+1)))),?_,
        e0.seq (ew.seq (.branchFalse hb (ev.seq (.branchFalse hb' e1)))),hT,?_,?_,?_⟩
      · unfold searchIterationCost
        omega
      · exact RAM.Memory.putData_same ..
      · rw [RAM.Memory.putData_ne _ (by decide : Scalar.passFuel ≠ Scalar.outerRemaining),
          hvCtrl _ (Or.inr (Or.inl rfl)),hWpass]
      · rw [RAM.Memory.putData_ne _ (by decide : Scalar.grid ≠ Scalar.outerRemaining),
          hvCtrl _ (Or.inl rfl),hWgrid]
    · simp only [ite_eq_right hFit] at hStep
      have hb' : (RAM.Cond.scalarLT Scalar.voters Scalar.capCost).test v = true := by
        simp [RAM.Cond.test,hVE.votersScalar,hcap,lt_of_not_ge hFit]
      cases hPrep : rationalPrepare E q δ passes S with
      | none => simp [hPrep] at hStep
      | some answer =>
        obtain ⟨d,U⟩ := answer
        simp only [hPrep] at hStep
        obtain ⟨hfinished,hTarget⟩ := Prod.mk.inj (Option.some.inj hStep)
        subst finished
        subst T
        have hvPass := (hvCtrl _ (Or.inr (Or.inl rfl))).trans hWpass
        have hvGrid := (hvCtrl _ (Or.inl rfl)).trans hWgrid
        have hvFuel := (hvCtrl _ (Or.inr (Or.inr rfl))).trans hWfuel
        obtain ⟨out,j,hj,eo,hOut,hCtrl⟩ := hA.deletion v d U hVE hv hvPass hvGrid
          (lt_of_not_ge hFit) hPrep
        refine ⟨out,1+(k+(1+(l+(1+j+1)))),?_,
          e0.seq (ew.seq (.branchFalse hb (ev.seq (.branchTrue hb' eo)))),hOut,?_,?_,?_⟩
        · unfold searchIterationCost
          omega
        · exact (hCtrl _ (Or.inr (Or.inr rfl))).trans hvFuel
        · exact (hCtrl _ (Or.inr (Or.inl rfl))).trans hvPass
        · exact (hCtrl _ (Or.inl rfl)).trans hvGrid

/-- Assemble the initialized countdown and the verified numerical branch steps.
The predicate can carry coefficient-growth invariants as the remaining fuel decreases. -/
theorem searchLoop_of_safe {n m : ℕ} (E : RationalElection n m) (bp cost : ℕ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp)
    (P : ℚ → Prop) (s : RAM.Memory ℚ)
    (I : ℕ → RationalSearchState n m → Prop)
    (hs : s.AllData P)
    (hS : let q := shiftedRate n E.budget bp
      let δ : ℚ := 1 / ((E.budget : ℚ)*m)
      EncodedSearchState E q δ (initialSearchState E q) s)
    (hRunFuel : ∀ k ∈ runFuelValues n m E.budget, P (k : ℚ))
    (hCount : ∀ k ≤ kernelOuterFuel n m E.budget, P (k : ℚ))
    (hInit : I (kernelOuterFuel n m E.budget) (initialSearchState E (shiftedRate n E.budget bp)))
    (hSafe : let q := shiftedRate n E.budget bp
      let δ : ℚ := 1 / ((E.budget : ℚ)*m)
      let pass := kernelPassFuel n m E.budget
      let grid := kernelGrid n m E.budget
      ∀ k S, I (k+1) S → SearchIterationSafe P E q δ pass grid cost S)
    (hNext : let q := shiftedRate n E.budget bp
      let δ : ℚ := 1 / ((E.budget : ℚ)*m)
      let pass := kernelPassFuel n m E.budget
      let grid := kernelGrid n m E.budget
      ∀ k S T, I (k+1) S →
        rationalSearchIteration E q δ pass grid S = some (false,T) → I k T) :
    let q := shiftedRate n E.budget bp
    let δ : ℚ := 1 / ((E.budget : ℚ)*m)
    ∃ t T k, k ≤ 20+kernelOuterFuel n m E.budget*(searchIterationCost n m cost+2)+1 ∧
      RAM.Block.Eval (RAM.Memory.AllData P) searchLoopBlock s k t ∧
      EncodedSearchState E q δ T t ∧ rationalSearch E = some T.selected := by
  let q := shiftedRate n E.budget bp
  let δ : ℚ := 1 / ((E.budget : ℚ)*m)
  let passFuel := kernelPassFuel n m E.budget
  let grid := kernelGrid n m E.budget
  let outer := kernelOuterFuel n m E.budget
  obtain ⟨T,hT,hReturned⟩ := rationalSearchLoop_returns_of_threshold E bp hbp
  obtain ⟨z,e,hZ,hPass,hGrid,hOuter⟩ := runFuels_correct P s hs hS hRunFuel
  let J (k : ℕ) (X : RationalSearchState n m) (w : RAM.Memory ℚ) :=
    I k X ∧ k ≤ outer ∧ w.data Scalar.passFuel = (passFuel : ℚ) ∧ w.data Scalar.grid = (grid : ℚ)
  have hJ : J outer (initialSearchState E q) z := ⟨hInit,le_rfl,hPass,hGrid⟩
  obtain ⟨t,k,hk,et,hEnc⟩ :=
    searchCountdown_invariant P E q δ passFuel grid (searchIterationCost n m cost) J
      (by
        intro fuel S T mem finished hMem hData hFuel hJ hStep
        obtain ⟨hI,hLe,hP,hG⟩ := hJ
        obtain ⟨out,k,hk,ev,hOut,hRemaining,hP',hG'⟩ :=
          searchIteration_correct P mem passFuel grid cost fuel finished hMem hData
            (hSafe fuel S hI) hFuel (hCount fuel (Nat.le_trans (Nat.le_succ _) hLe)) hP hG hStep
        refine ⟨out,k,hk,ev,hOut,hRemaining,?_⟩
        intro hf
        subst finished
        exact ⟨hNext fuel S T hI hStep,Nat.le_trans (Nat.le_succ _) hLe,hP',hG'⟩)
      outer (initialSearchState E q) T z hZ e.safe_end hOuter hJ hT
  change k ≤ kernelOuterFuel n m E.budget*(searchIterationCost n m cost+2)+1 at hk
  exact ⟨t,T,20+k,by omega,e.seq et,hEnc,hReturned⟩

/-- Both state-changing branches enlarge the common denominator and magnitude
exponents by the same fixed bound per outer move. -/
theorem searchIteration_growth {E : RationalElection n m} {q δ : ℚ} {H : ℕ}
    (passes grid : ℕ) (S T : RationalSearchState n m)
    (hPrice : ∀ c, EF1FPO.V5RamSize.Height H (q * E.cost c))
    (hStep : rationalSearchIteration E q δ passes grid S = some (false,T)) :
    let B := rationalSearchMoveBound n m E.inputBits H passes grid
    S.growth T (2*B) (2*B) := by
  let L := E.inputBits
  let C := clippingCoefficientHeight m L
  let C' := clippingCoefficientHeight m (L+1)
  let R := clippingCoefficientHeight m ((L+1)+(2*(grid+1)+L)+1+L+1)
  let addG := n*(2*(L+1)+1)+n*m*(C'+(L+1))
  let addH := 2*(L+1)+m+2+(C'+m+1)
  let prepG := n*C+n*(H+n*m*L)
  let prepH := C+m+1+n*(H+n+m+4)
  let remG := m*(n*(R+L))
  let remH := m*(R+m+1)
  let clipG := n*m*(C'+(L+1))
  let clipH := C'+m+1
  let B := rationalSearchMoveBound n m L H passes grid
  have hB : B = addG+addH+passes*(prepG+prepH)+grid*(remG+remH)+(clipG+clipH) := rfl
  have he : rationalSearchIteration E q δ passes grid S =
      (match equalityCandidate E q S with
      | some c => some (false,rationalAdd E S c)
      | none =>
        if (∑ c ∈ S.selected, q * E.cost c) ≤ n then some (true,S)
        else do
          let (d,U) ← rationalPrepare E q δ passes S
          some (false,rationalRemoveOnGrid E q d grid U)) := rfl
  rw [he] at hStep
  change S.growth T (2*B) (2*B)
  intro D A hEnv
  cases hf : equalityCandidate E q S with
  | some c =>
    rw [hf] at hStep
    have hT := (Prod.mk.inj (Option.some.inj hStep)).2
    subst T
    have hAdd : S.growth (rationalAdd E S c) addG addH := rationalAdd_growth E S c
    exact RationalSearchState.growth_mono (G' := 2*B) (H' := 2*B)
      hAdd (by rw [hB]; omega) (by rw [hB]; omega) hEnv
  | none =>
    rw [hf] at hStep
    by_cases hFit : (∑ c ∈ S.selected, q * E.cost c) ≤ n
    · simp [hFit] at hStep
    · simp only [ite_eq_right hFit] at hStep
      cases hPrep : rationalPrepare E q δ passes S with
      | none => simp [hPrep] at hStep
      | some answer =>
        obtain ⟨d,U⟩ := answer
        simp only [hPrep] at hStep
        have hT := (Prod.mk.inj (Option.some.inj hStep)).2
        subst T
        have hPrepare : S.growth U (passes*prepG) (passes*prepH) :=
          rationalPrepare_growth E q δ passes S U d hPrice hPrep
        have hRemove : U.growth (rationalRemoveOnGrid E q d grid U) (grid*remG+clipG) (grid*remH+clipH) :=
          rationalRemoveOnGrid_growth E q d grid U
        have hPG : passes*prepG ≤ passes*(prepG+prepH) := by gcongr; omega
        have hPH : passes*prepH ≤ passes*(prepG+prepH) := by gcongr; omega
        have hRG : grid*remG ≤ grid*(remG+remH) := by gcongr; omega
        have hRH : grid*remH ≤ grid*(remG+remH) := by gcongr; omega
        exact RationalSearchState.growth_mono (G' := 2*B) (H' := 2*B) (RationalSearchState.growth_trans hPrepare hRemove)
          (by rw [hB]; omega) (by rw [hB]; omega) hEnv

/-- The eligibility and individual project-cost assumptions needed by a
numeric deletion persist through every continuing exact search move. -/
theorem searchIteration_valid {E : RationalElection n m} (bp : ℕ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp)
    (S T : RationalSearchState n m) :
    let q := shiftedRate n E.budget bp
    let δ : ℚ := 1/((E.budget : ℚ)*m)
    let passes := kernelPassFuel n m E.budget
    let grid := kernelGrid n m E.budget
    S.Eligible E q →
    (∀ c ∈ S.selected, q * E.cost c ≤ n) →
    rationalSearchIteration E q δ passes grid S = some (false,T) →
    T.Eligible E q ∧ ∀ c ∈ T.selected, q * E.cost c ≤ n := by
  intro q δ passes grid hS hCaps hStep
  have he : rationalSearchIteration E q δ passes grid S =
      (match equalityCandidate E q S with
      | some c => some (false,rationalAdd E S c)
      | none =>
        if (∑ c ∈ S.selected, q * E.cost c) ≤ n then some (true,S)
        else do
          let (d,U) ← rationalPrepare E q δ passes S
          some (false,rationalRemoveOnGrid E q d grid U)) := rfl
  rw [he] at hStep
  cases hf : equalityCandidate E q S with
  | some c =>
    rw [hf] at hStep
    have hT := (Prod.mk.inj (Option.some.inj hStep)).2
    subst T
    unfold equalityCandidate at hf
    have h := List.find?_some hf
    obtain ⟨hC,hEq⟩ := of_decide_eq_true h
    refine ⟨(rationalAdd_progress hS hC hEq).1, ?_⟩
    intro x hx
    change x ∈ insert c S.selected at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [← hEq]
      calc
        _ ≤ ∑ _i : Fin n, (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro i _
          have hFav := E.toElection.utility_le_favoriteIn i (W := S.selected) (X := Finset.univ)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hC⟩)
          have hReserve : (E.utility i x : ℚ) ≤ E.reserveSize S.selected i := by
            have h := hFav.trans (le_max_left (E.toElection.favorite i S.selected) (E.phantom : ℝ))
            change E.toElection.utility i x ≤ E.toElection.phantomReserve (E.phantom : ℝ) S.selected i at h
            rw [← rationalReserve_eq] at h
            change (E.utility i x : ℝ) ≤ (E.reserveSize S.selected i : ℝ) at h
            exact_mod_cast h
          have hpos : 0 < E.reserveSize S.selected i := by
            exact_mod_cast ((rationalPhantom_isPhantom E).1.trans_le
              (show (E.phantom : ℝ) ≤ (E.reserveSize S.selected i : ℝ) by
                rw [rationalReserve_eq]
                exact le_max_right _ _))
          have hPaid : 0 ≤ ∑ c ∈ S.selected, S.amount i c :=
            Finset.sum_nonneg (fun j _ => hS.1 i j)
          have hUn : rationalUnspent S i ≤ 1 := sub_le_self _ hPaid
          unfold rationalOffer
          exact (div_le_one₀ hpos).mpr ((mul_le_mul_of_nonneg_right hReserve (hS.2.1 i)).trans
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hUn hpos.le))
        _ = _ := by simp
    · exact hCaps x hx
  | none =>
    rw [hf] at hStep
    by_cases hFit : (∑ c ∈ S.selected, q * E.cost c) ≤ n
    · simp [hFit] at hStep
    · simp only [ite_eq_right hFit] at hStep
      have hGap : (n : ℚ) < S.capCost E q := lt_of_not_ge hFit
      have hcast : (S.capCost E q : ℝ) = (q : ℝ)*E.toElection.costOf S.selected := by
        unfold RationalSearchState.capCost Election.costOf
        push_cast
        rw [Finset.mul_sum]
        rfl
      obtain ⟨_,hAff,hMargin,_⟩ := shiftedRate_spec E hbp
      have hNF : ¬ E.toElection.feasible S.selected := by
        intro h
        have hle := (hAff S.selected).mpr h
        change (q : ℝ) * E.toElection.costOf S.selected ≤ n at hle
        rw [← hcast] at hle
        exact (not_le_of_gt hGap) (by exact_mod_cast hle)
      have hm := hMargin S.selected hNF
      change (n : ℝ)+(S.selected.card : ℝ)*(1/((E.budget : ℝ)*m)) ≤
        (q : ℝ)*E.toElection.costOf S.selected at hm
      have hdcast : (δ : ℝ) = 1/((E.budget : ℝ)*m) := by simp [δ]
      rw [← hcast,← hdcast] at hm
      have hMargin' : (n : ℚ)+(S.selected.card : ℚ)*δ ≤ S.capCost E q := by exact_mod_cast hm
      let M := 4*n*E.budget*m
      obtain ⟨hM,hGrid,hTime⟩ := appendixD_delete_fuels n m E.budget E.candidates_pos E.budget_pos
      have hn : 0 < δ := one_div_pos.mpr
        (mul_pos (by exact_mod_cast E.budget_pos) (by exact_mod_cast E.candidates_pos))
      have hFuelEq : 1+4*n*m*M*E.budget*m = passes := by
        unfold passes kernelPassFuel M
        ring
      rw [hFuelEq] at hTime
      have hFuel : S.transferGamma E M < (passes : ℚ)*(δ/4) :=
        ((RationalSearchState.transferGamma_bounds hS.preparedAmounts M).2).trans_lt hTime
      obtain ⟨P,hP⟩ := prepareDeletion_run hS hn hGap hMargin' M hM passes hFuel
      obtain ⟨hNext,_,_,hNew,_⟩ := gridRemoval_progress_run P hn grid hGrid
      rw [hP] at hStep
      have hT := (Prod.mk.inj (Option.some.inj hStep)).2
      subst T
      refine ⟨hNext,?_⟩
      intro c hc
      by_cases hc' : c ∈ S.selected
      · exact hCaps c hc'
      · exact hNew c (Finset.mem_sdiff.mpr ⟨hc,hc'⟩)

/-- The search countdowns are polynomial in a common bound on both dimensions
and the numerical budget. -/
theorem kernelFuel_bounds (n m b X : ℕ) (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X) :
    kernelOuterFuel n m b ≤ 26*(X+1)^4 ∧
    kernelPassFuel n m b ≤ 17*(X+1)^7 ∧
    kernelGrid n m b ≤ 8*(X+1)^4 := by
  let Z := X+1
  have hn' : n ≤ Z := by omega
  have hm' : m ≤ Z := by omega
  have hb' : b ≤ Z := by omega
  have hZ : 1 ≤ Z := by omega
  have h1 : Z ≤ Z^4 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hZ (by decide : 1 ≤ 4))
  have h3 : Z^3 ≤ Z^4 := Nat.pow_le_pow_right hZ (by decide)
  have h0 : 1 ≤ Z^4 := hZ.trans h1
  have h7 : 1 ≤ Z^7 := Nat.one_le_pow 7 Z hZ
  refine ⟨?_,?_,?_⟩
  · unfold kernelOuterFuel
    calc
      _ ≤ 1 + 8*Z*(2*Z+1)*Z*Z+Z := by gcongr
      _ = 1 + 16*Z^4 + 8*Z^3 + Z := by ring
      _ ≤ 26*Z^4 := by omega
  · unfold kernelPassFuel
    calc
      _ ≤ 1+(4*Z*Z*Z)^2*Z := by gcongr
      _ = 1 + 16*Z^7 := by ring
      _ ≤ 17*Z^7 := by omega
  · unfold kernelGrid
    calc
      _ ≤ 8*Z*Z*Z*Z := by gcongr
      _ = 8*Z^4 := by ring

/-- Count the whole main-loop evaluation from a polynomial bound on one
preparation and grid deletion pair. -/
theorem searchLoop_count_bound (n m b X cost C D : ℕ)
    (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X) (hc : cost ≤ RAM.polyBound C D X) :
    20+kernelOuterFuel n m b*(searchIterationCost n m cost+2)+1 ≤
      RAM.polyBound (21+26*(C+300)) (max D 3+4) X := by
  let Z := X+1
  let c' := searchIterationCost n m 0+2
  have hZ : 1 ≤ Z := by omega
  have hn' : n ≤ Z := by omega
  have hm' : m ≤ Z := by omega
  have h1 : Z ≤ Z^3 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hZ (by decide : 1 ≤ 3))
  have h2 : Z^2 ≤ Z^3 := Nat.pow_le_pow_right hZ (by decide)
  have h0 : 1 ≤ Z^3 := hZ.trans h1
  have hBase : c' ≤ 300*Z^3 := by
    unfold c' searchIterationCost
    calc
      _ ≤ Z*(Z*(28*Z+27)+20)+5+(Z*(Z*(16*Z+86)+63)+9)+(11*Z+5)+0+6+2 := by gcongr
      _ = 44*Z^3+113*Z^2+94*Z+27 := by ring
      _ ≤ 300*Z^3 := by omega
  have hBody : searchIterationCost n m cost+2 = c'+cost := by unfold c' searchIterationCost; omega
  have hc' : cost ≤ C*Z^(max D 3) :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (le_max_left D 3)))
  have hBase' : c' ≤ 300*Z^(max D 3) :=
    hBase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (le_max_right D 3)))
  have hOuter : kernelOuterFuel n m b ≤ 26*Z^4 := (kernelFuel_bounds n m b X hn hm hb).1
  have hPos : 1 ≤ Z^(max D 3+4) := Nat.one_le_pow _ _ hZ
  calc
    _ ≤ 21+26*Z^4*((C+300)*Z^(max D 3)) := by
      have summed : c'+cost ≤ (C+300)*Z^(max D 3) := by rw [Nat.add_mul]; omega
      rw [hBody]
      have he := Nat.mul_le_mul hOuter summed
      omega
    _ = 21+26*(C+300)*Z^(max D 3+4) := by rw [pow_add]; ring
    _ ≤ RAM.polyBound (21+26*(C+300)) (max D 3+4) X := by
      unfold RAM.polyBound
      change _ ≤ (21+26*(C+300))*Z^(max D 3+4)
      rw [Nat.add_mul]
      have hP := Nat.mul_le_mul_left 21 hPos
      omega

/-- Every arithmetic result of the outer, preparation and grid fuel
initialization fits the same polynomial bound. -/
theorem runFuelValues_le (n m b X : ℕ) (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X)
    (v : ℕ) (hv : v ∈ runFuelValues n m b) : v ≤ 32*(X+1)^7 := by
  let Z := X+1
  have hZ : 1 ≤ Z := by omega
  have hn' : n ≤ Z := by omega
  have hm' : m ≤ Z := by omega
  have hb' : b ≤ Z := by omega
  have pow (j : ℕ) (hj : j ≤ 7) : Z^j ≤ Z^7 := Nat.pow_le_pow_right hZ hj
  have h0 := pow 0 (by decide)
  have h1 := pow 1 (by decide)
  have h2 := pow 2 (by decide)
  have h3 := pow 3 (by decide)
  have h4 := pow 4 (by decide)
  have h5 := pow 5 (by decide)
  have h6 := pow 6 (by decide)
  simp only [pow_zero] at h0
  simp only [pow_one] at h1
  simp only [runFuelValues,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · calc
      _ ≤ 4 := by gcongr
      _ = 4 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ 4 * Z := by gcongr
      _ = 4*Z := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (4 * Z) * Z := by gcongr
      _ = 4*Z^2 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ ((4 * Z) * Z) * Z := by gcongr
      _ = 4*Z^3 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (((4 * Z) * Z) * Z) * (((4 * Z) * Z) * Z) := by gcongr
      _ = 16*Z^6 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ ((((4 * Z) * Z) * Z) * (((4 * Z) * Z) * Z)) * Z := by gcongr
      _ = 16*Z^7 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (((((4 * Z) * Z) * Z) * (((4 * Z) * Z) * Z)) * Z) + 1 := by gcongr
      _ = 1 + 16*Z^7 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ 8 := by gcongr
      _ = 8 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ 8 * Z := by gcongr
      _ = 8*Z := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (8 * Z) * Z := by gcongr
      _ = 8*Z^2 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ ((8 * Z) * Z) * Z := by gcongr
      _ = 8*Z^3 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (((8 * Z) * Z) * Z) * Z := by gcongr
      _ = 8*Z^4 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ Z + Z := by gcongr
      _ = 2*Z := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (Z + Z) + 1 := by gcongr
      _ = 1 + 2*Z := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ 8 * Z := by gcongr
      _ = 8*Z := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (8 * Z) * ((Z + Z) + 1) := by gcongr
      _ = 8*Z + 16*Z^2 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ ((8 * Z) * ((Z + Z) + 1)) * Z := by gcongr
      _ = 8*Z^2 + 16*Z^3 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (((8 * Z) * ((Z + Z) + 1)) * Z) * Z := by gcongr
      _ = 8*Z^3 + 16*Z^4 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ ((((8 * Z) * ((Z + Z) + 1)) * Z) * Z) + Z := by gcongr
      _ = 1*Z + 8*Z^3 + 16*Z^4 := by ring
      _ ≤ 32*Z^7 := by omega
  · calc
      _ ≤ (((((8 * Z) * ((Z + Z) + 1)) * Z) * Z) + Z) + 1 := by gcongr
      _ = 1 + 1*Z + 8*Z^3 + 16*Z^4 := by ring
      _ ≤ 32*Z^7 := by omega

theorem runFuelValues_ratBits (n m b X : ℕ) (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X)
    {v : ℕ} (hv : v ∈ runFuelValues n m b) :
    RAM.ratBits (v : ℚ) ≤ 3+32*(X+1)^7 := by
  have h : RAM.ratBits (v : ℚ) = 3+v.log2 := by simp [RAM.ratBits]
  rw [h]
  exact Nat.add_le_add_left ((Nat.log2_le_self v).trans (runFuelValues_le n m b X hn hm hb v hv)) 3

theorem outerCounter_ratBits (n m b X v : ℕ) (hn : n ≤ X) (hm : m ≤ X) (hb : b ≤ X)
    (hv : v ≤ kernelOuterFuel n m b) :
    RAM.ratBits (v : ℚ) ≤ 3 + 26*(X+1)^4 := by
  have h : RAM.ratBits (v : ℚ) = 3+v.log2 := by simp [RAM.ratBits]
  rw [h]
  exact Nat.add_le_add_left ((Nat.log2_le_self v).trans
    (hv.trans (kernelFuel_bounds n m b X hn hm hb).1)) 3

/-- Payment magnitudes and the common denominator relative to the number of
outer moves already executed. -/
def kernelAmountExponent (outer fuel moveBound : ℕ) : ℕ :=
  (outer-fuel)*(2*moveBound)

structure KernelStateInvariant (E : RationalElection n m) (q : ℚ)
    (outer fuel moveBound : ℕ) (S : RationalSearchState n m) : Prop where
  remaining : fuel ≤ outer
  eligible : S.Eligible E q
  caps : ∀ c ∈ S.selected, q * E.cost c ≤ n
  envelope : ∃ D : ℕ, 0 < D ∧ D ≤ 2^(kernelAmountExponent outer fuel moveBound) ∧
    S.amountEnvelope D (kernelAmountExponent outer fuel moveBound)

theorem kernelStateInvariant_init (E : RationalElection n m) (bp B : ℕ) :
    let q := shiftedRate n E.budget bp
    let outer := kernelOuterFuel n m E.budget
    KernelStateInvariant E q outer outer B (initialSearchState E q) := by
  intro q outer
  have hq : 0 ≤ q := by unfold q shiftedRate; positivity
  refine ⟨le_rfl,initialSearchState_eligible E q hq,?_ ,?_⟩
  · intro c hc
    exact (Finset.mem_filter.mp hc).2
  · exact ⟨1,by decide,by simp [kernelAmountExponent],fun _ _ => RationalEnvelope.zero _ _⟩

theorem kernelStateInvariant_step (E : RationalElection n m) (bp fuel : ℕ)
    (hbp : (BudgetThreshold.compute E.budget E.costList).ret = some bp)
    {H : ℕ} (S T : RationalSearchState n m) :
    let q := shiftedRate n E.budget bp
    let δ : ℚ := 1/((E.budget : ℚ)*m)
    let passes := kernelPassFuel n m E.budget
    let grid := kernelGrid n m E.budget
    let outer := kernelOuterFuel n m E.budget
    let B := rationalSearchMoveBound n m E.inputBits H passes grid
    (∀ c, EF1FPO.V5RamSize.Height H (q * E.cost c)) →
    KernelStateInvariant E q outer (fuel+1) B S →
    rationalSearchIteration E q δ passes grid S = some (false,T) →
    KernelStateInvariant E q outer fuel B T := by
  intro q δ passes grid outer B hPrice hS hStep
  have hValid := searchIteration_valid bp hbp S T hS.eligible hS.caps hStep
  have hG : S.growth T (2*B) (2*B) := searchIteration_growth passes grid S T hPrice hStep
  obtain ⟨D,hD,hDpow,hDE⟩ := hS.envelope
  obtain ⟨K,hK,hKpow,hKE⟩ := hG hDE
  have hExp : kernelAmountExponent outer fuel B =
      kernelAmountExponent outer (fuel+1) B + 2*B := by
    unfold kernelAmountExponent
    have h : outer-fuel = (outer-(fuel+1))+1 := by have := hS.remaining; omega
    rw [h,Nat.add_mul,Nat.one_mul]
  refine ⟨(Nat.le_succ _).trans hS.remaining,hValid.1,hValid.2, K*D,Nat.mul_pos hK hD,?_,?_⟩
  · rw [hExp,pow_add,mul_comm]
    exact Nat.mul_le_mul hDpow hKpow
  · rw [hExp]
    exact hKE

/-- Assemble scalar safety for the ordinary and cost-test parts of an
iteration. Preparation and removal supply their own exact execution derivation. -/
theorem SearchIterationSafe.of_envelope {E : RationalElection n m} {q δ : ℚ}
    {S : RationalSearchState n m} {D G A H : ℕ} {P : ℚ → Prop}
    (passes grid cost : ℕ) (hD : 0 < D) (hG : D ≤ 2^G) (hE : S.amountEnvelope D A)
    (hPrice : ∀ c, EF1FPO.V5RamSize.Height H (q * E.cost c))
    (hOrd : ∀ x, RAM.ratBits x ≤ ordinaryScanBits n m E.inputBits G A H → P x)
    (hSelection : ∀ x, RAM.ratBits x ≤ selectionBits n m H G A → P x)
    (hClip : ∀ x, RAM.ratBits x ≤ insertionClipBits n m E.inputBits G A → P x)
    (hDelete : DeleteBranch P E q δ passes grid cost S) :
    SearchIterationSafe P E q δ passes grid cost S := by
  have hO := OrdinaryScanSafe.of_envelope E q S hD hG hE hPrice
  have hSel := selectionScalars_ratBits E q S hD hG hE hPrice
  exact ⟨hO.weaken hOrd, fun j _ => hSelection _ (hSel.2.1 j),
    fun c _ i => (ordinaryInsertion_clip_safe E S c hD hG hE i).weaken hClip,hDelete⟩

/-- Scalar widths outside the preparation and removal branch are bounded by
the current payment envelope plus a polynomial in the input dimensions. -/
theorem kernelOwnBits_bound (n m L H G A X : ℕ)
    (hn : n ≤ X) (hm : m ≤ X) (hL : L ≤ X) (hH : H ≤ 8*(X+1)) :
    let overhead := 200*(X+1)^3
    ordinaryScanBits n m L G A H ≤ 3+2*(G+A)+overhead ∧
    selectionBits n m H G A ≤ 3+2*(G+A)+overhead ∧
    insertionClipBits n m L G A ≤ 3+2*(G+A)+overhead := by
  intro overhead
  let Z := X+1
  have hZ : 1 ≤ Z := by omega
  have hn' : n ≤ Z := by omega
  have hm' : m ≤ Z := by omega
  have hL' : L ≤ Z := by omega
  have h1 : Z ≤ Z^3 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right hZ (by decide : 1 ≤ 3))
  have h2 : Z^2 ≤ Z^3 := Nat.pow_le_pow_right hZ (by decide)
  have h0 : 1 ≤ Z^3 := hZ.trans h1
  refine ⟨?_,?_,?_⟩
  · unfold ordinaryScanBits
    calc
      _ ≤ 3+2*(G+A+(Z+1)*(2*Z+1)+Z+Z+8*Z+5) := by gcongr
      _ = 3+2*(G+A)+4*Z^2+26*Z+12 := by ring
      _ ≤ 3+2*(G+A)+overhead := by change _ ≤ _+200*Z^3; omega
  · unfold selectionBits
    calc
      _ ≤ 3+2*(A+8*Z+Z+Z+1+(Z*(8*Z)+G)) := by gcongr
      _ = 3+2*(G+A)+16*Z^2+20*Z+2 := by ring
      _ ≤ 3+2*(G+A)+overhead := by change _ ≤ _+200*Z^3; omega
  · unfold insertionClipBits clipRowBits clippingCoefficientHeight
    calc
      _ ≤ 3+2*(G+Z*(2*Z+1)+(A+2*Z+Z+2)+Z*(Z+1)+4*(Z+1)+
        2*((Z+1)+((Z+1)*(Z+1)+Z)+1)+Z+2) := by gcongr
      _ = 3+2*(G+A)+10*Z^2+36*Z+28 := by ring
      _ ≤ 3+2*(G+A)+overhead := by change _ ≤ _+200*Z^3; omega

end AdditamentPB.SearchRAM
