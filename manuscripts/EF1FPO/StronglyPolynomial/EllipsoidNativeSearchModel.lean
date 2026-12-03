import EF1FPO.StronglyPolynomial.EllipsoidNativeSearch

/-! Geometry of unsuccessful queries and a polynomial trace bound for the
native ellipsoid search. -/

open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open EF1FPO.V5EllipsoidNativeSearch
open scoped Matrix

namespace EF1FPO.V5EllipsoidNativeSearchModel

section Schedule
open V5EllipsoidSqrtBounds
private theorem schedule_bound (D M : ℕ) : V5SignSearch.queryBudget D M ≤ stepLimit D M := by
  refine (V5SignSearch.queryBudget_le D M).trans ?_
  dsimp only [stepLimit]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  have hL : M.log2 + 1 ≤ M+1 := Nat.add_le_add_right (Nat.log2_le_self M) _
  unfold V5SignSearch.budgetExponent budgetExponent
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by omega)) _) hL
end Schedule

open Lax109476Proofs
open Lax109476Proofs.EllipsoidRounding
open Lax109476.RationalCertificates

private def signedNormal {D : ℕ} {α : Type*} (s : Sum α (Fin D → ℤ)) : Fin D → ℚ :=
  fun i => ((match s with | .inl _ => if i.val = 0 then (1 : ℤ) else 0 | .inr a => -a i) : ℤ)

private theorem signed_normal_ne {D M : ℕ} {α : Type*} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (c : Fin D → ℚ) (s : Sum α (Fin D → ℤ))
    (h : ∀ a, s = .inr a → V5SignSearch.Failed r M c a) : realVector (signedNormal s) ≠ 0 := by
  intro hz
  cases s with
  | inl x =>
    have h0 := congrFun hz ⟨0, by omega⟩
    norm_num [signedNormal, realVector] at h0
  | inr a =>
    have ha : a = 0 := by
      funext i
      have hi := congrFun hz i
      simp [signedNormal, realVector] at hi
      exact hi
    have hs := (h a rfl).2.1
    simp [ha] at hs

private theorem state_posDef {D M : ℕ} {α : Type*} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → V5SignSearch.Failed r M q a) (k : ℕ) :
    (realShape (V5SignSearch.searchState query k).1).PosDef := by
  induction k with
  | zero =>
    change (realShape (1 : Matrix (Fin D) (Fin D) ℚ)).PosDef
    have hI : realShape (1 : Matrix (Fin D) (Fin D) ℚ) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [realShape, Matrix.one_apply,h]
    rw [hI]
    exact Matrix.PosDef.one
  | succ k ih =>
    let st := V5SignSearch.searchState query k
    let g := EllipsoidPrecision.gridDenominator (2*k+2) (2*D+4) D
    let a := signedNormal (query st.2)
    have h : (V5SignSearch.searchState query (k+1)).1 =
        EllipsoidCenter.roundedStepShape D st.1 a g (EllipsoidIteration.stepAccuracy D) := by
      change EllipsoidCenter.roundedStepShape D st.1 _ g _ =
        EllipsoidCenter.roundedStepShape D st.1 a g _
      first
      | rfl
      | congr 1
        funext i
        change _ = signedNormal (query st.2) i
        cases query st.2 <;> rfl
    rw [h]
    apply EllipsoidCenter.roundedStepShape_posDef D hD st.1 ih a
      (signed_normal_ne hD r st.2 _ (hquery st.2)) g (EllipsoidPrecision.gridDenominator_pos ..)
    unfold EllipsoidIteration.stepAccuracy
    positivity
private theorem failed_form_positive {D M : ℕ} {α : Type*} (hD : 2 ≤ D) (r : Fin D → ℚ)
    (query : (Fin D → ℚ) → Sum α (Fin D → ℤ))
    (hquery : ∀ q a, query q = .inr a → V5SignSearch.Failed r M q a)
    (k : ℕ) (a : Fin D → ℤ) (hr : query (V5SignSearch.searchState query k).2 = .inr a) :
    let v : Fin D → ℚ := fun i => (-a i : ℤ)
    0 < v ⬝ᵥ ((V5SignSearch.searchState query k).1 *ᵥ v) := by
  let st := V5SignSearch.searchState query k
  let v : Fin D → ℚ := fun i => (-a i : ℤ)
  have ha := signed_normal_ne hD r st.2 (query st.2) (hquery st.2)
  have hn : realVector v ≠ 0 := by
    rw [show query st.2 = .inr a from hr] at ha
    exact ha
  have hp := (state_posDef hD r query hquery k).dotProduct_mulVec_pos hn
  simp only [star_trivial] at hp
  rw [← EllipsoidCenter.cast_direction_form] at hp
  exact_mod_cast hp

section Port
open EF1FPO.V5EllipsoidStepRAM
private def grid (n k : ℕ) := EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n

private theorem grid_eq (n k : ℕ) :
    (grid n k : ℚ) = (2 : ℚ)^V5EllipsoidSqrtBounds.gridExponent n k := by
  unfold grid EllipsoidPrecision.gridDenominator V5EllipsoidSqrtBounds.gridExponent
  push_cast
  congr 1
  omega

/-- The pure results of the native fragment agree with the licensed rounded geometry. -/
private theorem port_equations (n k : ℕ) (L : V5EllipsoidMatrix.Layout) (m : Memory ℚ) :
    (∀ i, nextCenter n k L m i = EllipsoidCenter.roundedCenter n (matrix n L m)
      (normal n L m) (center n L m) (grid n k) i) ∧
    ∀ i j, nextShape n k L m i j = EllipsoidCenter.roundedStepShape n (matrix n L m)
      (normal n L m) (grid n k) (EllipsoidIteration.stepAccuracy n) i j := by
  constructor
  · intro i
    simp [nextCenter,V5EllipsoidMatrix.rnd,V5EllipsoidSqrt.sqrtUpper,gamma,quadratic,direction,
      EllipsoidCenter.roundedCenter,EllipsoidCenter.approximateCenter,RationalRounding.roundDown,
      RationalRounding.sqrtUpper,grid_eq,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · intro i j
    simp [nextShape,V5EllipsoidMatrix.rnd,quadratic,direction,alpha,beta,rho,delta,
      EllipsoidCenter.roundedStepShape,EllipsoidRounding.roundedShape,EllipsoidBounds.cutShape,
      RationalRounding.roundDown,EllipsoidIteration.stepAccuracy,accuracyExp,grid_eq,
      Matrix.one_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_ite]

end Port

theorem geometry {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (dim : 2 ≤ D)
    (hr : ∀ i, 0 < r i) : Geometry r src L := by
  refine ⟨schedule_bound D M,?_⟩
  intro k a m reply ready wire
  obtain ⟨b,cut,ab⟩ := signed_inr r src reply
  have wn : V5EllipsoidStepRAM.normal D L m = fun i => ((-b i : ℤ) : ℚ) := by
    funext i
    simpa [ab] using wire i
  let state := V5SignSearch.searchState (query r src) k
  let grid := EllipsoidPrecision.gridDenominator (2*k+2) (2*D+4) D
  have pos : 0 < V5EllipsoidStepRAM.quadratic D L m := by
    unfold V5EllipsoidStepRAM.quadratic V5EllipsoidStepRAM.direction
    rw [wn,ready.2.1]
    exact failed_form_positive dim r (query r src) (V5ExactSearch.query_sound r hr src) k b cut
  have next : V5SignSearch.searchState (query r src) (k+1) =
      (EllipsoidCenter.roundedStepShape D (V5EllipsoidStepRAM.matrix D L m)
          (V5EllipsoidStepRAM.normal D L m) grid (EllipsoidIteration.stepAccuracy D),
        EllipsoidCenter.roundedCenter D (V5EllipsoidStepRAM.matrix D L m)
          (V5EllipsoidStepRAM.normal D L m) (V5EllipsoidStepRAM.center D L m) grid) := by
    rw [V5SignSearch.searchState,cut,ready.2.1,ready.2.2,wn] <;> rfl
  obtain ⟨cent,shape⟩ := port_equations D k L m
  refine ⟨pos,fun i => ?_,fun i j => ?_⟩
  · rw [next]
    exact cent i
  · rw [next]
    exact shape i j

/-- The only supplied executable is the short trial. The surrounding machine calls
it once per iteration, reusing the exact certified signed-cut and output ABI. -/
theorem exact_polynomial_trace {ι : Type*} {D K M C : ℕ} (r : Fin D → ℚ)
    (src : V5ExactSearch.Source ι D K M C) (L : Layout) (base cap : ℕ) (S I : Set ℕ)
    (T X valueBits : ℕ) (trialTime trialWidth : Polynomial ℕ)
    (Hit : V5ExactSearch.Trial ι D K M C → Mem → Prop)
    (trial : Fragment) [trial.FixedAccess]
    (contract : ShortTrial r src L base cap S I T
      (valueBits+(widthPolynomial+trialWidth).eval X) Hit trial)
    (dim : 2 ≤ D) (nonempty : 1 ≤ M) (hr : ∀ i, 0 < r i) (work : Work D M L base cap S I)
    (hD : D ≤ X) (hM : M ≤ X) (hT : T ≤ trialTime.eval X) (m : Mem)
    (safe : Safe (valueBits+(widthPolynomial+trialWidth).eval X) m)
    (entry : V5EllipsoidStepRAM.Addresses D M 0 L m) (quota : m.index ports.quota=horizon D M) :
    ∃ l ≤ (totalPolynomial trialTime).eval X, ∃ tr : Fin (l+1) → State ℚ,
      Trace ((fragment trial).program 0) (m.atPC 0) l tr ∧
      (tr (Fin.last l)).output=some 0 ∧
      (∀ i, scalarBound (valueBits+(widthPolynomial+trialWidth).eval X) (tr i)) ∧
      V5EllipsoidLoopRAM.Frame S I m (tr (Fin.last l)).memory ∧ Result r src Hit (tr (Fin.last l)).memory := by
  let g := geometry r src L dim hr
  obtain ⟨time,width⟩ := dimension_bounds D M X T trialTime hD hM hT g.horizon_le
  have hw : widthCap D M ≤ valueBits+(widthPolynomial+trialWidth).eval X := by
    rw [Polynomial.eval_add]
    omega
  obtain ⟨l,hl,tr,ht⟩ := search_trace r src L base cap S I T _ Hit trial contract dim nonempty hr g
    work hw m safe entry quota
  exact ⟨l,hl.trans time,tr,ht⟩

end EF1FPO.V5EllipsoidNativeSearchModel
