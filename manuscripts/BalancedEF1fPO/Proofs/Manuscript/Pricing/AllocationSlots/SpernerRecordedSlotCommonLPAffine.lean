import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonLPCode
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotCommonRows
import BalancedEF1fPO.Proofs.Manuscript.Pricing.AllocationSlots.SpernerRecordedSlotQueryAffine
import BalancedEF1fPO.Proofs.Shared.ExactAlgorithms.Comparison.Search.WeakInequalityBasisSearch
import Mathlib.Tactic

/-!
# The actual rational common-label LP

There is one complete query coordinate vector per returned label, together
with the manuscript's nonnegative coincidence variable. Simplex rows are
included explicitly. Ordered coincidence rows encode both orientations of
the absolute-value bound. All auxiliary QP and dual coordinates are free
variables before the existing positive/negative slack conversion.

The coincidence variable becomes exactly the slack in its nonnegativity
row. Consequently it is a genuine nonnegative standard-form coordinate,
which is the coordinate to which the Gram gap applies.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRecordedSlotCommonLP

open FairDivision.FE


def objectiveVar {n m : ℕ} : Var n m := .inl ()

def localVector {n m : ℕ} (x : Var n m → ℚ) (i : Fin n) : QueryVar n m → ℚ :=
  fun c => x (.inr (i, c))

def weights {n m : ℕ} (x : Var n m → ℚ) (i k : Fin n) : ℚ :=
  x (.inr (i, .weight k))

def auxiliary {n m : ℕ} (x : Var n m → ℚ) (i : Fin n) :
    SpernerRecordedSlotCommonAux n m :=
  let q := spernerRecordedSlotQueryState (localVector x i)
  ⟨q.2.1, q.2.2.1, q.2.2.2⟩

/-- Original simplex constraints, retained in the recovered common point. -/
def InSimplex {n : ℕ} (w : Fin n → ℚ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1

/-- The literal weak row slack of the manuscript's common-point LP. -/
def rowSlack {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (x : Var n m → ℚ) : Row n m → ℚ
  | .objectiveNonnegative => x objectiveVar
  | .region i r => spernerRecordedSlotCommonRowSlack hn hmn v
      rho eps lam M₀ gamma delta (T i) i (weights x i) (auxiliary x i) r
  | .simplexNonnegative i k => weights x i k
  | .simplexLower i => (∑ k, weights x i k) - 1
  | .simplexUpper i => 1 - ∑ k, weights x i k
  | .coincidence i j k => x objectiveVar - weights x i k + weights x j k

def Feasible {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (x : Var n m → ℚ) : Prop :=
  ∀ r, 0 ≤ rowSlack hn hmn v rho eps lam M₀ gamma delta T x r

/-- Flatten the original manuscript variables, with no numerical change. -/
def pack {n m : ℕ} (a : Fin n → Fin n → ℚ)
    (z : Fin n → SpernerRecordedSlotCommonAux n m) (t : ℚ) : Var n m → ℚ
  | .inl _ => t
  | .inr (i, .weight k) => a i k
  | .inr (i, .qp (.xi k)) => (z i).point.xi k
  | .inr (i, .qp (.price g)) => (z i).point.price g
  | .inr (i, .qp (.positiveXi k)) => (z i).point.positiveXi k
  | .inr (i, .kktMultiplier r) => (z i).kktMultiplier r
  | .inr (i, .slotMultiplier r) => (z i).slotMultiplier r

@[simp] theorem weights_pack {n m : ℕ} (a : Fin n → Fin n → ℚ)
    (z : Fin n → SpernerRecordedSlotCommonAux n m) (t : ℚ) :
    weights (pack a z t) = a := rfl

@[simp] theorem auxiliary_pack {n m : ℕ} (a : Fin n → Fin n → ℚ)
    (z : Fin n → SpernerRecordedSlotCommonAux n m) (t : ℚ) :
    auxiliary (pack a z t) = z := by
  funext i
  cases hz : z i with
  | mk point kkt slot =>
      cases point with
      | mk xi price positiveXi =>
          simp only [auxiliary,pack,localVector,spernerRecordedSlotQueryState,hz]

/-- Exact semantic equivalence, including all simplex rows. -/
theorem feasible_iff {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (x : Var n m → ℚ) :
    Feasible hn hmn v rho eps lam M₀ gamma delta T x ↔
      CommonLabelFeasible (SpernerRecordedSlotCommonQ hn hmn v
        rho eps lam M₀ gamma delta T) (weights x) (auxiliary x) (x objectiveVar) ∧
      ∀ i, InSimplex (weights x i) := by
  constructor
  · intro h
    refine ⟨⟨h .objectiveNonnegative, ?_, ?_⟩, ?_⟩
    · intro i
      exact (spernerRecordedSlotCommonQ_iff_rows hn hmn v rho eps lam M₀ gamma delta
        (T i) i (weights x i) (auxiliary x i)).mpr (fun r => h (.region i r))
    · intro i j k
      apply abs_le.mpr
      have hforward := h (.coincidence i j k)
      have hreverse := h (.coincidence j i k)
      simp only [rowSlack] at hforward hreverse
      constructor <;> linarith
    · intro i
      refine ⟨fun k => h (.simplexNonnegative i k), ?_⟩
      have hlo := h (.simplexLower i)
      have hhi := h (.simplexUpper i)
      simp only [rowSlack] at hlo hhi
      linarith
  · rintro ⟨⟨ht, hQ, hclose⟩, hsimplex⟩ r
    cases r with
    | objectiveNonnegative => exact ht
    | region i r =>
        exact (spernerRecordedSlotCommonQ_iff_rows hn hmn v rho eps lam M₀ gamma delta
          (T i) i (weights x i) (auxiliary x i)).mp (hQ i) r
    | simplexNonnegative i k => exact (hsimplex i).1 k
    | simplexLower i => simp [rowSlack, (hsimplex i).2]
    | simplexUpper i => simp [rowSlack, (hsimplex i).2]
    | coincidence i j k =>
        have h := (abs_le.mp (hclose i j k)).2
        dsimp only [rowSlack]
        linarith

private theorem affine_local {n m : ℕ} {f : (QueryVar n m → ℚ) → ℚ}
    (hf : IsFiniteRationalAffine f) (i : Fin n) :
    IsFiniteRationalAffine (fun x : Var n m → ℚ => f (localVector x i)) := by
  obtain ⟨c, a, h⟩ := hf
  refine ⟨c, fun j => match j with
    | .inl _ => 0
    | .inr (k, q) => if k = i then a q else 0, ?_⟩
  intro x
  change f (localVector x i) = _
  rw [h (localVector x i)]
  simp [localVector, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem affine_weight_form {n m : ℕ} (f : RationalAffine n) (i : Fin n) :
    IsFiniteRationalAffine (fun x : Var n m → ℚ => f.eval (weights x i)) := by
  apply finiteRationalAffine_add (finiteRationalAffine_const f.constant)
  apply finiteRationalAffine_sum (α := Var n m) (Finset.univ : Finset (Fin n))
    (fun (k : Fin n) (x : Var n m → ℚ) => f.coefficient k * weights x i k)
  intro k _
  exact finiteRationalAffine_smul _ (finiteRationalAffine_coord (α := Var n m) (.inr (i, .weight k)))

/-- Every literal common-LP row is affine in the one fixed coordinate type. -/
theorem row_affine {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (r : Row n m) :
    IsFiniteRationalAffine (fun x => rowSlack hn hmn v rho eps lam M₀ gamma delta T x r) := by
  cases r with
  | objectiveNonnegative => exact finiteRationalAffine_coord (α := Var n m) objectiveVar
  | region i r =>
      cases r with
      | query r =>
          change IsFiniteRationalAffine (fun x : Var n m → ℚ =>
            spernerRecordedSlotQueryRowAt (T i).base v rho eps lam M₀ r (localVector x i))
          exact affine_local
            (spernerRecordedSlotQueryRow_finiteAffine (T i).base v rho eps lam M₀ r) i
      | branch a b =>
          by_cases hab : a = b
          · simpa [rowSlack, spernerRecordedSlotCommonRowSlack, hab] using
              (finiteRationalAffine_const (α := Var n m) 0)
          · have h := affine_weight_form (m := m)
              (shiftedFlowArgumentAffine rho gamma delta ((T i).residual hn hmn v) a b) i
            by_cases hbranch : (T i).flowBranch a b
            · simpa [rowSlack, spernerRecordedSlotCommonRowSlack, hab, hbranch] using h
            · simpa [rowSlack, spernerRecordedSlotCommonRowSlack, hab, hbranch] using
                finiteRationalAffine_neg h
      | label k =>
          exact finiteRationalAffine_sub
            (affine_weight_form ((T i).divergenceAffine hn hmn v rho gamma delta k) i)
            (affine_weight_form ((T i).divergenceAffine hn hmn v rho gamma delta i) i)
  | simplexNonnegative i k => exact finiteRationalAffine_coord (α := Var n m) (.inr (i, .weight k))
  | simplexLower i =>
      exact finiteRationalAffine_sub
        (finiteRationalAffine_sum Finset.univ (fun k x => weights x i k)
          (fun k _ => finiteRationalAffine_coord (α := Var n m) (.inr (i, .weight k))))
        (finiteRationalAffine_const 1)
  | simplexUpper i =>
      exact finiteRationalAffine_sub (finiteRationalAffine_const 1)
        (finiteRationalAffine_sum Finset.univ (fun k x => weights x i k)
          (fun k _ => finiteRationalAffine_coord (α := Var n m) (.inr (i, .weight k))))
  | coincidence i j k =>
      exact finiteRationalAffine_add
        (finiteRationalAffine_sub (finiteRationalAffine_coord (α := Var n m) objectiveVar)
          (finiteRationalAffine_coord (α := Var n m) (.inr (i, .weight k))))
        (finiteRationalAffine_coord (α := Var n m) (.inr (j, .weight k)))

/-- Constant and coefficients are extracted from the actual row, so no
independent formula can silently encode a different polyhedron. -/
def constant {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (r : Row n m) : ℚ :=
  rowSlack hn hmn v rho eps lam M₀ gamma delta T (fun _ => 0) r

def coefficient {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (r : Row n m) (c : Var n m) : ℚ :=
  rowSlack hn hmn v rho eps lam M₀ gamma delta T (finiteRationalBasis c) r -
    constant hn hmn v rho eps lam M₀ gamma delta T r

theorem row_expansion {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (x : Var n m → ℚ) (r : Row n m) :
    rowSlack hn hmn v rho eps lam M₀ gamma delta T x r =
      constant hn hmn v rho eps lam M₀ gamma delta T r +
        ∑ c, coefficient hn hmn v rho eps lam M₀ gamma delta T r c * x c :=
  finiteRationalAffine_basis_expansion (row_affine hn hmn v rho eps lam M₀ gamma delta T r) x

def rowEquiv (n m : ℕ) : Fin (Fintype.card (Row n m)) ≃ Row n m :=
  (finCongr (card_rows n m)).trans (rowCode n m).symm

def varEquiv (n m : ℕ) : Fin (Fintype.card (Var n m)) ≃ Var n m :=
  (finCongr (card_freeColumns n m)).trans (freeColumnCode n m).symm

noncomputable def matrix {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) :
    Matrix (Fin (Fintype.card (Row n m))) (Fin (Fintype.card (Var n m))) ℚ :=
  fun r c => coefficient hn hmn v rho eps lam M₀ gamma delta T
    (rowEquiv n m r) (varEquiv n m c)

noncomputable def rhs {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) : Fin (Fintype.card (Row n m)) → ℚ :=
  fun r => -constant hn hmn v rho eps lam M₀ gamma delta T (rowEquiv n m r)

/-- The ordinary `b ≤ Ax` system is exactly the intended common-label LP. -/
theorem weak_feasible_iff {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m) (x : Var n m → ℚ) :
    WeakFeasible (matrix hn hmn v rho eps lam M₀ gamma delta T)
      (rhs hn hmn v rho eps lam M₀ gamma delta T) (x ∘ varEquiv n m) ↔
    Feasible hn hmn v rho eps lam M₀ gamma delta T x := by
  have hsum (r : Row n m) :
      (∑ c : Fin (Fintype.card (Var n m)),
        coefficient hn hmn v rho eps lam M₀ gamma delta T r (varEquiv n m c) *
          x (varEquiv n m c)) =
      ∑ c : Var n m, coefficient hn hmn v rho eps lam M₀ gamma delta T r c * x c :=
    Equiv.sum_comp (varEquiv n m)
      (fun c : Var n m => coefficient hn hmn v rho eps lam M₀ gamma delta T r c * x c)
  constructor
  · intro hx r
    have h := hx ((rowEquiv n m).symm r)
    have hRow : -constant hn hmn v rho eps lam M₀ gamma delta T r≤
        ∑ c : Var n m,coefficient hn hmn v rho eps lam M₀ gamma delta T r c*x c := by
      simpa only [matrix,rhs,Function.comp_apply,Equiv.apply_symm_apply,hsum] using h
    rw [row_expansion]
    linarith only [hRow]
  · intro hx r
    have h := hx (rowEquiv n m r)
    rw [row_expansion] at h
    change -constant hn hmn v rho eps lam M₀ gamma delta T (rowEquiv n m r)≤
      ∑ c : Fin (Fintype.card (Var n m)),
        coefficient hn hmn v rho eps lam M₀ gamma delta T (rowEquiv n m r) (varEquiv n m c)*
          x (varEquiv n m c)
    rw [hsum]
    linarith only [h]

/-- The row whose slack is precisely the nonnegative coincidence objective. -/
noncomputable def objectiveRow (n m : ℕ) : Fin (Fintype.card (Row n m)) :=
  (rowEquiv n m).symm .objectiveNonnegative

noncomputable def objectiveColumn (n m : ℕ) :
    Fin (Fintype.card (Var n m) + Fintype.card (Var n m) + Fintype.card (Row n m)) :=
  (weakSlackFinEquiv _ _).symm (.inr (objectiveRow n m))

/-- In every standard feasible solution, its designated slack coordinate
is the original coincidence variable. It is never a difference of two
unrelated nonnegative coordinates. -/
theorem objective_slack_eq {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    (v : Fin n → Fin m → ℚ) (rho eps lam M₀ gamma delta : ℚ)
    (T : Fin n → SpernerRecordedSlotCommonTemplate n m)
    (z : Fin (Fintype.card (Var n m) + Fintype.card (Var n m) + Fintype.card (Row n m)) → ℚ)
    (hz : StandardFeasible (weakSlackFinMatrix
      (matrix hn hmn v rho eps lam M₀ gamma delta T))
      (rhs hn hmn v rho eps lam M₀ gamma delta T) z) :
    z (objectiveColumn n m) =
      (weakSlackDecode (z ∘ (weakSlackFinEquiv _ _).symm) ∘ (varEquiv n m).symm) objectiveVar := by
  let y : Fin (Fintype.card (Var n m)) → ℚ := weakSlackDecode
    (z ∘ (weakSlackFinEquiv (Fintype.card (Row n m)) (Fintype.card (Var n m))).symm)
  let x : Var n m → ℚ := y ∘ (varEquiv n m).symm
  have h := (weakSlackFin_feasible_iff _ _ z).mp hz
  have heq := congrFun h.2 (objectiveRow n m)
  rw [weakSlackMatrix_mulVec] at heq
  have hExpansion : x objectiveVar = ∑ c : Var n m,
      coefficient hn hmn v rho eps lam M₀ gamma delta T .objectiveNonnegative c * x c := by
    simpa only [rowSlack,constant,zero_add] using
      row_expansion hn hmn v rho eps lam M₀ gamma delta T x .objectiveNonnegative
  have hSum : (∑ c : Fin (Fintype.card (Var n m)),
      matrix hn hmn v rho eps lam M₀ gamma delta T (objectiveRow n m) c * y c) = x objectiveVar := by
    simp only [matrix,objectiveRow,Equiv.apply_symm_apply]
    calc
      _ = ∑ c : Var n m,
          coefficient hn hmn v rho eps lam M₀ gamma delta T .objectiveNonnegative c * x c := by
        simpa only [x,Function.comp_apply,Equiv.symm_apply_apply] using
          Equiv.sum_comp (varEquiv n m) (fun c : Var n m =>
            coefficient hn hmn v rho eps lam M₀ gamma delta T .objectiveNonnegative c * x c)
      _ = x objectiveVar := hExpansion.symm
  have hRhs : rhs hn hmn v rho eps lam M₀ gamma delta T (objectiveRow n m)=0 := by
    simp only [rhs,objectiveRow,Equiv.apply_symm_apply,constant,rowSlack,neg_zero]
  change (∑ c : Fin (Fintype.card (Var n m)),
    matrix hn hmn v rho eps lam M₀ gamma delta T (objectiveRow n m) c * y c) -
      z (objectiveColumn n m) = rhs hn hmn v rho eps lam M₀ gamma delta T (objectiveRow n m) at heq
  rw [hSum,hRhs] at heq
  change z (objectiveColumn n m)=x objectiveVar
  linarith only [heq]

end FairDivision.FE.SpernerRecordedSlotCommonLP
