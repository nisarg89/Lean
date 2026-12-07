import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPriceObjective
import BalancedEF1fPO.Proofs.Shared.Pricing.Construction.FoldedPricePrecision
import BalancedEF1fPO.Proofs.Shared.Pricing.AllocationSlots.SpernerRecordedSlotAffineExpansion
import Lax109476.LinearProgram

/-! A rational LP table for the folded objective. Its input has one variable
per trace coordinate and per positive part. A signed original coordinate is
read from its normalized initial trace entry. -/

set_option autoImplicit false

namespace FairDivision.FE.MixedManna.FoldedPriceProgram
open FairDivision.Optimization.FoldedSquare
open Lax109476.LinearProgram

def columnCount (n m k : ℕ) := (n+m)*(k+1)+n
def constraints (n m k : ℕ) := n*m+(n+(n+((n+m)*(k+1)+((n+m)*k+(n+m)*k))))

abbrev Vector (n m k : ℕ) := Fin (columnCount n m k) → ℚ
abbrev FieldIndex (n m : ℕ) := Fin (n+m)
abbrev Row (n m k : ℕ) :=
  (Fin n × Fin m) ⊕ (Fin n ⊕ (Fin n ⊕ ((FieldIndex n m × Fin (k+1)) ⊕
  ((FieldIndex n m × Fin k) ⊕ (FieldIndex n m × Fin k)))))

def rowIndex (n m k : ℕ) : Row n m k ≃ Fin (constraints n m k) :=
  let sumIndex {a b : Type} {p q : ℕ} (e : a ≃ Fin p) (f : b ≃ Fin q) :
      (a ⊕ b) ≃ Fin (p+q) := (Equiv.sumCongr e f).trans finSumFinEquiv
  sumIndex finProdFinEquiv (sumIndex (Equiv.refl _) (sumIndex (Equiv.refl _)
    (sumIndex finProdFinEquiv (sumIndex finProdFinEquiv finProdFinEquiv))))

def trace {n m k : ℕ} (x : Vector n m k) (s : FieldIndex n m) (j : Fin (k+1)) : ℚ :=
  x (Fin.castAdd n (finProdFinEquiv (s,j)))

def pos {n m k : ℕ} (x : Vector n m k) (i : Fin n) : ℚ :=
  x (Fin.natAdd ((n+m)*(k+1)) i)

def signed {n m k : ℕ} (M : ℚ) (x : Vector n m k) (s : FieldIndex n m) : ℚ :=
  M * (2 * trace x s 0 - 1)

def unpack {n m k : ℕ} (M : ℚ) (x : Vector n m k) : FoldedPriceObjective.Point n m k where
  original := ⟨fun i => signed M x (Fin.castAdd m i), fun g => signed M x (Fin.natAdd n g), pos x⟩
  rowTrace i := trace x (Fin.castAdd m i)
  priceTrace g := trace x (Fin.natAdd n g)

/-- Each residual is required to be at most zero. Nonnegativity belongs to the
ordinary LP convention. -/
def residual {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ) (M : ℚ)
    (x : Vector n m k) : Row n m k → ℚ
  | .inl (i,g) => weight i * v i g - signed M x (Fin.castAdd m i) - signed M x (Fin.natAdd n g)
  | .inr (.inl i) => pos x i - M
  | .inr (.inr (.inl i)) => signed M x (Fin.castAdd m i) - pos x i
  | .inr (.inr (.inr (.inl (s,j)))) => trace x s j - 1
  | .inr (.inr (.inr (.inr (.inl (s,j))))) => 2 * trace x s j.castSucc - 1 - trace x s j.succ
  | .inr (.inr (.inr (.inr (.inr (s,j))))) => 1 - 2 * trace x s j.castSucc - trace x s j.succ

def cost {n m k : ℕ} (M lam : ℚ) (x : Vector n m k) : ℚ :=
  FoldedPriceObjective.objective M lam (unpack M x)

def coefficient {d : ℕ} (f : (Fin d → ℚ) → ℚ) (i : Fin d) : ℚ :=
  f (finiteRationalBasis i) - f 0

def program {n m : ℕ} (k : ℕ) (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M lam : ℚ) : Program ℚ (constraints n m k) (columnCount n m k) where
  A i := coefficient (fun x => residual v weight M x ((rowIndex n m k).symm i))
  b i := -residual v weight M (0 : Vector n m k) ((rowIndex n m k).symm i)
  c j := -coefficient (cost (n := n) (m := m) (k := k) M lam) j

private theorem trace_affine {n m k : ℕ} (s : FieldIndex n m) (j : Fin (k+1)) :
    IsFiniteRationalAffine (fun x : Vector n m k => trace x s j) :=
  finiteRationalAffine_coord _

private theorem signed_affine {n m k : ℕ} (M : ℚ) (s : FieldIndex n m) :
    IsFiniteRationalAffine (fun x : Vector n m k => signed M x s) :=
  finiteRationalAffine_smul M (finiteRationalAffine_sub
    (finiteRationalAffine_smul 2 (trace_affine s 0)) (finiteRationalAffine_const 1))

private theorem upper_affine {d k : ℕ} (u : (Fin d → ℚ) → Trace k)
    (hu : ∀ j, IsFiniteRationalAffine (fun x => u x j)) :
    IsFiniteRationalAffine (fun x => upper k (u x)) := by
  induction k with
  | zero => exact finiteRationalAffine_const 1
  | succ k ih =>
    simpa only [upper, div_eq_inv_mul] using finiteRationalAffine_add
      (finiteRationalAffine_sub (hu 0) (finiteRationalAffine_const (1/4)))
      (finiteRationalAffine_smul (4 : ℚ)⁻¹ (ih (fun x i => u x i.succ) (fun i => hu i.succ)))

private theorem scaled_affine {n m k : ℕ} (M : ℚ) (s : FieldIndex n m) :
    IsFiniteRationalAffine (fun x : Vector n m k => scaled M (trace x s)) :=
  finiteRationalAffine_add (finiteRationalAffine_smul (4*M^2) (finiteRationalAffine_sub
    (upper_affine _ (trace_affine s)) (trace_affine s 0))) (finiteRationalAffine_const _)

theorem residual_affine {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M : ℚ) (r : Row n m k) : IsFiniteRationalAffine (fun x => residual v weight M x r) := by
  rcases r with ⟨i,g⟩ | i | i | ⟨s,j⟩ | ⟨s,j⟩ | ⟨s,j⟩
  · exact finiteRationalAffine_sub (finiteRationalAffine_sub (finiteRationalAffine_const _)
      (signed_affine _ _)) (signed_affine _ _)
  · exact finiteRationalAffine_sub (finiteRationalAffine_coord _) (finiteRationalAffine_const _)
  · exact finiteRationalAffine_sub (signed_affine _ _) (finiteRationalAffine_coord _)
  · exact finiteRationalAffine_sub (trace_affine _ _) (finiteRationalAffine_const _)
  · exact finiteRationalAffine_sub (finiteRationalAffine_sub (finiteRationalAffine_smul 2
      (trace_affine _ _)) (finiteRationalAffine_const _)) (trace_affine _ _)
  · exact finiteRationalAffine_sub (finiteRationalAffine_sub (finiteRationalAffine_const 1)
      (finiteRationalAffine_smul 2 (trace_affine _ _))) (trace_affine _ _)

theorem cost_affine {n m k : ℕ} (M lam : ℚ) :
    IsFiniteRationalAffine (cost (n := n) (m := m) (k := k) M lam) := by
  exact finiteRationalAffine_add (finiteRationalAffine_add
    (finiteRationalAffine_sum Finset.univ _ (fun g _ => signed_affine _ _))
    (finiteRationalAffine_sum Finset.univ _ (fun i _ => finiteRationalAffine_add
      (finiteRationalAffine_smul _ (signed_affine _ _)) (finiteRationalAffine_coord _))))
    (finiteRationalAffine_smul _ (finiteRationalAffine_add
      (finiteRationalAffine_sum Finset.univ _ (fun i _ => scaled_affine _ _))
      (finiteRationalAffine_sum Finset.univ _ (fun g _ => scaled_affine _ _))))

theorem feasible_iff {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    {M : ℚ} (hM : 0 ≤ M) (lam : ℚ) (x : Vector n m k) :
    PrimalFeasible (program k v weight M lam) x ↔ FoldedPriceObjective.Feasible v weight M (unpack M x) := by
  let P := program k v weight M lam
  have rule (r : Row n m k) :
      rowValue P x (rowIndex n m k r) ≤ P.b (rowIndex n m k r) ↔ residual v weight M x r ≤ 0 := by
    have h := finiteRationalAffine_basis_expansion (residual_affine v weight M r) x
    simp only [P, rowValue, program, Equiv.symm_apply_apply, coefficient]
    change residual v weight M x r = residual v weight M 0 r +
      ∑ j, (residual v weight M (finiteRationalBasis j) r - residual v weight M 0 r) * x j at h
    constructor <;> intro hle <;> linarith
  constructor
  · intro hx
    have hr (r : Row n m k) := (rule r).mp (hx.2 _)
    have htrace (s : FieldIndex n m) : Rows (trace x s) := by
      constructor
      · intro j
        refine ⟨hx.1 _, ?_⟩
        exact sub_nonpos.mp (hr (.inr (.inr (.inr (.inl (s,j))))))
      · intro j
        refine ⟨sub_nonpos.mp (hr (.inr (.inr (.inr (.inr (.inl (s,j))))))), ?_⟩
        have hz := sub_nonpos.mp (hr (.inr (.inr (.inr (.inr (.inr (s,j)))))))
        change 1 - 2 * trace x s j.castSucc ≤ _ at hz
        linarith
    have hbox (s : FieldIndex n m) : |signed M x s| ≤ M := by
      obtain ⟨ha,hb⟩ := (htrace s).1 0
      apply abs_le.mpr
      dsimp only [signed]
      constructor <;> nlinarith [mul_nonneg hM ha, mul_nonneg hM (sub_nonneg.mpr hb)]
    refine ⟨⟨?_, fun i => hbox _, fun g => hbox _, ?_⟩,
      fun i => ⟨htrace _, rfl⟩, fun g => ⟨htrace _, rfl⟩⟩
    · intro i g
      have h := hr (.inl (i,g))
      dsimp only [unpack, residual] at h ⊢
      linarith
    · intro i
      exact ⟨hx.1 _, sub_nonpos.mp (hr (.inr (.inl i))), sub_nonpos.mp (hr (.inr (.inr (.inl i))))⟩
  · intro hx
    have htrace (s : FieldIndex n m) : Rows (trace x s) :=
      Fin.addCases (fun i => (hx.2.1 i).1) (fun g => (hx.2.2 g).1) s
    constructor
    · intro j
      refine Fin.addCases (fun l => ?_) (fun i => (hx.1.2.2.2 i).1) j
      obtain ⟨⟨s,q⟩,rfl⟩ := finProdFinEquiv.surjective l
      exact (htrace s).1 q |>.1
    · intro j
      obtain ⟨r,rfl⟩ := (rowIndex n m k).surjective j
      apply (rule r).mpr
      rcases r with ⟨i,g⟩ | i | i | ⟨s,q⟩ | ⟨s,q⟩ | ⟨s,q⟩
      · have h := hx.1.1 i g
        dsimp only [unpack, residual] at h ⊢
        linarith
      · exact sub_nonpos.mpr (hx.1.2.2.2 i).2.1
      · exact sub_nonpos.mpr (hx.1.2.2.2 i).2.2
      · exact sub_nonpos.mpr ((htrace s).1 q).2
      · exact sub_nonpos.mpr ((htrace s).2 q).1
      · have h := ((htrace s).2 q).2
        dsimp only [residual]
        linarith

theorem pack_feasible {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    {M : ℚ} (p : FoldedPriceObjective.Point n m k) (hp : FoldedPriceObjective.Feasible v weight M p) :
    ∃ x : Vector n m k, unpack M x = p := by
  let field (s : FieldIndex n m) : Trace k := Fin.addCases p.rowTrace p.priceTrace s
  let x : Vector n m k := Fin.addCases (fun a => field (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    p.original.positiveXi
  have htrace (s : FieldIndex n m) (q : Fin (k+1)) : trace x s q = field s q := by
    simp only [trace, x, Fin.addCases_left, Equiv.symm_apply_apply]
  have hrow (i : Fin n) : trace x (Fin.castAdd m i) = p.rowTrace i := by
    funext q
    rw [htrace]
    simp [field]
  have hprice (g : Fin m) : trace x (Fin.natAdd n g) = p.priceTrace g := by
    funext q
    rw [htrace]
    simp [field]
  have hpos : pos x = p.original.positiveXi := by
    funext i
    simp [pos,x]
  have hu (i : Fin n) : signed M x (Fin.castAdd m i) = p.original.xi i := by
    rw [signed,hrow]
    exact (hp.2.1 i).2.symm
  have hv (g : Fin m) : signed M x (Fin.natAdd n g) = p.original.price g := by
    rw [signed,hprice]
    exact (hp.2.2 g).2.symm
  refine ⟨x, ?_⟩
  cases p with
  | mk orig row price =>
    cases orig
    simp only [unpack, funext hu, funext hv, hpos, funext hrow, funext hprice]

theorem value_eq {n m k : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    (M lam : ℚ) (x : Vector n m k) :
    primalValue (program k v weight M lam) x = cost M lam (0 : Vector n m k) - cost M lam x := by
  have h := finiteRationalAffine_basis_expansion (cost_affine (n := n) (m := m) (k := k) M lam) x
  change cost M lam x = cost M lam (0 : Vector n m k) + ∑ j, coefficient (cost M lam) j * x j at h
  simp only [primalValue, program, neg_mul, Finset.sum_neg_distrib]
  linarith

theorem classifier_gap {n m H : ℕ} (v : Fin n → Fin m → ℚ) (weight : Fin n → ℚ)
    {M lam : ℚ} (hH : 1 ≤ H) (hM : 0 < M) (hMH : M ≤ H) (hlam : 0 < lam)
    {x : Vector n m (FoldedPricePrecision.depth n m H)}
    (hx : IsPrimalOptimal (program (FoldedPricePrecision.depth n m H) v weight M lam) x)
    {y : SpernerRationalQPPoint n m} (hy : SpernerRationalQPFeasible v weight M y) :
    spernerRationalQPObjective lam (unpack M x).original - spernerRationalQPObjective lam y <
      lam * (spernerQPSelectedActiveResolutionEta n m H)^2 := by
  have h := (feasible_iff v weight hM.le lam x).mp hx.1
  have hmin (p : FoldedPriceObjective.Point n m (FoldedPricePrecision.depth n m H))
      (hp : FoldedPriceObjective.Feasible v weight M p) :
      cost M lam x ≤ FoldedPriceObjective.objective M lam p := by
    obtain ⟨z,rfl⟩ := pack_feasible v weight p hp
    have hv := hx.2 z ((feasible_iff v weight hM.le lam z).mpr hp)
    rw [value_eq, value_eq] at hv
    change _ ≤ cost M lam z
    linarith
  exact (FoldedPriceObjective.objective_gap hM hlam.le h hmin hy).trans_lt
    (FoldedPricePrecision.strict_gap n m H hH hM.le hMH hlam)

end FairDivision.FE.MixedManna.FoldedPriceProgram
