import SantaClaus.Algorithm.Submodular.Relaxation
import SantaClaus.Algorithm.Submodular.ValueProgram
import SantaClaus.Algorithm.ExchangeWriter

/-! Finite numbering and short integer writing for explicit and implicit rows. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular.Layout
open ExchangeTree (Flow)
open SantaClaus.Oracle

abbrev OldRow (s : SMExchangeInput) := ExchangeTree.Layout.Row s.projection

def cols (s : SMExchangeInput) : ℕ :=
  ExchangeTree.Layout.cols s.projection +
    ExchangeTree.Layout.count s.projection.I.n s.projection.h * s.projection.I.m

abbrev Point (s : SMExchangeInput) := Oracle.Point (cols s)

def oldPoint (s : SMExchangeInput) (x : Point s) : ExchangeTree.Layout.Vec s.projection :=
  fun j => x (Fin.castAdd _ j)

def budgetColumn (s : SMExchangeInput) (u : FlowNode s) (g : Good s) : Fin (cols s) :=
  Fin.natAdd _ (finProdFinEquiv (ExchangeTree.Layout.numbering s.projection s.projection.h u, g))

def readFlow (s : SMExchangeInput) (x : Point s) : SMFlow s where
  flow := ExchangeTree.Layout.read s.projection (oldPoint s x)
  budget := fun u g => if h : u.length ≤ s.projection.h then x (budgetColumn s ⟨u,h⟩ g) else 0

noncomputable instance (s : SMExchangeInput) : Fintype (FlowNode s) :=
  Fintype.ofEquiv _ (ExchangeTree.Layout.numbering s.projection s.projection.h).symm

inductive ExplicitId (s : SMExchangeInput) where
  | nonneg (j : Fin (cols s))
  | old (u : FlowNode s) (r : OldRow s)
  | rootLower
  | budgetCap (u : FlowNode s) (g : Good s)
  | budgetMass (u : FlowNode s)
  | rootBudget (g : Good s)
  deriving Fintype

def integerRow {d : ℕ} (scale : ℕ) (coeff : Fin d → ℚ) (rhs : ℚ) : ShortRow d where
  coeff := fun j => ⌈(scale : ℚ) * coeff j⌉
  rhs := ⌈(scale : ℚ) * rhs⌉

def lossNat (s : SMExchangeInput) : ℕ := lossSC s.projection.I.n s.projection.h

def explicitExpr (s : SMExchangeInput) (r : ExplicitId s) (x : Point s) : ℚ × ℚ :=
  match r with
  | .nonneg j => (-x j, 0)
  | .old u k =>
    match k with
    | .inl i =>
      if i.val = 5 ∨ i.val = 6 then (0,0) else
        (ExchangeTree.Layout.line s.projection u.val k (oldPoint s x),
          ExchangeTree.Layout.upper s.projection k)
    | .inr _ =>
      (ExchangeTree.Layout.line s.projection u.val k (oldPoint s x), ExchangeTree.Layout.upper s.projection k)
  | .rootLower => (-((readFlow s x).flow []).mass, -1)
  | .budgetCap u g =>
    ((readFlow s x).budget u.val g - s.delta * firstFlow (readFlow s x) u.val g, 0)
  | .budgetMass u =>
    ((∑ g, (readFlow s x).budget u.val g) - ((readFlow s x).flow u.val).mass, 0)
  | .rootBudget g => ((readFlow s x).budget [] g, 0)

def writeExplicit (s : SMExchangeInput) (k : ExplicitId s) : ShortRow (cols s) :=
  integerRow (lossNat s) (fun j => (explicitExpr s k (Pi.single j 1)).1)
    (explicitExpr s k 0).2

private abbrev Form (s : SMExchangeInput) := Point s →ₗ[ℚ] ℚ

private def oldRestriction (s : SMExchangeInput) :
    Point s →ₗ[ℚ] ExchangeTree.Layout.Vec s.projection :=
  LinearMap.pi (fun j => LinearMap.proj (Fin.castAdd _ j))

private def budgetForm (s : SMExchangeInput) (u : FlowHistory s) (g : Good s) : Form s :=
  if h : u.length ≤ s.projection.h then LinearMap.proj (budgetColumn s ⟨u,h⟩ g) else 0

private def scaledExplicitForm (s : SMExchangeInput) (k : ExplicitId s) : Form s :=
  let scale := (lossNat s : ℚ)
  let takeOld := fun a : ExchangeTree.Layout.Form s.projection => a.comp (oldRestriction s)
  let mass := fun u => takeOld (ExchangeTree.Layout.mass s.projection u)
  match k with
  | .nonneg j => -(scale • LinearMap.proj j)
  | .old u (.inl r) =>
    if r.val = 5 ∨ r.val = 6 then 0
    else scale • takeOld (ExchangeTree.Layout.scalar s.projection u.val r)
  | .old u (.inr r) => scale • takeOld (ExchangeTree.Layout.line s.projection u.val (.inr r))
  | .rootLower => -(scale • mass [])
  | .budgetCap u g =>
    scale • budgetForm s u.val g -
      ∑ i, takeOld (ExchangeTree.Layout.first s.projection u.val i g)
  | .budgetMass u => scale • ((∑ g, budgetForm s u.val g) - mass u.val)
  | .rootBudget g => scale • budgetForm s [] g

private theorem lossNat_pos (s : SMExchangeInput) : 0 < lossNat s := by
  have h := ExchangeTree.loss_lower s.projection
  change (4 : ℚ) ≤ (lossNat s : ℚ) at h
  exact_mod_cast (show (0 : ℚ) < (lossNat s : ℚ) by linarith)

private theorem scaledExplicitForm_apply (s : SMExchangeInput) (k : ExplicitId s) (x : Point s) :
    scaledExplicitForm s k x = (lossNat s : ℚ) * (explicitExpr s k x).1 := by
  have take_old (a : ExchangeTree.Layout.Form s.projection) :
      a (oldRestriction s x) = a (oldPoint s x) := rfl
  have scale_pos : 0 < (lossNat s : ℚ) := by exact_mod_cast lossNat_pos s
  have delta_eq : s.delta = 1 / (lossNat s : ℚ) := rfl
  have cancel (v : ℚ) : (lossNat s : ℚ) * (s.delta * v) = v := by
    rw [delta_eq]
    field_simp
  cases k with
  | nonneg j => simp [scaledExplicitForm, explicitExpr, smul_eq_mul, mul_neg]
  | old u r =>
    rcases r with r | r
    · by_cases hr : r.val = 5 ∨ r.val = 6 <;>
        simp [scaledExplicitForm, explicitExpr, hr, ExchangeTree.Layout.line, take_old, smul_eq_mul]
    · simp [scaledExplicitForm, explicitExpr, take_old, smul_eq_mul]
  | rootLower =>
    simp [scaledExplicitForm, explicitExpr, readFlow, ExchangeTree.Layout.read, take_old, smul_eq_mul]
  | budgetCap u g =>
    simp [scaledExplicitForm, explicitExpr, readFlow, budgetForm, take_old, LinearMap.sum_apply,
      ExchangeTree.Layout.read, firstFlow, smul_eq_mul, mul_sub, cancel, u.property]
  | budgetMass u =>
    simp [scaledExplicitForm, explicitExpr, readFlow, budgetForm, take_old, LinearMap.sum_apply,
      ExchangeTree.Layout.read, smul_eq_mul, u.property]
  | rootBudget g =>
    simp [scaledExplicitForm, explicitExpr, readFlow, budgetForm, smul_eq_mul]

private theorem explicit_rhs_independent (s : SMExchangeInput) (k : ExplicitId s) (x : Point s) :
    (explicitExpr s k x).2 = (explicitExpr s k 0).2 := by
  cases k with
  | old u r =>
    cases r with
    | inl r => by_cases hr : r.val = 5 ∨ r.val = 6 <;> simp [explicitExpr, hr]
    | inr r => rfl
  | _ => rfl

private theorem evaluate {d : ℕ} (a : Oracle.Point d →ₗ[ℚ] ℚ) (x : Oracle.Point d) :
    (∑ j, a (Pi.single j 1) * x j) = a x := by
  have entry (j : Fin d) : a (Pi.single j 1) * x j = a (Pi.single j (x j)) := by
    have eq : Pi.single j (x j) = x j • (Pi.single j (1 : ℚ) : Oracle.Point d) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [eq, map_smul, smul_eq_mul, mul_comm]
  simp_rw [entry]
  rw [← map_sum, Finset.univ_sum_single]

private def IntegralWithin (x : ℚ) (b : ℕ) : Prop :=
  ∃ z : ℤ, x = (z : ℚ) ∧ z.natAbs ≤ b

private theorem IntegralWithin.cast (z : ℤ) : IntegralWithin (z : ℚ) z.natAbs :=
  ⟨z, rfl, le_rfl⟩

private theorem IntegralWithin.mono {x : ℚ} {a b : ℕ} (h : IntegralWithin x a)
    (hab : a ≤ b) : IntegralWithin x b := by
  obtain ⟨z, xz, hz⟩ := h
  exact ⟨z, xz, hz.trans hab⟩

private theorem IntegralWithin.zero (b : ℕ) : IntegralWithin 0 b :=
  ⟨0, by norm_num, by simp⟩

private theorem IntegralWithin.neg {x : ℚ} {b : ℕ} (h : IntegralWithin x b) :
    IntegralWithin (-x) b := by
  obtain ⟨z, rfl, hz⟩ := h
  exact ⟨-z, by simp, by simpa using hz⟩

private theorem IntegralWithin.add {x y : ℚ} {a b : ℕ} (hx : IntegralWithin x a)
    (hy : IntegralWithin y b) : IntegralWithin (x + y) (a+b) := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨w, rfl, hw⟩ := hy
  exact ⟨z+w, by simp, (Int.natAbs_add_le z w).trans (add_le_add hz hw)⟩

private theorem IntegralWithin.sub {x y : ℚ} {a b : ℕ} (hx : IntegralWithin x a)
    (hy : IntegralWithin y b) : IntegralWithin (x - y) (a+b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

private theorem IntegralWithin.nsmul {x : ℚ} {b : ℕ} (hx : IntegralWithin x b) (c : ℕ) :
    IntegralWithin ((c : ℚ) * x) (c*b) := by
  obtain ⟨z, rfl, hz⟩ := hx
  exact ⟨(c : ℤ)*z, by push_cast; rfl, by simpa [Int.natAbs_mul] using Nat.mul_le_mul_left c hz⟩

private theorem IntegralWithin.sum {ι : Type*} (A : Finset ι) (v : ι → ℚ) (b : ℕ)
    (h : ∀ a ∈ A, IntegralWithin (v a) b) :
    IntegralWithin (∑ a ∈ A, v a) (A.card*b) := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ι → ℤ, ∀ a ∈ A, v a = (z a : ℚ) ∧ (z a).natAbs ≤ b := by
    have witness (a : ι) : ∃ z : ℤ, a ∈ A → v a = (z : ℚ) ∧ z.natAbs ≤ b := by
      by_cases ha : a ∈ A
      · obtain ⟨z, hv⟩ := h a ha
        exact ⟨z, fun _ => hv⟩
      · exact ⟨0, fun hm => (ha hm).elim⟩
    choose z hz using witness
    exact ⟨z, hz⟩
  refine ⟨∑ a ∈ A, z a, ?_, ?_⟩
  · rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun a ha => (hz a ha).1
  · calc
      (∑ a ∈ A, z a).natAbs ≤ ∑ a ∈ A, (z a).natAbs := by
        clear h hz
        induction A using Finset.induction_on with
        | empty => simp
        | insert a A ha ih =>
          simp only [Finset.sum_insert ha]
          exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      _ ≤ ∑ _a ∈ A, b := Finset.sum_le_sum fun a ha => (hz a ha).2
      _ = _ := by simp

private theorem IntegralWithin.ceil {x : ℚ} {b : ℕ} (h : IntegralWithin x b) :
    (⌈x⌉ : ℚ) = x ∧ (⌈x⌉ : ℤ).natAbs ≤ b := by
  obtain ⟨z, rfl, hz⟩ := h
  simpa only [Int.ceil_intCast, true_and] using hz

def cutExpr (s : SMExchangeInput) (k : CutId s) (x : Point s) : ℚ :=
  let t := readFlow s x
  let u := k.node.val
  let f := s.valuation k.agent
  let m := s.projection.I.m
  (t.flow u).mass * (1 / 2 - up m (f k.setOfGoods)) -
    (∑ g ∈ k.marginalGoods, firstFlow t u g * up m (f.marginal k.setOfGoods g)) -
    ∑ g ∈ s.small k.agent \ k.marginalGoods, t.budget u g

abbrev CutTag (s : SMExchangeInput) :=
  (Unit ⊕ (Agent s × Good s)) ⊕ Good s

private def cutTagField (s : SMExchangeInput) :
    (Unit ⊕ (Agent s × Good s)) ↪ ExchangeTree.Layout.Field s.projection where
  toFun
    | .inl _ => .inl 0
    | .inr (i,g) => .inr (.inr (.inl (0,i,g)))
  inj' := by
    rintro (_ | ⟨i, g⟩) (_ | ⟨i', g'⟩) h <;> simp_all

def cutColumn (s : SMExchangeInput) (u : FlowNode s) : CutTag s ↪ Fin (cols s) :=
  let atNode : ExchangeTree.Layout.Field s.projection ↪
      ExchangeTree.Layout.Node s.projection × ExchangeTree.Layout.Field s.projection :=
    ⟨fun field => (u, field), fun _ _ e => congrArg Prod.snd e⟩
  let old := ((cutTagField s).trans atNode).trans (ExchangeTree.Layout.column s.projection).toEmbedding
  let new : Good s ↪ Fin
      (ExchangeTree.Layout.count s.projection.I.n s.projection.h * s.projection.I.m) :=
    ⟨fun g => finProdFinEquiv (ExchangeTree.Layout.numbering s.projection s.projection.h u, g),
      fun _ _ e => congrArg Prod.snd (finProdFinEquiv.injective e)⟩
  (old.sumMap new).trans finSumFinEquiv.toEmbedding

private def cutWeight (s : SMExchangeInput) (k : CutId s) : CutTag s → ℚ
  | .inl (.inl _) => 1 / 2 - up s.projection.I.m (s.valuation k.agent k.setOfGoods)
  | .inl (.inr (_,g)) =>
    if g ∈ k.marginalGoods then -up s.projection.I.m ((s.valuation k.agent).marginal k.setOfGoods g)
    else 0
  | .inr g => if g ∈ s.small k.agent \ k.marginalGoods then -1 else 0

def cutWeightZ (s : SMExchangeInput) (k : CutId s) : CutTag s → ℤ
  | .inl (.inl _) =>
    64 * (s.projection.I.m : ℤ) - 2 * ⌈64 * (s.projection.I.m : ℚ) * s.valuation k.agent k.setOfGoods⌉
  | .inl (.inr (_,g)) =>
    if g ∈ k.marginalGoods then
      -2 * ⌈64 * (s.projection.I.m : ℚ) * (s.valuation k.agent).marginal k.setOfGoods g⌉
    else 0
  | .inr g => if g ∈ s.small k.agent \ k.marginalGoods then -128 * (s.projection.I.m : ℤ) else 0

theorem scaled_up (m : ℕ) (z : ℚ) :
    (128 * (m : ℚ)) * up m z = 2 * (⌈64 * (m : ℚ) * z⌉ : ℤ) := by
  by_cases hm : m = 0
  · simp [hm, up]
  · have mne : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    unfold up
    field_simp
    ring

private theorem cutWeight_scaled (s : SMExchangeInput) (k : CutId s) (tag : CutTag s) :
    (128 * (s.projection.I.m : ℚ)) * cutWeight s k tag = (cutWeightZ s k tag : ℚ) := by
  rcases tag with ((_ | ⟨i,g⟩) | g)
  · simp only [cutWeight, cutWeightZ, mul_sub, scaled_up, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    ring
  · by_cases hg : g ∈ k.marginalGoods
    · simp [cutWeight, cutWeightZ, hg, scaled_up]
    · simp [cutWeight, cutWeightZ, hg]
  · by_cases hg : g ∈ s.small k.agent \ k.marginalGoods <;> simp [cutWeight, cutWeightZ, hg]

def writeCut (s : SMExchangeInput) (k : CutId s) : ShortRow (cols s) :=
  integerRow (128 * s.projection.I.m) (fun j => cutExpr s k (Pi.single j 1)) 0

private theorem cutExpr_sum (s : SMExchangeInput) (k : CutId s) (x : Point s) :
    cutExpr s k x = ∑ tag, cutWeight s k tag * x (cutColumn s k.node tag) := by
  classical
  have mass_eq :
      ((readFlow s x).flow k.node.val).mass = x (cutColumn s k.node (.inl (.inl ()))) := by
    simp [readFlow, ExchangeTree.Layout.read, ExchangeTree.Layout.mass,
      ExchangeTree.Layout.lookup, oldPoint, cutColumn, cutTagField, k.node.property]
    rfl
  have first_eq (i : Agent s) (g : Good s) :
      ((readFlow s x).flow k.node.val).first i g =
        x (cutColumn s k.node (.inl (.inr (i,g)))) := by
    simp [readFlow, ExchangeTree.Layout.read, ExchangeTree.Layout.first,
      ExchangeTree.Layout.lookup, oldPoint, cutColumn, cutTagField, k.node.property]
    rfl
  have budget_eq (g : Good s) :
      (readFlow s x).budget k.node.val g = x (cutColumn s k.node (.inr g)) := by
    simp [readFlow, budgetColumn, cutColumn, k.node.property]
    rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, cutWeight, Fintype.sum_unique]
  simp only [cutExpr, mass_eq, firstFlow, first_eq, budget_eq]
  let weight := fun g => up s.projection.I.m ((s.valuation k.agent).marginal k.setOfGoods g)
  let entry := fun (i : Agent s) (g : Good s) => x (cutColumn s k.node (.inl (.inr (i,g))))
  have first_sum :
      (∑ i, ∑ g, (if g ∈ k.marginalGoods then -weight g else 0) * entry i g) =
        -(∑ g ∈ k.marginalGoods, (∑ i, entry i g) * weight g) := by
    rw [Finset.sum_comm]
    calc
      (∑ g, ∑ i, (if g ∈ k.marginalGoods then -weight g else 0) * entry i g)
          = ∑ g, if g ∈ k.marginalGoods then -(∑ i, entry i g) * weight g else 0 := by
            apply Finset.sum_congr rfl
            intro g _
            by_cases hg : g ∈ k.marginalGoods
            · simp only [ite_eq_left hg, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
              ring
            · simp [hg]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_neg_distrib]
  have budget_sum :
      (∑ g, (if g ∈ s.small k.agent \ k.marginalGoods then (-1 : ℚ) else 0) *
        x (cutColumn s k.node (.inr g))) =
          -(∑ g ∈ s.small k.agent \ k.marginalGoods, x (cutColumn s k.node (.inr g))) := by
    simp only [ite_mul, zero_mul, neg_one_mul]
    rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
    congr 1
    ext g
    simp
  change _ = _ + (∑ i, ∑ g, (if g ∈ k.marginalGoods then -weight g else 0) * entry i g) + _
  rw [first_sum, budget_sum]
  ring

theorem writeCut_rhs (s : SMExchangeInput) (k : CutId s) : (writeCut s k).rhs = 0 := by
  simp [writeCut, integerRow]

private theorem cutWeight_abs (s : SMExchangeInput) (k : CutId s) (tag : CutTag s) :
    |cutWeight s k tag| ≤ 1 := by
  have rounded (z : ℚ) (hz : 0 ≤ z) (h₁ : z ≤ 1) :
      0 ≤ up s.projection.I.m z ∧ up s.projection.I.m z ≤ 1 := by
    by_cases hm : s.projection.I.m = 0
    · simp [up, hm]
    · exact up_unit_interval (Nat.pos_of_ne_zero hm) hz h₁
  have cap (S : Finset (Good s)) : s.valuation k.agent S ≤ 1 :=
    min_le_left _ _
  rcases tag with ((_ | ⟨i,g⟩) | g)
  · have h := rounded (s.valuation k.agent k.setOfGoods) ((s.valuation k.agent).nonneg _)
      (cap k.setOfGoods)
    simp only [cutWeight, abs_le]
    constructor <;> linarith [h.1, h.2]
  · by_cases hg : g ∈ k.marginalGoods
    · have h := rounded ((s.valuation k.agent).marginal k.setOfGoods g)
          ((s.valuation k.agent).marginal_nonneg _ _)
          (((s.valuation k.agent).marginal_le_singleton _ _).trans (cap {g}))
      simp [cutWeight, hg, abs_of_nonneg h.1, h.2]
    · simp [cutWeight, hg]
  · by_cases hg : g ∈ s.small k.agent \ k.marginalGoods <;> simp [cutWeight, hg]


theorem writeCut_coeff (s : SMExchangeInput) (k : CutId s) (j : Fin (cols s)) :
    (writeCut s k).coeff j =
      ∑ tag, if cutColumn s k.node tag = j then cutWeightZ s k tag else 0 := by
  classical
  have scaled_basis :
      (128 * (s.projection.I.m : ℚ)) * cutExpr s k (Pi.single j 1) =
        ((∑ tag, if cutColumn s k.node tag = j then cutWeightZ s k tag else 0) : ℤ) := by
    rw [cutExpr_sum, Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro tag _
    by_cases hj : cutColumn s k.node tag = j
    · simpa [Pi.single_apply, hj, mul_one] using cutWeight_scaled s k tag
    · simp [hj]
  change ⌈((128 * s.projection.I.m : ℕ) : ℚ) * cutExpr s k (Pi.single j 1)⌉ = _
  push_cast
  rw [scaled_basis, Int.ceil_intCast]

private theorem writeCut_value (s : SMExchangeInput) (k : CutId s) (x : Point s) :
    (writeCut s k).value x = (128 * (s.projection.I.m : ℚ)) * cutExpr s k x := by
  classical
  simp only [ShortRow.value, writeCut_coeff, Int.cast_sum, Finset.sum_mul, cutExpr_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tag _
  simp [ite_mul, ← cutWeight_scaled, mul_assoc]

private theorem cutWeightZ_bound (s : SMExchangeInput) (k : CutId s) (tag : CutTag s) :
    (cutWeightZ s k tag).natAbs ≤ 128 * s.projection.I.m := by
  have abs_rat : |(cutWeightZ s k tag : ℚ)| ≤ 128 * (s.projection.I.m : ℚ) := by
    rw [← cutWeight_scaled, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 128 * (s.projection.I.m : ℚ))]
    exact mul_le_of_le_one_right (by positivity) (cutWeight_abs s k tag)
  have abs_int : |cutWeightZ s k tag| ≤ (128 * s.projection.I.m : ℕ) := by exact_mod_cast abs_rat
  rw [Int.abs_eq_natAbs] at abs_int
  exact_mod_cast abs_int

def rowBound (s : SMExchangeInput) : ℕ :=
  128 * (s.projection.I.m + 1) * (s.projection.I.n + 1) * (lossNat s + 1)

private theorem writeCut_short (s : SMExchangeInput) (k : CutId s) :
    (writeCut s k).Bounded (rowBound s) := by
  classical
  have bound : 128 * s.projection.I.m ≤ rowBound s := by
    unfold rowBound
    calc
      128 * s.projection.I.m ≤ 128 * (s.projection.I.m+1) := by omega
      _ ≤ 128 * (s.projection.I.m+1) * (s.projection.I.n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by rw [writeCut_rhs]; simp, fun j => ?_⟩
  rw [writeCut_coeff]
  by_cases exists_tag : ∃ tag, cutColumn s k.node tag = j
  · obtain ⟨tag, htag⟩ := exists_tag
    rw [Finset.sum_eq_single_of_mem tag (Finset.mem_univ _), ite_eq_left htag]
    · exact (cutWeightZ_bound s k tag).trans bound
    · intro other _ hne
      exact ite_eq_right fun hother => hne ((cutColumn s k.node).injective (hother.trans htag.symm))
  · push Not at exists_tag
    simp [exists_tag]

private theorem oldLookup_integral (s : SMExchangeInput) (j : Fin (cols s))
    (u : FlowHistory s) (field : ExchangeTree.Layout.Field s.projection) :
    IntegralWithin (ExchangeTree.Layout.lookup s.projection u field
      (oldPoint s (Pi.single j 1))) 1 := by
  by_cases hu : u.length ≤ s.projection.h
  · let ix := ExchangeTree.Layout.column s.projection (⟨u,hu⟩,field)
    simp only [ExchangeTree.Layout.lookup, dite_eq_left hu, LinearMap.proj_apply, oldPoint]
    let i : Fin (cols s) := Fin.castAdd _ ix
    change IntegralWithin ((Pi.single j 1 : Point s) i) 1
    by_cases hj : i = j
    · rw [hj, Pi.single_eq_same]
      simpa using IntegralWithin.cast 1
    · rw [Pi.single_eq_of_ne hj]
      exact IntegralWithin.zero 1
  · simpa [ExchangeTree.Layout.lookup, hu] using IntegralWithin.zero 1

private theorem oldLine_integral (s : SMExchangeInput) (j : Fin (cols s)) (u : FlowHistory s)
    (r : OldRow s)
    (hr : ∀ t : Fin 9, r = .inl t → ¬(t.val = 5 ∨ t.val = 6)) :
    IntegralWithin (ExchangeTree.Layout.line s.projection u r
      (oldPoint s (Pi.single j 1))) (8*(s.projection.I.m+1)*(s.projection.I.n+1)) := by
  let p := s.projection
  let n := p.I.n
  let m := p.I.m
  let x := oldPoint s (Pi.single j 1)
  have get (w : FlowHistory s) (f : ExchangeTree.Layout.Field p) :
      IntegralWithin (ExchangeTree.Layout.lookup p w f x) 1 := oldLookup_integral s j w f
  have mass (w : FlowHistory s) : IntegralWithin (ExchangeTree.Layout.mass p w x) 1 :=
    get w (.inl 0)
  have amount (w : FlowHistory s) : IntegralWithin (ExchangeTree.Layout.amount p w x) 1 :=
    get w (.inl 1)
  have empty (i : Agent s) : IntegralWithin (ExchangeTree.Layout.empty p u i x) 1 :=
    get u (.inr (.inl (0,i)))
  have stop (i : Agent s) : IntegralWithin (ExchangeTree.Layout.stop p u i x) 1 :=
    get u (.inr (.inl (1,i)))
  have first (i : Agent s) (g : Good s) : IntegralWithin (ExchangeTree.Layout.first p u i g x) 1 :=
    get u (.inr (.inr (.inl (0,i,g))))
  have more (i : Agent s) (g : Good s) : IntegralWithin (ExchangeTree.Layout.more p u i g x) 1 :=
    get u (.inr (.inr (.inl (1,i,g))))
  have cap (w : FlowHistory s) (g : Good s) : IntegralWithin (ExchangeTree.Layout.cap p w g x) 1 :=
    get w (.inr (.inr (.inr g)))
  have load (g : Good s) : IntegralWithin (ExchangeTree.Layout.load p u g x) (n*2) := by
    simp only [ExchangeTree.Layout.load, LinearMap.sum_apply, LinearMap.add_apply]
    simpa [n] using IntegralWithin.sum Finset.univ _ 2 (fun i _ => (first i g).add (more i g))
  have starts (i : Agent s) : IntegralWithin (ExchangeTree.Layout.starts p u i x) (1+m) := by
    simp only [ExchangeTree.Layout.starts, LinearMap.add_apply, LinearMap.sum_apply]
    refine (empty i).add ?_
    simpa [m] using IntegralWithin.sum Finset.univ _ 1 (fun g _ => first i g)
  have arrival (i : Agent s) : IntegralWithin (ExchangeTree.Layout.arrival p u i x) (m*(n*2)) := by
    simp only [ExchangeTree.Layout.arrival, LinearMap.sum_apply]
    have h (g : Good s) : IntegralWithin
        ((if p.M g = some i then ExchangeTree.Layout.load p u g else 0) x) (n*2) := by
      split
      · exact load g
      · exact IntegralWithin.zero _
    simpa [m] using IntegralWithin.sum Finset.univ _ _ (fun g _ => h g)
  have rootStarts : IntegralWithin (∑ i, ExchangeTree.Layout.starts p u i x) (n*(1+m)) := by
    simpa [n] using IntegralWithin.sum Finset.univ _ _ (fun i _ => starts i)
  have rootStops : IntegralWithin (∑ i, ExchangeTree.Layout.stop p u i x) n := by
    simpa [n] using IntegralWithin.sum Finset.univ _ 1 (fun i _ => stop i)
  have demand : IntegralWithin (ExchangeTree.Layout.demand p * ExchangeTree.Layout.mass p u x) n := by
    have card : p.R.card ≤ n := by simpa [n] using p.R.card_le_univ
    unfold ExchangeTree.Layout.demand
    exact ((mass u).nsmul ((p.R.card+1)/2)).mono (by simp; omega)
  have notRoot : IntegralWithin ((if u = [] then 0 else ExchangeTree.Layout.mass p u) x) 1 := by
    split
    · exact IntegralWithin.zero _
    · exact mass u
  have amounts : IntegralWithin (∑ i : Agent s, ExchangeTree.Layout.amount p (i :: u) x) n := by
    simpa [n] using IntegralWithin.sum Finset.univ _ 1 (fun i _ => amount (i :: u))
  change IntegralWithin (ExchangeTree.Layout.line p u r x) (8*(m+1)*(n+1))
  rcases r with r | (⟨r,i⟩ | (⟨r,i,g⟩ | ⟨r,g⟩))
  · have hd := hr r rfl
    fin_cases r
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using
          (mass u).mono (show 1 ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using
          IntegralWithin.zero (8*(m+1)*(n+1))
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h, LinearMap.sum_apply,
          smul_eq_mul] using (rootStarts.sub demand).mono (show n*(1+m)+n ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using IntegralWithin.zero _
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h, LinearMap.sum_apply,
          smul_eq_mul] using (demand.sub rootStarts).mono (show n+n*(1+m) ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using IntegralWithin.zero _
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h, LinearMap.sum_apply,
          smul_eq_mul] using (rootStops.sub demand).mono (show n+n ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using IntegralWithin.zero _
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h, LinearMap.sum_apply,
          smul_eq_mul] using (demand.sub rootStops).mono (show n+n ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, h] using IntegralWithin.zero _
    · exact (hd (Or.inl rfl)).elim
    · exact (hd (Or.inr rfl)).elim
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, LinearMap.sum_apply,
        apply_ite] using ((notRoot.add amounts).sub (amount u)).mono
        (show 1+n+1 ≤ 8*(m+1)*(n+1) by nlinarith)
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.scalar, smul_eq_mul] using
        ((amount u).sub ((mass u).nsmul n)).mono (show 1+n*1 ≤ 8*(m+1)*(n+1) by nlinarith)
  · have mores : IntegralWithin (∑ g, ExchangeTree.Layout.more p u i g x) m := by
      simpa [m] using IntegralWithin.sum Finset.univ _ 1 (fun g _ => more i g)
    fin_cases r
    · by_cases h : u = [] ∧ i ∈ p.R
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, h] using IntegralWithin.zero _
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, h] using
          (empty i).mono (show 1 ≤ 8*(m+1)*(n+1) by nlinarith)
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, LinearMap.sum_apply] using
        (((stop i).add mores).sub ((empty i).add (arrival i))).mono
        (show (1+m)+(1+m*(n*2)) ≤ 8*(m+1)*(n+1) by nlinarith)
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, LinearMap.sum_apply] using
        (((empty i).add (arrival i)).sub ((stop i).add mores)).mono
        (show (1+m*(n*2))+(1+m) ≤ 8*(m+1)*(n+1) by nlinarith)
    · by_cases h : u = []
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, h] using
          ((starts i).sub (mass u)).mono (show 1+m+1 ≤ 8*(m+1)*(n+1) by nlinarith)
      · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow, h] using
          IntegralWithin.zero _
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow] using
        ((stop i).sub (mass (i :: u))).mono (show 1+1 ≤ 8*(m+1)*(n+1) by nlinarith)
    · simpa [ExchangeTree.Layout.line, ExchangeTree.Layout.agentRow] using
        ((mass (i :: u)).sub (stop i)).mono (show 1+1 ≤ 8*(m+1)*(n+1) by nlinarith)
  · simp only [ExchangeTree.Layout.line, ExchangeTree.Layout.pairRow]
    split
    · split
      · exact IntegralWithin.zero _
      · exact (first i g).mono (by nlinarith)
    · split
      · exact (more i g).mono (by nlinarith)
      · exact IntegralWithin.zero _
  · have caps : IntegralWithin (∑ i : Agent s, ExchangeTree.Layout.cap p (i :: u) g x) n := by
      simpa [n] using IntegralWithin.sum Finset.univ _ 1 (fun i _ => cap (i :: u) g)
    simp only [ExchangeTree.Layout.line, ExchangeTree.Layout.goodRow]
    split
    · simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply] using
        (((load g).add caps).sub (cap u g)).mono
        (show (n*2+n)+1 ≤ 8*(m+1)*(n+1) by nlinarith)
    · simpa only [LinearMap.sub_apply] using
        ((cap u g).sub (mass u)).mono (show 1+1 ≤ 8*(m+1)*(n+1) by nlinarith)

private theorem scaledExplicit_coeff (s : SMExchangeInput) (k : ExplicitId s) (j : Fin (cols s)) :
    IntegralWithin (scaledExplicitForm s k (Pi.single j 1)) (rowBound s) := by
  let p := s.projection
  let n := p.I.n
  let m := p.I.m
  let B := (m+1)*(n+1)
  let L := lossNat s
  let x : Point s := Pi.single j 1
  have col (i : Fin (cols s)) : IntegralWithin (x i) 1 := by
    by_cases h : i = j
    · simpa [x, Pi.single_apply, h] using IntegralWithin.cast 1
    · simpa [x, Pi.single_apply, h] using IntegralWithin.zero 1
  have bud (u : FlowHistory s) (g : Good s) : IntegralWithin (budgetForm s u g x) 1 := by
    unfold budgetForm
    split
    · exact col _
    · exact IntegralWithin.zero _
  have mass (u : FlowHistory s) :
      IntegralWithin (ExchangeTree.Layout.mass p u (oldPoint s x)) 1 :=
    oldLookup_integral s j u (.inl 0)
  have start (u : FlowHistory s) (i : Agent s) (g : Good s) :
      IntegralWithin (ExchangeTree.Layout.first p u i g (oldPoint s x)) 1 :=
    oldLookup_integral s j u (.inr (.inr (.inl (0,i,g))))
  have mB : m+1 ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have nB : n+1 ≤ B := by
    unfold B
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have Lb : L ≤ rowBound s := by
    change L ≤ 128*(m+1)*(n+1)*(L+1)
    calc
      L ≤ L+1 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have bound (A : ℕ) (hA : A ≤ 8*B) : L*A ≤ rowBound s := by
    change L*A ≤ 128*(m+1)*(n+1)*(L+1)
    rw [Nat.mul_comm L A, Nat.mul_assoc 128, ← Nat.mul_assoc 128, Nat.mul_assoc 128 (m+1) (n+1)]
    change A*L ≤ (128*B)*(L+1)
    exact Nat.mul_le_mul (hA.trans (Nat.mul_le_mul_right B (by decide))) (by omega)
  have old (u : FlowHistory s) (r : OldRow s)
      (hr : ∀ t : Fin 9, r = .inl t → ¬(t.val = 5 ∨ t.val = 6)) :
      IntegralWithin ((L : ℚ) * ExchangeTree.Layout.line p u r (oldPoint s x)) (rowBound s) :=
    ((oldLine_integral s j u r hr).nsmul L).mono (bound _ (by simp [B, p, m, n, mul_assoc]))
  have take_old (a : ExchangeTree.Layout.Form p) :
      a (oldRestriction s x) = a (oldPoint s x) := rfl
  change IntegralWithin (scaledExplicitForm s k x) (rowBound s)
  cases k with
  | nonneg i =>
    simpa [scaledExplicitForm, smul_eq_mul] using ((col i).nsmul L).neg.mono (by simpa using Lb)
  | old u r =>
    rcases r with r | r
    · by_cases hr : r.val = 5 ∨ r.val = 6
      · simpa [scaledExplicitForm, hr] using IntegralWithin.zero (rowBound s)
      · have h : ∀ t : Fin 9, (Sum.inl r : OldRow s) = .inl t → ¬(t.val = 5 ∨ t.val = 6) := by
          intro t ht
          cases ht
          exact hr
        simpa [scaledExplicitForm, hr, take_old, smul_eq_mul, ExchangeTree.Layout.line] using
          old u.val (.inl r) h
    · simpa [scaledExplicitForm, take_old, smul_eq_mul] using
        old u.val (.inr r) (by intro t h; cases h)
  | rootLower =>
    simpa [scaledExplicitForm, take_old, smul_eq_mul] using
      ((mass []).nsmul L).neg.mono (by simpa using Lb)
  | budgetCap u g =>
    have starts : IntegralWithin (∑ i, ExchangeTree.Layout.first p u.val i g (oldPoint s x)) n := by
      simpa [n] using IntegralWithin.sum Finset.univ _ 1 (fun i _ => start u.val i g)
    have cap_bound : L*1+n ≤ rowBound s := by
      change L*1+n ≤ 128*(m+1)*(n+1)*(L+1)
      have h : L*1+n ≤ B*(L+1) := by rw [mul_add, mul_one]; nlinarith
      rw [Nat.mul_assoc 128 (m+1) (n+1)]
      exact h.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
    simpa [scaledExplicitForm, take_old, smul_eq_mul, LinearMap.sum_apply] using
      (((bud u.val g).nsmul L).sub starts).mono cap_bound
  | budgetMass u =>
    have bs : IntegralWithin (∑ g, budgetForm s u.val g x) m := by
      simpa [m] using IntegralWithin.sum Finset.univ _ 1 (fun g _ => bud u.val g)
    simpa [scaledExplicitForm, take_old, smul_eq_mul, LinearMap.sum_apply] using
      (((bs.sub (mass u.val)).nsmul L).mono (bound _ (by omega)))
  | rootBudget g =>
    simpa [scaledExplicitForm, smul_eq_mul] using ((bud [] g).nsmul L).mono (by simpa using Lb)

private theorem scaledExplicit_rhs (s : SMExchangeInput) (k : ExplicitId s) :
    IntegralWithin ((lossNat s : ℚ) * (explicitExpr s k 0).2) (rowBound s) := by
  have range : (explicitExpr s k 0).2 = 0 ∨ (explicitExpr s k 0).2 = 1 ∨ (explicitExpr s k 0).2 = -1 := by
    cases k with
    | old u r =>
      cases r with
      | inl r =>
        by_cases h : r.val = 5 ∨ r.val = 6
        · simp [explicitExpr, h]
        · by_cases hr : r = 0 <;> simp [explicitExpr, h, ExchangeTree.Layout.upper, hr]
      | inr r => exact Or.inl rfl
    | rootLower => exact Or.inr (Or.inr rfl)
    | _ => exact Or.inl rfl
  have bound : lossNat s ≤ rowBound s := by
    unfold rowBound
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have scale : IntegralWithin (lossNat s : ℚ) (rowBound s) := by
    simpa using (IntegralWithin.cast (lossNat s : ℤ)).mono (by simpa using bound)
  rcases range with h|h|h
  · simpa [h] using IntegralWithin.zero (rowBound s)
  · simpa [h] using scale
  · simpa [h, mul_neg] using scale.neg

private theorem writeExplicit_data (s : SMExchangeInput) (k : ExplicitId s) :
    ((writeExplicit s k).rhs : ℚ) = (lossNat s : ℚ) * (explicitExpr s k 0).2 ∧
      ((writeExplicit s k).rhs).natAbs ≤ rowBound s ∧
      ∀ j, ((writeExplicit s k).coeff j : ℚ) = scaledExplicitForm s k (Pi.single j 1) ∧
        ((writeExplicit s k).coeff j).natAbs ≤ rowBound s := by
  obtain ⟨rhs, hb⟩ := (scaledExplicit_rhs s k).ceil
  refine ⟨rhs,hb,fun j => ?_⟩
  unfold writeExplicit integerRow
  dsimp only
  rw [← scaledExplicitForm_apply]
  exact (scaledExplicit_coeff s k j).ceil

private theorem writeExplicit_short (s : SMExchangeInput) (k : ExplicitId s) :
    (writeExplicit s k).Bounded (rowBound s) :=
  ⟨(writeExplicit_data s k).2.1, fun j => ((writeExplicit_data s k).2.2 j).2⟩

/-- The machine can serialize the scaled rational coefficients directly. -/
theorem writeExplicit_word_eq (s : SMExchangeInput) (k : ExplicitId s) :
    rowWord (writeExplicit s k) =
      pack [tab (fun j => ratBits ((lossNat s : ℚ) * (explicitExpr s k (Pi.single j 1)).1)),
        ratBits ((lossNat s : ℚ) * (explicitExpr s k 0).2)] := by
  have data := writeExplicit_data s k
  have coeff (j : Fin (cols s)) :
      ((writeExplicit s k).coeff j : ℚ) =
        (lossNat s : ℚ) * (explicitExpr s k (Pi.single j 1)).1 :=
    ((data.2.2 j).1).trans (scaledExplicitForm_apply s k (Pi.single j 1))
  simp only [rowWord, pointWord, coeff, data.1]

theorem writeExplicit_iff (s : SMExchangeInput) (k : ExplicitId s) (x : Point s) :
    (writeExplicit s k).Holds x ↔ (explicitExpr s k x).1 ≤ (explicitExpr s k x).2 := by
  obtain ⟨rhs, _, coeff⟩ := writeExplicit_data s k
  have value : (writeExplicit s k).value x = scaledExplicitForm s k x := by
    simp only [ShortRow.value, fun j => (coeff j).1]
    exact evaluate _ _
  have scale : 0 < (lossNat s : ℚ) := by exact_mod_cast lossNat_pos s
  simp only [ShortRow.Holds, value, rhs, scaledExplicitForm_apply, ← explicit_rhs_independent s k x]
  exact (mul_le_mul_iff_right₀ scale)

def system (s : SMExchangeInput) : ShortSystem (cols s) where
  box := s.projection.I.n
  bound := rowBound s
  rows := Set.range (writeExplicit s) ∪ Set.range (writeCut s)
  rows_short := by
    rintro row (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · exact writeExplicit_short s k
    · exact writeCut_short s k

def firstExplicitViolation (s : SMExchangeInput) (x : Point s) : Option (ExplicitId s) :=
  Finset.univ.toList.find? (fun k => decide ((writeExplicit s k).Violated x))

private theorem scalar_kept_iff (s : SMExchangeInput) (x : Point s) (u : FlowNode s) :
    (∀ k : Fin 9, (explicitExpr s (.old u (.inl k)) x).1 ≤
        (explicitExpr s (.old u (.inl k)) x).2) ↔
    (u.val = [] → ((readFlow s x).flow u.val).mass ≤ 1 ∧
      (∑ i, ((readFlow s x).flow u.val).starts i) =
        (s.nu : ℚ) * ((readFlow s x).flow u.val).mass ∧
      (∑ i, ((readFlow s x).flow u.val).stop i) =
        (s.nu : ℚ) * ((readFlow s x).flow u.val).mass) ∧
    (if u.val = [] then 0 else ((readFlow s x).flow u.val).mass) +
        (∑ i, ExchangeTree.Layout.amount s.projection (i :: u.val) (oldPoint s x)) ≤
        ExchangeTree.Layout.amount s.projection u.val (oldPoint s x) ∧
    ExchangeTree.Layout.amount s.projection u.val (oldPoint s x) ≤
      s.projection.I.n * ((readFlow s x).flow u.val).mass := by
  rcases u with ⟨u, hu⟩
  by_cases root : u = []
  · subst u
    simp [Fin.forall_fin_succ, explicitExpr, ExchangeTree.Layout.line, ExchangeTree.Layout.scalar,
      ExchangeTree.Layout.upper, LinearMap.sum_apply, ExchangeTree.Layout.starts_eval,
      ExchangeTree.Layout.read, readFlow, ExchangeTree.Layout.demand, SMExchangeInput.nu]
    simp only [le_antisymm_iff, and_assoc]
  · simp [Fin.forall_fin_succ, explicitExpr, ExchangeTree.Layout.line, ExchangeTree.Layout.scalar,
      ExchangeTree.Layout.upper, root, LinearMap.sum_apply, ExchangeTree.Layout.read, readFlow]

private theorem all_explicit_rows (s : SMExchangeInput) (x : Point s)
    (h : firstExplicitViolation s x = none) (k : ExplicitId s) :
    (explicitExpr s k x).1 ≤ (explicitExpr s k x).2 := by
  apply (writeExplicit_iff s k x).mp
  apply le_of_not_gt
  have hk : k ∈ (Finset.univ : Finset (ExplicitId s)).toList := by simp
  exact fun hv => by
    have hn := List.find?_eq_none.mp h k hk
    simp [ShortRow.Violated, hv] at hn

open ExchangeTree.Layout in
theorem explicit_of_no_violation (s : SMExchangeInput) (x : Point s)
    (h : firstExplicitViolation s x = none) : Explicit (readFlow s x) := by
  let p := s.projection
  let y := oldPoint s x
  let row := all_explicit_rows s x h
  have xpos (j : Fin (cols s)) : 0 ≤ x j := by
    have e := row (.nonneg j)
    simpa [explicitExpr] using e
  have ypos (j : Fin (ExchangeTree.Layout.cols p)) : 0 ≤ y j := xpos _
  have sc (u : FlowHistory s) (hu : u.length ≤ p.h) :=
    (scalar_kept_iff s x ⟨u,hu⟩).mp fun k => row (.old ⟨u,hu⟩ (.inl k))
  have ag (u : FlowHistory s) (hu : u.length ≤ p.h) (i : Agent s) :=
    (agent_iff p y u i).mp fun k => row (.old ⟨u,hu⟩ (.inr (.inl (k,i))))
  have pr (u : FlowHistory s) (hu : u.length ≤ p.h) (i : Agent s) (g : Good s) :=
    (pair_iff p y u i g).mp fun k => row (.old ⟨u,hu⟩ (.inr (.inr (.inl (k,i,g)))))
  have gd (u : FlowHistory s) (hu : u.length ≤ p.h) (g : Good s) :=
    (goods_iff p y u g).mp fun k => row (.old ⟨u,hu⟩ (.inr (.inr (.inr (k,g)))))
  have bp (u : FlowHistory s) (hu : u.length ≤ p.h) (g : Good s) :
      0 ≤ (readFlow s x).budget u g := by
    change u.length ≤ s.projection.h at hu
    simpa only [readFlow, dite_eq_left hu] using xpos (budgetColumn s ⟨u,hu⟩ g)
  have one : ((readFlow s x).flow []).mass = 1 := by
    have upper := ((sc [] (Nat.zero_le _)).1 rfl).1
    have lower := row .rootLower
    change -((readFlow s x).flow []).mass ≤ -1 at lower
    exact upper.antisymm (by linarith)
  refine ⟨one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    refine ⟨lookup_nonneg p ypos _ (.inl 0), ?_, ?_, ?_,
      fun i => lookup_nonneg p ypos u (.inr (.inl (1,i))), fun i => (ag u hu i).2.1, ?_, ?_⟩
    · intro i g
      have hn := lookup_nonneg p ypos u (.inr (.inr (.inl (0,i,g))))
      exact ⟨hn, fun ho => ((pr u hu i g).1 ho).antisymm hn⟩
    · intro i g
      have hn := lookup_nonneg p ypos u (.inr (.inr (.inl (1,i,g))))
      exact ⟨hn, fun ho => ((pr u hu i g).2 ho).antisymm hn⟩
    · intro i
      have hn := lookup_nonneg p ypos u (.inr (.inl (0,i)))
      exact ⟨hn, fun ho => ((ag u hu i).1 ho).antisymm hn⟩
    · rintro rfl
      refine ⟨fun i => ((ag [] hu i).2.2.1 rfl).trans one.le, ?_⟩
      simpa only [one, mul_one] using ((sc [] hu).1 rfl).2
    · intro e i
      change (read p y u).stop i = 0
      rw [(ag u hu i).2.2.2]
      exact lookup_past p y (i :: u) (by
        simp only [List.length_cons, e]
        exact Nat.lt_succ_self _) (.inl 0)
  · intro u hu i
    exact (ag u hu.le i).2.2.2.symm
  · intro u hu g
    refine le_trans ?_ (gd u hu g).2
    exact recur_le p _ (fun v => cap p v g y) (fun v hv => (gd v hv g).1)
      (fun v hv => lookup_past p y v hv (.inr (.inr (.inr g)))) u _ (Nat.add_sub_of_le hu)
  · intro u hu
    refine le_trans ?_ (sc u hu).2.2
    exact recur_le p _ (fun v => amount p v y) (fun v hv => (sc v hv).2.1)
      (fun v hv => lookup_past p y v hv (.inl 1)) u _ (Nat.add_sub_of_le hu)
  · intro u hu g
    refine ⟨bp u hu g, ?_⟩
    have e := row (.budgetCap ⟨u,hu⟩ g)
    change (readFlow s x).budget u g - s.delta * firstFlow (readFlow s x) u g ≤ 0 at e
    exact sub_nonpos.mp e
  · intro u hu
    have e := row (.budgetMass ⟨u,hu⟩)
    change (∑ g, (readFlow s x).budget u g) - ((readFlow s x).flow u).mass ≤ 0 at e
    exact sub_nonpos.mp e
  · intro g
    have e := row (.rootBudget g)
    exact (show (readFlow s x).budget [] g ≤ 0 from e).antisymm (bp [] (Nat.zero_le _) g)

theorem cut_iff (s : SMExchangeInput) (k : CutId s) (x : Point s)
    (hm : 0 < s.projection.I.m) : (writeCut s k).Holds x ↔ Cut (readFlow s x) k := by
  have scale_pos : 0 < 128 * (s.projection.I.m : ℚ) := by positivity
  have cancel : (128 * (s.projection.I.m : ℚ)) * cutExpr s k x ≤ 0 ↔ cutExpr s k x ≤ 0 :=
    ⟨fun h => le_of_not_gt fun hgt => (not_lt_of_ge h) (mul_pos scale_pos hgt),
      mul_nonpos_of_nonneg_of_nonpos scale_pos.le⟩
  simp only [ShortRow.Holds, writeCut_value, writeCut_rhs, Int.cast_zero, cancel]
  unfold Cut cutExpr
  dsimp only
  simp only [mul_sub, mul_one_div]
  constructor <;> intro h <;> linarith only [h]

private def fillPoint (s : SMExchangeInput) (t : SMFlow s) : Point s :=
  fun j => (finSumFinEquiv.symm j).elim (ExchangeTree.Layout.fill s.projection t.flow) fun k =>
    let q := finProdFinEquiv.symm k
    t.budget ((ExchangeTree.Layout.numbering s.projection s.projection.h).symm q.1).val q.2

private theorem oldPoint_fill (s : SMExchangeInput) (t : SMFlow s) :
    oldPoint s (fillPoint s t) = ExchangeTree.Layout.fill s.projection t.flow := by
  ext j
  unfold oldPoint fillPoint
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
  rfl

private theorem fillPoint_budget (s : SMExchangeInput) (t : SMFlow s)
    (u : FlowNode s) (g : Good s) : fillPoint s t (budgetColumn s u g) = t.budget u.val g := by
  simp only [fillPoint, budgetColumn, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Sum.elim_inr]

private theorem read_fill_flow (s : SMExchangeInput) (t : SMFlow s)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) :
    (readFlow s (fillPoint s t)).flow u = t.flow u := by
  simp only [readFlow, oldPoint_fill, ExchangeTree.Layout.read_fill _ _ _ hu]

private theorem read_fill_budget (s : SMExchangeInput) (t : SMFlow s)
    (u : FlowHistory s) (hu : u.length ≤ s.projection.h) (g : Good s) :
    (readFlow s (fillPoint s t)).budget u g = t.budget u g := by
  simp only [readFlow, dite_eq_left hu, fillPoint_budget]

open ExchangeTree.Layout in
private theorem fillPoint_box (s : SMExchangeInput) {t : SMFlow s} (h : Explicit t)
    (j : Fin (cols s)) :
    0 ≤ fillPoint s t j ∧ fillPoint s t j ≤ (s.projection.I.n : ℚ) := by
  let p := s.projection
  have n₁ : (1 : ℚ) ≤ (p.I.n : ℚ) := by exact_mod_cast p.I.hn
  have box_of_mass (u : FlowHistory s) (hu : u.length ≤ p.h) {a : ℚ}
      (h0 : 0 ≤ a) (hm : a ≤ (t.flow u).mass) : 0 ≤ a ∧ a ≤ (p.I.n : ℚ) :=
    ⟨h0, hm.trans ((h.mass_le_one u hu).trans n₁)⟩
  generalize hj : finSumFinEquiv.symm j = which
  cases which with
  | inl j₀ =>
    let q := (column p).symm j₀
    let u := q.1.val
    have hu : u.length ≤ p.h := q.1.property
    have rel (i : Fin (ExchangeTree.Layout.cols p)) (hi : i = j₀) :
        fillPoint s t j = fill p t.flow i := by
      simp only [fillPoint, hj, hi, Sum.elim_inl]
      rfl
    rw [rel _ rfl]
    change 0 ≤ raw p t.flow u q.2 ∧ raw p t.flow u q.2 ≤ (p.I.n : ℚ)
    obtain ⟨mass, first, more, empty, stop, _, source, _⟩ := h.localFlow u hu
    rcases q.2 with k | ⟨k,i⟩ | ⟨k,i,g⟩ | g
    · simp only [raw]
      split
      · exact box_of_mass u hu mass le_rfl
      · refine ⟨budget_nonneg p _ ?_ _ hu, ?_⟩
        · intro v hv
          split
          · exact le_rfl
          · exact (h.localFlow v hv).1
        · unfold size budget
          rw [ite_eq_left hu]
          exact (h.total u hu).trans
            (mul_le_of_le_one_right (by positivity) (h.mass_le_one u hu))
    · simp only [raw]
      split
      · refine ⟨(empty i).1, ?_⟩
        by_cases root : u = []
        · exact ((le_add_of_nonneg_right (Finset.sum_nonneg fun g _ => (first i g).1)).trans
              ((source root).1 i)).trans n₁
        · rw [(empty i).2 (fun hr => root hr.1)]
          positivity
      · exact box_of_mass u hu (stop i) (h.stop_le u hu i)
    · simp only [raw]
      have loads : (t.flow u).first i g + (t.flow u).more i g ≤ (t.flow u).load g :=
        Finset.single_le_sum (fun a _ => add_nonneg (first a g).1 (more a g).1) (Finset.mem_univ i)
      split
      · exact box_of_mass u hu (first i g).1
          ((le_add_of_nonneg_right (more i g).1).trans (loads.trans (h.load_le u hu g)))
      · exact box_of_mass u hu (more i g).1
          ((le_add_of_nonneg_left (first i g).1).trans (loads.trans (h.load_le u hu g)))
    · change 0 ≤ budget p (fun v => (t.flow v).load g) u ∧
        budget p (fun v => (t.flow v).load g) u ≤ (p.I.n : ℚ)
      refine box_of_mass u hu (budget_nonneg p _ (fun v hv => h.load_nonneg v hv g) _ hu) ?_
      rw [budget, ite_eq_left hu]
      exact h.goods u hu g
  | inr k =>
    let q := finProdFinEquiv.symm k
    let u := (numbering p p.h).symm q.1
    have eq : fillPoint s t j = t.budget u.val q.2 := by
      simp only [fillPoint, hj, Sum.elim_inr]
      rfl
    rw [eq]
    exact box_of_mass u.val u.property (h.budget_le u.val u.property q.2).1
      (h.budget_le_mass u.val u.property q.2)

open ExchangeTree.Layout in
private theorem fillPoint_explicit (s : SMExchangeInput) {t : SMFlow s} (h : Explicit t)
    (k : ExplicitId s) : (writeExplicit s k).Holds (fillPoint s t) := by
  let p := s.projection
  let x := fillPoint s t
  let y := fill p t.flow
  rw [writeExplicit_iff]
  have flows (u : FlowHistory s) (hu : u.length ≤ p.h) : (readFlow s x).flow u = t.flow u :=
    read_fill_flow s t u hu
  have budgets (u : FlowHistory s) (hu : u.length ≤ p.h) (g : Good s) :
      (readFlow s x).budget u g = t.budget u g := read_fill_budget s t u hu g
  cases k with
  | nonneg j => simpa [explicitExpr] using (fillPoint_box s h j).1
  | old u k =>
    have hu := u.property
    obtain ⟨_, first, more, empty, _, balance, source, bottom⟩ := h.localFlow u.val hu
    rcases k with k | (⟨k,i⟩ | (⟨k,i,g⟩ | ⟨k,g⟩))
    · apply (scalar_kept_iff s x u).mpr _ k
      refine ⟨?_, ?_, ?_⟩
      · intro rt
        rw [flows _ hu, show t.flow u.val = t.flow [] by rw [rt], h.root, mul_one]
        exact ⟨le_rfl, by simpa [rt] using (source rt).2⟩
      · rw [oldPoint_fill, flows _ hu]
        simp only [size_fill]
        exact (budget_eq p (fun v => if v = [] then 0 else (t.flow v).mass) u.val hu).le
      · rw [oldPoint_fill, flows _ hu, size_fill, size, budget, ite_eq_left hu]
        exact h.total u.val hu
    · change line p u.val (.inr (.inl (k,i))) (oldPoint s x) ≤ upper p (.inr (.inl (k,i)))
      rw [oldPoint_fill]
      apply (agent_iff p y u.val i).mpr _ k
      rw [read_fill p _ _ hu]
      refine ⟨fun hv => ((empty i).2 hv).le, balance i, ?_, ?_⟩
      · intro rt
        rw [rt, h.root]
        simpa [rt] using (source rt).1 i
      · rcases hu.eq_or_lt with ht|ht
        · rw [bottom ht]
          exact (lookup_past p y (i :: u.val) (by
            simp only [List.length_cons, ht]
            exact Nat.lt_succ_self _) (.inl 0)).symm
        · rw [read_fill p _ _ (by simp; omega), h.child _ ht i]
    · change line p u.val (.inr (.inr (.inl (k,i,g)))) (oldPoint s x) ≤
        upper p (.inr (.inr (.inl (k,i,g))))
      rw [oldPoint_fill]
      apply (pair_iff p y u.val i g).mpr _ k
      rw [read_fill p _ _ hu]
      exact ⟨fun hv => ((first i g).2 hv).le, fun hv => ((more i g).2 hv).le⟩
    · change line p u.val (.inr (.inr (.inr (k,g)))) (oldPoint s x) ≤
        upper p (.inr (.inr (.inr (k,g))))
      rw [oldPoint_fill]
      apply (goods_iff p y u.val g).mpr _ k
      rw [read_fill p _ _ hu]
      simp only [y, cap_fill]
      refine ⟨(budget_eq p (fun v => (t.flow v).load g) u.val hu).le, ?_⟩
      rw [budget, ite_eq_left hu]
      exact h.goods u.val hu g
  | rootLower =>
    change -((readFlow s x).flow []).mass ≤ -1
    rw [flows [] (Nat.zero_le _), h.root]
  | budgetCap u g =>
    change (readFlow s x).budget u.val g - s.delta * firstFlow (readFlow s x) u.val g ≤ 0
    simp only [budgets _ u.property, firstFlow, flows _ u.property]
    exact sub_nonpos.mpr (h.budget_le u.val u.property g).2
  | budgetMass u =>
    change (∑ g, (readFlow s x).budget u.val g) - ((readFlow s x).flow u.val).mass ≤ 0
    simp only [budgets _ u.property, flows _ u.property]
    exact sub_nonpos.mpr (h.budget_sum u.val u.property)
  | rootBudget g =>
    change (readFlow s x).budget [] g ≤ 0
    rw [budgets [] (Nat.zero_le _) _, h.root_budget]

theorem system_feasible (s : SMExchangeInput) {t : SMFlow s}
    (hm : 0 < s.projection.I.m) (h : Feasible t) : ∃ x, (system s).Feasible x := by
  let x := fillPoint s t
  refine ⟨x, ?_⟩
  intro row valid
  rcases valid with (⟨k,rfl⟩ | ⟨k,rfl⟩) | ⟨j,upper,rfl⟩
  · exact fillPoint_explicit s h.1 k
  · apply (cut_iff s k x hm).mpr
    change Cut (readFlow s (fillPoint s t)) k
    simpa only [Cut, firstFlow, read_fill_flow s t _ k.node.property,
      read_fill_budget s t _ k.node.property] using h.2 k
  · obtain ⟨hn, hb⟩ := fillPoint_box s h.1 j
    cases upper
    · simpa [ShortRow.Holds, ShortRow.value, boxRow, system, ite_mul] using
        (neg_nonpos.mpr hn).trans (show (0 : ℚ) ≤ (s.projection.I.n : ℚ) by positivity)
    · simpa [ShortRow.Holds, ShortRow.value, boxRow, system, ite_mul] using hb

end SantaClaus.Submodular.Layout
