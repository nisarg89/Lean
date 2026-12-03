import EF1FPO.StronglyPolynomial.ForestEndpointPass
import EF1FPO.StronglyPolynomial.ScalarEnvelope

/-! Exact uniform numerical widths of the reachable forest data. The scheduled forest height already appears for physical tapes
in V5ForestDriverRAM.driver_factor_height. The pure factor-height transport needed
here avoids a separate pre-forest packet assumption. V5CeilingSize supplies
masked valuations, subset-sum arithmetic and attained decision roots; the exact
reachable endpoint witness is SemanticWitness.endpoint_roots. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.ForestWidths

open EF1FPO EF1FPO.StronglyPolynomial
open OAI.Optimization.LinearProgramming
open EF1FPO.V5RamSize (Height)

private theorem one_height (B : ℕ) : Height B (1 : ℚ) :=
  (show Height 0 (1 : ℚ) by unfold Height; decide).mono (Nat.zero_le B)

private abbrev StateBound {J : Instance} (B : ℕ) (s : V5ForestBuild.State J) : Prop :=
  ∀ x, Height B (s.value x)

private theorem attach_height {J : Instance} {B L : ℕ} {s : V5ForestBuild.State J}
    (old : StateBound B s) (edge : V5ForestBuild.Entry J) (x : V5Forest.Vertex J)
    {q : ℚ} (next : Height (B + L) q) :
    StateBound (B + L) (V5ForestBuild.attach s edge x q) := by
  intro y
  by_cases same : y = x
  · subst y
    simpa [V5ForestBuild.State.value, V5ForestBuild.attach] using next
  · simpa [V5ForestBuild.State.value, V5ForestBuild.attach, Function.update_of_ne same] using
      (old y).mono (Nat.le_add_right B L)

private theorem visit_height {J : Instance} {B L : ℕ} {s : V5ForestBuild.State J}
    (old : StateBound B s) (h : ∀ i g, Height L (J.v i g)) (e : V5ForestBuild.Entry J) :
    StateBound (B + L) (V5ForestBuild.visit s e) := by
  obtain ⟨i,g⟩ := e
  have stays : StateBound (B+L) s := fun x => (old x).mono (Nat.le_add_right B L)
  unfold V5ForestBuild.visit
  dsimp only
  split
  · cases a : s.scale (.inl i) <;> cases b : s.scale (.inr g)
    · exact stays
    · rename_i y
      have oldY : Height B y := by simpa [V5ForestBuild.State.value,b] using old (.inr g)
      exact attach_height old _ _ (oldY.div (h i g))
    · rename_i x
      have oldX : Height B x := by simpa [V5ForestBuild.State.value,a] using old (.inl i)
      exact attach_height old _ _ (oldX.mul (h i g))
    · exact stays
  · exact stays

private theorem scan_height {J : Instance} {L : ℕ} (h : ∀ i g, Height L (J.v i g))
    (es : List (V5ForestBuild.Entry J)) (B : ℕ) (s : V5ForestBuild.State J)
    (old : StateBound B s) : StateBound (B + es.length * L) (es.foldl V5ForestBuild.visit s) := by
  induction es generalizing B s with
  | nil => simpa using old
  | cons e es ih =>
    have next := ih (B + L) (V5ForestBuild.visit s e) (visit_height old h e)
    simpa only [List.length_cons, List.foldl_cons, Nat.succ_mul, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using next

private theorem passes_height {J : Instance} {L : ℕ} (h : ∀ i g, Height L (J.v i g))
    (k B : ℕ) (s : V5ForestBuild.State J) (old : StateBound B s) :
    StateBound (B + k * ((J.n * J.m) * L)) (V5ForestBuild.passes k s) := by
  induction k generalizing B s with
  | zero => simpa [V5ForestBuild.passes] using old
  | succ k ih =>
    have stepped : StateBound (B + (J.n * J.m) * L) (V5ForestBuild.pass s) := by
      simpa only [V5ForestBuild.pass, V5Forest.scanEntries_length] using
        scan_height h (V5Forest.scanEntries J) B s old
    have next := ih (B + (J.n * J.m) * L) (V5ForestBuild.pass s) stepped
    simpa only [V5ForestBuild.passes, Nat.succ_mul, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using next

private theorem roots_height {J : Instance} {L : ℕ} (h : ∀ i g, Height L (J.v i g))
    (agents : List J.Agent) (B : ℕ) (s : V5ForestBuild.State J) (old : StateBound B s) :
    StateBound (B + agents.length * ((J.n+J.m) * ((J.n*J.m)*L)))
      (agents.foldl V5ForestBuild.root s) := by
  induction agents generalizing B s with
  | nil => simpa using old
  | cons i agents ih =>
    let cost := (J.n+J.m) * ((J.n*J.m)*L)
    have step : StateBound (B + cost) (V5ForestBuild.root s i) := by
      unfold V5ForestBuild.root
      split
      · exact fun x => (old x).mono (Nat.le_add_right B cost)
      · apply passes_height h (J.n+J.m) B
        intro x
        by_cases same : x = .inl i
        · subst x
          simpa [V5ForestBuild.seed,V5ForestBuild.State.value] using one_height B
        · simpa [V5ForestBuild.seed,V5ForestBuild.State.value, Function.update_of_ne same] using old x
    have next := ih (B + cost) (V5ForestBuild.root s i) step
    simpa only [cost, List.length_cons, List.foldl_cons, Nat.succ_mul, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using next

theorem forest_height (J : Instance) (L : ℕ) (h : ∀ i g, Height L (J.v i g)) :
    let B := V5ForestDriverRAM.heightBudget J 0 L
    (∀ i, Height B ((V5ForestBuild.factors J).rho i)) ∧
      ∀ g, Height B ((V5ForestBuild.factors J).kappa g) := by
  have heights := roots_height h (List.finRange J.n) 0 (V5ForestBuild.initial J)
    (fun x => by simpa [V5ForestBuild.initial, V5ForestBuild.State.value] using one_height 0)
  simp only [List.length_finRange, Nat.mul_assoc, Nat.zero_add] at heights
  constructor
  · intro i
    simpa only [V5ForestDriverRAM.heightBudget,Nat.zero_add,V5ForestBuild.factors,
      V5ForestBuild.build] using heights (.inl i)
  · intro g
    simpa only [V5ForestDriverRAM.heightBudget,Nat.zero_add,V5ForestBuild.factors,
      V5ForestBuild.build] using heights (.inr g)

def height (D : ℕ) : ℕ := 4 * D ^ 5

structure Bounds (J : Instance) (D : ℕ) : Prop where
  dimensions : J.n + J.m + 1 ≤ D
  values : ∀ i g, Height D (J.v i g)
  rho : ∀ i, Height (D ^ 5) ((V5ForestBuild.factors J).rho i)
  kappa : ∀ g, Height (D ^ 5) ((V5ForestBuild.factors J).kappa g)
  ratio : ∀ i g, Height (3 * D ^ 5) ((V5ForestBuild.factors J).ratio i g)
  phi : Height (3 * D ^ 5) (V5ForestBuild.factors J).phi
  rootRoom : D ^ 5 + (D * (J.m + 1) + J.m) ≤ height D
  sum : ∀ i S, Height (2 * D ^ 2) (V5CeilingSize.rowSum J i S)
  endpoint : ∀ i, Height (height D) (SemanticWitness.endpoints J (V5ForestBuild.factors J) i)
  center : ∀ i, Height (height D) (V5CeilingPassRAM.center SemanticWitness.endpoints J i)

theorem at_mask {I : Instance} (P : Preparation I true) (hP : P.IsPreparation)
    (s : V5Eliminate.Mask P.prepared) (w : I.Weights) (inv : V5Eliminate.Invariant P s w)
    (L D : ℕ) (values : ∀ i g, Height L (P.prepared.v i g))
    (room : P.prepared.n + P.prepared.m + L + 1 ≤ D) :
    Bounds (V5Eliminate.working P.prepared s) D := by
  let J := V5Eliminate.working P.prepared s
  let f := V5ForestBuild.factors J
  have dims : J.n + J.m + L + 1 ≤ D := room
  have dpos : 0 < D := by omega
  have lD : L ≤ D := by omega
  have dn : J.n ≤ D := by omega
  have dm : J.m ≤ D := by omega
  have ds : J.n+J.m ≤ D := by omega
  have p12 : D ≤ D^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right dpos (show 1 ≤ 2 by decide)
  have p15 : D ≤ D^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right dpos (show 1 ≤ 5 by decide)
  have p25 : D^2 ≤ D^5 := Nat.pow_le_pow_right dpos (by decide)
  have raw : ∀ i g, Height L (J.v i g) := V5CeilingSize.masked_value_height values s
  have val (i : J.Agent) (g : J.Good) : Height D (J.v i g) := (raw i g).mono lD
  have factorBudget : V5ForestDriverRAM.heightBudget J 0 L ≤ D^5 := by
    unfold V5ForestDriverRAM.heightBudget
    rw [Nat.zero_add]
    calc
      _ ≤ D * (D * (D * (D * D))) :=
        Nat.mul_le_mul dn (Nat.mul_le_mul ds (Nat.mul_le_mul dn (Nat.mul_le_mul dm lD)))
      _ = _ := by ring
  obtain ⟨hr, hk⟩ := forest_height J L raw
  have rho (i : J.Agent) : Height (D^5) (f.rho i) := (hr i).mono factorBudget
  have kap (g : J.Good) : Height (D^5) (f.kappa g) := (hk g).mono factorBudget
  have ratio (i : J.Agent) (g : J.Good) : Height (3*D^5) (f.ratio i g) :=
    (((rho i).mul (val i g)).div (kap g)).mono (by omega)
  have discrepancy (i : J.Agent) (g : J.Good) : Height (3*D^5) (f.discrepancy i g) := by
    unfold V5Forest.Factors.discrepancy
    split
    · obtain ge | le := le_total (f.ratio i g) (f.ratio i g)⁻¹
      · rw [max_eq_right ge]
        exact (ratio i g).inv
      · rw [max_eq_left le]
        exact ratio i g
    · exact one_height _
  have phi : Height (3*D^5) f.phi := by
    classical
    unfold V5Forest.Factors.phi
    obtain ⟨q, hq, hEq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (1 : ℚ)
      ((Finset.univ : Finset (J.Agent × J.Good)).image (fun e => f.discrepancy e.1 e.2))) id
    rw [hEq]
    rcases Finset.mem_insert.mp hq with same | hq
    · rw [same]
      exact one_height _
    · obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp hq
      exact discrepancy i g
  have rootRoom : D^5 + (D*(J.m+1)+J.m) ≤ height D := by
    have prod : D * (J.m+1) ≤ D^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_left D (show J.m+1 ≤ D by omega)
    unfold height
    omega
  have sum (i : J.Agent) (S : Finset J.Good) :
      Height (2*D^2) (V5CeilingSize.rowSum J i S) := by
    have card : S.card ≤ J.m := by simpa using S.card_le_univ
    have mul : D * (S.card+1) ≤ D^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_left D (show S.card+1 ≤ D by omega)
    exact (V5RamSize.height_sum_nonneg S (J.v i) (fun g _ => ⟨J.nonneg i g, val i g⟩)).mono
      (by omega)
  have roots := SemanticWitness.endpoint_roots J f (ForestEndpointPass.private_cap P hP s w inv)
  have endpoint (i : J.Agent) : Height (3*D^5) (SemanticWitness.endpoints J f i) := by
    obtain ⟨j, S, _, eq⟩ := roots i
    rw [eq, V5CeilingSize.decisionRoot]
    exact ((rho j).mul (sum j S)).inv.mono (by omega)
  have dim : J.n + J.m + 1 ≤ D := by omega
  refine ⟨dim, val, rho, kap, ratio, phi, rootRoom, sum,
    fun i => (endpoint i).mono (by unfold height; omega), ?_⟩
  intro i
  exact ((rho i).mul (endpoint i)).mono (by unfold height; omega)

noncomputable def width : Polynomial ℕ :=
  Polynomial.C 16 * (Polynomial.C 20 * Polynomial.X ^ 3) ^ 5 + Polynomial.C 7

theorem eval_width (X : ℕ) :
    width.eval X = 4 * height (V5ScalarEnvelope.ceilingDim X) + 7 := by
  simp [width, height, V5ScalarEnvelope.ceilingDim]
  ring

theorem prepared {n m : ℕ} {hn : 0 < n} {a b : V5Preparation.Table n m}
    (P : Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation)
    (s : V5Eliminate.Mask P.prepared) (w : (V5Preparation.integral hn a b).Weights)
    (inv : V5Eliminate.Invariant P s w) :
    Bounds (V5Eliminate.working P.prepared s) (V5ScalarEnvelope.ceilingDim (V5ScalarEnvelope.inputSize a b)) := by
  obtain ⟨raw, _, room⟩ := V5ScalarEnvelope.prepared_height P hP
  exact at_mask P hP s w inv _ _ raw room

end EF1FPO.StronglyPolynomial.ForestWidths
