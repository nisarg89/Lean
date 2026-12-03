import EF1FPO.StronglyPolynomial.CeilingStep
import EF1FPO.StronglyPolynomial.RamSize
import EF1FPO.StronglyPolynomial.SolverLimit

/-! Uniform scalar bounds for the data of one retained set of agent-good pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open OAI.Optimization.LinearProgramming EF1FPO.V5RamSize
open scoped BigOperators

namespace EF1FPO.V5CeilingSize

variable {I : Instance}

def ForestPaths (f : V5Forest.Factors I) : Prop :=
  let cert (q : ℚ) := ∃ xs : List ℚ, xs.length ≤ I.n + I.m ∧ xs.prod = q ∧
    ∀ x ∈ xs, ∃ i g, x = I.v i g ∨ x = (I.v i g)⁻¹
  (∀ i, cert (f.rho i)) ∧ ∀ g, cert (f.kappa g)

def rowSum (I : Instance) (i : I.Agent) (S : Finset I.Good) : ℚ := ∑ g ∈ S, I.v i g

def decisionRoot (f : V5Forest.Factors I) (i : I.Agent) (S : Finset I.Good) : ℚ :=
  (f.rho i * rowSum I i S)⁻¹

def Roots (f : V5Forest.Factors I) (T : I.Agent → ℚ) : Prop :=
  ∀ i, ∃ j S, S ∈ I.positiveBundles j ∧ T i = decisionRoot f j S

def center (f : V5Forest.Factors I) (T : I.Agent → ℚ) (i : I.Agent) : ℚ := f.rho i * T i

def decisionGain (f : V5Forest.Factors I) (i j : I.Agent) (g : I.Good) : ℚ :=
  f.rho j * I.v j g / (f.rho i * I.v i g)

def psi (f : V5Forest.Factors I) : ℚ := max 2 (f.phi ^ 2)

def decisionFloor (f : V5Forest.Factors I) : ℚ := (psi f ^ (2 * I.n))⁻¹

def ShortProducts {κ : Type*} (d : ℕ) (v : κ → ℚ) (X : I.Agent → ℚ) : Prop :=
  ∀ i, ∃ p : List κ, p.length ≤ d ∧ X i = (p.map v).prod

def DecisionPrimitive (f : V5Forest.Factors I) (q : ℚ) : Prop :=
  q = 1 ∨ q = decisionFloor f ∨ ∃ i j g, q = decisionGain f i j g

def DecisionReadout (f : V5Forest.Factors I) (X : I.Agent → ℚ) : Prop :=
  ShortProducts I.n (fun q : {q // DecisionPrimitive f q} => q.val) X

def GridReadout (f : V5Forest.Factors I) (T W : I.Agent → ℚ) : Prop :=
  ShortProducts I.n (V5Grid.Solver.primitiveValue I (center f T) f.phi) W

def size (D : ℕ) : ℕ := 128 * D ^ 5

structure Scalars (B : ℕ) (f : V5Forest.Factors I) (T X W : I.Agent → ℚ) : Prop where
  values : ∀ i g, RAM.ratBits (I.v i g) ≤ B
  rho : ∀ i, RAM.ratBits (f.rho i) ≤ B
  kappa : ∀ g, RAM.ratBits (f.kappa g) ≤ B
  ratio : ∀ i g, RAM.ratBits (f.ratio i g) ≤ B
  phi : RAM.ratBits f.phi ≤ B
  sums : ∀ i S, RAM.ratBits (rowSum I i S) ≤ B
  roots : ∀ i S, RAM.ratBits (decisionRoot f i S) ≤ B
  endpoints : ∀ i, RAM.ratBits (T i) ≤ B
  center : ∀ i, RAM.ratBits (V5CeilingSize.center f T i) ≤ B
  psi : RAM.ratBits (V5CeilingSize.psi f) ≤ B
  floor : RAM.ratBits (decisionFloor f) ≤ B
  ordinaryLeaves : ∀ q, DecisionPrimitive f q → RAM.ratBits q ≤ B
  ordinaryReadout : ∀ i, RAM.ratBits (X i) ≤ B
  gridLow : ∀ i, RAM.ratBits (V5Grid.low I.n (V5CeilingSize.center f T i) f.phi) ≤ B
  gridLeaves : ∀ k, RAM.ratBits (V5Grid.Solver.primitiveValue I (V5CeilingSize.center f T) f.phi k) ≤ B
  gridReadout : ∀ i, RAM.ratBits (W i) ≤ B
  scanBids : ∀ i g, RAM.ratBits (f.phi * (W i * I.v i g ^ (I.n + 1))) ≤ B

theorem list_product_height {L : ℕ} (xs : List ℚ) (h : ∀ q ∈ xs, Height L q) :
    Height (L * xs.length) xs.prod := by
  induction xs with
  | nil => simp [Height]
  | cons q xs ih =>
    rw [List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (h q (by simp)).mul (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

theorem masked_value_height {L : ℕ} (h : ∀ i g, Height L (I.v i g))
    (s : V5Eliminate.Mask I) : ∀ i g, Height L ((V5Eliminate.working I s).v i g) := by
  intro i g
  unfold V5Eliminate.working
  dsimp only
  split
  · exact h i g
  · exact (show Height 0 0 by unfold Height; decide).mono (Nat.zero_le _)

theorem root_active_iff (f : V5Forest.Factors I) (i : I.Agent) (S : Finset I.Good)
    (hS : S ∈ I.positiveBundles i) (t : ℝ) :
    (V5Localize.clauses (V5CeilingStep.asLocalize f) t).active i S ↔
      (decisionRoot f i S : ℝ) < t := by
  have hc : (rowSum I i S : ℝ) = I.utility i S := by
    simp [rowSum, Instance.utility, FairDivision.additiveValue]
  have hv : 0 < I.utility i S := by
    apply Finset.sum_pos _ (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    intro g hg
    have hm := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2 hg
    simpa [Instance.positiveGoods] using hm
  have hρ : 0 < (f.rho i : ℝ) := Rat.cast_pos.mpr (f.rho_pos i)
  change (S ∈ I.positiveBundles i ∧ 1 < (f.rho i : ℝ) * t * I.utility i S) ↔ _
  rw [and_iff_right hS, decisionRoot, Rat.cast_inv, Rat.cast_mul, hc,
    inv_lt_iff_one_lt_mul₀' (mul_pos hρ hv), mul_right_comm (f.rho i : ℝ) t]

theorem forest_height {L : ℕ} {f : V5Forest.Factors I} (hv : ∀ i g, Height L (I.v i g))
    (hp : ForestPaths f) :
    (∀ i, Height (L * (I.n + I.m)) (f.rho i)) ∧
      ∀ g, Height (L * (I.n + I.m)) (f.kappa g) := by
  have bound {q : ℚ} (h : ∃ xs : List ℚ, xs.length ≤ I.n + I.m ∧ xs.prod = q ∧
      ∀ x ∈ xs, ∃ i g, x = I.v i g ∨ x = (I.v i g)⁻¹) : Height (L * (I.n + I.m)) q := by
    obtain ⟨xs, hl, rfl, he⟩ := h
    apply Height.mono (list_product_height xs ?_) (Nat.mul_le_mul_left L hl)
    intro x hx
    obtain ⟨i, g, rfl | rfl⟩ := he x hx
    · exact hv i g
    · exact (hv i g).inv
  exact ⟨fun i => bound (hp.1 i), fun g => bound (hp.2 g)⟩

theorem size_eval (D : ℕ) : size D = (Polynomial.monomial 5 128).eval D := by
  simp [size]

theorem per_instance {L D : ℕ} (hD : I.n + I.m + L + 1 ≤ D)
    (hv : ∀ i g, Height L (I.v i g)) (f : V5Forest.Factors I) (T X W : I.Agent → ℚ)
    (hf : ForestPaths f) (ht : Roots f T) (hx : DecisionReadout f X) (hw : GridReadout f T W) :
    Scalars (size D) f T X W := by
  have hd : 0 < D := by omega
  have hL : L ≤ D := by omega
  have hn : I.n ≤ D := by omega
  have he : I.n + 1 ≤ D := by omega
  have powers {a b : ℕ} (h : a ≤ b) : D ^ a ≤ D ^ b := Nat.pow_le_pow_right hd h
  have p12 : D ≤ D ^ 2 := by simpa using powers (show 1 ≤ 2 by decide)
  have p23 : D ^ 2 ≤ D ^ 3 := powers (by decide)
  have p25 : D ^ 2 ≤ D ^ 5 := powers (by decide)
  have times {a b e j x y : ℕ} (hx : x ≤ a * D ^ e) (hy : y ≤ b * D ^ j) :
      x * y ≤ (a * b) * D ^ (e + j) := by
    calc
      _ ≤ (a * D ^ e) * (b * D ^ j) := Nat.mul_le_mul hx hy
      _ = _ := by rw [pow_add]; ac_rfl
  have d1 : D ≤ 1 * D ^ 1 := by simp
  have hOne (a : ℕ) : Height a 1 := (show Height 0 1 by unfold Height; decide).mono (Nat.zero_le _)
  have finish {q : ℚ} {a e : ℕ} (h : Height (a * D ^ e) q) (ha : a ≤ 32) (he : e ≤ 5) :
      RAM.ratBits q ≤ size D := by
    have hp : 1 ≤ D ^ 5 := Nat.one_le_pow _ _ hd
    have hab : a * D ^ e ≤ 32 * D ^ 5 := Nat.mul_le_mul ha (powers he)
    have hb := (h.mono hab).ratBits
    unfold size
    omega
  obtain ⟨hρ, hκ⟩ := forest_height hv hf
  have hForest : L * (I.n + I.m) ≤ D ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hL (show I.n + I.m ≤ D by omega)
  have rho (i : I.Agent) : Height (D ^ 2) (f.rho i) := (hρ i).mono hForest
  have kappa (g : I.Good) : Height (D ^ 2) (f.kappa g) := (hκ g).mono hForest
  have val (i : I.Agent) (g : I.Good) : Height D (I.v i g) := (hv i g).mono hL
  have ratio (i : I.Agent) (g : I.Good) : Height (3 * D ^ 2) (f.ratio i g) :=
    (((rho i).mul (val i g)).div (kappa g)).mono (by omega)
  have disc (i : I.Agent) (g : I.Good) : Height (3 * D ^ 2) (f.discrepancy i g) := by
    unfold V5Forest.Factors.discrepancy
    split
    · rcases le_total (f.ratio i g) (f.ratio i g)⁻¹ with h | h
      · rw [max_eq_right h]; exact (ratio i g).inv
      · rw [max_eq_left h]; exact ratio i g
    · exact hOne _
  have phi : Height (3 * D ^ 2) f.phi := by
    classical
    unfold V5Forest.Factors.phi
    obtain ⟨q, hq, hEq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty (1 : ℚ)
      ((Finset.univ : Finset (I.Agent × I.Good)).image (fun e => f.discrepancy e.1 e.2))) id
    rw [hEq]
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hOne _
    · obtain ⟨⟨i, g⟩, _, rfl⟩ := Finset.mem_image.mp hq
      exact disc i g
  have sums (i : I.Agent) (S : Finset I.Good) : Height (2 * D ^ 2) (rowSum I i S) := by
    have hs : S.card ≤ I.m := by simpa using S.card_le_univ
    have hprod : L * (S.card + 1) ≤ D ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul hL (show S.card + 1 ≤ D by omega)
    exact (height_sum_nonneg S (I.v i) (fun g _ => ⟨I.nonneg i g, hv i g⟩)).mono (by omega)
  have roots (i : I.Agent) (S : Finset I.Good) : Height (3 * D ^ 2) (decisionRoot f i S) :=
    ((rho i).mul (sums i S)).inv.mono (by omega)
  have ends (i : I.Agent) : Height (3 * D ^ 2) (T i) := by
    obtain ⟨j, S, _, h⟩ := ht i
    rw [h]
    exact roots j S
  have centers (i : I.Agent) : Height (4 * D ^ 2) (center f T i) :=
    ((rho i).mul (ends i)).mono (by omega)
  have ψ : Height (6 * D ^ 2) (psi f) := by
    unfold psi
    rcases le_total (2 : ℚ) (f.phi ^ 2) with h | h
    · rw [max_eq_right h]
      exact (phi.pow 2).mono (by omega)
    · rw [max_eq_left h]
      exact (show Height 1 2 by unfold Height; decide).mono (by have := Nat.one_le_pow 2 D hd; omega)
  have twoD : 2 * I.n ≤ 2 * D ^ 1 := by simpa using Nat.mul_le_mul_left 2 hn
  have floor : Height (12 * D ^ 3) (decisionFloor f) :=
    ((ψ.pow (2 * I.n)).inv).mono (times le_rfl twoD)
  have decision (q : ℚ) (hq : DecisionPrimitive f q) : Height (12 * D ^ 3) q := by
    rcases hq with rfl | rfl | ⟨i, j, g, rfl⟩
    · exact hOne _
    · exact floor
    · exact (((rho j).mul (val j g)).div ((rho i).mul (val i g))).mono (by omega)
  have lows (i : I.Agent) : Height (10 * D ^ 3) (V5Grid.low I.n (center f T i) f.phi) := by
    have hp : Height (6 * D ^ 3) (f.phi ^ (2 * I.n)) :=
      (phi.pow (2 * I.n)).mono (times le_rfl twoD)
    exact ((centers i).div hp).mono (by omega)
  have lev (i : I.Agent) (a : V5Grid.Index I.n) :
      Height (22 * D ^ 4) (V5Grid.level I.n (center f T i) f.phi a) := by
    have ih : I.n + 1 ≤ 1 * D ^ 1 := he.trans d1
    have ha : a.val ≤ 4 * D ^ 2 := by
      have hidx := a.isLt
      have hrad : 2 * V5Grid.radius I.n = 4 * (I.n * (I.n + 1)) := by
        unfold V5Grid.radius V5Grid.exponent; ring
      exact (show a.val ≤ 2 * V5Grid.radius I.n by omega).trans
        (hrad.symm ▸ (by simpa [pow_two] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul hn he)))
    have left : Height (10 * D ^ 4) (V5Grid.low I.n (center f T i) f.phi ^ (I.n + 1)) :=
      ((lows i).pow _).mono (times le_rfl ih)
    have right : Height (12 * D ^ 4) (f.phi ^ a.val) := (phi.pow _).mono (times le_rfl ha)
    exact (left.mul right).mono (by omega)
  have prim (k : V5Grid.Solver.Primitive I) :
      Height (22 * D ^ 4) (V5Grid.Solver.primitiveValue I (center f T) f.phi k) := by
    rcases k with ⟨i, a⟩ | ⟨i, j, g⟩
    · exact lev i a
    · change Height (22 * D ^ 4) (if 0 < V5Grid.gain I i j g then V5Grid.gain I i j g else 1)
      split
      · have h2 : D + D ≤ 2 * D ^ 1 := by simpa [two_mul]
        have hh : Height (2 * D ^ 2) (V5Grid.gain I i j g) :=
          (((val j g).div (val i g)).pow (I.n + 1)).mono (times h2 (he.trans d1))
        exact hh.mono (by have := powers (show 2 ≤ 4 by decide); omega)
      · exact hOne _
  have xBound (i : I.Agent) : Height (12 * D ^ 4) (X i) := by
    obtain ⟨p, hp, hpX⟩ := hx i
    rw [hpX]
    have hh := list_product_height (L := 12 * D ^ 3)
      (p.map (fun a => a.val)) (fun q hq => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        exact decision a.val a.property)
    have hlen := times (show 12 * D ^ 3 ≤ 12 * D ^ 3 from le_rfl) ((hp.trans hn).trans d1)
    exact hh.mono (by simpa only [List.length_map] using hlen)
  have wBound (i : I.Agent) : Height (22 * D ^ 5) (W i) := by
    let v := V5Grid.Solver.primitiveValue I (center f T) f.phi
    have hb (j : I.Agent) : 0 < center f T j := by
      obtain ⟨a, S, hs, hT⟩ := ht j
      have hsum : 0 < rowSum I a S := by
        apply Finset.sum_pos _ (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
        intro g hg
        have hm := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2 hg
        have hval : 0 < I.value a g := by simpa [Instance.positiveGoods] using hm
        exact (Rat.cast_pos (K := ℝ)).mp hval
      unfold center
      rw [hT]
      exact mul_pos (f.rho_pos j) (inv_pos.mpr (mul_pos (f.rho_pos a) hsum))
    have hp : 0 < f.phi := zero_lt_one.trans_le f.one_le_phi
    obtain ⟨p, hlen, hW⟩ := hw i
    have hr (k : V5Grid.Solver.Primitive I) : 0 < v k ∧ Height (22 * D ^ 4) (v k) :=
      ⟨V5Grid.Solver.primitiveValue_pos I _ _ hb hp k, prim k⟩
    have hraw := (V5SolverLimit.rat_path_product_bounds (fun _ : Unit => p) v
      (2 ^ (22 * D ^ 4)) hr ()).2
    simp only [← pow_mul] at hraw
    rw [hW]
    exact (show Height ((22 * D ^ 4) * p.length) (p.map v).prod from hraw).mono
      (times le_rfl ((hlen.trans hn).trans d1))
  have bid (i : I.Agent) (g : I.Good) : Height (26 * D ^ 5) (f.phi * (W i * I.v i g ^ (I.n + 1))) := by
    have hp : Height (1 * D ^ 2) (I.v i g ^ (I.n + 1)) :=
      ((val i g).pow _).mono (times d1 (he.trans d1))
    exact (phi.mul ((wBound i).mul hp)).mono (by omega)
  exact ⟨fun i g => finish ((val i g).mono d1) (by decide) (by decide),
    fun i => finish (a := 1) (e := 2) (by simpa using rho i) (by decide) (by decide),
    fun g => finish (a := 1) (e := 2) (by simpa using kappa g) (by decide) (by decide),
    fun i g => finish (ratio i g) (by decide) (by decide), finish phi (by decide) (by decide),
    fun i S => finish (sums i S) (by decide) (by decide),
    fun i S => finish (roots i S) (by decide) (by decide),
    fun i => finish (ends i) (by decide) (by decide),
    fun i => finish (centers i) (by decide) (by decide), finish ψ (by decide) (by decide),
    finish floor (by decide) (by decide), fun q hq => finish (decision q hq) (by decide) (by decide),
    fun i => finish (xBound i) (by decide) (by decide), fun i => finish (lows i) (by decide) (by decide),
    fun k => finish (prim k) (by decide) (by decide), fun i => finish (wBound i) (by decide) (by decide),
    fun i g => finish (bid i g) (by decide) (by decide)⟩

theorem all_masks {L D : ℕ} (hD : I.n + I.m + L + 1 ≤ D)
    (hv : ∀ i g, Height L (I.v i g)) (T X W : V5Eliminate.Mask I → I.Agent → ℚ)
    (h : ∀ s, let J := V5Eliminate.working I s; let f := V5ForestBuild.factors J;
      ForestPaths f ∧ Roots f (T s) ∧ DecisionReadout f (X s) ∧ GridReadout f (T s) (W s)) :
    ∀ s, Scalars (size D) (V5ForestBuild.factors (V5Eliminate.working I s)) (T s) (X s) (W s) := by
  intro s
  obtain ⟨hf, ht, hx, hw⟩ := h s
  exact per_instance (I := V5Eliminate.working I s) hD (masked_value_height hv s) _ _ _ _ hf ht hx hw

end EF1FPO.V5CeilingSize
