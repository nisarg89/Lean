import EF1FPO.StronglyPolynomial.Preparation
import EF1FPO.StronglyPolynomial.CeilingSize
import EF1FPO.StronglyPolynomial.RowRAM
import EF1FPO.StronglyPolynomial.RowsRAMSpec
import EF1FPO.StronglyPolynomial.OwnerOutputRAM

/-! Global native scalar envelope adapter. -/
set_option autoImplicit false
open OAI.Optimization.LinearProgramming RAM RAM.Callable EF1FPO.V5RamSize
open scoped BigOperators

namespace EF1FPO.V5ScalarEnvelope

abbrev Table := V5Preparation.Table
abbrev Safe (B : ℕ) (s : Memory ℚ) := s.AllData (fun q => RAM.ratBits q ≤ B)

noncomputable def Q : Polynomial ℕ :=
  Polynomial.C 128 * (Polynomial.C 20 * Polynomial.X ^ 3) ^ 5 +
    Polynomial.C 32 * Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 2 +
    Polynomial.X + Polynomial.C 3

noncomputable def withStages (trial intermediate : Polynomial ℕ) : Polynomial ℕ := Q + trial + intermediate

def inputBits {n m : ℕ} (a b : Table n m) : ℕ := RAM.totalBits (V5RamBridge.input a b)
def inputSize {n m : ℕ} (a b : Table n m) : ℕ := n + m + inputBits a b + 1

def width {n m : ℕ} (P : Polynomial ℕ) (a b : Table n m) : ℕ := P.eval (inputSize a b)
def ceilingDim (N : ℕ) : ℕ := 20 * N ^ 3

theorem input_components {n m : ℕ} (a b : Table n m) :
    (∀ i g, a i g ≤ 2 ^ inputBits a b) ∧ ∀ i g, b i g ≤ 2 ^ inputBits a b := by
  have hc {q : ℚ} (hq : q ∈ V5RamBridge.input a b) : Height (inputBits a b) q :=
    height_of_ratBits (ratBits_le_totalBits hq)
  constructor
  · intro i g
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using (hc (rowMajor_mem a b i g).1).1
  · intro i g
    simpa only [Rat.num_natCast, Int.natAbs_natCast] using (hc (rowMajor_mem a b i g).2).1

theorem eval_Q (N : ℕ) : Q.eval N = V5CeilingSize.size (ceilingDim N) + 32 * N ^ 3 +
    4 * N ^ 2 + N + 3 := by
  simp [Q, V5CeilingSize.size, ceilingDim]

theorem scalar_domination {n m : ℕ} (a b : Table n m) :
    let N := inputSize a b
    let W := width Q a b
    3 ≤ W ∧ inputBits a b ≤ W ∧ 3 + 2 * (inputBits a b * (m + 2)) ≤ W ∧
      3 + 2 * (16 * N ^ 3) ≤ W ∧ V5CeilingSize.size (ceilingDim N) ≤ W := by
  let N := inputSize a b
  let L := inputBits a b
  have hN : N = n + m + L + 1 := rfl
  have hrow : L * (m + 2) ≤ 2 * N ^ 2 := by
    calc
      _ ≤ N * (2 * N) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  change 3 ≤ Q.eval N ∧ L ≤ Q.eval N ∧ 3 + 2 * (L * (m + 2)) ≤ Q.eval N ∧
    3 + 2 * (16 * N ^ 3) ≤ Q.eval N ∧ V5CeilingSize.size (ceilingDim N) ≤ Q.eval N
  rw [eval_Q]
  omega

theorem prepared_height {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    (P : Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation) :
    (∀ i g, Height (V5Preparation.preparedBits n m (inputBits a b)) (P.prepared.v i g)) ∧
      V5Preparation.preparedBits n m (inputBits a b) ≤ 16 * (inputSize a b) ^ 3 ∧
      P.prepared.n + P.prepared.m + V5Preparation.preparedBits n m (inputBits a b) + 1 ≤
        ceilingDim (inputSize a b) := by
  obtain ⟨ha, hb⟩ := input_components a b
  let N := inputSize a b
  let L := inputBits a b
  have hN : N = n + m + L + 1 := rfl
  have hnpos : 0 < N := by omega
  have hm : n * m ≤ N ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul (show n ≤ N by omega) (show m ≤ N by omega)
  have hr : V5Preparation.rowBits m L ≤ N ^ 2 := by
    unfold V5Preparation.rowBits
    simpa only [pow_two] using Nat.mul_le_mul (show L ≤ N by omega) (show m + 1 ≤ N by omega)
  have hrc : V5Preparation.rowBits m L * (n + 1) ≤ N ^ 3 := by
    simpa only [show N ^ 3 = N ^ 2 * N from pow_succ N 2] using
      Nat.mul_le_mul hr (show n + 1 ≤ N by omega)
  have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hnpos
  have h13 : N ≤ N ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hnpos (show 1 ≤ 3 by decide)
  have h23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hnpos (by decide)
  have hPbits : V5Preparation.preparedBits n m L ≤ 16 * N ^ 3 := by
    unfold V5Preparation.preparedBits V5Preparation.deltaBits
    omega
  refine ⟨fun i g => V5Preparation.prepared_height P hP L ha hb i g, hPbits, ?_⟩
  have hk : P.keptCount ≤ m := V5Preparation.keptCount_le P hP
  change n + (P.keptCount + n) + V5Preparation.preparedBits n m L + 1 ≤ 20 * N ^ 3
  omega

theorem scalars_weaken {I : Instance} {f : V5Forest.Factors I} {T X W : I.Agent → ℚ} {B C : ℕ}
    (h : V5CeilingSize.Scalars B f T X W) (hle : B ≤ C) : V5CeilingSize.Scalars C f T X W := by
  exact ⟨fun i g => (h.values i g).trans hle, fun i => (h.rho i).trans hle,
    fun g => (h.kappa g).trans hle, fun i g => (h.ratio i g).trans hle, h.phi.trans hle,
    fun i S => (h.sums i S).trans hle, fun i S => (h.roots i S).trans hle,
    fun i => (h.endpoints i).trans hle, fun i => (h.center i).trans hle,
    h.psi.trans hle, h.floor.trans hle, fun q hq => (h.ordinaryLeaves q hq).trans hle,
    fun i => (h.ordinaryReadout i).trans hle, fun i => (h.gridLow i).trans hle,
    fun k => (h.gridLeaves k).trans hle, fun i => (h.gridReadout i).trans hle,
    fun i g => (h.scanBids i g).trans hle⟩

theorem ceiling_scalars {n m : ℕ} {hn : 0 < n} {a b : Table n m}
    (P : Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation)
    (T X W : V5Eliminate.Mask P.prepared → P.prepared.Agent → ℚ)
    (h : ∀ s, let J := V5Eliminate.working P.prepared s; let f := V5ForestBuild.factors J;
      V5CeilingSize.ForestPaths f ∧ V5CeilingSize.Roots f (T s) ∧
        V5CeilingSize.DecisionReadout f (X s) ∧ V5CeilingSize.GridReadout f (T s) (W s)) :
    ∀ s, V5CeilingSize.Scalars (width Q a b) (V5ForestBuild.factors (V5Eliminate.working P.prepared s))
      (T s) (X s) (W s) := by
  obtain ⟨hv, _, hd⟩ := prepared_height P hP
  intro s
  exact scalars_weaken (V5CeilingSize.all_masks hd hv T X W h s) (scalar_domination a b).2.2.2.2

theorem allData_weaken {s : Memory ℚ} {B C : ℕ} (h : Safe B s) (hle : B ≤ C) : Safe C s :=
  fun j => (h j).trans hle

theorem run_weaken {f : Fragment} {s t : Memory ℚ} {k B C : ℕ}
    (h : f.Run (fun q => RAM.ratBits q ≤ B) s k t) (hle : B ≤ C) :
    f.Run (fun q => RAM.ratBits q ≤ C) s k t := by
  intro prog pc code
  obtain ⟨r, hr, run⟩ := h prog pc code
  obtain ⟨tr, htr, hend, hsafe⟩ := run.to_trace
  refine ⟨r, hr, hend ▸ ?_⟩
  exact Execution.of_trace htr (fun i j => (hsafe i j).trans hle)

theorem initial_safe {n m : ℕ} (a b : Table n m) :
    Safe (width Q a b) (V5RamBridge.initial n m (V5RamBridge.input a b)) := by
  obtain ⟨hzero, hin, _⟩ := scalar_domination a b
  have hraw := V5RamBridge.initial_scalarBound n m (V5RamBridge.input a b) hzero hin
  intro j
  by_cases hj : j % 2 = 0
  · rw [show j = 2 * (j / 2) by omega, V5RamBridge.initial, Odd.data_even]
    exact (show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans hzero
  · rw [show j = Odd.slot (j / 2) by unfold Odd.slot; omega, V5RamBridge.initial, Odd.data_slot]
    exact hraw _

theorem row_safety {cols stride B L : ℕ} (s : Memory ℚ) (num den : Fin cols → ℕ)
    (hs : Safe B s) (hB : 3 + 2 * (L * (cols + 2)) ≤ B) (hp : ∀ j, 0 < den j)
    (hn : ∀ j, num j ≤ 2 ^ L) (hd : ∀ j, den j ≤ 2 ^ L)
    (hnum : ∀ j : Fin cols, V5RowRAM.num stride s j.val = (num j : ℚ))
    (hden : ∀ j : Fin cols, V5RowRAM.den stride s j.val = (den j : ℚ)) :
    V5RowRAM.ScalarSafety (fun q => RAM.ratBits q ≤ B) stride s cols := by
  have hnat (k : ℕ) (h : k ≤ 2 ^ L) : Height L (k : ℚ) := by
    simpa only [Height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast] using
      And.intro h (Nat.one_le_pow L 2 (by decide))
  have pref (j : ℕ) (hj : j ≤ cols) : Height (L * j) (V5RowRAM.product stride s j) := by
    have h := height_prod (Finset.range j) (V5RowRAM.den stride s) (L := L) (fun k hk => by
      let g : Fin cols := ⟨k, (Finset.mem_range.mp hk).trans_le hj⟩
      rw [hden g]
      exact hnat _ (hd g))
    simpa only [Finset.card_range, V5RowRAM.product] using h
  have quot (j : Fin cols) : Height (L * cols + L)
      (V5RowRAM.product stride s cols / V5RowRAM.den stride s j.val) := by
    rw [hden j]
    exact (pref cols le_rfl).div (hnat _ (hd j))
  have finish {H : ℕ} {q : ℚ} (h : Height H q) (hH : H ≤ L * (cols + 2)) :
      RAM.ratBits q ≤ B := (h.mono hH).ratBits.trans hB
  refine ⟨hs, fun j hj => finish (pref j hj) (Nat.mul_le_mul_left _ (by omega)), ?_, ?_, ?_⟩
  · intro j hj
    rw [hden ⟨j, hj⟩]
    exact_mod_cast (hp ⟨j, hj⟩).ne'
  · intro j hj
    exact finish (quot ⟨j, hj⟩) (by rw [Nat.mul_add]; omega)
  · intro j hj
    let g : Fin cols := ⟨j, hj⟩
    unfold V5RowRAM.value
    rw [hnum g]
    exact finish ((hnat _ (hn g)).mul (quot g)) (by rw [Nat.mul_add]; omega)

theorem rows_safety {n m B : ℕ} (a b : Table n m) (s : Memory ℚ) (hs : Safe B s)
    (hQ : width Q a b ≤ B) (hb : ∀ i g, 0 < b i g)
    (hnum : ∀ (i : Fin n) (g : Fin m),
      V5RowRAM.num 4 (V5RowsRAM.sourceView s m i.val) g.val = (a i g : ℚ))
    (hden : ∀ (i : Fin n) (g : Fin m),
      V5RowRAM.den 4 (V5RowsRAM.sourceView s m i.val) g.val = (b i g : ℚ)) :
    V5RowsRAM.ScalarSafety (fun q => RAM.ratBits q ≤ B) s n m := by
  obtain ⟨ha, hd⟩ := input_components a b
  refine ⟨hs, fun i hi => ?_⟩
  let r : Fin n := ⟨i, hi⟩
  exact row_safety (V5RowsRAM.sourceView s m i) (a r) (b r) hs
    ((scalar_domination a b).2.2.1.trans hQ) (hb r) (ha r) (hd r) (hnum r) (hden r)

theorem row_run {cols stride B L : ℕ} (s : Memory ℚ) (num den : Fin cols → ℕ)
    (layout : V5RowRAM.Layout stride s cols)
    (hs : Safe B s) (hB : 3 + 2 * (L * (cols + 2)) ≤ B) (hp : ∀ j, 0 < den j)
    (hn : ∀ j, num j ≤ 2 ^ L) (hd : ∀ j, den j ≤ 2 ^ L)
    (hnum : ∀ j : Fin cols, V5RowRAM.num stride s j.val = (num j : ℚ))
    (hden : ∀ j : Fin cols, V5RowRAM.den stride s j.val = (den j : ℚ)) :
    ∃ t, (V5RowRAM.fragment stride).Run (fun q => RAM.ratBits q ≤ B) s
      (V5RowRAM.cost stride cols) t ∧ V5RowRAM.ScaleAt (fun q => RAM.ratBits q ≤ B) stride s cols cols t := by
  exact V5RowRAM.row_correct layout (row_safety s num den hs hB hp hn hd hnum hden)

def RowsCorrect : Prop :=
  ∀ {n m B : ℕ} {s : Memory ℚ}, V5RowsRAM.Entry s n m →
    V5RowsRAM.ScalarSafety (fun q => RAM.ratBits q ≤ B) s n m →
    ∃ t, V5RowsRAM.fragment.Run (fun q => RAM.ratBits q ≤ B) s (V5RowsRAM.cost n m) t ∧
      V5RowsRAM.RowsAt (fun q => RAM.ratBits q ≤ B) s n m n t

theorem rows_run (correct : RowsCorrect) {n m B : ℕ} (a b : Table n m) (s : Memory ℚ)
    (hs : Safe B s) (hQ : width Q a b ≤ B) (entry : V5RowsRAM.Entry s n m)
    (hb : ∀ i g, 0 < b i g)
    (hnum : ∀ (i : Fin n) (g : Fin m),
      V5RowRAM.num 4 (V5RowsRAM.sourceView s m i.val) g.val = (a i g : ℚ))
    (hden : ∀ (i : Fin n) (g : Fin m),
      V5RowRAM.den 4 (V5RowsRAM.sourceView s m i.val) g.val = (b i g : ℚ)) :
    ∃ t, V5RowsRAM.fragment.Run (fun q => RAM.ratBits q ≤ B) s (V5RowsRAM.cost n m) t ∧
      V5RowsRAM.RowsAt (fun q => RAM.ratBits q ≤ B) s n m n t := by
  exact correct entry (rows_safety a b s hs hQ hb hnum hden)

theorem owner_width {n m : ℕ} (a b : Table n m) (o : Fin n) :
    RAM.ratBits (o.val : ℚ) ≤ width Q a b := by
  let N := inputSize a b
  have hN : N = n + m + inputBits a b + 1 := rfl
  have hpos : 0 < N := by omega
  have hv : o.val ≤ N := o.isLt.le.trans (by omega)
  have hb : Height N (o.val : ℚ) := by
    simpa only [Height, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast] using
      And.intro (hv.trans Nat.lt_two_pow_self.le) (Nat.one_le_pow N 2 (by decide))
  have hpow : N ≤ N ^ 2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1 ≤ 2 by decide)
  have hbits := hb.ratBits
  change RAM.ratBits (o.val : ℚ) ≤ Q.eval N
  rw [eval_Q]
  omega

theorem owner_run {n m B : ℕ} (a b : Table n m) (layout : V5OwnerOutputRAM.Layout) (stride : ℕ)
    (s : Memory ℚ) (A : Fin m → Fin n) (h : Safe B s) (hB : B ≤ width Q a b)
    (dim : s.index layout.dim = m) (separated : m ≤ s.index layout.base)
    (src : V5OwnerOutputRAM.buffered layout stride s A) :
    ∃ t, (V5OwnerOutputRAM.fragment layout stride).Run (fun q => RAM.ratBits q ≤ width Q a b)
      s (RAM.polyBound (stride + 6) 1 (n + m)) t ∧ ∀ g, t.data g.val = ((A g).val : ℚ) := by
  obtain ⟨t, ht, hown, _, _⟩ := V5OwnerOutputRAM.run_owners layout stride s _
    (allData_weaken h hB) dim separated A src
  exact ⟨t, ht, hown⟩

theorem withStages_domination {n m : ℕ} (a b : Table n m) (trial intermediate : Polynomial ℕ) :
    width Q a b ≤ width (withStages trial intermediate) a b ∧
      width trial a b ≤ width (withStages trial intermediate) a b ∧
      width intermediate a b ≤ width (withStages trial intermediate) a b := by
  simp only [withStages, width, Polynomial.eval_add]
  omega

theorem lift_stages {n m : ℕ} (a b : Table n m) (trial intermediate : Polynomial ℕ)
    {f g : Fragment} {s t u : Memory ℚ} {k l BT BI : ℕ}
    (ht : f.Run (fun q => RAM.ratBits q ≤ BT) s k t) (hBT : BT ≤ width trial a b)
    (hi : g.Run (fun q => RAM.ratBits q ≤ BI) t l u) (hBI : BI ≤ width intermediate a b) :
    (f.seq g).Run (fun q => RAM.ratBits q ≤ width (withStages trial intermediate) a b) s (k + l) u := by
  obtain ⟨_, hT, hI⟩ := withStages_domination a b trial intermediate
  exact (run_weaken ht (hBT.trans hT)).seq (run_weaken hi (hBI.trans hI))

end EF1FPO.V5ScalarEnvelope
