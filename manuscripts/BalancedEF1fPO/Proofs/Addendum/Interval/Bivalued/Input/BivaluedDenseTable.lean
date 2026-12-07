import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Compression.BivaluedCostQuery
import BalancedEF1fPO.Proofs.Addendum.Interval.Bivalued.Output.BivaluedSolution

/-! A dimension-sized bit table for all comparisons on arbitrary signed private input scalars. -/
set_option autoImplicit false

namespace FairDivision.FE.MixedManna.Interval.BivaluedDenseTable

open BivaluedCostQuery BivaluedSolution
variable {n m N r : ℕ}

abbrev Query (N r : ℕ) := Fin N × Fin N × Fin N × Fin N × Fin (2*r+1)

def count (N r : ℕ) := N*(N*(N*(N*(2*r+1))))

def index (N r : ℕ) : Query N r ≃ Fin (count N r) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr
    (((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def shift (r : ℕ) (s : Fin (2*r+1)) : ℤ := (s.val : ℤ) - r

def zero (r : ℕ) : Fin (2*r+1) := ⟨r,by omega⟩

def evaluate (v : Fin N → ℚ) (q : Query N r) : Bool :=
  let (a,b,c,d,s) := q
  decide (left (v a) (v b) (v c) (v d) (shift r s) < right (v a) (v b) (v c))

def encode (r : ℕ) (v : Fin N → ℚ) : List Bool :=
  List.ofFn fun i => evaluate v ((index N r).symm i)

def read (bits : List Bool) (q : Query N r) : Bool := (bits[(index N r q).val]?).getD false

def flat (v : Fin n → Fin m → ℚ) (a : Fin (n*m)) : ℚ :=
  v (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2

def rawLT (r : ℕ) (bits : List Bool) (a b : Fin N) : Bool := read bits (a,a,b,b,zero r)

def select (r : ℕ) (bits : List Bool) (hm : 0 < m) (i : Fin n) (top : Bool) : Fin m :=
  let addr (g : Fin m) := finProdFinEquiv (i,g)
  let good (g : Fin m) := (List.finRange m).all fun h =>
    !(if top then rawLT r bits (addr g) (addr h) else rawLT r bits (addr h) (addr g))
  ((List.finRange m).find? good).getD ⟨0,hm⟩

def strict (bits : List Bool) (hm : 0 < m) (i j : Fin n) (s : Fin (2*r+1)) : Bool :=
  let a (u : Fin n) (top : Bool) := finProdFinEquiv (u, select r bits hm u top)
  read bits (a i false, a i true, a j false, a j true, s)

def weak (bits : List Bool) (hm : 0 < m) (i j : Fin n) (s : Fin (2*r+1)) : Bool :=
  !(strict bits hm j i s.rev)

theorem code_size (v : Fin N → ℚ) : (encode r v).length = N^4*(2*r+1) := by
  simp only [encode, List.length_ofFn, count]
  ring

theorem read_encode (v : Fin N → ℚ) (q : Query N r) : read (encode r v) q = evaluate v q := by
  simp [read, encode]

theorem raw_order (v : Fin N → ℚ) (a b : Fin N) : rawLT r (encode r v) a b = decide (v a < v b) := by
  simp [rawLT, read_encode, evaluate, zero, shift, left, right, effectiveGap]

theorem selected_values (v : Fin n → Fin m → ℚ) (hm : 0 < m) (i : Fin n) :
    v i (select r (encode r (flat v)) hm i false) = rowLow v i ∧
    v i (select r (encode r (flat v)) hm i true) = rowHigh v i := by
  let bits := encode r (flat v)
  let addr (g : Fin m) := finProdFinEquiv (i,g)
  let good (top : Bool) (g : Fin m) := (List.finRange m).all fun h =>
    !(if top then rawLT r bits (addr g) (addr h) else rawLT r bits (addr h) (addr g))
  have condition (top : Bool) (g : Fin m) : good top g = true ↔
      if top then ∀ h, v i h ≤ v i g else ∀ h, v i g ≤ v i h := by
    cases top <;> simp [good, bits, addr, raw_order, flat, not_lt]
  have selected (top : Bool) (z : Fin m) (hz : good top z = true) :
      good top (select r bits hm i top) = true := by
    change good top (((List.finRange m).find? (good top)).getD ⟨0,hm⟩) = true
    generalize hx : (List.finRange m).find? (good top) = picked
    cases picked with
    | none => exact False.elim ((List.find?_eq_none.mp hx) z (List.mem_finRange z) hz)
    | some a => exact List.find?_some hx
  let S := rowEntries v i
  have mem (g : Fin m) : v i g ∈ S := Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
  have ne : S.Nonempty := ⟨_,mem ⟨0,hm⟩⟩
  obtain ⟨z,_,lo⟩ := Finset.mem_image.mp (show S.min' ne ∈ rowEntries v i from S.min'_mem ne)
  obtain ⟨w,_,hi⟩ := Finset.mem_image.mp (show S.max' ne ∈ rowEntries v i from S.max'_mem ne)
  have low (h : Fin m) : v i z ≤ v i h := lo ▸ S.min'_le _ (mem h)
  have high (h : Fin m) : v i h ≤ v i w := hi ▸ S.le_max' _ (mem h)
  have chosenL := (condition false _).mp (selected false z ((condition false z).mpr low))
  have chosenH := (condition true _).mp (selected true w ((condition true w).mpr high))
  change v i (select r bits hm i false) = rowLow v i ∧ v i (select r bits hm i true) = rowHigh v i
  rw [show rowLow v i = S.min' ne from dite_eq_left ne, ← lo,
    show rowHigh v i = S.max' ne from dite_eq_left ne, ← hi]
  exact ⟨le_antisymm (chosenL z) (low _), le_antisymm (high _) (chosenH w)⟩

theorem threshold_flags (v : Fin n → Fin m → ℚ) (hm : 0 < m) (i j : Fin n) (s : Fin (2*r+1)) :
    let bits := encode r (flat v)
    let t (u : Fin n) := rowLow v u / gap v u
    strict bits hm i j s = decide (t i + (shift r s : ℚ) < t j) ∧
    weak bits hm i j s = decide (t i + (shift r s : ℚ) ≤ t j) := by
  let bits := encode r (flat v)
  let t (u : Fin n) := rowLow v u / gap v u
  have strictEq (i j : Fin n) (s : Fin (2*r+1)) :
      strict bits hm i j s = decide (t i + (shift r s : ℚ) < t j) := by
    simp only [strict, bits, read_encode, evaluate, flat, Equiv.symm_apply_apply]
    rw [(selected_values (r:=r) v hm i).1, (selected_values (r:=r) v hm i).2,
      (selected_values (r:=r) v hm j).1, (selected_values (r:=r) v hm j).2]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (comparison (rowLow v i) (rowHigh v i) (rowLow v j) (rowHigh v j) (shift r s)).2
  change strict bits hm i j s = _ ∧ weak bits hm i j s = _
  refine ⟨strictEq i j s, ?_⟩
  change (!(strict bits hm j i s.rev)) = decide (t i + (shift r s : ℚ) ≤ t j)
  rw [strictEq]
  have opposite : shift r s.rev = -shift r s := by
    simp only [shift, Fin.rev]
    omega
  rw [opposite, Int.cast_neg]
  by_cases h : t i + (shift r s : ℚ) ≤ t j
  · have h' : ¬t j + -(shift r s : ℚ) < t i := by linarith
    simp [h,h']
  · have h' : t j + -(shift r s : ℚ) < t i := by linarith
    simp [h,h']

end FairDivision.FE.MixedManna.Interval.BivaluedDenseTable
