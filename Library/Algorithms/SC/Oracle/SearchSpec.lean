import Algorithms.SC.Bit

/-! S7. Implicit short rational systems and a callback that may return a checked output.
The mathematical row family is never part of the wire encoding. -/
noncomputable section

namespace SantaClaus.Oracle

abbrev Point (d : ℕ) := Fin d → ℚ

structure ShortRow (d : ℕ) where
  coeff : Fin d → ℤ
  rhs : ℤ

def ShortRow.value {d : ℕ} (row : ShortRow d) (x : Point d) : ℚ :=
  ∑ i, (row.coeff i : ℚ) * x i

def ShortRow.realValue {d : ℕ} (row : ShortRow d) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (row.coeff i : ℝ) * x i

def ShortRow.Holds {d : ℕ} (row : ShortRow d) (x : Point d) : Prop :=
  row.value x ≤ (row.rhs : ℚ)

def ShortRow.Violated {d : ℕ} (row : ShortRow d) (x : Point d) : Prop :=
  (row.rhs : ℚ) < row.value x

def ShortRow.Bounded {d : ℕ} (row : ShortRow d) (magnitude : ℕ) : Prop :=
  row.rhs.natAbs ≤ magnitude ∧ ∀ i, (row.coeff i).natAbs ≤ magnitude

def boxRow {d : ℕ} (box : ℕ) (i : Fin d) (upper : Bool) : ShortRow d where
  coeff j := if j = i then (if upper then 1 else -1) else 0
  rhs := box

structure ShortSystem (d : ℕ) where
  box : ℕ
  bound : ℕ
  rows : Set (ShortRow d)
  rows_short : ∀ row ∈ rows, ShortRow.Bounded row bound

def ShortSystem.magnitude {d : ℕ} (sys : ShortSystem d) : ℕ :=
  max 1 (max sys.box sys.bound)

def ShortSystem.ValidRow {d : ℕ} (sys : ShortSystem d) (row : ShortRow d) : Prop :=
  row ∈ sys.rows ∨ ∃ (i : Fin d) (upper : Bool), row = boxRow sys.box i upper

def ShortSystem.Feasible {d : ℕ} (sys : ShortSystem d) (x : Point d) : Prop :=
  ∀ row, sys.ValidRow row → row.Holds x

/-- The success branch returns a certified final output, such
as a subtype of valid exchanges; it may occur at any tested point. -/
inductive CutOrOutput {d : ℕ} (sys : ShortSystem d) (Output : Type) (x : Point d) where
  | cut (row : ShortRow d) (valid : sys.ValidRow row) (violated : row.Violated x)
  | output (out : Output)

inductive SearchResult {d : ℕ} (sys : ShortSystem d) (Output : Type) where
  | output (out : Output)
  | infeasible (certificate : ¬ ∃ x, sys.Feasible x)

abbrev Decision {d : ℕ} (sys : ShortSystem d) (Output : Type) :=
  (x : Point d) → CutOrOutput sys Output x

def pointWord {d : ℕ} (x : Point d) : Word :=
  tab (fun i => ratBits (x i))

def rowWord {d : ℕ} (row : ShortRow d) : Word :=
  pack [pointWord (fun i => (row.coeff i : ℚ)), ratBits (row.rhs : ℚ)]

def ShortSystem.publicWord {d : ℕ} (sys : ShortSystem d) : Word :=
  pack [List.replicate d false, natBits sys.box, natBits sys.bound]

def ShortSystem.publicSize {d : ℕ} (sys : ShortSystem d) : ℕ :=
  sys.publicWord.length + 1

def CutOrOutput.word {d : ℕ} {sys : ShortSystem d} {Output : Type} {x : Point d}
    (encode : Output → Word) : CutOrOutput sys Output x → Word
  | .cut row _ _ => pack [[false], rowWord row]
  | .output out => pack [[true], encode out]

def SearchResult.word {d : ℕ} {sys : ShortSystem d} {Output : Type}
    (encode : Output → Word) : SearchResult sys Output → Word
  | .output out => pack [[true], encode out]
  | .infeasible _ => pack [[false]]

theorem ShortSystem.validRow_short {d : ℕ} (sys : ShortSystem d) {row : ShortRow d}
    (h : sys.ValidRow row) : row.Bounded sys.magnitude := by
  rcases h with h | ⟨i, upper, rfl⟩
  · have hbound : sys.bound ≤ sys.magnitude :=
      (le_max_right sys.box sys.bound).trans (le_max_right 1 _)
    obtain ⟨hrhs, hcoeff⟩ := sys.rows_short row h
    exact ⟨hrhs.trans hbound, fun j => (hcoeff j).trans hbound⟩
  · have h₁ : 1 ≤ sys.magnitude := le_max_left 1 _
    refine ⟨?_, fun j => ?_⟩
    · simp only [boxRow, Int.natAbs_natCast, ShortSystem.magnitude]
      exact (le_max_left sys.box sys.bound).trans (le_max_right 1 _)
    · by_cases hij : j = i <;> cases upper <;> simp [boxRow, hij, h₁]

theorem ShortSystem.feasible_box {d : ℕ} {sys : ShortSystem d} {x : Point d}
    (h : sys.Feasible x) (i : Fin d) : |x i| ≤ (sys.box : ℚ) := by
  have hplus := h (boxRow sys.box i true) (Or.inr ⟨i, true, rfl⟩)
  have hminus := h (boxRow sys.box i false) (Or.inr ⟨i, false, rfl⟩)
  simp [ShortRow.Holds, ShortRow.value, boxRow, ite_mul] at hplus hminus
  exact abs_le.mpr ⟨by linarith only [hminus], hplus⟩

-- uses: ShortSystem.validRow_short
theorem ShortSystem.rowWordBound :
    ∃ C k : ℕ, ∀ {d : ℕ} (sys : ShortSystem d) {row : ShortRow d},
      sys.ValidRow row → (rowWord row).length ≤ C * sys.publicSize ^ k := by
  have frameLength (word : Word) : (frame word).length = 2 * word.length + 1 := by
    simp [frame]
    omega
  have packCons (word : Word) (rest : List Word) :
      (pack (word :: rest)).length = 2 * word.length + 1 + (pack rest).length := by
    simp [pack, frameLength]
  have packBound (words : List Word) (cap : ℕ) (h : ∀ w ∈ words, w.length ≤ cap) :
      (pack words).length ≤ words.length * (2 * cap + 1) := by
    induction words with
    | nil => simp [pack]
    | cons w rest ih =>
      rw [packCons]
      have hw := h w (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      simp only [List.length_cons, add_mul, one_mul]
      omega
  refine ⟨60, 2, fun {d} sys {row} hrow => ?_⟩
  let size := sys.publicSize
  have hlen : size = 2 * d + 1 + (2 * (natBits sys.box).length + 1 +
      (2 * (natBits sys.bound).length + 1)) + 1 := by
    simp [size, ShortSystem.publicSize, ShortSystem.publicWord, pack, frameLength]
  have hsize : 1 ≤ size := by omega
  have hd : d ≤ size := by omega
  have hmagnitude : (natBits sys.magnitude).length ≤ size := by
    unfold ShortSystem.magnitude
    rw [max_def, max_def]
    split_ifs <;> first | omega | simpa [natBits] using hsize
  have intBits (x : ℤ) (hx : x.natAbs ≤ sys.magnitude) :
      (ratBits (x : ℚ)).length ≤ 2 * size + 7 := by
    have hx' : (natBits x.natAbs).length ≤ (natBits sys.magnitude).length := by
      simpa only [natBits, Nat.size_eq_bits_len] using Nat.size_le_size hx
    simp [ratBits, pack, frameLength, show (natBits 1).length = 1 by decide]
    omega
  obtain ⟨hrhs, hcoeff⟩ := sys.validRow_short hrow
  have hcoords := packBound (List.ofFn fun i => ratBits (row.coeff i : ℚ)) (2 * size + 7) (by
    rw [List.forall_mem_ofFn_iff]
    exact fun i => intBits _ (hcoeff i))
  have hpoint : (pointWord fun i => (row.coeff i : ℚ)).length ≤ d * (4 * size + 15) := by
    simpa only [pointWord, tab, List.length_ofFn,
      show 2 * (2 * size + 7) + 1 = 4 * size + 15 by omega] using hcoords
  have hlast := intBits _ hrhs
  change (rowWord row).length ≤ 60 * size ^ 2
  simp only [rowWord, packCons, show (pack []).length = 0 from rfl, Nat.add_zero]
  have hmul := Nat.mul_le_mul_right (4 * size + 15) hd
  have hpow : size ≤ size ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) size
  nlinarith only [hsize, hmul, hpoint, hlast, hpow]

end SantaClaus.Oracle
