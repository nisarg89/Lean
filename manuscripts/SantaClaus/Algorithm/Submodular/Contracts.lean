import FairDivision.SC.AdditiveOracle
import Algorithms.SC.Oracle.Dialogue
import Algorithms.SC.Output
import SantaClaus.Algorithm.Parameters

/-! Value-only public input, exact replies, and the four clauses of revised Theorem 1. -/
noncomputable section
open scoped Classical
namespace SantaClaus.Submodular

/-- A packet has one framed agent index and one framed bit mask of length `m`. -/
def valuePacket {n m : ℕ} (i : Fin n) (S : Finset (Fin m)) : Word :=
  pack [natBits i.val, List.ofFn (fun g : Fin m => decide (g ∈ S))]

def valueOracle (I : SMInst) : WordOracle := fun w =>
  if h : ∃ p : Fin I.n × Finset (Fin I.m), valuePacket p.1 p.2 = w then
    let p := Classical.choose h
    some (ratBits (I.v p.1 p.2))
  else none

-- uses: pack_injective natBits_injective
theorem valuePacket_injective (n m : ℕ) :
    Function.Injective (fun p : Fin n × Finset (Fin m) => valuePacket p.1 p.2) := by
  rintro ⟨i, S⟩ ⟨j, T⟩ h
  have hfields := pack_injective h
  simp only [List.cons.injEq, and_true] at hfields
  have hi : i = j := Fin.ext (natBits_injective hfields.1)
  have hmask := List.ofFn_injective hfields.2
  exact Prod.ext hi (Finset.ext (fun g => decide_eq_decide.mp (congrFun hmask g)))

-- uses: valuePacket_injective
theorem valueOracle_reply (I : SMInst) (i : Fin I.n) (S : Finset (Fin I.m)) :
    valueOracle I (valuePacket i S) = some (ratBits (I.v i S)) := by
  unfold valueOracle
  split
  · rename_i h
    have hp : Classical.choose h = (i,S) :=
      valuePacket_injective I.n I.m (Classical.choose_spec h)
    simp [hp]
  · rename_i h
    exact (h ⟨(i,S), rfl⟩).elim

inductive Mode where
  | depth (b : ℕ)
  | automatic
  deriving DecidableEq

def Mode.fields : Mode → List Word
  | .depth b => [[true], natBits b]
  | .automatic => [[false]]

/-- Public input contains dimensions and the mode only. -/
def publicInput (n m : ℕ) (mode : Mode) : Word :=
  pack ([natBits n, natBits m] ++ mode.fields)

def tableInput (I : Inst) (mode : Mode) : Word :=
  pack ([encode I] ++ mode.fields)

def OracleApprox (P : OracleProgram) (I : SMInst) (input : Word) (F Q T : ℝ) : Prop :=
  ∃ (a : SMAlloc I) (q : ℕ), (q : ℝ) ≤ Q ∧
    OracleRuns P (valueOracle I) input (smOut I a) q T ∧
    (smOpt I : ℝ) ≤ F * (smScore I a : ℝ)

inductive Clause where
  | uniform (b : ℕ)
  | fixed (ε : ℝ)
  | quasi

def Clause.valid : Clause → Prop
  | .uniform b => 1 ≤ b
  | .fixed ε => 0 < ε ∧ ε ≤ 1
  | .quasi => True

def Clause.mode : Clause → Mode
  | .uniform b => .depth b
  | .fixed ε => .depth ⌈1 / ε⌉₊
  | .quasi => .automatic

def Clause.factor (C n : ℕ) : Clause → ℝ
  | .uniform b => (C : ℝ) * ((n : ℝ) ^ (1 / (b : ℝ)) + lg n ^ 3)
  | .fixed ε => (C : ℝ) * (1 / ε) ^ 3 * (n : ℝ) ^ ε
  | .quasi => (C : ℝ) * lg (2 * (n : ℝ)) ^ 3

def Clause.exponent (C n : ℕ) : Clause → ℝ
  | .uniform b => (C : ℝ) * b
  | .fixed ε => (C : ℝ) / ε
  | .quasi => (C : ℝ) * lg (2 * (n : ℝ)) / max 1 (lg (lg (2 * (n : ℝ))))

def Clause.bound (C d n s : ℕ) (c : Clause) : ℝ :=
  (C : ℝ) * (n : ℝ) ^ c.exponent C n * ((s : ℝ) + 1) ^ d

def Clause.oracleGuarantee (c : Clause) (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ I : SMInst, OracleApprox P I (publicInput I.n I.m c.mode) (c.factor C I.n)
    (c.bound C d I.n I.m) (c.bound C d I.n (I.m + I.B))

def Uniform (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ b : ℕ, 1 ≤ b → (Clause.uniform b).oracleGuarantee P C d

def Fixed (P : OracleProgram) (C d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (Clause.fixed ε).oracleGuarantee P C d

def Quasi (P : OracleProgram) (C d : ℕ) : Prop :=
  Clause.quasi.oracleGuarantee P C d

/-- On each additive instance both computations produce the same allocation word. -/
def TableSimulation (P : OracleProgram) (M : Machine) (C d : ℕ) : Prop :=
  ∀ (I : Inst) (c : Clause), c.valid →
    ∃ (a : Alloc I) (q : ℕ),
      (q : ℝ) ≤ c.bound C d I.n I.m ∧
      OracleRuns P (valueOracle (ofAdditive I)) (publicInput I.n I.m c.mode) (out I a) q
        (c.bound C d I.n (I.m + (ofAdditive I).B)) ∧
      Runs M (tableInput I c.mode) (out I a) (c.bound C d I.n (bits I)) ∧
      (opt I : ℝ) ≤ c.factor C I.n * (score I a : ℝ)

end SantaClaus.Submodular
