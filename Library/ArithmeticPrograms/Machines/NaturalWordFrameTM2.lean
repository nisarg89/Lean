import ArithmeticPrograms.RAM.NaturalWordFrameRAM
import ArithmeticPrograms.Machines.PolynomialBaseProgramTM2
import FairDivision.Computation.Optimization.Convexity.PolytimeDomainTransport
import Mathlib.Tactic

/-!
# Finite polynomial machines for fixed literal word frames

Every input cell has at most the input tape's binary length. A fixed expression
therefore has at most a fixed multiple of that length in binary bits, including
all operands of a truncated subtraction. The padded header has fixed extent,
and every valid emitted slice has at most the literal input's word count.
Together these facts discharge every word-width, layout and time premise of
the existing current-RAM to finite-TM2 transport.

Applications supply only a finite description, the mathematical validity of
its intervals, and the identification of its output with their chosen frame.
No preprocessing, arithmetic, machine, output-size or runtime premise remains.

-/

set_option autoImplicit false

namespace FairDivision.Optimization.NaturalWordFrame

open FairDivision.Optimization.FiniteTM2
open FairDivision.Optimization.PolytimeDomainTransport
open Lax759944.BinaryWordEncoding
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Polynomial

/-- A linear bit-width budget. The fixed header index and natural literals
are already charged in `capacity` and the expression weights. -/
noncomputable def exponentPolynomial (plan : Plan) : Polynomial ℕ :=
  C (weight plan + capacity plan + 20) * (X + 1)

noncomputable def instructionPolynomial (plan : Plan) : Polynomial ℕ :=
  C (12 + NaturalWordFrameRAM.slope plan) * (X + 1) +
    C (12 * capacity plan + 10)

noncomputable def wordBase (plan : Plan) (xs : List ℕ) : ℕ :=
  FairDivision.FE.PolynomialBaseProgramTM2.base (exponentPolynomial plan) xs

/-- All numeric obligations, including the length prefix, follow from the
literal input alone. This also covers empty and shorter-than-header records. -/
theorem wordBase_numeric (plan : Plan) (xs : List ℕ) :
    capacity plan < wordBase plan xs ∧
    xs.length < wordBase plan xs ∧
    (∀ u ∈ xs, u < wordBase plan xs) ∧
    (∀ e : Expr, e.weight ≤ weight plan → e.eval xs < wordBase plan xs) := by
  let L := bitSize xs
  let E := (weight plan + capacity plan + 20) * (L + 1)
  have hE : E = (exponentPolynomial plan).eval (bitSize xs) := by
    simp [E, L, exponentPolynomial]
  have hFit (z : ℕ) (hz : Nat.size z ≤ E) : z < wordBase plan xs := by
    apply (Nat.lt_size_self z).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simpa [wordBase, FairDivision.FE.PolynomialBaseProgramTM2.base, ← hE] using hz
  have hLen := Lax759944Proofs.Encoding.length_le_bitSize xs
  have hSizeLen := Lax109476Proofs.RationalSizeBounds.size_le_self xs.length
  have hSizeH := Lax109476Proofs.RationalSizeBounds.size_le_self (capacity plan)
  refine ⟨hFit _ (by dsimp [E]; nlinarith),
    hFit _ (by dsimp [E, L]; nlinarith), ?_, ?_⟩
  · intro u hu
    have h := Lax109476Proofs.WordSolverSize.member_size_le hu
    apply hFit
    dsimp [E, L]
    nlinarith
  · intro e he
    have h := e.eval_size_le xs
    apply hFit
    have hMul := Nat.mul_le_mul_right (L + 1) he
    dsimp [E]
    dsimp [L] at hMul
    nlinarith

theorem programCost_le_instructionPolynomial (plan : Plan) (xs : List ℕ)
    (hValid : Valid xs plan) :
    NaturalWordFrameRAM.programCost plan xs ≤
      (instructionPolynomial plan).eval (bitSize xs) := by
  have hLen := Lax759944Proofs.Encoding.length_le_bitSize xs
  have hWrite := NaturalWordFrameRAM.piecesCost_le xs plan hValid
  have hScale := Nat.mul_le_mul_left (NaturalWordFrameRAM.slope plan)
    (Nat.add_le_add_right hLen 1)
  simp only [NaturalWordFrameRAM.programCost, instructionPolynomial,
    eval_add, eval_mul, eval_C, eval_X, eval_one]
  nlinarith

/-- The physical source-word machine for the complete canonical frame domain. -/
theorem finitePolytime (plan : Plan) :
    FinitePolytime (fun a : Input plan => encode a.val) encode
      (fun a => output plan a.val) := by
  apply FairDivision.FE.PolynomialBaseProgramTM2.finitePolytime_of_spec
    (fun a : Input plan => a.val) id (fun a => output plan a.val)
    (NaturalWordFrameRAM.program plan)
    (fun a => NaturalWordFrameRAM.extent plan a.val)
    (exponentPolynomial plan) (instructionPolynomial plan)
    (fun a => NaturalWordFrameRAM.programCost plan a.val)
  · intro a
    simp only [exponentPolynomial, eval_mul, eval_C, eval_add, eval_X, eval_one]
    positivity
  · intro a
    obtain ⟨hH, hLen, hWords, hExpr⟩ := wordBase_numeric plan a.val
    exact NaturalWordFrameRAM.program_spec _ plan a.val hH hLen hWords hExpr a.property
  · intro a u hu
    obtain ⟨_, hLen, hWords, _⟩ := wordBase_numeric plan a.val
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hLen
    · exact hWords u hu
  · intro a
    exact programCost_le_instructionPolynomial plan a.val a.property

/-- Convenient application interface: the only supplied facts concern the
mathematical frame itself. In particular no machine or resource witness is
hidden in the domain type or requested as a hypothesis. -/
theorem finitePolytime_of_valid {α β : Type}
    (ea : α → List ℕ) (eb : β → List ℕ) (f : α → β) (plan : Plan)
    (hValid : ∀ a, Valid (ea a) plan)
    (hOutput : ∀ a, output plan (ea a) = eb (f a)) :
    FinitePolytime (fun a => encode (ea a)) (fun b => encode (eb b)) f := by
  let lift : α → Input plan := fun a => ⟨ea a, hValid a⟩
  have h := finiteReindex (finitePolytime plan) lift
  exact finiteChangeOutput h (fun a => congrArg encode (hOutput a))

/-- A common context-retention use: copy a prefix whose length is computed
from the fixed syntax and omit the remaining literal source suffix. -/
def prefixPlan (length : Expr) : Plan := [.emitSlice (.literal 0) length]

@[simp] theorem prefixPlan_valid (xs : List ℕ) (length : Expr) :
    Valid xs (prefixPlan length) ↔ length.eval xs ≤ xs.length := by
  simp [prefixPlan, Valid, Piece.Valid, Expr.eval]

@[simp] theorem prefixPlan_output (xs : List ℕ) (length : Expr) :
    output (prefixPlan length) xs = xs.take (length.eval xs) := by
  simp [prefixPlan, output, Piece.output, Expr.eval]

end FairDivision.Optimization.NaturalWordFrame
