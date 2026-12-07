import BalancedEF1fPO.Proofs.Shared.Hardness.Replication.ExistingCanonicalEntryRunParent

/-!
# The native guarded price loop, on the one entry this consumer needs

The canonical-entry normalizer always sets hz.price.count to one. Its fixed
while program therefore runs exactly one entry step on both accepted and
malformed words. This proof uses the same command and test, and proves only
that required specialization rather than the unused arbitrary-price-count
traversal. The child is the native entry step's all-word counted contract.
-/

set_option autoImplicit false

namespace FEBlueprint.ExistingCanonicalOneEntryParserParent

open FairDivision.FE FairDivision.FE.Hardness
open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RationalArithmeticBounds

abbrev Word := List Bool

def Result (bits : Word) (τ : Env) : Prop :=
  match parseRationalEntryPrefix bits with
  | none => τ.inp = [] ∧ τ.vars "input.remaining" = 0 ∧ τ.vars "input.valid" = 0
  | some (symbols, tail) =>
    Represents "hz.price" [decodeRationalSymbolsDirect symbols] τ ∧
    τ.inp = bitWords tail ∧ τ.vars "input.remaining" = (bitWords tail).length ∧
    τ.vars "input.valid" = 1

structure Children where
  step : Com
  step_spec : ∀ (B : ℕ) (bits : Word), 2 ^ (bits.length + 1) < B → 1 < B →
    Spec B
      (fun σ => Represents "hz.price" (List.replicate 1 0) σ ∧
        σ.vars "vec.i" = 0 ∧ σ.vars "hz.price.count" = 1 ∧
        σ.inp = bitWords bits ∧ σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      step
      (fun σ τ => Result bits τ ∧ τ.vars "vec.i" = 1 ∧
        τ.vars "hz.price.count" = 1 ∧ τ.out = σ.out)
      (250 * bits.length + 300)

def test : Cond := .lt (.var "vec.i") (.var "hz.price.count")

def parser (children : Children) : Com :=
  .seq (.assign "vec.i" (.lit 0)) (.while test children.step)

theorem parser_spec (children : Children) (B : ℕ) (bits : Word)
    (hPower : 2 ^ (bits.length + 1) < B) (hOne : 1 < B) :
    Spec B
      (fun σ => Represents "hz.price" (List.replicate 1 0) σ ∧
        σ.vars "hz.price.count" = 1 ∧ σ.inp = bitWords bits ∧
        σ.vars "input.remaining" = (bitWords bits).length ∧
        σ.vars "input.valid" = 1 ∧ σ.InpBounded B)
      (parser children)
      (fun σ τ => Result bits τ ∧ τ.out = σ.out)
      (250 * bits.length + 312) := by
  intro σ ⟨hRep, hCount, hInput, hRemaining, hValid, hBounded⟩
  let η := σ.setVar "vec.i" 0
  have hAssign : Run B (.assign "vec.i" (.lit 0)) σ η 2 :=
    Run.assign (evalB_lit (by omega))
  have hIndexη : η.vars "vec.i" = 0 := by simp [η]
  have hCountη : η.vars "hz.price.count" = 1 := by simpa [η] using hCount
  have hTrue : test.evalB B η = some true := by
    simpa [test, hIndexη, hCountη] using
      evalB_condLt
        (evalB_var (B := B) (σ := η) (x := "vec.i") (by simp [hIndexη]; omega))
        (evalB_var (B := B) (σ := η) (x := "hz.price.count")
          (by simpa [hCountη] using hOne))
  obtain ⟨τ, hStep, hResult, hIndexτ, hCountτ, hOut⟩ :=
    children.step_spec B bits hPower hOne η
      ⟨by simpa [η, Represents] using hRep, hIndexη, hCountη,
        by simpa [η] using hInput, by simpa [η] using hRemaining,
        by simpa [η] using hValid, hAssign.inpBounded hBounded⟩
  have hFalse : test.evalB B τ = some false := by
    simpa [test, hIndexτ, hCountτ] using
      evalB_condLt
        (evalB_var (B := B) (σ := τ) (x := "vec.i") (by simpa [hIndexτ] using hOne))
        (evalB_var (B := B) (σ := τ) (x := "hz.price.count")
          (by simpa [hCountτ] using hOne))
  have hStop : Run B (.while test children.step) τ τ 4 := by
    simpa [test, Cond.size, Expr.size] using
      (Run.while_false (c := children.step) hFalse)
  obtain ⟨k, hk, hBody⟩ := hStep
  obtain ⟨t, ht, hEnd⟩ := hStop
  have hWhole : Run B (.while test children.step) η τ (250 * bits.length + 310) := by
    refine ⟨1 + test.size + k + t, ?_, .while_true hTrue hBody hEnd⟩
    simp only [test, Cond.size, Expr.size] at *
    omega
  refine ⟨τ, ?_, hResult, ?_⟩
  · exact (hAssign.seq hWhole).mono (by omega)
  · simpa [η] using hOut

/-- Exact same initialized normalizer; pure height is its separate child. -/
def runChildren (children : Children)
    (height : ∀ (bits : Word) (symbols : List (Bool ⊕ Bool)) (tail : Word),
      parseRationalEntryPrefix bits = some (symbols, tail) →
      Height (decodeRationalSymbolsDirect symbols) (2 ^ (bits.length + 1))) :
    ExistingCanonicalEntryRunParent.Children where
  parser := parser children
  parser_spec := parser_spec children
  decoded_height := height

end FEBlueprint.ExistingCanonicalOneEntryParserParent

#print axioms FEBlueprint.ExistingCanonicalOneEntryParserParent.parser_spec
#print axioms FEBlueprint.ExistingCanonicalOneEntryParserParent.runChildren
