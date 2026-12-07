import Algorithms.Complexity.WordPrograms.HardnessNatHeaderBinaryStepRAM
import Algorithms.Complexity.Kuhn.Combinatorics.SpernerKuhnCellWordDecode
import Lax109476Proofs.RamFrame
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Fixed-width little-endian fields for Kuhn words

The zero-safe low-bit arithmetic step is reused unchanged from the existing
natural header writer. A counted loop continues for the requested width,
including after the remaining quotient is zero; padding is therefore an
actual sequence of output instructions. The bit identity is Mathlib's
`Nat.testBit_add_one`, and the output agrees with the existing BitVec codec.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnFixedWidthBitsRAM

open FairDivision.FE Hardness Hardness.LiteralBitEmitterRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamFrame

def bits (v : ℕ) : ℕ → List Bool
  | 0 => []
  | w + 1 => v.bodd :: bits (v / 2) w

@[simp] theorem bits_length (v w : ℕ) : (bits v w).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [bits, ih]

/-- Exact match to the existing low-order-first BitVec field convention. -/
theorem bits_eq_ofFn (v w : ℕ) : bits v w = List.ofFn (fun i : Fin w => v.testBit i.val) := by
  induction w generalizing v with
  | zero => simp [bits]
  | succ w ih =>
      rw [bits, List.ofFn_succ, ih]
      refine congrArg (List.cons v.bodd) ?_
      apply congrArg List.ofFn
      funext i
      exact (Nat.testBit_add_one v i.val).symm

theorem bits_eq_bitVec (v w : ℕ) :
    bits v w = List.ofFn (fun i : Fin w => (BitVec.ofNat w v).getLsb i) := by
  rw [bits_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  change v.testBit i.val = (BitVec.ofNat w v).getLsbD i.val
  simpa only [i.isLt, decide_true, Bool.true_and] using
    (BitVec.getLsbD_ofNat w v i.val).symm

def step : Com :=
  .seq NatHeaderBinaryStepRAM.emitBinaryStep
    (.assign "fixed.i" (.add (.var "fixed.i") (.lit 1)))

def program : Com :=
  .seq (.assign "fixed.i" (.lit 0))
    (.while (.lt (.var "fixed.i") (.var "fixed.width")) step)

def Invariant (v w : ℕ) (O : List ℕ) (σ : Env) : Prop :=
  σ.vars "fixed.width" = w ∧ σ.vars "fixed.i" ≤ w ∧
    ∃ «prefix», bits v w = «prefix» ++ bits (σ.vars "hdr.v") (w - σ.vars "fixed.i") ∧
      «prefix».length = σ.vars "fixed.i" ∧ σ.vars "hdr.v" ≤ v ∧
      σ.out = O ++ bitWords «prefix»

theorem step_spec (v w B : ℕ) (O : List ℕ) (hB : 2 < B) (hv : v < B) (hw : w < B) :
    Spec B (fun σ => Invariant v w O σ ∧ σ.vars "fixed.i" < w)
      step (fun σ τ => Invariant v w O τ ∧ τ.vars "fixed.i" = σ.vars "fixed.i" + 1)
      18 := by
  intro σ ⟨⟨hwidth, hi, «prefix», hbits, hlen, hvalue, hout⟩, hlt⟩
  let x := σ.vars "hdr.v"
  have hx : x < B := hvalue.trans_lt hv
  obtain ⟨ρ, hr, hhalf, houtρ⟩ := NatHeaderBinaryStepRAM.emitBinaryStep_spec B x hB hx σ rfl
  have hiρ : ρ.vars "fixed.i" = σ.vars "fixed.i" := hr.frame_var _ (by decide)
  let τ := ρ.setVar "fixed.i" (σ.vars "fixed.i" + 1)
  have hnextB : ρ.vars "fixed.i" + 1 < B := by omega
  have hincExpr : (Expr.add (.var "fixed.i") (.lit 1)).evalB B ρ =
      some (σ.vars "fixed.i" + 1) := by
    simpa only [Expr.add, Bop.apply_add, hiρ] using
      (evalB_bin (op := .add)
        (evalB_var (B := B) (σ := ρ) (x := "fixed.i") (by omega))
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hnextB))
  have hinc : Run B (.assign "fixed.i" (.add (.var "fixed.i") (.lit 1))) ρ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hincExpr
  have hdecomp : bits v w = («prefix» ++ [x.bodd]) ++
      bits (x / 2) (w - (σ.vars "fixed.i" + 1)) := by
    have hremaining : w - σ.vars "fixed.i" = (w - (σ.vars "fixed.i" + 1)) + 1 := by omega
    rw [hbits, hremaining, bits]
    simp [x, List.append_assoc]
  have hbit : x - 2 * (x / 2) = bitWord x.bodd :=
    lowBitWord_eq_remainder x
  refine ⟨τ, by simpa [step] using hr.seq hinc, ?_, by simp [τ]⟩
  refine ⟨(hinc.frame_var _ (by decide)).trans ((hr.frame_var _ (by decide)).trans hwidth),
    by simp [τ]; omega, «prefix» ++ [x.bodd], ?_, ?_, ?_, ?_⟩
  · simpa [τ, hhalf] using hdecomp
  · simp [hlen, τ]
  · simpa [τ, hhalf] using (Nat.div_le_self x 2).trans hvalue
  · rw [hinc.out_eq (by decide), houtρ, hout, hbit]
    simp [bitWords, List.append_assoc]

/-- Exactly w physical bits, including all leading zero padding. -/
theorem program_spec (v w B : ℕ) (hB : 2 < B) (hv : v < B) (hw : w < B) :
    Spec B (fun σ => σ.vars "hdr.v" = v ∧ σ.vars "fixed.width" = w)
      program
      (fun σ τ => τ.out = σ.out ++ bitWords (bits v w) ∧
        τ.vars "fixed.width" = w ∧ τ.arrs = σ.arrs ∧ τ.inp = σ.inp)
      (22 * w + 6) := by
  intro σ ⟨hvalue, hwidth⟩
  let I := Invariant v w σ.out
  have hloop := Spec.forRangeZero "fixed.i" "fixed.width" I w 18 hw
    (fun _ h => h.2.1) (fun _ h => h.1) (step_spec v w B σ.out hB hv hw)
  have hpre : I (σ.setVar "fixed.i" 0) := by
    change Invariant v w σ.out (σ.setVar "fixed.i" 0)
    refine ⟨?_, ?_, [], ?_, ?_, ?_, ?_⟩
    · simpa [Env.setVar] using hwidth
    · simp
    · simp [hvalue]
    · simp
    · simpa [Env.setVar] using hvalue.le
    · simp [bitWords]
  obtain ⟨τ, hr, hI, hi⟩ := hloop σ hpre
  obtain ⟨hwτ, _, «prefix», hbits, _, _, hout⟩ := hI
  have hprefix : «prefix» = bits v w := by simpa [hi, bits] using hbits.symm
  exact ⟨τ, by simpa [program] using hr, by simpa [hprefix] using hout,
    hwτ, hr.frame_arrs_eqOn (by decide), hr.frame_inp (by decide)⟩

end FairDivision.FE.SpernerKuhnFixedWidthBitsRAM
