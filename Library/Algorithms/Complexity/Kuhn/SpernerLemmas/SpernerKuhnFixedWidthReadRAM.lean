import Algorithms.Complexity.Kuhn.SpernerLemmas.SpernerKuhnFixedWidthBitsRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketBinaryGraphHeaderRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitCappedBinaryTotalHeaderRAM
import Mathlib.Tactic

/-!
# Padded binary field reader from the existing forward-scan machine

The upstream FE graph-header scanner is reused. Its raw value is retained
without Mathlib's variable-length numeral finalizer, since a padded BitVec
field may end in zero. The input length is an ordinary register, and the
reader preserves every following field at the exact same source cost.
Source writing only;
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerKuhnFixedWidthReadRAM

open FairDivision.FE Hardness Hardness.LiteralBitEmitterRAM
open GraphBinaryHeaderRAM GraphBinaryHeaderLoopRAM HZBinaryTrackUpdateRAM
open CircuitCappedBinaryTotalHeaderRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning

/-- Value of a padded prefix, before the existing canonical-numeral finish. -/
def program : Com :=
  .seq initializeBinaryHeader
    (.seq readBinaryHeaderLoop (.assign "fixed.decoded" (.var "graph.header.value")))

theorem allPrefixesFit (bits : List Bool) (B : ℕ)
    (hB : 2 ^ (bits.length + 1) < B) :
    AllHeaderPrefixesFit B ⟨0,1,false,false⟩ bits := by
  intro «prefix» suffix heq
  have hlen : «prefix».length ≤ bits.length := by rw [heq]; simp
  have hplace : (binaryScanState «prefix»).place = 2 ^ «prefix».length :=
    (binaryScanState_invariant «prefix»).2.1
  have hvalue : (binaryScanState «prefix»).value < (binaryScanState «prefix»).place :=
    fold_binaryScanStep_value_lt_place ⟨0,1,false,false⟩ «prefix» (by decide)
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hlen
  have htwo : 2 * 2 ^ bits.length < B := by simpa [pow_succ, Nat.mul_comm] using hB
  change (binaryScanState «prefix»).value + (binaryScanState «prefix»).place < B
  omega

/-- Any fixed-width Boolean field, with any trailing machine words. -/
theorem program_spec (bits : List Bool) (tail : List ℕ) (B : ℕ)
    (hB : 2 ^ (bits.length + 1) < B) :
    Spec B (fun σ => σ.vars "graph.header.len" = bits.length ∧
      σ.inp = bitWords bits ++ tail)
      program
      (fun σ τ => τ.vars "fixed.decoded" = littleEndianValue bits ∧
        τ.vars "graph.header.len" = bits.length ∧ τ.inp = tail ∧
        τ.out = σ.out ∧ τ.arrs = σ.arrs) (25 * bits.length + 16) := by
  have htwo : 2 < B := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (show 1 ≤ bits.length + 1 by omega)
    norm_num at h
    omega
  have hlen : bits.length < B := (Nat.lt_two_pow_self (n := bits.length)).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : bits.length ≤ bits.length + 1)).trans_lt hB)
  intro σ ⟨hl, hin⟩
  obtain ⟨υ, hinit, hi, htrack, hlenυ, hinυ, houtυ⟩ := initializeBinaryHeader_spec B (by omega) σ trivial
  obtain ⟨ρ, hloop, hiρ, hlenρ, htrackρ, hinρ, houtρ⟩ :=
    readBinaryHeaderLoop_run B 0 ⟨0,1,false,false⟩ bits tail υ htwo
      (by omega) (allPrefixesFit bits B hB) hi (by simpa [hl] using hlenυ)
      htrack (by simpa [hinυ] using hin)
  have hvalue : ρ.vars "graph.header.value" = littleEndianValue bits :=
    htrackρ.1.trans (binaryScanState_invariant bits).1
  have hvalueB : ρ.vars "graph.header.value" < B := by
    have hfit := allPrefixesFit bits B hB bits [] (by simp)
    change ρ.vars ("graph.header" ++ ".value") < B
    rw [htrackρ.1]
    simpa only [List.foldl_nil] using lt_of_le_of_lt (Nat.le_add_right _ _) hfit
  let τ := ρ.setVar "fixed.decoded" (littleEndianValue bits)
  have hcopy : Run B (.assign "fixed.decoded" (.var "graph.header.value")) ρ τ 2 := by
    simpa [τ, hvalue, Expr.size] using Run.assign (evalB_var hvalueB)
  have hall := hinit.seq (hloop.seq hcopy)
  have hclock : 10 + ((25 * bits.length + 4) + 2) = 25 * bits.length + 16 := by omega
  exact ⟨τ, by simpa only [program, hclock] using hall, by simp [τ],
    (hcopy.frame_var _ (by decide)).trans
      (by simpa only [Nat.zero_add] using hlenρ),
    (hcopy.frame_inp (by decide)).trans hinρ,
    (hcopy.out_eq (by decide)).trans (houtρ.trans houtυ),
    hall.frame_arrs_eqOn (by decide)⟩

/-- The exact value of a padded binary word is the natural residue. -/
theorem littleEndianValue_bits (v w : ℕ) :
    littleEndianValue (SpernerKuhnFixedWidthBitsRAM.bits v w) = v % 2 ^ w := by
  induction w generalizing v with
  | zero => simp [SpernerKuhnFixedWidthBitsRAM.bits, littleEndianValue, Nat.mod_one]
  | succ w ih =>
      rw [SpernerKuhnFixedWidthBitsRAM.bits, littleEndianValue, ih]
      have hbit : (if v.bodd then 1 else 0) = v % 2 := by
        have h := Nat.bodd_add_div2 v
        simp only [Nat.div2_val] at h
        have hr := Nat.mod_add_div v 2
        cases hb : v.bodd <;> simp [hb] at * <;> omega
      rw [hbit]
      let P := 2 ^ w
      let r := v % 2 + 2 * ((v / 2) % P)
      have hP : 0 < P := by unfold P; positivity
      have hrem : v / 2 % P < P := Nat.mod_lt _ hP
      have hbitlt : v % 2 < 2 := Nat.mod_lt _ (by decide)
      have hr : r < 2 * P := by unfold r; omega
      have hdiv1 := Nat.mod_add_div v 2
      have hdiv2 := Nat.mod_add_div (v / 2) P
      have heq : v = r + 2 * P * ((v / 2) / P) := by
        unfold r
        nlinarith
      change r = v % 2 ^ (w + 1)
      rw [pow_succ, Nat.mul_comm]
      change r = v % (2 * P)
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- Canonical padded fields decode to their exact mathematical value. -/
theorem padded_spec (v w : ℕ) (tail : List ℕ) (B : ℕ)
    (hv : v < 2 ^ w) (hB : 2 ^ (w + 1) < B) :
    Spec B (fun σ => σ.vars "graph.header.len" = w ∧
      σ.inp = bitWords (SpernerKuhnFixedWidthBitsRAM.bits v w) ++ tail)
      program
      (fun σ τ => τ.vars "fixed.decoded" = v ∧
        τ.vars "graph.header.len" = w ∧ τ.inp = tail ∧
        τ.out = σ.out ∧ τ.arrs = σ.arrs) (25 * w + 16) := by
  simpa only [SpernerKuhnFixedWidthBitsRAM.bits_length, littleEndianValue_bits,
    Nat.mod_eq_of_lt hv] using program_spec (SpernerKuhnFixedWidthBitsRAM.bits v w) tail B
      (by simpa using hB)

end FairDivision.FE.SpernerKuhnFixedWidthReadRAM
