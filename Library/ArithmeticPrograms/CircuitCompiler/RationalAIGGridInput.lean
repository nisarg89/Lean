import ArithmeticPrograms.CircuitCompiler.RationalAIGProgramCorrectness
import Algorithms.Complexity.StrongSperner.Construction.HardnessStrongSpernerCircuitSource
import Std.Sat.AIG.CachedLemmas

/-!
# Actual binary grid-input wires for the rational field compiler

The certificate's existing StrongSperner input word contains one fixed-width
binary field per coordinate. This layer creates its actual atom nodes, then
zero-extends each numerator and attaches the literal denominator M−1. No
unary decoder, rational normalization, or external input-evaluator premise is
introduced.
-/

set_option autoImplicit false

namespace FairDivision.Optimization.RationalAIGGridInput

open Std.Sat AIGRawBuilder AIGExpression RationalCircuitProgram RationalWordFraction
open RationalAIGMacros FairDivision.FE FairDivision.FE.Hardness

variable {α : Type} [Hashable α] [DecidableEq α]

def atom (j : α) : Builder α Wire := fun aig =>
  let result := aig.mkAtomCached j
  (writeRef result.ref, result.aig)

theorem atom_prefix (aig : AIG α) (j : α) :
    AIG.IsPrefix aig.decls (atom j aig).2.decls :=
  AIG.LawfulOperator.isPrefix_aig (f := AIG.mkAtomCached) aig j

theorem atom_size (aig : AIG α) (j : α) :
    (atom j aig).2.decls.size ≤ aig.decls.size + 1 :=
  StdBitblastNodeBounds.mkAtomCached_size aig j

theorem atom_correct (aig : AIG α) (assign : α → Bool) (j : α) :
    RepresentsBit (atom j aig).2 assign (atom j aig).1 (assign j) := by
  refine ⟨valid_write_ref _, ?_⟩
  simp [atom, denoteWire, AIG.mkAtomCached_eval_eq_mkAtom_eval, AIG.denote_mkAtom]

/-- Atom nodes are installed once in their literal public input order. -/
def atomPrefix (K : ℕ) : ℕ → Builder (Fin K) (Fin K → Wire)
  | 0 => pure (fun _ => RationalAIGBooleanCall.falseWire)
  | k + 1 => do
      let old ← atomPrefix K k
      if hk : k < K then
        let r ← atom ⟨k, hk⟩
        pure (Function.update old ⟨k, hk⟩ r)
      else pure old

private theorem atomPrefix_zero_eq (K : ℕ) (aig : AIG (Fin K)) :
    atomPrefix K 0 aig = (fun _ => RationalAIGBooleanCall.falseWire, aig) := by
  simp only [atomPrefix, Pure.pure, StateT.pure]

private theorem atomPrefix_succ_eq (K k : ℕ) (aig : AIG (Fin K)) (hk : k < K) :
    atomPrefix K (k + 1) aig =
      let old := atomPrefix K k aig
      let result := atom ⟨k, hk⟩ old.2
      (Function.update old.1 ⟨k, hk⟩ result.1, result.2) := by
  simp [atomPrefix, hk, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  rcases atomPrefix K k aig with ⟨bank, previous⟩
  change (match atom ⟨k, hk⟩ previous with
    | (value, next) => (Function.update bank ⟨k, hk⟩ value, next)) = _
  cases atom ⟨k, hk⟩ previous
  rfl

private theorem atomPrefix_succ_outside_eq (K k : ℕ) (aig : AIG (Fin K)) (hk : ¬k < K) :
    atomPrefix K (k + 1) aig = atomPrefix K k aig := by
  simp [atomPrefix, hk, Bind.bind, Pure.pure, StateT.bind, StateT.pure]
  cases atomPrefix K k aig
  rfl

theorem atomPrefix_prefix (K k : ℕ) (aig : AIG (Fin K)) :
    AIG.IsPrefix aig.decls (atomPrefix K k aig).2.decls := by
  induction k with
  | zero => rw [atomPrefix_zero_eq]; exact AIGExpression.prefix_refl aig
  | succ k ih =>
      let old := atomPrefix K k aig
      by_cases hk : k < K
      · rw [atomPrefix_succ_eq K k aig hk]
        exact prefix_trans ih (atom_prefix old.2 ⟨k, hk⟩)
      · rwa [atomPrefix_succ_outside_eq K k aig hk]

theorem atomPrefix_size (K k : ℕ) (aig : AIG (Fin K)) :
    (atomPrefix K k aig).2.decls.size ≤ aig.decls.size + k := by
  induction k with
  | zero => simp [atomPrefix_zero_eq]
  | succ k ih =>
      let old := atomPrefix K k aig
      by_cases hk : k < K
      · have hs := atom_size old.2 ⟨k, hk⟩
        rw [atomPrefix_succ_eq K k aig hk]
        change (atom ⟨k, hk⟩ old.2).2.decls.size ≤ _
        change old.2.decls.size ≤ _ at ih
        omega
      · rw [atomPrefix_succ_outside_eq K k aig hk]
        exact ih.trans (by omega)

theorem atomPrefix_correct (K k : ℕ) (aig : AIG (Fin K)) (assign : Fin K → Bool) :
    (∀ j, validWire (atomPrefix K k aig).2 ((atomPrefix K k aig).1 j)) ∧
    (∀ j, j.val < k → RepresentsBit (atomPrefix K k aig).2 assign
      ((atomPrefix K k aig).1 j) (assign j)) := by
  induction k with
  | zero =>
      rw [atomPrefix_zero_eq]
      exact ⟨fun _ => RationalAIGBooleanCall.falseWire_valid aig,
        fun j hj => False.elim (by omega)⟩
  | succ k ih =>
      let old := atomPrefix K k aig
      by_cases hk : k < K
      · let i : Fin K := ⟨k, hk⟩
        let step := atom i old.2
        have hs := atom_correct old.2 assign i
        have hp := atom_prefix old.2 i
        rw [atomPrefix_succ_eq K k aig hk]
        change (∀ j, validWire step.2 (Function.update old.1 i step.1 j)) ∧
          (∀ j, j.val < k + 1 → RepresentsBit step.2 assign
            (Function.update old.1 i step.1 j) (assign j))
        constructor
        · intro j
          by_cases hj : j = i
          · subst j; simpa using hs.1
          · simp only [Function.update_of_ne hj]
            exact (wire_frame hp _ (ih.1 j) assign).1
        · intro j hj
          by_cases heq : j = i
          · subst j; simpa using hs
          · have hjk : j.val < k := by
              have hne : j.val ≠ k := fun h => heq (Fin.ext h)
              omega
            simp only [Function.update_of_ne heq]
            exact bit_frame hp assign _ _ (ih.2 j hjk)
      · rw [atomPrefix_succ_outside_eq K k aig hk]
        refine ⟨ih.1, ?_⟩
        intro j hj
        exact ih.2 j (by omega)

variable {N M w : ℕ}

def inputRegisters (aig : AIG (Fin (N * M.size)))
    (atoms : Fin (N * M.size) → Wire) : Fin N → FractionRegister w := fun i =>
  { negative := RationalAIGBooleanCall.falseWire
    numerator := fun b => if hb : b.val < M.size then
      atoms (finProdFinEquiv (i, ⟨b.val, hb⟩)) else RationalAIGBooleanCall.falseWire
    denominator := writeWord (Std.Tactic.BVDecide.BVExpr.bitblast.blastConst aig
      (BitVec.ofNat w (M - 1))) }

theorem pointInput_bit (x : Fin N → Fin M) (i : Fin N) (b : Fin M.size) :
    strongSpernerCircuitPointInput x (finProdFinEquiv (i, b)) =
      Nat.testBit (x i).val b.val := by
  simp [strongSpernerCircuitPointInput, BitVec.getLsb, BitVec.getLsbD_ofNatLT, b.isLt]

/-- The finite atom table gives the exact raw input fraction at every grid
point. Numerator words are zero-extended, or truncated only above the chosen
working width, exactly as BitVec.ofNat specifies. -/
theorem inputRegisters_correct (aig : AIG (Fin (N * M.size)))
    (atoms : Fin (N * M.size) → Wire) (hM : 2 ≤ M) (x : Fin N → Fin M)
    (ha : ∀ j, RepresentsBit aig (strongSpernerCircuitPointInput x) (atoms j)
      (strongSpernerCircuitPointInput x j)) (i : Fin N) :
    RepresentsFraction aig (strongSpernerCircuitPointInput x) (inputRegisters (w := w) aig atoms i)
      (encode (w := w) (gridCoordinate M hM (x i).val)) := by
  refine ⟨RationalAIGBooleanCall.falseWire_correct _ _, ⟨?_, ?_⟩, ?_⟩
  · intro b
    by_cases hb : b.val < M.size
    · simpa [inputRegisters, hb] using (ha (finProdFinEquiv (i, ⟨b.val, hb⟩))).1
    · simpa [inputRegisters, hb] using RationalAIGBooleanCall.falseWire_valid aig
  · intro b
    have hOfBit : (BitVec.ofNat w (x i).val).getLsbD b.val =
        (x i).val.testBit b.val := by
      simpa only [decide_eq_true_eq.mpr b.isLt, Bool.true_and] using
        BitVec.getLsbD_ofNat w (x i).val b.val
    by_cases hb : b.val < M.size
    · simpa only [inputRegisters, dite_eq_left hb, encode, gridCoordinate, hOfBit, pointInput_bit] using
        (ha (finProdFinEquiv (i, ⟨b.val, hb⟩))).2
    · have hx : (x i).val < 2 ^ b.val :=
        ((x i).isLt.trans (Nat.lt_size_self M)).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hbit : (x i).val.testBit b.val = false := Nat.testBit_lt_two_pow hx
      simpa only [inputRegisters, dite_eq_right hb, encode, gridCoordinate, hOfBit, hbit] using
        (RationalAIGBooleanCall.falseWire_correct aig (strongSpernerCircuitPointInput x)).2
  · exact wordConstant_correct aig (strongSpernerCircuitPointInput x) (BitVec.ofNat w (M - 1))

end FairDivision.Optimization.RationalAIGGridInput
