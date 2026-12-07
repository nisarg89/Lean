import Algorithms.Complexity.BooleanCircuits.BooleanCircuitPrefixExtension
import Complexitylib.Circuits.Internal.CircuitDescriptor
import Complexitylib.Circuits.Internal.CircuitToDescriptor
import Mathlib.Tactic

/-!
# Linear gate normalization of upstream ordered AND/OR descriptors

The upstream descriptor semantics and orderedness certificate are reused.
Each negated-input AND/OR gate becomes two explicit negate/copy nodes and
one ordinary AND/OR node in FE's finite Boolean language. This small syntax
bridge is independent of the public parser and preserves the upstream
recursive wire semantics exactly.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace EndOfLineCubicalEmbedding
namespace DescriptorBoolCircuit

open Complexity Complexity.CircDesc

/-- Primary inputs are explicit FE gates; each raw output occupies the
last position of a three-node block. -/
def wire (N reference : ℕ) : ℕ := if reference < N then reference else N + 3 * (reference - N) + 2

def count (N s : ℕ) : ℕ := N + 3 * s

theorem wire_lt_before (N j reference : ℕ) (hRef : reference < N + j) : wire N reference < N + 3 * j := by
  unfold wire
  split_ifs with hInput
  · omega
  · have hSub : reference - N < j := by omega
    omega

theorem wire_lt_count (N s reference : ℕ) (hRef : reference < N + s) : wire N reference < count N s :=
  wire_lt_before N s reference hRef

def gate {N s : ℕ} (d : CircDesc N s) (hOrdered : Ordered d) (i : Fin (count N s)) :
    BoolGate N (count N s) :=
  if hInput : i.val < N then .input ⟨i.val, hInput⟩
  else
    let j : Fin s := ⟨(i.val - N) / 3, by dsimp [count] at *; omega⟩
    let slot := d j
    let left : Fin (count N s) := ⟨wire N slot.2.1.1.val, wire_lt_count N s _ slot.2.1.1.isLt⟩
    let right : Fin (count N s) := ⟨wire N slot.2.1.2.val, wire_lt_count N s _ slot.2.1.2.isLt⟩
    if (i.val - N) % 3 = 0 then
      if slot.2.2.1 then .negate left else .conj left left
    else if (i.val - N) % 3 = 1 then
      if slot.2.2.2 then .negate right else .conj right right
    else
      let first : Fin (count N s) := ⟨N + 3 * j.val, by dsimp [count] at *; omega⟩
      let second : Fin (count N s) := ⟨N + 3 * j.val + 1, by dsimp [count] at *; omega⟩
      if slot.1 then .conj first second else .disj first second

def circuit {N s : ℕ} (d : CircDesc N s) (hOrdered : Ordered d) (hs : 0 < s) : BoolCircuit N 1 (count N s) where
  gate := gate d hOrdered
  output _ := ⟨N + 3 * s - 1, by dsimp [count]; omega⟩

theorem wellScoped {N s : ℕ} (d : CircDesc N s) (hOrdered : Ordered d) (hs : 0 < s) :
    (circuit d hOrdered hs).WellScoped := by
  intro i
  change BoolGate.WellScoped i (gate d hOrdered i)
  by_cases hInput : i.val < N
  · simp only [gate, hInput, ↓reduceDIte, BoolGate.WellScoped]
  · have hRow : (i.val - N) / 3 < s := by
      have hi : i.val < N + 3 * s := i.isLt
      omega
    simp only [gate, hInput, ↓reduceDIte]
    split_ifs with hFirst hNegFirst hSecond hNegSecond hAnd
    all_goals
      have hRefs := hOrdered ⟨(i.val - N) / 3, hRow⟩
      have hLeft := wire_lt_before N ((i.val - N) / 3) _ hRefs.1
      have hRight := wire_lt_before N ((i.val - N) / 3) _ hRefs.2
      have hDecomp := Nat.mod_add_div (i.val - N) 3
      simp only [BoolGate.WellScoped]
      first | exact hLeft.trans_le (by omega) | exact hRight.trans_le (by omega) |
        exact ⟨hLeft.trans_le (by omega), hLeft.trans_le (by omega)⟩ |
        exact ⟨hRight.trans_le (by omega), hRight.trans_le (by omega)⟩ |
        exact ⟨by omega, by omega⟩

/-- Exact wire semantics of all normalized descriptor gates. -/
theorem eval_wire {N s : ℕ} (d : CircDesc N s) (hOrdered : Ordered d) (hs : 0 < s)
    (x : BitString N) (w : Fin (N + s)) :
    (circuit d hOrdered hs).evalGate x ⟨wire N w.val, wire_lt_count N s w.val w.isLt⟩ = wireVal d x w := by
  have hStrong : ∀ t : ℕ, ∀ w : Fin (N + s), w.val = t →
      (circuit d hOrdered hs).evalGate x ⟨wire N w.val, wire_lt_count N s w.val w.isLt⟩ = wireVal d x w := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
        intro w hValue
        by_cases hInput : w.val < N
        · simp [wire, circuit, gate, BoolCircuit.evalGate, wireVal, hInput]
        · let j : Fin s := ⟨w.val - N, by omega⟩
          let slot := d j
          have hRefs := hOrdered j
          have hPriorLeft : slot.2.1.1.val < w.val := by
            change (d j).2.1.1.val < w.val
            have hRef := hRefs.1
            dsimp only [j] at hRef ⊢
            omega
          have hPriorRight : slot.2.1.2.val < w.val := by
            change (d j).2.1.2.val < w.val
            have hRef := hRefs.2
            dsimp only [j] at hRef ⊢
            omega
          have hLeft := ih slot.2.1.1.val (by omega) slot.2.1.1 rfl
          have hRight := ih slot.2.1.2.val (by omega) slot.2.1.2 rfl
          have hFirst : (N + 3 * j.val - N) / 3 = j.val := by omega
          have hSecond : (N + 3 * j.val + 1 - N) / 3 = j.val := by omega
          have hThird : (N + 3 * j.val + 2 - N) / 3 = j.val := by omega
          have hFirstMod : (N + 3 * j.val - N) % 3 = 0 := by omega
          have hSecondMod : (N + 3 * j.val + 1 - N) % 3 = 1 := by omega
          have hThirdMod : (N + 3 * j.val + 2 - N) % 3 = 2 := by omega
          have hMappedLeft := wire_lt_before N j.val slot.2.1.1.val hRefs.1
          have hMappedRight := wire_lt_before N j.val slot.2.1.2.val hRefs.2
          have hRightGuard : wire N slot.2.1.2.val < N + 3 * j.val + 1 := by omega
          have hFirstGuard : N + 3 * j.val < N + 3 * j.val + 2 := by omega
          have hSecondGuard : N + 3 * j.val + 1 < N + 3 * j.val + 2 := by omega
          have hNotFirstInput : ¬N + 3 * j.val < N := by omega
          have hNotSecondInput : ¬N + 3 * j.val + 1 < N := by omega
          have hNotThirdInput : ¬N + 3 * j.val + 2 < N := by omega
          have hRightGuardLe : wire N slot.2.1.2.val ≤ N + 3 * j.val := by omega
          dsimp only [slot] at hRightGuard hRightGuardLe
          have hFirstValue : (circuit d hOrdered hs).evalGate x ⟨N + 3 * j.val, by dsimp [count]; omega⟩ =
              slot.2.2.1.xor (wireVal d x slot.2.1.1) := by
            cases hNeg : slot.2.2.1 <;>
              rw [BoolCircuit.evalGate] <;>
              simp [circuit, gate, hNotFirstInput, hFirst, hFirstMod, hNeg, hMappedLeft, slot]
            all_goals simpa only [circuit, slot] using hLeft
          have hSecondValue : (circuit d hOrdered hs).evalGate x ⟨N + 3 * j.val + 1, by dsimp [count]; omega⟩ =
              slot.2.2.2.xor (wireVal d x slot.2.1.2) := by
            cases hNeg : slot.2.2.2 <;>
              rw [BoolCircuit.evalGate] <;>
              simp [circuit, gate, hNotSecondInput, hSecond, hSecondMod, hNeg,
                hRightGuard, hRightGuardLe, slot]
            all_goals simpa only [circuit, slot] using hRight
          have hFirstValueNative := hFirstValue
          have hSecondValueNative := hSecondValue
          dsimp only [circuit, slot] at hFirstValueNative hSecondValueNative
          have hWire : wire N w.val = N + 3 * j.val + 2 := by simp [wire, hInput, j]
          have hIndex :
              (⟨wire N w.val, wire_lt_count N s w.val w.isLt⟩ : Fin (count N s)) =
                ⟨N + 3 * j.val + 2, by dsimp [count]; omega⟩ := Fin.ext hWire
          rw [hIndex]
          conv_rhs => unfold wireVal
          simp only [hInput, if_false]
          change _ = if slot.1 then
            slot.2.2.1.xor (if slot.2.1.1.val < w.val then wireVal d x slot.2.1.1 else false) &&
              slot.2.2.2.xor (if slot.2.1.2.val < w.val then wireVal d x slot.2.1.2 else false)
            else slot.2.2.1.xor (if slot.2.1.1.val < w.val then wireVal d x slot.2.1.1 else false) ||
              slot.2.2.2.xor (if slot.2.1.2.val < w.val then wireVal d x slot.2.1.2 else false)
          cases hAnd : slot.1 <;>
            rw [BoolCircuit.evalGate] <;>
            simp [circuit, gate, hNotThirdInput, hThird, hThirdMod, hAnd, hPriorLeft, hPriorRight,
              hFirstGuard, hSecondGuard, hFirstValueNative, hSecondValueNative, slot]
  exact hStrong w.val w rfl

/-- The last normalized triple has exactly the upstream descriptor output. -/
theorem eval_eq {N s : ℕ} (d : CircDesc N s) (hOrdered : Ordered d) (hs : 0 < s) (x : BitString N) :
    (circuit d hOrdered hs).eval x 0 = CircDesc.eval hs d x := by
  have hWire : wire N (N + s - 1) = N + 3 * s - 1 := by unfold wire; split_ifs <;> omega
  simpa [circuit, BoolCircuit.eval, CircDesc.eval, hWire] using
    eval_wire d hOrdered hs x ⟨N + s - 1, by omega⟩

end DescriptorBoolCircuit
end EndOfLineCubicalEmbedding
end FairDivision.FE.Hardness
