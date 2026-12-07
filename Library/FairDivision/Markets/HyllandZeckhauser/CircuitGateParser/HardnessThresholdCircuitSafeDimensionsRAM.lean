import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeNatHeaderRAM
import Lax109476Proofs.RamInput
import Mathlib.Tactic

/-!
# Safe reading of the two public Pure-Circuit dimensions

The physical input length is loaded first. Two fixed self-delimiting
natural readers then parse the wire and gate counts, storing both in
separate registers before the gate table begins. This is the canonical
behavior theorem; the all-word branch uses the total reader contracts.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeDimensionsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamInput
open CircuitSafeNatHeaderRAM
open LiteralBitEmitterRAM

def safeNatCost (k : ℕ) : ℕ :=
  (100 * (Nat.size k + 1) + 14) +
    (44 * Nat.size k + 22)

def readSafeCircuitDimensions : Com :=
  .seq startInput
    (.seq readSafeNatHeader
      (.seq (.assign "circuit.n"
        (.var "graph.header.decoded"))
        (.seq readSafeNatHeader
          (.assign "gate.count"
            (.var "graph.header.decoded")))))

theorem readSafeCircuitDimensions_canonical
    (B n m : ℕ) (tail : List ℕ)
    (hB : 1 < B)
    (hbinN : 2 ^ (Nat.size n + 1) < B)
    (hbinM : 2 ^ (Nat.size m + 1) < B)
    (hfull :
      (bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        tail).length < B) :
    Spec B
      (fun σ =>
        σ.inp =
          (bitWords
            (FairDivision.FE.lengthPrefixedNatBits n) ++
            bitWords
              (FairDivision.FE.lengthPrefixedNatBits m) ++
            tail).length ::
          (bitWords
            (FairDivision.FE.lengthPrefixedNatBits n) ++
            bitWords
              (FairDivision.FE.lengthPrefixedNatBits m) ++
            tail) ∧
        σ.InpBounded B)
      readSafeCircuitDimensions
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.count" = m ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (3 + safeNatCost n + 2 +
        safeNatCost m + 2) := by
  let first :=
    bitWords
      (FairDivision.FE.lengthPrefixedNatBits n)
  let second :=
    bitWords
      (FairDivision.FE.lengthPrefixedNatBits m)
  let xs := first ++ second ++ tail
  intro σ ⟨hin, hbounded⟩
  obtain ⟨υ, hrStart, hinυ, hremainingυ,
    hvalidυ, hboundedυ, _⟩ :=
    (startInput_spec B xs hB)
      σ ⟨by simpa [xs, first, second]
            using hin, hbounded⟩
  have hfirstInput :
      υ.inp = first ++ (second ++ tail) := by
    simpa [xs, List.append_assoc] using hinυ
  have hfirstRemaining :
      υ.vars "input.remaining" =
        (first ++ (second ++ tail)).length := by
    simpa [xs, List.append_assoc] using
      hremainingυ
  obtain ⟨θ, hrFirst, hdecodedN,
    hinθ, hremainingθ, hvalidθ,
    hboundedθ, houtθ⟩ :=
    (readSafeNatHeader_canonical
      B n (second ++ tail) hbinN
      (by simpa [first, second,
        List.append_assoc] using hfull))
      υ ⟨hfirstInput, hfirstRemaining,
        hvalidυ, hboundedυ⟩
  have hnB : n < B := by
    have hpow : n <
        2 ^ (Nat.size n + 1) := by
      have hself : n < 2 ^ Nat.size n :=
        Nat.lt_size_self n
      have hmono : 2 ^ Nat.size n ≤
          2 ^ (Nat.size n + 1) :=
        Nat.pow_le_pow_right
          (by decide) (by omega)
      omega
    omega
  have hevalN :
      (Expr.var "graph.header.decoded").evalB B θ =
        some n := by
    simpa only [hdecodedN] using
      (evalB_var (B := B) (σ := θ) (x := "graph.header.decoded")
        (by simpa only [hdecodedN] using hnB))
  let κ := θ.setVar "circuit.n" n
  have hrSaveN : Run B
      (.assign "circuit.n"
        (.var "graph.header.decoded"))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      Run.assign hevalN
  have hsecondInput :
      κ.inp = second ++ tail := by
    simpa [κ, Env.setVar] using hinθ
  have hsecondRemaining :
      κ.vars "input.remaining" =
        (second ++ tail).length := by
    simpa [κ, Env.setVar] using
      hremainingθ
  have hsecondValid :
      κ.vars "input.valid" = 1 := by
    simpa [κ, Env.setVar] using
      hvalidθ
  have hsecondBounded : κ.InpBounded B :=
    hrSaveN.inpBounded hboundedθ
  have hsecondLength :
      (second ++ tail).length < B := by
    have hfirstLength :
        (first ++ second ++ tail).length < B := by
      simpa [first, second] using hfull
    simp only [List.length_append] at hfirstLength ⊢
    omega
  obtain ⟨afterSecond, hrSecond, hdecodedM,
    hinSecond, hremainingSecond, hvalidSecond,
    hboundedSecond, houtSecond⟩ :=
    (readSafeNatHeader_canonical
      B m tail hbinM
      (by simpa [second] using
        hsecondLength))
      κ ⟨hsecondInput,
        hsecondRemaining,
        hsecondValid, hsecondBounded⟩
  have hcircuitN :
      afterSecond.vars "circuit.n" = n := by
    rw [hrSecond.frame_var "circuit.n"
      (by decide)]
    simp [κ, Env.setVar]
  have hmB : m < B := by
    have hself : m < 2 ^ Nat.size m :=
      Nat.lt_size_self m
    have hmono : 2 ^ Nat.size m ≤
        2 ^ (Nat.size m + 1) :=
      Nat.pow_le_pow_right
        (by decide) (by omega)
    omega
  have hevalM :
      (Expr.var "graph.header.decoded").evalB B afterSecond =
        some m := by
    simpa only [hdecodedM] using
      (evalB_var (B := B) (σ := afterSecond) (x := "graph.header.decoded")
        (by simpa only [hdecodedM] using hmB))
  let τ := afterSecond.setVar "gate.count" m
  have hrSaveM : Run B
      (.assign "gate.count"
        (.var "graph.header.decoded"))
      afterSecond τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign hevalM
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, hrSaveM.inpBounded hboundedSecond, ?_⟩
  · have hCost : 3 + (safeNatCost n + (2 + (safeNatCost m + 2))) =
        3 + safeNatCost n + 2 + safeNatCost m + 2 := by omega
    rw [← hCost]
    exact hrStart.seq (hrFirst.seq (hrSaveN.seq (hrSecond.seq hrSaveM)))
  · simpa [τ, Env.setVar] using hcircuitN
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hinSecond
  · simpa [τ, Env.setVar] using
      hremainingSecond
  · simpa [τ, Env.setVar] using hvalidSecond
  · rw [hrSaveM.out_eq (by decide),
      houtSecond, hrSaveN.out_eq (by decide),
      houtθ, hrStart.out_eq (by decide)]

end CircuitSafeDimensionsRAM
end FairDivision.FE.Hardness
