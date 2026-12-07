import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedDimensionsRAM
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitInputCapArithmetic
import FairDivision.Markets.HyllandZeckhauser.CircuitParser.HardnessThresholdCircuitLengthGuardedCanonicalRAM
import Mathlib.Tactic

/-!
# Canonical two-dimension path through the total source reader

On a promised circuit the wire and gate counts are linearly bounded
by the source word. Both fields therefore fit the common input cap,
and the early-exit guards store the two decoded counts exactly. Source
staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitLengthGuardedDimensionsCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitLengthGuardedDimensionsRAM
open CircuitLengthGuardedCanonicalRAM
open CircuitLengthGuardedNatHeaderRAM
open CircuitInputCapRAM CircuitInputCapArithmetic
open CircuitCappedBinaryLoopRAM
open LiteralBitEmitterRAM

def guardedNatCost (k : ℕ) : ℕ :=
  100 * (Nat.size k + 1) + 14 +
    64 * Nat.size k + 142

/-- Exact dimensions and gate-table suffix on a canonical promised
public source word. -/
theorem readLengthGuardedCircuitDimensions_canonical
    (B n m : ℕ) (tail : List ℕ)
    (hBoundN : n ≤ 2 *
      (bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        tail).length)
    (hBoundM : m ≤ 2 *
      (bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        tail).length)
    (hB :
      16 * ((bitWords
        (FairDivision.FE.lengthPrefixedNatBits n) ++
        bitWords
          (FairDivision.FE.lengthPrefixedNatBits m) ++
        tail).length + 1) ^ 2 < B) :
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
      readLengthGuardedCircuitDimensions
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.count" = m ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" =
          tail.length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (9 + guardedNatCost n + 2 +
        guardedNatCost m + 2 + 100) := by
  let first := bitWords
    (FairDivision.FE.lengthPrefixedNatBits n)
  let second := bitWords
    (FairDivision.FE.lengthPrefixedNatBits m)
  let xs := first ++ second ++ tail
  let L := xs.length
  let cap := 4 * (L + 1)
  have hLn : n ≤ 2 * L := by
    simpa [L, xs, first, second, Nat.add_assoc] using hBoundN
  have hLm : m ≤ 2 * L := by
    simpa [L, xs, first, second, Nat.add_assoc] using hBoundM
  have hcapB : cap < B := by
    dsimp [cap]
    have hpos : 1 ≤ L + 1 := by omega
    nlinarith [hB]
  have hstartB : 4 * (xs.length + 1) < B := by
    simpa [L, cap] using hcapB
  have hbinaryN :
      2 ^ (Nat.size n + 1) < B :=
    encodedHeader_wordWidth_of_dimension
      n L B hLn (by simpa [L, xs, first, second, Nat.add_assoc]
        using hB)
  have hbinaryM :
      2 ^ (Nat.size m + 1) < B :=
    encodedHeader_wordWidth_of_dimension
      m L B hLm (by simpa [L, xs, first, second, Nat.add_assoc]
        using hB)
  have hcapFitN :
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat n) := by
    simpa [cap] using
      encodedHeader_capFit_of_dimension
        n L hLn
  have hcapFitM :
      AllHeaderPlacesBelowCap cap
        ⟨0, 1, false, false⟩
        (Computability.encodeNat m) := by
    simpa [cap] using
      encodedHeader_capFit_of_dimension
        m L hLm
  have hinputB : L < B := by
    have hpos : 1 ≤ L + 1 := by omega
    nlinarith [hB]
  intro σ ⟨hin, hbounded⟩
  obtain ⟨υ, hrStart, hinυ,
    hremainingυ, hvalidυ,
    hcapυ, hboundedυ, houtυ⟩ :=
    (startAndCapInput_spec B xs hstartB)
      σ ⟨by simpa [xs, first, second]
        using hin, hbounded⟩
  have hfirstInput :
      υ.inp = first ++ (second ++ tail) := by
    simpa [xs, List.append_assoc] using
      hinυ
  have hfirstRemaining :
      υ.vars "input.remaining" =
        (first ++ (second ++ tail)).length := by
    simpa [xs, List.append_assoc] using
      hremainingυ
  obtain ⟨θ, hrFirst, hdecodedN,
    hinθ, hremainingθ, hcapθ,
    hvalidθ, hboundedθ,
    houtθ⟩ :=
    (readLengthGuardedNatHeader_canonical
      B n cap (second ++ tail)
      hbinaryN hcapB hcapFitN
      (by simpa [L, xs, first, second,
        List.append_assoc, Nat.add_assoc] using hinputB))
      υ ⟨hfirstInput,
        hfirstRemaining, hcapυ,
        hvalidυ, hboundedυ⟩
  change Run B readLengthGuardedNatHeader υ θ (guardedNatCost n) at hrFirst
  have hnB : n < B := by omega
  let κ := θ.setVar "circuit.n" n
  have hevalN :
      (Expr.var "graph.header.decoded").evalB B θ =
        some n := by
    rw [← hdecodedN]
    apply evalB_var
    rwa [hdecodedN]
  have hrSaveN : Run B
      (.assign "circuit.n"
        (.var "graph.header.decoded"))
      θ κ 2 := by
    simpa [κ, Expr.size] using
      Run.assign hevalN
  have hsecondInput :
      κ.inp = second ++ tail := by
    simpa [κ, Env.setVar] using
      hinθ
  have hsecondRemaining :
      κ.vars "input.remaining" =
        (second ++ tail).length := by
    simpa [κ, Env.setVar] using
      hremainingθ
  have hsecondCap :
      κ.vars "input.cap" = cap := by
    simpa [κ, Env.setVar] using
      hcapθ
  have hsecondValid :
      κ.vars "input.valid" = 1 := by
    simpa [κ, Env.setVar] using
      hvalidθ
  have hsecondLength :
      (second ++ tail).length < B := by
    have hfull : (first ++ second ++ tail).length < B :=
      hinputB
    simp only [List.length_append] at hfull ⊢
    omega
  obtain ⟨lambdaState, hrSecond, hdecodedM,
    hinSecond, hremainingSecond, hcapSecond,
    hvalidSecond, hboundedSecond,
    houtSecond⟩ :=
    (readLengthGuardedNatHeader_canonical
      B m cap tail hbinaryM hcapB
      hcapFitM
      (by simpa [second] using hsecondLength))
      κ ⟨hsecondInput,
        hsecondRemaining, hsecondCap,
        hsecondValid,
        hrSaveN.inpBounded hboundedθ⟩
  change Run B readLengthGuardedNatHeader κ lambdaState (guardedNatCost m) at hrSecond
  have hmB : m < B := by omega
  let τ := lambdaState.setVar "gate.count" m
  have hevalM :
      (Expr.var "graph.header.decoded").evalB B lambdaState =
        some m := by
    rw [← hdecodedM]
    apply evalB_var
    rwa [hdecodedM]
  have hrSaveM : Run B
      (.assign "gate.count"
        (.var "graph.header.decoded"))
      lambdaState τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign hevalM
  have hfirstCond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B θ =
          some true := by
    simpa [hvalidθ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := θ)
          (x := "input.valid")
          (by simpa only [hvalidθ]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hsecondCond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B lambdaState =
          some true := by
    simpa [hvalidSecond] using
      (evalB_condEq
        (evalB_var (B := B) (σ := lambdaState)
          (x := "input.valid")
          (by simpa only [hvalidSecond]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  have hrInner : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.assign "gate.count"
          (.var "graph.header.decoded"))
        .skip) lambdaState τ 30 :=
    (Run.ite_true (d := (.skip : Com))
      hsecondCond hrSaveM).mono
        (by simp [Cond.size, Expr.size])
  have hrOuter : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq
          (.assign "circuit.n"
            (.var "graph.header.decoded"))
          (.seq readLengthGuardedNatHeader
            (.ite
              (.eq (.var "input.valid")
                (.lit 1))
              (.assign "gate.count"
                (.var "graph.header.decoded"))
              .skip)))
        .skip) θ τ
      (2 + guardedNatCost m + 30 + 70) :=
    (Run.ite_true (d := (.skip : Com))
      hfirstCond
      (hrSaveN.seq
        (hrSecond.seq hrInner))).mono
          (by simp [Cond.size, Expr.size] <;> omega)
  have hnSecond :
      lambdaState.vars "circuit.n" = n := by
    rw [hrSecond.frame_var "circuit.n"
      (by decide)]
    simp [κ, Env.setVar]
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_,
    ?_, hrSaveM.inpBounded hboundedSecond,
    ?_⟩
  · unfold readLengthGuardedCircuitDimensions
    exact (hrStart.seq (hrFirst.seq hrOuter)).mono (by omega)
  · simpa [τ, Env.setVar] using
      hnSecond
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using
      hinSecond
  · simpa [τ, Env.setVar] using
      hremainingSecond
  · simpa [τ, Env.setVar] using
      hvalidSecond
  · rw [hrSaveM.out_eq (by decide),
      houtSecond,
      hrSaveN.out_eq (by decide),
      houtθ, houtυ]

end CircuitLengthGuardedDimensionsCanonicalRAM
end FairDivision.FE.Hardness
