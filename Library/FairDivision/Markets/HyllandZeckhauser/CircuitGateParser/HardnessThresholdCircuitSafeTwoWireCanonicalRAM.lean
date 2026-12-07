import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeGateRecordProgram
import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeWireIndexCanonicalRAM
import Mathlib.Tactic

/-!
# Canonical two-wire gate fields

The fixed safe field reader stores the two public wire indices in the
same registers used by the gadget writer. Source staged without
elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeTwoWireCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeWireIndexRAM
open CircuitSafeWireIndexCanonicalRAM
open CircuitCappedBinaryLoopRAM
open LiteralBitEmitterRAM

def canonicalWireCost (u : ℕ) : ℕ :=
  100 * (Nat.size u + 1) + 14 +
    64 * Nat.size u + 182

/-- A canonical two-field suffix is read exactly, leaving both
indices in the physical gate registers and preserving the following
record suffix. -/
theorem readSafeTwoWireFields_canonical
    {n B cap : ℕ} (u v : Fin n)
    (tail : List ℕ)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hinputB :
      (bitWords (pureWireIndexBits u) ++
        bitWords (pureWireIndexBits v) ++
          tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWords (pureWireIndexBits u) ++
          bitWords (pureWireIndexBits v) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeTwoWireFields
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.u" = u.val ∧
        τ.vars "gate.v" = v.val ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (canonicalWireCost u.val +
        canonicalWireCost v.val + 100) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  have hfirstInput :
      (bitWords (pureWireIndexBits u) ++
        (bitWords (pureWireIndexBits v) ++
          tail)).length < B := by
    simpa [List.append_assoc] using hinputB
  obtain ⟨υ, hrFirst, hnυ,
    hdecodedU, hcapυ, hvalidυ,
    hinυ, hremainingυ, hboundedυ,
    houtυ⟩ :=
    (readSafeWireIndex_canonical u
      (bitWords (pureWireIndexBits v) ++
        tail) hBu hnB hcapB
      hfitU hfirstInput) σ
      ⟨hn, by simpa [List.append_assoc]
          using hin,
       by simpa [List.append_assoc]
          using hremaining,
       hcap, hvalid, hbounded⟩
  have hvalidCond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B υ = some true := by
    simpa [hvalidυ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := υ)
          (x := "input.valid")
          (by simpa only [hvalidυ]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  let κ := υ.setVar "gate.u" u.val
  have eU : (Expr.var "graph.header.decoded").evalB B υ = some u.val := by
    simpa only [hdecodedU] using
      (evalB_var (B := B) (σ := υ) (x := "graph.header.decoded")
        (by simpa only [hdecodedU] using (show u.val < B by omega)))
  have hrSaveU : Run B
      (.assign "gate.u"
        (.var "graph.header.decoded"))
      υ κ 2 := by
    simpa [κ, Expr.size] using
      (Run.assign (x := "gate.u") eU)
  have hnκ : κ.vars "circuit.n" = n := by
    simpa [κ, Env.setVar] using hnυ
  have hcapκ : κ.vars "input.cap" = cap := by
    simpa [κ, Env.setVar] using hcapυ
  have hvalidκ : κ.vars "input.valid" = 1 := by
    simpa [κ, Env.setVar] using hvalidυ
  have hinκ : κ.inp =
      bitWords (pureWireIndexBits v) ++ tail := by
    simpa [κ, Env.setVar] using hinυ
  have hremainingκ :
      κ.vars "input.remaining" =
        (bitWords (pureWireIndexBits v) ++
          tail).length := by
    simpa [κ, Env.setVar] using
      hremainingυ
  have hsecondInput :
      (bitWords (pureWireIndexBits v) ++
        tail).length < B := by
    simp only [List.length_append] at hinputB ⊢
    omega
  obtain ⟨θ, hrSecond, hnθ,
    hdecodedV, hcapθ, hvalidθ,
    hinθ, hremainingθ, hboundedθ,
    houtθ⟩ :=
    (readSafeWireIndex_canonical v
      tail hBv hnB hcapB hfitV
      hsecondInput) κ
      ⟨hnκ, hinκ, hremainingκ,
       hcapκ, hvalidκ,
       hrSaveU.inpBounded hboundedυ⟩
  change Run B readSafeWireIndex σ υ (canonicalWireCost u.val) at hrFirst
  change Run B readSafeWireIndex κ θ (canonicalWireCost v.val) at hrSecond
  have huθ : θ.vars "gate.u" = u.val := by
    rw [hrSecond.frame_var "gate.u"
      (by decide)]
    simp [κ, Env.setVar]
  have hsecondCond :
      (Cond.eq (.var "input.valid")
        (.lit 1)).evalB B θ = some true := by
    simpa [hvalidθ] using
      (evalB_condEq
        (evalB_var (B := B) (σ := θ)
          (x := "input.valid")
          (by simpa only [hvalidθ]
            using (show 1 < B by omega)))
        (evalB_lit
          (by omega : 1 < B)))
  let τ := θ.setVar "gate.v" v.val
  have eV : (Expr.var "graph.header.decoded").evalB B θ = some v.val := by
    simpa only [hdecodedV] using
      (evalB_var (B := B) (σ := θ) (x := "graph.header.decoded")
        (by simpa only [hdecodedV] using (show v.val < B by omega)))
  have hrSaveV : Run B
      (.assign "gate.v"
        (.var "graph.header.decoded"))
      θ τ 2 := by
    simpa [τ, Expr.size] using
      (Run.assign (x := "gate.v") eV)
  have hrInner : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.assign "gate.v"
          (.var "graph.header.decoded"))
        .skip) θ τ 12 :=
    (Run.ite_true (d := (.skip : Com))
      hsecondCond hrSaveV).mono
        (by norm_num [Cond.size, Expr.size])
  have hrOuter : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq
          (.assign "gate.u"
            (.var "graph.header.decoded"))
          (.seq readSafeWireIndex
            (.ite (.eq (.var "input.valid")
                (.lit 1))
              (.assign "gate.v"
                (.var "graph.header.decoded"))
              .skip)))
        .skip) υ τ
        (canonicalWireCost v.val + 80) := by
    exact (Run.ite_true (d := (.skip : Com)) hvalidCond
      (hrSaveU.seq (hrSecond.seq hrInner))).mono (by
        norm_num [Cond.size, Expr.size] <;> omega)
  have hRun : Run B readSafeTwoWireFields σ τ
      (canonicalWireCost u.val + (canonicalWireCost v.val + 80)) :=
    hrFirst.seq hrOuter
  refine ⟨τ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    hrSaveV.inpBounded hboundedθ,
    ?_⟩
  · exact hRun.mono (by omega)
  · simpa [τ, Env.setVar] using hnθ
  · simpa [τ, Env.setVar] using huθ
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hcapθ
  · simpa [τ, Env.setVar] using hvalidθ
  · simpa [τ, Env.setVar] using hinθ
  · simpa [τ, Env.setVar] using
      hremainingθ
  · rw [hrSaveV.out_eq (by decide),
      houtθ, hrSaveU.out_eq (by decide),
      houtυ]

end CircuitSafeTwoWireCanonicalRAM
end FairDivision.FE.Hardness
