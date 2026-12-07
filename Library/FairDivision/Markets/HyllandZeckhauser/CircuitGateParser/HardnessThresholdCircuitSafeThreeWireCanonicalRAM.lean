import FairDivision.Markets.HyllandZeckhauser.CircuitGateParser.HardnessThresholdCircuitSafeTwoWireCanonicalRAM
import Mathlib.Tactic

/-!
# Canonical three-wire gate fields

The third field follows the same bounded public wire codec. The
first two registers are framed through the last read and saved with
the third. Source staged without elaboration.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace CircuitSafeThreeWireCanonicalRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open CircuitSafeGateRecordProgram
open CircuitSafeWireIndexRAM
open CircuitSafeWireIndexCanonicalRAM
open CircuitSafeTwoWireCanonicalRAM
open CircuitCappedBinaryLoopRAM
open LiteralBitEmitterRAM

/-- The fixed three-field reader recovers exactly the three public
indices of a genuine NOR or PURIFY gate record. -/
theorem readSafeThreeWireFields_canonical
    {n B cap : ℕ} (u v w : Fin n)
    (tail : List ℕ)
    (hBu : 2 ^ (Nat.size u.val + 1) < B)
    (hBv : 2 ^ (Nat.size v.val + 1) < B)
    (hBw : 2 ^ (Nat.size w.val + 1) < B)
    (hnB : n < B)
    (hcapB : cap < B)
    (hfitU : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat u.val))
    (hfitV : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat v.val))
    (hfitW : AllHeaderPlacesBelowCap cap
      ⟨0, 1, false, false⟩
      (Computability.encodeNat w.val))
    (hinputB :
      (bitWords (pureWireIndexBits u) ++
        bitWords (pureWireIndexBits v) ++
          bitWords (pureWireIndexBits w) ++
            tail).length < B) :
    Spec B
      (fun σ =>
        σ.vars "circuit.n" = n ∧
        σ.inp = bitWords (pureWireIndexBits u) ++
          bitWords (pureWireIndexBits v) ++
            bitWords (pureWireIndexBits w) ++ tail ∧
        σ.vars "input.remaining" =
          (bitWords (pureWireIndexBits u) ++
            bitWords (pureWireIndexBits v) ++
              bitWords (pureWireIndexBits w) ++
                tail).length ∧
        σ.vars "input.cap" = cap ∧
        σ.vars "input.valid" = 1 ∧
        σ.InpBounded B)
      readSafeThreeWireFields
      (fun σ τ =>
        τ.vars "circuit.n" = n ∧
        τ.vars "gate.u" = u.val ∧
        τ.vars "gate.v" = v.val ∧
        τ.vars "gate.w" = w.val ∧
        τ.vars "input.cap" = cap ∧
        τ.vars "input.valid" = 1 ∧
        τ.inp = tail ∧
        τ.vars "input.remaining" = tail.length ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (canonicalWireCost u.val +
        canonicalWireCost v.val +
        canonicalWireCost w.val + 200) := by
  intro σ ⟨hn, hin, hremaining,
    hcap, hvalid, hbounded⟩
  have hfirstInput :
      (bitWords (pureWireIndexBits u) ++
        bitWords (pureWireIndexBits v) ++
          (bitWords (pureWireIndexBits w) ++
            tail)).length < B := by
    simpa [List.append_assoc] using
      hinputB
  obtain ⟨υ, hrTwo, hnυ, huυ,
    hvυ, hcapυ, hvalidυ,
    hinυ, hremainingυ, hboundedυ,
    houtυ⟩ :=
    (readSafeTwoWireFields_canonical u v
      (bitWords (pureWireIndexBits w) ++
        tail) hBu hBv hnB hcapB
      hfitU hfitV hfirstInput) σ
      ⟨hn,
       by simpa [List.append_assoc]
         using hin,
       by simpa [List.append_assoc]
         using hremaining,
       hcap, hvalid, hbounded⟩
  have hthirdInput :
      (bitWords (pureWireIndexBits w) ++
        tail).length < B := by
    simp only [List.length_append] at hinputB ⊢
    omega
  have hfirstCond :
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
  obtain ⟨θ, hrThird, hnθ,
    hdecodedW, hcapθ, hvalidθ,
    hinθ, hremainingθ, hboundedθ,
    houtθ⟩ :=
    (readSafeWireIndex_canonical w
      tail hBw hnB hcapB hfitW
      hthirdInput) υ
      ⟨hnυ, hinυ, hremainingυ,
       hcapυ, hvalidυ, hboundedυ⟩
  change Run B readSafeWireIndex υ θ (canonicalWireCost w.val) at hrThird
  have huθ : θ.vars "gate.u" = u.val := by
    rw [hrThird.frame_var "gate.u"
      (by decide)]
    exact huυ
  have hvθ : θ.vars "gate.v" = v.val := by
    rw [hrThird.frame_var "gate.v"
      (by decide)]
    exact hvυ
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
  let τ := θ.setVar "gate.w" w.val
  have hDecoded : (Expr.var "graph.header.decoded").evalB B θ = some w.val := by
    rw [← hdecodedW]
    apply evalB_var
    rw [hdecodedW]
    exact w.isLt.trans hnB
  have hrSaveW : Run B
      (.assign "gate.w"
        (.var "graph.header.decoded"))
      θ τ 2 := by
    simpa [τ, Expr.size] using Run.assign (x := "gate.w") hDecoded
  have hrSecondBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.assign "gate.w"
          (.var "graph.header.decoded"))
        .skip) θ τ 12 :=
    (Run.ite_true (d := (.skip : Com))
      hsecondCond hrSaveW).mono
        (by simp [Cond.size, Expr.size])
  have hrFirstBranch : Run B
      (.ite (.eq (.var "input.valid")
          (.lit 1))
        (.seq readSafeWireIndex
          (.ite (.eq (.var "input.valid")
              (.lit 1))
            (.assign "gate.w"
              (.var "graph.header.decoded"))
            .skip))
        .skip) υ τ
      (canonicalWireCost w.val + 100) := by
    exact (Run.ite_true (d := (.skip : Com)) hfirstCond
      (hrThird.seq hrSecondBranch)).mono (by simp [Cond.size, Expr.size] <;> omega)
  refine ⟨τ, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    hrSaveW.inpBounded hboundedθ,
    ?_⟩
  · unfold readSafeThreeWireFields
    exact (hrTwo.seq hrFirstBranch).mono (by omega)
  · simpa [τ, Env.setVar] using hnθ
  · simpa [τ, Env.setVar] using huθ
  · simpa [τ, Env.setVar] using hvθ
  · simp [τ, Env.setVar]
  · simpa [τ, Env.setVar] using hcapθ
  · simpa [τ, Env.setVar] using hvalidθ
  · simpa [τ, Env.setVar] using hinθ
  · simpa [τ, Env.setVar] using
      hremainingθ
  · rw [hrSaveW.out_eq (by decide),
      houtθ, houtυ]

end CircuitSafeThreeWireCanonicalRAM
end FairDivision.FE.Hardness
