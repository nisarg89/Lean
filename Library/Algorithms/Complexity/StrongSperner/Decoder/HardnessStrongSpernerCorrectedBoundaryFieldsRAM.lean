import Algorithms.Complexity.StrongSperner.Decoder.HardnessStrongSpernerCorrectedBoundaryNumeric
import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryOutputFieldsRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed four-case boundary-correction field selector

For each coordinate the source program chooses one of the four
manuscript boundary gates. Its six input scalars are exact gate and
raw-label addresses, computed by the preceding address pass. The
same finite command handles every coordinate and slot.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerCorrectedBoundaryFieldsRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerCorrectedBoundaryNumeric
open StrongSpernerUnaryOutputFieldsRAM

def chooseCorrectedBoundaryFields : Com :=
  .ite (.eq (.var "unary.boundary.slot")
      (.lit 0))
    (putOutputRecord 5
      (.var "unary.boundary.exact0")
      (.var "unary.boundary.exact1"))
    (.ite (.eq (.var "unary.boundary.slot")
        (.lit 1))
      (putOutputRecord 3
        (.var "unary.boundary.exactM")
        (.lit 0))
      (.ite (.eq (.var "unary.boundary.slot")
          (.lit 2))
        (putOutputRecord 4
          (.var "unary.boundary.rawOutput")
          (.var "unary.boundary.base1"))
        (putOutputRecord 5
          (.var "unary.boundary.base0")
          (.var "unary.boundary.base2"))))

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ)
      (x := x) (by simpa [hx] using hv))

private theorem runTwoVars
    (B kind a b : ℕ) (x y : String)
    (hB : kind < B) (ha : a < B)
    (hb : b < B) (σ : Env)
    (hx : σ.vars x = a)
    (hy : σ.vars y = b)
    (hkind : x ≠ "source.kind" ∧
      y ≠ "source.kind")
    (harg : y ≠ "source.arg0") :
    ∃ τ, Run B
      (putOutputRecord kind (.var x) (.var y))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (kind, a, b) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, h0, h1,
    harr, hin, hout⟩ :=
    runRecord (a := a) (b := b) σ (.var x) (.var y)
      hB
      (evalVar (σ.setVar "source.kind" kind)
        x a ha (by simp [hkind.1, hx]))
      (evalVar
        ((σ.setVar "source.kind" kind).setVar
          "source.arg0" a)
        y b hb
        (by simp [hkind.2, harg, hy]))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, h0, h1],
    harr, hin, hout⟩

private theorem runVarZero
    (B kind a : ℕ) (x : String)
    (hB : kind < B) (ha : a < B)
    (σ : Env) (hx : σ.vars x = a)
    (hkind : x ≠ "source.kind") :
    ∃ τ, Run B
      (putOutputRecord kind (.var x) (.lit 0))
      σ τ 6 ∧
      (τ.vars "source.kind",
       τ.vars "source.arg0",
       τ.vars "source.arg1") =
        (kind, a, 0) ∧
      τ.arrs = σ.arrs ∧
      τ.inp = σ.inp ∧ τ.out = σ.out := by
  obtain ⟨τ, hr, hk, h0, h1,
    harr, hin, hout⟩ :=
    runRecord (a := a) (b := 0) σ (.var x) (.lit 0)
      hB
      (evalVar (σ.setVar "source.kind" kind)
        x a ha (by simp [hkind, hx]))
      (evalB_lit (B := B) (by omega : 0 < B))
      rfl rfl
  exact ⟨τ, hr,
    by simp [hk, h0, h1],
    harr, hin, hout⟩

theorem chooseCorrectedBoundaryFields_spec
    (N M gates coordinate rawOutput slot B : ℕ)
    (hB : 7 < B)
    (hSlotB : slot < B)
    (hExact0 : exactReference N M 0 coordinate < B)
    (hExact1 : exactReference N M 1 coordinate < B)
    (hExactM : exactReference N M M coordinate < B)
    (hRawOutput : rawOutput < B)
    (hBase0 :
      boundaryReference N M gates coordinate 0 < B)
    (hBase1 :
      boundaryReference N M gates coordinate 1 < B)
    (hBase2 :
      boundaryReference N M gates coordinate 2 < B) :
    Spec B
      (fun σ =>
        σ.vars "unary.boundary.slot" = slot ∧
        σ.vars "unary.boundary.exact0" =
          exactReference N M 0 coordinate ∧
        σ.vars "unary.boundary.exact1" =
          exactReference N M 1 coordinate ∧
        σ.vars "unary.boundary.exactM" =
          exactReference N M M coordinate ∧
        σ.vars "unary.boundary.rawOutput" =
          rawOutput ∧
        σ.vars "unary.boundary.base0" =
          boundaryReference N M gates
            coordinate 0 ∧
        σ.vars "unary.boundary.base1" =
          boundaryReference N M gates
            coordinate 1 ∧
        σ.vars "unary.boundary.base2" =
          boundaryReference N M gates
            coordinate 2)
      chooseCorrectedBoundaryFields
      (fun σ τ =>
        (τ.vars "source.kind",
         τ.vars "source.arg0",
         τ.vars "source.arg1") =
          boundaryTriple N M gates coordinate
            rawOutput slot ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      30 := by
  intro σ ⟨hSlotσ, hExact0σ,
    hExact1σ, hExactMσ,
    hRawσ, hBase0σ,
    hBase1σ, hBase2σ⟩
  have eslot0 :
      (Cond.eq (.var "unary.boundary.slot")
        (.lit 0)).evalB B σ =
          some (decide (slot = 0)) :=
    evalB_condEq
      (evalVar σ "unary.boundary.slot"
        slot hSlotB hSlotσ)
      (evalB_lit (by omega : 0 < B))
  have eslot1 :
      (Cond.eq (.var "unary.boundary.slot")
        (.lit 1)).evalB B σ =
          some (decide (slot = 1)) :=
    evalB_condEq
      (evalVar σ "unary.boundary.slot"
        slot hSlotB hSlotσ)
      (evalB_lit (by omega : 1 < B))
  have eslot2 :
      (Cond.eq (.var "unary.boundary.slot")
        (.lit 2)).evalB B σ =
          some (decide (slot = 2)) :=
    evalB_condEq
      (evalVar σ "unary.boundary.slot"
        slot hSlotB hSlotσ)
      (evalB_lit (by omega : 2 < B))
  by_cases h0 : slot = 0
  · obtain ⟨τ, hr, htriple,
      harr, hin, hout⟩ :=
      runTwoVars B 5
        (exactReference N M 0 coordinate)
        (exactReference N M 1 coordinate)
        "unary.boundary.exact0"
        "unary.boundary.exact1"
        (by omega) hExact0 hExact1
        σ hExact0σ hExact1σ
        (by decide) (by decide)
    have hrun : Run B chooseCorrectedBoundaryFields
        σ τ 30 := by
      exact (Run.ite_true
        (by simpa [h0] using eslot0)
        hr).mono
          (by simp [chooseCorrectedBoundaryFields,
            Cond.size] <;> omega)
    exact ⟨τ, hrun,
      by simpa [boundaryTriple, h0]
        using htriple,
      harr, hin, hout⟩
  · by_cases h1 : slot = 1
    · obtain ⟨τ, hr, htriple,
        harr, hin, hout⟩ :=
        runVarZero B 3
          (exactReference N M M coordinate)
          "unary.boundary.exactM"
          (by omega) hExactM
          σ hExactMσ (by decide)
      have rInner : Run B
          (.ite (.eq (.var "unary.boundary.slot")
            (.lit 1))
            (putOutputRecord 3
              (.var "unary.boundary.exactM")
              (.lit 0))
            (.ite (.eq
              (.var "unary.boundary.slot")
              (.lit 2))
              (putOutputRecord 4
                (.var "unary.boundary.rawOutput")
                (.var "unary.boundary.base1"))
              (putOutputRecord 5
                (.var "unary.boundary.base0")
                (.var "unary.boundary.base2"))))
          σ τ 22 := by
        exact (Run.ite_true
          (by simpa [h1] using eslot1)
          hr).mono (by simp [Cond.size] <;> omega)
      have hrun : Run B chooseCorrectedBoundaryFields
          σ τ 30 := by
        exact (Run.ite_false
          (by simpa [h0] using eslot0)
          rInner).mono
            (by simp [chooseCorrectedBoundaryFields,
              Cond.size] <;> omega)
      exact ⟨τ, hrun,
        by simpa [boundaryTriple, h0, h1]
          using htriple,
        harr, hin, hout⟩
    · by_cases h2 : slot = 2
      · obtain ⟨τ, hr, htriple,
          harr, hin, hout⟩ :=
          runTwoVars B 4 rawOutput
            (boundaryReference N M gates
              coordinate 1)
            "unary.boundary.rawOutput"
            "unary.boundary.base1"
            (by omega) hRawOutput hBase1
            σ hRawσ hBase1σ
            (by decide) (by decide)
        have rMiddle : Run B
            (.ite (.eq
              (.var "unary.boundary.slot")
              (.lit 2))
              (putOutputRecord 4
                (.var "unary.boundary.rawOutput")
                (.var "unary.boundary.base1"))
              (putOutputRecord 5
                (.var "unary.boundary.base0")
                (.var "unary.boundary.base2")))
            σ τ 14 := by
          exact (Run.ite_true
            (by simpa [h2] using eslot2)
            hr).mono (by simp [Cond.size] <;> omega)
        have rInner : Run B
            (.ite (.eq
              (.var "unary.boundary.slot")
              (.lit 1))
              (putOutputRecord 3
                (.var "unary.boundary.exactM")
                (.lit 0))
              (.ite (.eq
                (.var "unary.boundary.slot")
                (.lit 2))
                (putOutputRecord 4
                  (.var "unary.boundary.rawOutput")
                  (.var "unary.boundary.base1"))
                (putOutputRecord 5
                  (.var "unary.boundary.base0")
                  (.var "unary.boundary.base2"))))
            σ τ 22 := by
          exact (Run.ite_false
            (by simpa [h1] using eslot1)
            rMiddle).mono (by simp [Cond.size] <;> omega)
        have hrun : Run B chooseCorrectedBoundaryFields
            σ τ 30 := by
          exact (Run.ite_false
            (by simpa [h0] using eslot0)
            rInner).mono
              (by simp [chooseCorrectedBoundaryFields,
                Cond.size] <;> omega)
        exact ⟨τ, hrun,
          by simpa [boundaryTriple, h0,
            h1, h2] using htriple,
          harr, hin, hout⟩
      · obtain ⟨τ, hr, htriple,
          harr, hin, hout⟩ :=
          runTwoVars B 5
            (boundaryReference N M gates
              coordinate 0)
            (boundaryReference N M gates
              coordinate 2)
            "unary.boundary.base0"
            "unary.boundary.base2"
            (by omega) hBase0 hBase2
            σ hBase0σ hBase2σ
            (by decide) (by decide)
        have rMiddle : Run B
            (.ite (.eq
              (.var "unary.boundary.slot")
              (.lit 2))
              (putOutputRecord 4
                (.var "unary.boundary.rawOutput")
                (.var "unary.boundary.base1"))
              (putOutputRecord 5
                (.var "unary.boundary.base0")
                (.var "unary.boundary.base2")))
            σ τ 14 := by
          exact (Run.ite_false
            (by simpa [h2] using eslot2)
            hr).mono (by simp [Cond.size] <;> omega)
        have rInner : Run B
            (.ite (.eq
              (.var "unary.boundary.slot")
              (.lit 1))
              (putOutputRecord 3
                (.var "unary.boundary.exactM")
                (.lit 0))
              (.ite (.eq
                (.var "unary.boundary.slot")
                (.lit 2))
                (putOutputRecord 4
                  (.var "unary.boundary.rawOutput")
                  (.var "unary.boundary.base1"))
                (putOutputRecord 5
                  (.var "unary.boundary.base0")
                  (.var "unary.boundary.base2"))))
            σ τ 22 := by
          exact (Run.ite_false
            (by simpa [h1] using eslot1)
            rMiddle).mono (by simp [Cond.size] <;> omega)
        have hrun : Run B chooseCorrectedBoundaryFields
            σ τ 30 := by
          exact (Run.ite_false
            (by simpa [h0] using eslot0)
            rInner).mono
              (by simp [chooseCorrectedBoundaryFields,
                Cond.size] <;> omega)
        exact ⟨τ, hrun,
          by simpa [boundaryTriple, h0,
            h1, h2] using htriple,
          harr, hin, hout⟩

end StrongSpernerCorrectedBoundaryFieldsRAM
end FairDivision.FE.Hardness
