import Algorithms.Complexity.StrongSperner.SourceWords.HardnessStrongSpernerUnaryExactOutputNumericFields
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed register writer for an exact unary count gate

The `count = M` and `slot = 0` tests are performed by the same
program for every decoder.  The last threshold is represented by a
true constant.  All other threshold references are computed from the
last-row base and twice the count.  This file writes the three gate
registers; the decoder-bank store consumes them separately.  Source
only; uncompiled.
-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace StrongSpernerUnaryExactCountRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open StrongSpernerUnaryExactOutputNumericFields

private def putExactConstant : Com :=
  .seq (.assign "source.kind" (.lit 2))
    (.seq (.assign "source.arg0" (.lit 0))
      (.assign "source.arg1" (.lit 0)))

private def putExactNegation : Com :=
  .seq (.assign "source.kind" (.lit 3))
    (.seq (.assign "source.arg0"
      (.add (.add (.var "unary.lastRowBase")
        (.var "unary.twiceCount")) (.lit 3)))
      (.assign "source.arg1" (.lit 0)))

private def putExactConjunction : Com :=
  .seq (.assign "source.kind" (.lit 4))
    (.seq (.assign "source.arg0"
      (.add (.add (.var "unary.lastRowBase")
        (.var "unary.twiceCount")) (.lit 1)))
      (.assign "source.arg1"
        (.add (.var "unary.exactBase")
          (.var "unary.twiceCount"))))

/-- One fixed command for either of the two slots.  The register
`unary.lastRowBase` is the start of the last threshold row. -/
def prepareUnaryExactCount : Com :=
  .seq
    (.assign "unary.twiceCount"
      (.mul (.lit 2) (.var "unary.count")))
    (.ite (.eq (.var "unary.slot") (.lit 0))
      (.ite (.eq (.var "unary.count")
        (.var "unary.M"))
        putExactConstant putExactNegation)
      putExactConjunction)

private theorem evalVar
    {B : ℕ} (σ : Env) (x : String) (v : ℕ)
    (hv : v < B) (hx : σ.vars x = v) :
    (Expr.var x).evalB B σ = some v := by
  simpa [hx] using
    (evalB_var (B := B) (σ := σ) (x := x)
      (by simpa [hx] using hv))

private theorem runLiteralTriple
    (B : ℕ) (hB : 4 < B) (σ : Env) :
    ∃ τ, Run B putExactConstant σ τ 6 ∧
      τ.vars "source.kind" = 2 ∧
      τ.vars "source.arg0" = 0 ∧
      τ.vars "source.arg1" = 0 ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  let υ := σ.setVar "source.kind" 2
  let θ := υ.setVar "source.arg0" 0
  let τ := θ.setVar "source.arg1" 0
  have r0 : Run B (.assign "source.kind" (.lit 2))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit (by omega : 2 < B))
  have r1 : Run B (.assign "source.arg0" (.lit 0))
      υ θ 2 := by
    simpa [θ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  have r2 : Run B (.assign "source.arg1" (.lit 0))
      θ τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  exact ⟨τ, (by simpa [putExactConstant] using r0.seq (r1.seq r2)),
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ]⟩

private theorem evalBasePlus
    {B : ℕ} (σ : Env) (base twice offset : ℕ)
    (hbase : base < B) (htwice : twice < B)
    (hsum : base + twice < B)
    (hresult : base + twice + offset < B)
    (hbaseσ : σ.vars "unary.lastRowBase" = base)
    (htwiceσ : σ.vars "unary.twiceCount" = twice) :
    (Expr.add
      (.add (.var "unary.lastRowBase")
        (.var "unary.twiceCount"))
      (.lit offset)).evalB B σ =
        some (base + twice + offset) := by
  have ebase := evalVar σ "unary.lastRowBase"
    base hbase hbaseσ
  have etwice := evalVar σ "unary.twiceCount"
    twice htwice htwiceσ
  have esum :
      (Expr.add (.var "unary.lastRowBase")
        (.var "unary.twiceCount")).evalB B σ =
          some (base + twice) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ebase etwice
        (by simpa only [hbaseσ, htwiceσ,
          Bop.apply_add] using hsum))
  simpa only [Bop.apply_add] using
    (evalB_bin (op := .add) esum (evalB_lit (by omega : offset < B))
      (by simpa only [hbaseσ, htwiceσ,
        Bop.apply_add] using hresult))

private theorem runNegation
    (B base twice : ℕ) (hB : 4 < B)
    (hbase : base < B) (htwice : twice < B)
    (hsum : base + twice < B)
    (harg : base + twice + 3 < B)
    (σ : Env)
    (hbaseσ : σ.vars "unary.lastRowBase" = base)
    (htwiceσ : σ.vars "unary.twiceCount" = twice) :
    ∃ τ, Run B putExactNegation σ τ 12 ∧
      τ.vars "source.kind" = 3 ∧
      τ.vars "source.arg0" = base + twice + 3 ∧
      τ.vars "source.arg1" = 0 ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  let υ := σ.setVar "source.kind" 3
  let θ := υ.setVar "source.arg0"
    (base + twice + 3)
  let τ := θ.setVar "source.arg1" 0
  have r0 : Run B (.assign "source.kind" (.lit 3))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit (by omega : 3 < B))
  have earg := evalBasePlus υ base twice 3
    hbase htwice hsum harg
    (by simp [υ, hbaseσ])
    (by simp [υ, htwiceσ])
  have r1 : Run B
      (.assign "source.arg0"
        (.add (.add (.var "unary.lastRowBase")
          (.var "unary.twiceCount")) (.lit 3)))
      υ θ 8 := by
    exact (Run.assign earg).mono (by simp [Expr.size])
  have r2 : Run B (.assign "source.arg1" (.lit 0))
      θ τ 2 := by
    simpa [τ, Expr.size] using
      Run.assign (evalB_lit (by omega : 0 < B))
  exact ⟨τ, (by simpa [putExactNegation] using r0.seq (r1.seq r2)),
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ]⟩

private theorem runConjunction
    (B base twice exactBase : ℕ) (hB : 4 < B)
    (hbase : base < B) (htwice : twice < B)
    (hsum : base + twice < B)
    (harg0 : base + twice + 1 < B)
    (hexact : exactBase < B)
    (harg1 : exactBase + twice < B)
    (σ : Env)
    (hbaseσ : σ.vars "unary.lastRowBase" = base)
    (htwiceσ : σ.vars "unary.twiceCount" = twice)
    (hexactσ : σ.vars "unary.exactBase" = exactBase) :
    ∃ τ, Run B putExactConjunction σ τ 14 ∧
      τ.vars "source.kind" = 4 ∧
      τ.vars "source.arg0" = base + twice + 1 ∧
      τ.vars "source.arg1" = exactBase + twice ∧
      τ.arrs = σ.arrs ∧ τ.inp = σ.inp ∧
      τ.out = σ.out := by
  let υ := σ.setVar "source.kind" 4
  let θ := υ.setVar "source.arg0"
    (base + twice + 1)
  let τ := θ.setVar "source.arg1"
    (exactBase + twice)
  have r0 : Run B (.assign "source.kind" (.lit 4))
      σ υ 2 := by
    simpa [υ, Expr.size] using
      Run.assign (evalB_lit (by omega : 4 < B))
  have earg0 := evalBasePlus υ base twice 1
    hbase htwice hsum harg0
    (by simp [υ, hbaseσ])
    (by simp [υ, htwiceσ])
  have r1 : Run B
      (.assign "source.arg0"
        (.add (.add (.var "unary.lastRowBase")
          (.var "unary.twiceCount")) (.lit 1)))
      υ θ 8 := by
    exact (Run.assign earg0).mono (by simp [Expr.size])
  have earg1 :
      (Expr.add (.var "unary.exactBase")
        (.var "unary.twiceCount")).evalB B θ =
          some (exactBase + twice) := by
    have ebase := evalVar θ "unary.exactBase"
      exactBase hexact
      (by simp [θ, υ, hexactσ])
    have etwice := evalVar θ "unary.twiceCount"
      twice htwice
      (by simp [θ, υ, htwiceσ])
    simpa only [Bop.apply_add] using
      (evalB_bin (op := .add) ebase etwice
        (by simpa only [Bop.apply_add]
          using harg1))
  have r2 : Run B
      (.assign "source.arg1"
        (.add (.var "unary.exactBase")
          (.var "unary.twiceCount")))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign earg1
  exact ⟨τ, (by simpa [putExactConjunction] using r0.seq (r1.seq r2)),
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ],
    by simp [τ, θ, υ], by simp [τ, θ, υ]⟩

/-- Fixed-source behavior of the two-slot exact-count selector.
The register triple is the represented decoder gate's numeric
record.  The cost is independent of `M` and `count`. -/
theorem prepareUnaryExactCount_spec
    (M count slot B : ℕ)
    (hB : 4 < B) (hM : M < B)
    (hcount : count < B) (hslot : slot < B)
    (hbase : M + 2 * ((M + 1) * M) < B)
    (htwice : 2 * count < B)
    (hsum : M + 2 * ((M + 1) * M) +
      2 * count < B)
    (hargNext : M + 2 * ((M + 1) * M) +
      2 * count + 3 < B)
    (hexact : unaryDecoderThresholdGates M < B)
    (hargExact : unaryDecoderThresholdGates M +
      2 * count < B) :
    Spec B
      (fun σ => σ.vars "unary.M" = M ∧
        σ.vars "unary.count" = count ∧
        σ.vars "unary.slot" = slot ∧
        σ.vars "unary.lastRowBase" =
          M + 2 * ((M + 1) * M) ∧
        σ.vars "unary.exactBase" =
          unaryDecoderThresholdGates M)
      prepareUnaryExactCount
      (fun σ τ =>
        (τ.vars "source.kind",
         τ.vars "source.arg0",
         τ.vars "source.arg1") =
          exactCountTriple M count slot ∧
        τ.vars "unary.count" = count ∧
        τ.vars "unary.slot" = slot ∧
        τ.arrs = σ.arrs ∧
        τ.inp = σ.inp ∧ τ.out = σ.out)
      100 := by
  intro σ ⟨hMσ, hcountσ, hslotσ,
    hbaseσ, hexactσ⟩
  let base := M + 2 * ((M + 1) * M)
  let twice := 2 * count
  let υ := σ.setVar "unary.twiceCount" twice
  have etwo : (Expr.lit 2).evalB B σ =
      some 2 := evalB_lit (by omega)
  have ec := evalVar σ "unary.count" count
    hcount hcountσ
  have etwice :
      (Expr.mul (.lit 2) (.var "unary.count")).evalB B σ = some twice := by
    simpa only [Bop.apply_mul] using
      (evalB_bin (op := .mul) etwo ec
        (by simpa only [hcountσ, Bop.apply_mul]
          using htwice))
  have rTwice : Run B
      (.assign "unary.twiceCount"
        (.mul (.lit 2) (.var "unary.count")))
      σ υ 4 := by
    simpa [υ, Expr.size] using Run.assign etwice
  have eslot :
      (Cond.eq (.var "unary.slot") (.lit 0)).evalB B υ = some (decide (slot = 0)) := by
    exact evalB_condEq
      (evalVar υ "unary.slot" slot hslot
        (by simp [υ, hslotσ]))
      (evalB_lit (by omega : 0 < B))
  have ecount :
      (Cond.eq (.var "unary.count")
        (.var "unary.M")).evalB B υ =
          some (decide (count = M)) := by
    exact evalB_condEq
      (evalVar υ "unary.count" count hcount
        (by simp [υ, hcountσ]))
      (evalVar υ "unary.M" M hM
        (by simp [υ, hMσ]))
  by_cases hs : slot = 0
  · by_cases hlast : count = M
    · obtain ⟨τ, hr, hk, ha0, ha1,
        harr, hin, hout⟩ :=
        runLiteralTriple B hB υ
      have rBranch : Run B
          (.ite (.eq (.var "unary.count")
            (.var "unary.M"))
            putExactConstant putExactNegation)
          υ τ 40 := by
        exact (Run.ite_true
          (by simpa [hlast] using ecount)
          hr).mono (by simp [Cond.size] <;> omega)
      have rSlot : Run B
          (.ite (.eq (.var "unary.slot") (.lit 0))
            (.ite (.eq (.var "unary.count")
              (.var "unary.M"))
              putExactConstant putExactNegation)
            putExactConjunction)
          υ τ 96 := by
        exact (Run.ite_true
          (by simpa [hs] using eslot)
          rBranch).mono (by simp [Cond.size] <;> omega)
      exact ⟨τ,
        by simpa [prepareUnaryExactCount] using
          rTwice.seq rSlot,
        by simp [exactCountTriple, hs, hlast,
          hk, ha0, ha1],
        by rw [rSlot.frame_var "unary.count"
          (by decide), rTwice.frame_var
          "unary.count" (by decide)]; exact hcountσ,
        by rw [rSlot.frame_var "unary.slot"
          (by decide), rTwice.frame_var
          "unary.slot" (by decide)]; exact hslotσ,
        by rw [harr]; simp [υ],
        by rw [hin]; simp [υ],
        by rw [hout]; simp [υ]⟩
    · obtain ⟨τ, hr, hk, ha0, ha1,
        harr, hin, hout⟩ :=
        runNegation B base twice hB
          hbase htwice hsum hargNext υ
          (by simpa [base, υ] using hbaseσ)
          (by simp [υ, twice])
      have rBranch : Run B
          (.ite (.eq (.var "unary.count")
            (.var "unary.M"))
            putExactConstant putExactNegation)
          υ τ 40 := by
        exact (Run.ite_false
          (by simpa [hlast] using ecount)
          hr).mono (by simp [Cond.size] <;> omega)
      have rSlot : Run B
          (.ite (.eq (.var "unary.slot") (.lit 0))
            (.ite (.eq (.var "unary.count")
              (.var "unary.M"))
              putExactConstant putExactNegation)
            putExactConjunction)
          υ τ 96 := by
        exact (Run.ite_true
          (by simpa [hs] using eslot)
          rBranch).mono (by simp [Cond.size] <;> omega)
      exact ⟨τ,
        by simpa [prepareUnaryExactCount] using
          rTwice.seq rSlot,
        by simp [exactCountTriple, hs, hlast,
          base, twice, hk, ha0, ha1] <;> omega,
        by rw [rSlot.frame_var "unary.count"
          (by decide), rTwice.frame_var
          "unary.count" (by decide)]; exact hcountσ,
        by rw [rSlot.frame_var "unary.slot"
          (by decide), rTwice.frame_var
          "unary.slot" (by decide)]; exact hslotσ,
        by rw [harr]; simp [υ],
        by rw [hin]; simp [υ],
        by rw [hout]; simp [υ]⟩
  · obtain ⟨τ, hr, hk, ha0, ha1,
      harr, hin, hout⟩ :=
      runConjunction B base twice
        (unaryDecoderThresholdGates M)
        hB hbase htwice hsum
        (by omega) hexact hargExact
        υ
        (by simpa [base, υ] using hbaseσ)
        (by simp [υ, twice])
        (by simpa [υ] using hexactσ)
    have rSlot : Run B
        (.ite (.eq (.var "unary.slot") (.lit 0))
          (.ite (.eq (.var "unary.count")
            (.var "unary.M"))
            putExactConstant putExactNegation)
          putExactConjunction)
        υ τ 96 := by
      exact (Run.ite_false
        (by simpa [hs] using eslot)
        hr).mono (by simp [Cond.size] <;> omega)
    exact ⟨τ,
      by simpa [prepareUnaryExactCount] using
        rTwice.seq rSlot,
      by simp [exactCountTriple, hs,
        base, twice, hk, ha0, ha1] <;> omega,
      by rw [rSlot.frame_var "unary.count"
        (by decide), rTwice.frame_var
        "unary.count" (by decide)]; exact hcountσ,
      by rw [rSlot.frame_var "unary.slot"
        (by decide), rTwice.frame_var
        "unary.slot" (by decide)]; exact hslotσ,
      by rw [harr]; simp [υ],
      by rw [hin]; simp [υ],
      by rw [hout]; simp [υ]⟩

end StrongSpernerUnaryExactCountRAM
end FairDivision.FE.Hardness
