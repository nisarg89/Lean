import Algorithms.Complexity.WordPrograms.HardnessLiteralBitEmitterCoreRAM
import Lax808846Proofs.Lib.Fill
import Lax109476Proofs.RamInput
import Lax109476Proofs.RamRationalArrays

/-! Original runtime-count price-array/input initialization, separated from
the graph-dependent high-base and threshold-constant setup. -/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.HZAnswerUniformSetupRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamInput
open FairDivision.FE.Hardness.LiteralBitEmitterRAM

/-- Initialize the price denominator array using a runtime market-size
register, then consume the physical input-length prefix. -/
def uniformPriceAndInputInit : Com :=
  .seq
    (.seq (.assign "hz.price.init.i" (.lit 0))
      (.while
        (.lt (.var "hz.price.init.i")
          (.var "hz.price.count"))
        (Fill.put "hz.price.d" "hz.price.init.i"
          (.lit 1))))
    startInput

/-- The dynamic-count version of the HZ answer price initializer. Its
output and cost differ from the older literal-count version only by the
omitted two-instruction count assignment. -/
theorem uniformPriceAndInputInit_spec
    (B A : ℕ) (bits : List Bool)
    (hB : 1 < B) (hA : A < B) :
    Spec B
      (fun σ =>
        σ.vars "hz.price.count" = A ∧
        σ.arrs "hz.price.s" = List.replicate A 0 ∧
        σ.arrs "hz.price.n" = List.replicate A 0 ∧
        σ.arrs "hz.price.d" = List.replicate A 0 ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      uniformPriceAndInputInit
      (fun σ τ =>
        Represents "hz.price" (List.replicate A 0) τ ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" = (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.vars "hz.price.count" = A ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (11 * A + 9) := by
  intro σ ⟨hcount, hs, hn, hd, hinp, hbounded⟩
  have hfillSpec :=
    Fill.loop_spec B A "hz.price.d" "hz.price.init.i"
      "hz.price.count" (.lit 1) (fun _ => 1)
      (by decide) hA
      (by
        intro ρ _ _ _
        exact evalB_lit (B := B) (σ := ρ) hB)
  obtain ⟨θ, hfill, hfilled, _⟩ :=
    hfillSpec σ
      ⟨⟨fun _ => 0,
        by simpa [replicate_eq_arrOf] using hd⟩,
        hcount⟩
  obtain ⟨g, harray, hg⟩ := hfilled
  have hdθ : θ.arrs "hz.price.d" =
      List.replicate A 1 := by
    calc
      θ.arrs "hz.price.d" = arrOf A g := harray
      _ = arrOf A (fun _ => 1) :=
        arrOf_congr (fun i hi => hg i hi)
      _ = List.replicate A 1 :=
        (replicate_eq_arrOf A 1).symm
  have hsθ : θ.arrs "hz.price.s" =
      List.replicate A 0 := by
    rw [hfill.frame_arr "hz.price.s" (by decide)]
    exact hs
  have hnθ : θ.arrs "hz.price.n" =
      List.replicate A 0 := by
    rw [hfill.frame_arr "hz.price.n" (by decide)]
    exact hn
  have hcountθ : θ.vars "hz.price.count" = A := by
    rw [hfill.frame_var "hz.price.count" (by decide)]
    exact hcount
  have hinpθ : θ.inp =
      bits.length :: bitWords bits := by
    rw [hfill.frame_inp (by decide)]
    exact hinp
  have hboundedθ : θ.InpBounded B :=
    hfill.inpBounded hbounded
  have hlen : bits.length = (bitWords bits).length := by
    simp [bitWords]
  obtain ⟨τ, hstart, hinpτ, hremainingτ,
    hvalidτ, hboundedτ, _⟩ :=
    startInput_spec B (bitWords bits) hB θ
      ⟨by simpa [hlen] using hinpθ, hboundedθ⟩
  have hsτ : τ.arrs "hz.price.s" =
      List.replicate A 0 := by
    rw [hstart.frame_arr "hz.price.s" (by decide)]
    exact hsθ
  have hnτ : τ.arrs "hz.price.n" =
      List.replicate A 0 := by
    rw [hstart.frame_arr "hz.price.n" (by decide)]
    exact hnθ
  have hdτ : τ.arrs "hz.price.d" =
      List.replicate A 1 := by
    rw [hstart.frame_arr "hz.price.d" (by decide)]
    exact hdθ
  have hprice : Represents "hz.price"
      (List.replicate A 0) τ := by
    simpa [Represents, rationalSign] using
      (show τ.arrs "hz.price.s" = List.replicate A 0 ∧
        τ.arrs "hz.price.n" = List.replicate A 0 ∧
        τ.arrs "hz.price.d" = List.replicate A 1 from
        ⟨hsτ, hnτ, hdτ⟩)
  have hcountτ : τ.vars "hz.price.count" = A := by
    rw [hstart.frame_var "hz.price.count" (by decide)]
    exact hcountθ
  have hout : τ.out = σ.out := by
    rw [hstart.out_eq (by decide),
      hfill.out_eq (by decide)]
  refine ⟨τ, ?_, hprice, hinpτ,
    hremainingτ, hvalidτ, hcountτ,
    hboundedτ, hout⟩
  simpa only [uniformPriceAndInputInit] using
    (hfill.seq hstart).mono (K' := 11 * A + 9)
      (by simp only [Expr.size]; omega)

end FairDivision.FE.Hardness.HZAnswerUniformSetupRAM
