import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceTableRAM
import Lax808846Proofs.Lib.Fill
import Lax109476Proofs.RamInput

/-!
# Initial HZ answer tape and zero-price array

The IMP+ initial environment has zeroed arrays. A canonical rational zero
requires denominator one, so this phase fills precisely the denominator
array, then reads the physical input-length prefix. The graph high-block
bases and four affine constants are initialized by a separate graph phase.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZAnswerInitRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax808846Proofs.Reasoning.Lib
open Lax109476Proofs.RamRationalArrays
open Lax109476Proofs.RamInput
open LiteralBitEmitterRAM

/-- Fill the price denominator array with ones, then remove the physical
input-length prefix and initialize the safe-read counters. -/
def initializePriceAndInput (A : ℕ) : Com :=
  .seq (.assign "hz.price.count" (.lit A))
    (.seq
      (.seq (.assign "hz.price.init.i" (.lit 0))
        (.while
          (.lt (.var "hz.price.init.i")
            (.var "hz.price.count"))
          (Fill.put "hz.price.d" "hz.price.init.i"
            (.lit 1))))
      startInput)

/-- The only nonzero price-field initialization is one denominator per
market good. The input length is read from the prefixed physical tape. -/
theorem initializePriceAndInput_spec
    (B A : ℕ) (bits : List Bool)
    (hB : 1 < B) (hA : A < B) :
    Spec B
      (fun σ =>
        σ.arrs "hz.price.s" = List.replicate A 0 ∧
        σ.arrs "hz.price.n" = List.replicate A 0 ∧
        σ.arrs "hz.price.d" = List.replicate A 0 ∧
        σ.inp = bits.length :: bitWords bits ∧
        σ.InpBounded B)
      (initializePriceAndInput A)
      (fun σ τ =>
        Represents "hz.price" (List.replicate A 0) τ ∧
        τ.inp = bitWords bits ∧
        τ.vars "input.remaining" = (bitWords bits).length ∧
        τ.vars "input.valid" = 1 ∧
        τ.InpBounded B ∧
        τ.out = σ.out)
      (11 * A + 11) := by
  intro σ ⟨hs, hn, hd, hinp, hbounded⟩
  let υ := σ.setVar "hz.price.count" A
  have hset : Run B (.assign "hz.price.count" (.lit A))
      σ υ 2 := by
    simpa [υ] using
      (Run.assign (evalB_lit (B := B) (σ := σ) hA))
  have hcount : υ.vars "hz.price.count" = A := by
    simp [υ, Env.setVar]
  have hdυ : υ.arrs "hz.price.d" =
      List.replicate A 0 := by
    simpa [υ] using hd
  have hfillSpec :=
    Fill.loop_spec B A "hz.price.d" "hz.price.init.i"
      "hz.price.count" (.lit 1) (fun _ => 1)
      (by decide) hA
      (by
        intro ρ _ _ _
        exact evalB_lit (B := B) (σ := ρ) hB)
  obtain ⟨θ, hfill, hfilled, _⟩ :=
    hfillSpec υ
      ⟨⟨fun _ => 0,
        by simpa [replicate_eq_arrOf] using hdυ⟩,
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
    simpa [υ] using hs
  have hnθ : θ.arrs "hz.price.n" =
      List.replicate A 0 := by
    rw [hfill.frame_arr "hz.price.n" (by decide)]
    simpa [υ] using hn
  have hinpθ : θ.inp =
      bits.length :: bitWords bits := by
    rw [hfill.frame_inp (by decide)]
    simpa [υ] using hinp
  have hboundedθ : θ.InpBounded B :=
    hfill.inpBounded (hset.inpBounded hbounded)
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
  have hout : τ.out = σ.out := by
    rw [hstart.out_eq (by decide),
      hfill.out_eq (by decide),
      hset.out_eq (by simp [Com.NoWrite])]
  refine ⟨τ, ?_, hprice, hinpτ,
    hremainingτ, hvalidτ, hboundedτ, hout⟩
  exact (hset.seq (hfill.seq hstart)).mono
    (by simp only [Expr.size]; omega)

/-- With these array extents, the IMP+ zero-memory state satisfies the
precondition of the concrete HZ answer initializer. -/
theorem initEnv_price_pre
    (A : ℕ) (bits : List Bool)
    (ext : String → ℕ)
    (hs : ext "hz.price.s" = A)
    (hn : ext "hz.price.n" = A)
    (hd : ext "hz.price.d" = A) :
    let σ := initEnv ext
      (bits.length :: bitWords bits)
    σ.arrs "hz.price.s" = List.replicate A 0 ∧
    σ.arrs "hz.price.n" = List.replicate A 0 ∧
    σ.arrs "hz.price.d" = List.replicate A 0 ∧
    σ.inp = bits.length :: bitWords bits := by
  simp [initEnv, hs, hn, hd]


/-- The prefixed Boolean HZ tape is bounded whenever its length fits the
machine word bound. All Boolean payload cells are at most one. -/
theorem initEnv_boolean_input_bounded
    (B : ℕ) (bits : List Bool) (ext : String → ℕ)
    (hB : 1 < B) (hlen : bits.length < B) :
    (initEnv ext (bits.length :: bitWords bits)).InpBounded B := by
  intro v hv
  simp only [initEnv, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact hlen
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    cases b <;> simp [bitWord] <;> omega

/-- Fully concrete zero-memory start for the price arrays and the physical
HZ answer tape. The graph-derived arrays and rational constants are handled
by their own initializer before the accepted decoder is called. -/
theorem initializePriceAndInput_from_initEnv
    (B A : ℕ) (bits : List Bool) (ext : String → ℕ)
    (hB : 1 < B) (hA : A < B)
    (hlen : bits.length < B)
    (hs : ext "hz.price.s" = A)
    (hn : ext "hz.price.n" = A)
    (hd : ext "hz.price.d" = A) :
    ∃ τ, Run B (initializePriceAndInput A)
        (initEnv ext (bits.length :: bitWords bits)) τ
        (11 * A + 11) ∧
      Represents "hz.price" (List.replicate A 0) τ ∧
      τ.inp = bitWords bits ∧
      τ.vars "input.remaining" = (bitWords bits).length ∧
      τ.vars "input.valid" = 1 ∧
      τ.InpBounded B ∧
      τ.out = [] := by
  let σ := initEnv ext (bits.length :: bitWords bits)
  have hpre := initEnv_price_pre A bits ext hs hn hd
  have hinput := initEnv_boolean_input_bounded
    B bits ext hB hlen
  obtain ⟨τ, hrun, hrep, hinp, hremaining,
    hvalid, hbounded, hout⟩ :=
    initializePriceAndInput_spec B A bits hB hA
      σ ⟨hpre.1, hpre.2.1, hpre.2.2.1,
        hpre.2.2.2, hinput⟩
  refine ⟨τ, hrun, hrep, hinp,
    hremaining, hvalid, hbounded, ?_⟩
  simpa [σ, initEnv] using hout

end HZAnswerInitRAM
end FairDivision.FE.Hardness
