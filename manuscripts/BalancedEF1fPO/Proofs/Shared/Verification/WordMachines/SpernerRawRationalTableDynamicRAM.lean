import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalEntryUniformCost
import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerRawRationalTablePrefix
import FairDivision.Markets.HyllandZeckhauser.Equilibrium.HardnessHZPriceEntryRAM
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Fixed data-dependent rational-table input machine

The earlier HZ table parser unrolls one reader per public coordinate.
For a single Section 3 machine, this command instead uses the number
of entries stored in `raw.entryCount`. The loop body is the same proved
exact rational decoder. Its source syntax is independent of both table
dimensions; the cost is quadratic in the physical input-word length.


-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerRawRationalTableDynamicRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open FairDivision.FE.Hardness
open FairDivision.FE.Hardness.LiteralBitEmitterRAM
open HZPriceEntryRAM HZPriceTableRAM HZTaggedEntryLoopRAM
open SpernerRawRationalTablePrefix
open SpernerRawRationalEntryUniformCost

/-- One entry followed by an increment of the row-major flat index. -/
def readTableEntryAndAdvance : Com :=
  .seq (readAndStorePrice "fe.v")
    (.assign "vec.i" (.add (.var "vec.i") (.lit 1)))

/-- A single fixed program for every valuation-table dimension. -/
def readTableDynamic : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while (.lt (.var "vec.i") (.var "raw.entryCount"))
      readTableEntryAndAdvance)

/-- Remaining suffix theorem. The prefix has already been decoded into
its canonical rational arrays; every remaining cell is zero. -/
theorem readTableSuffix_run
    (B L : ℕ) («prefix» : List ℚ)
    (symbols : List (List (Bool ⊕ Bool)))
    (tail : List Bool) (σ : Env)
    (hCountB : «prefix».length + symbols.length < B)
    (hWordB : 2 ^ (L + 1) < B)
    (hSuffixL : (entryBlocksBits symbols ++ tail).length ≤ L)
    (hrep : Represents "fe.v"
      («prefix» ++ List.replicate symbols.length 0) σ)
    (hindex : σ.vars "vec.i" = «prefix».length)
    (hcount : σ.vars "raw.entryCount" =
      «prefix».length + symbols.length)
    (hinp : σ.inp = bitWords (entryBlocksBits symbols ++ tail))
    (hremaining : σ.vars "input.remaining" =
      (bitWords (entryBlocksBits symbols ++ tail)).length)
    (hvalid : σ.vars "input.valid" = 1)
    (hbounded : σ.InpBounded B) :
    ∃ τ, Run B
      (.while (.lt (.var "vec.i") (.var "raw.entryCount"))
        readTableEntryAndAdvance) σ τ
      ((136 * L + 143) * symbols.length + 4) ∧
      Represents "fe.v"
        («prefix» ++ symbols.map decodeRationalSymbolsDirect) τ ∧
      τ.vars "vec.i" = «prefix».length + symbols.length ∧
      τ.vars "raw.entryCount" = «prefix».length + symbols.length ∧
      τ.inp = bitWords tail ∧
      τ.vars "input.remaining" = (bitWords tail).length ∧
      τ.vars "input.valid" = 1 ∧
      τ.out = σ.out := by
  induction symbols generalizing «prefix» σ with
  | nil =>
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "raw.entryCount")).evalB B σ =
              some false := by
        have hiB : «prefix».length < B := by omega
        simpa [hindex, hcount] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
              (by simpa only [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "raw.entryCount")
              (by simpa [hcount] using hiB)))
      refine ⟨σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simpa [readTableEntryAndAdvance, Cond.size,
          Expr.size] using
          (Run.while_false
            (c := readTableEntryAndAdvance) hcond)
      · simpa using hrep
      · simpa using hindex
      · simpa using hcount
      · simpa [entryBlocksBits] using hinp
      · simpa [entryBlocksBits] using hremaining
      · exact hvalid
  | cons head rest ih =>
      have hlength : «prefix».length + (head :: rest).length =
          («prefix».length + 1) + rest.length := by
        simp only [List.length_cons]
        omega
      have hcountNext : («prefix».length + 1) + rest.length < B := by
        simpa only [hlength] using hCountB
      let q := decodeRationalSymbolsDirect head
      let restBits := entryBlocksBits rest ++ tail
      let prices := «prefix» ++ List.replicate (rest.length + 1) (0 : ℚ)
      have hfirst :
          entryBlocksBits (head :: rest) ++ tail =
            framedEntryBits head restBits := by
        simpa [restBits] using next_entry_block head rest tail
      have hentryLen :
          (framedEntryBits head restBits).length ≤ L := by
        simpa [hfirst] using hSuffixL
      have hguards := firstEntry_guards B head restBits L
        hentryLen hWordB
      have hsmall : 2 < B := by
        have htwo : 2 ≤ 2 ^ (L + 1) := by
          calc
            2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (L + 1) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      have hiB : «prefix».length < B := by omega
      have hcountLen : «prefix».length + (head :: rest).length < B :=
        hCountB
      have hcond :
          (Cond.lt (.var "vec.i")
            (.var "raw.entryCount")).evalB B σ =
              some true := by
        have hlt : «prefix».length <
            «prefix».length + (head :: rest).length := by
          rw [hlength]
          omega
        simpa [hindex, hcount, hlt] using
          (evalB_condLt
            (evalB_var (B := B) (σ := σ) (x := "vec.i")
              (by simpa only [hindex] using hiB))
            (evalB_var (B := B) (σ := σ) (x := "raw.entryCount")
              (by simpa only [hcount] using hcountLen)))
      obtain ⟨θ, hread, hrepθ, hiθ,
        hinpθ, hremainingθ, hvalidθ, houtθ⟩ :=
        (readAndStorePrice_spec B «prefix».length
          "fe.v" prices head restBits
          (by simp [prices]) hiB hsmall
          hguards.1 hguards.2)
          σ ⟨by simpa [prices] using hrep,
            hindex,
            by simpa [hfirst] using hinp,
            by simpa [hfirst] using hremaining,
            hvalid, hbounded⟩
      have hcountθ : θ.vars "raw.entryCount" =
          «prefix».length + (head :: rest).length := by
        rw [hread.frame_var "raw.entryCount" (by decide)]
        exact hcount
      have hnextB : «prefix».length + 1 < B := by omega
      have hincEval :
          (Expr.add (.var "vec.i") (.lit 1)).evalB B θ =
            some («prefix».length + 1) := by
        apply evalB_bin
        · simpa only [hiθ] using
            (evalB_var (B := B) (σ := θ) (x := "vec.i")
              (by simpa only [hiθ] using hiB))
        · exact evalB_lit (B := B) (σ := θ) (by omega : 1 < B)
        · simpa [hiθ, Bop.apply_add] using hnextB
      let υ := θ.setVar "vec.i" («prefix».length + 1)
      have hinc : Run B
          (.assign "vec.i" (.add (.var "vec.i") (.lit 1)))
          θ υ 4 := by
        simpa [υ, Expr.size] using Run.assign hincEval
      have hrepυ : Represents "fe.v"
          ((«prefix» ++ [q]) ++
            List.replicate rest.length 0) υ := by
        have hset : prices.set «prefix».length q =
            («prefix» ++ [q]) ++ List.replicate rest.length 0 := by
          simpa only [prices, List.length_map] using
            set_next_zero_cell «prefix» (rest.map decodeRationalSymbolsDirect) q
        rw [← hset]
        simpa only [υ, Represents, Env.setVar] using hrepθ
      have hcountυ : υ.vars "raw.entryCount" =
          («prefix» ++ [q]).length + rest.length := by
        simpa [υ, List.length_append] using hcountθ.trans hlength
      have hindexυ : υ.vars "vec.i" =
          («prefix» ++ [q]).length := by
        simp [υ]
      have htailL : restBits.length ≤ L := by
        have hlen := framedEntryBits_length head restBits
        omega
      obtain ⟨τ, htail, hrepτ, hiτ, hcountτ,
        hinpτ, hremainingτ, hvalidτ, houtτ⟩ :=
        ih («prefix» ++ [q]) υ
          (by simpa only [List.length_append, List.length_singleton] using hcountNext)
          htailL hrepυ hindexυ hcountυ
          (by simpa [υ, restBits] using hinpθ)
          (by simpa [υ, restBits] using hremainingθ)
          (by simpa [υ] using hvalidθ)
          (hinc.inpBounded (hread.inpBounded hbounded))
      have hentryCost :
          100 * head.length +
            36 * (entryDenominatorCode head).size + 99 ≤
            136 * L + 135 := by
        apply oneEntryCost_le
        simp only [framedEntryBits_length, List.length_nil, Nat.add_zero]
        rw [framedEntryBits_length] at hentryLen
        omega
      have hbody : Run B readTableEntryAndAdvance σ υ
          (136 * L + 139) := by
        exact (hread.seq hinc).mono (by
          simpa [readTableEntryAndAdvance] using
            Nat.add_le_add_right hentryCost 4)
      obtain ⟨kb, hkb, hbsBody⟩ := hbody
      obtain ⟨kt, hkt, hbsTail⟩ := htail
      have hwhole : Run B
          (.while (.lt (.var "vec.i")
            (.var "raw.entryCount"))
            readTableEntryAndAdvance) σ τ
          ((136 * L + 143) * (head :: rest).length + 4) := by
        refine ⟨4 + kb + kt, ?_, ?_⟩
        · simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
        · exact .while_true hcond hbsBody hbsTail
      refine ⟨τ, hwhole, ?_, ?_, ?_, hinpτ,
        hremainingτ, hvalidτ, ?_⟩
      · simpa [q, List.map_cons, List.append_assoc] using hrepτ
      · rw [hlength]
        simpa only [List.length_append, List.length_singleton] using hiτ
      · rw [hlength]
        simpa only [List.length_append, List.length_singleton] using hcountτ
      · rw [houtτ, hinc.out_eq (by decide), houtθ]

end FairDivision.FE.SpernerRawRationalTableDynamicRAM
