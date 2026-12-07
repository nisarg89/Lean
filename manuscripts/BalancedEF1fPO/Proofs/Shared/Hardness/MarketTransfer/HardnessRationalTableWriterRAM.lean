import FairDivision.Markets.HyllandZeckhauser.Support.HardnessRationalEntryWriterRAM
import Mathlib.Tactic

/-!
# Costed writer for an already represented rational valuation table

The three parallel RAM arrays contain canonical signs, numerator magnitudes,
and denominators. A single bounded loop emits the public rational-entry bits
in array order. This separates the generic bitstream writer from the FE
expanded-market arithmetic that populates the arrays.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace RationalTableWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open Lax109476Proofs.RamRationalArrays
open LiteralBitEmitterRAM

/-- Public entry bits for a row-major rational list. -/
def tableBitWords (qs : List ℚ) : List ℕ :=
  qs.flatMap (fun q => bitWords (FairDivision.FE.rationalEntryBits q))

/-- Load the canonical fields of one entry directly into the registers
expected by the public rational-entry writer. -/
def loadEntry (a : String) : Com :=
  .seq (.assign "rat.s" (.get (a ++ ".s") (.var "vec.i")))
    (.seq (.assign "rat.n" (.get (a ++ ".n") (.var "vec.i")))
      (.assign "rat.d" (.get (a ++ ".d") (.var "vec.i"))))

theorem loadEntry_spec
    (B : ℕ) (a : String) (qs : List ℚ) (i : ℕ)
    (hi : i < qs.length) (hB : 1 < B) (hiB : i < B)
    (hn : qs[i].num.natAbs < B) (hd : qs[i].den < B) :
    Spec B
      (fun σ => Represents a qs σ ∧ σ.vars "vec.i" = i)
      (loadEntry a)
      (fun σ τ =>
        τ.vars "rat.s" = rationalSign qs[i] ∧
        τ.vars "rat.n" = qs[i].num.natAbs ∧
        τ.vars "rat.d" = qs[i].den ∧
        τ.vars "vec.i" = i ∧
        τ.arrs = σ.arrs ∧ τ.out = σ.out)
      9 := by
  rintro σ ⟨⟨hσs, hσn, hσd⟩, hσi⟩
  have hsB := (rationalSign_le_one qs[i]).trans_lt hB
  have hsl : i < (σ.arrs (a ++ ".s")).length := by
    rw [hσs, List.length_map]
    exact hi
  have hnl : i < (σ.arrs (a ++ ".n")).length := by
    rw [hσn, List.length_map]
    exact hi
  have hdl : i < (σ.arrs (a ++ ".d")).length := by
    rw [hσd, List.length_map]
    exact hi
  have hsg : (σ.arrs (a ++ ".s")).getD i 0 =
      rationalSign qs[i] := by
    rw [hσs]
    exact map_getD _ _ _ hi
  have hng : (σ.arrs (a ++ ".n")).getD i 0 =
      qs[i].num.natAbs := by
    rw [hσn]
    exact map_getD _ _ _ hi
  have hdg : (σ.arrs (a ++ ".d")).getD i 0 =
      qs[i].den := by
    rw [hσd]
    exact map_getD _ _ _ hi
  run_vcg
  all_goals simp_all [loadEntry]

/-- One source entry has been emitted for each index below `vec.i`. -/
def Invariant (a : String) (qs : List ℚ) (O : List ℕ)
    (N : ℕ) (σ : Env) : Prop :=
  Represents a qs σ ∧
  σ.vars "vec.i" ≤ N ∧
  σ.vars "table.count" = N ∧
  σ.out = O ++ tableBitWords (qs.take (σ.vars "vec.i"))

/-- Load, emit, and advance one physical table cell. -/
def emitEntryStep (a : String) : Com :=
  .seq (loadEntry a)
    (.seq RationalEntryWriterRAM.emitRationalEntry
      (.assign "vec.i" (.add (.var "vec.i") (.lit 1))))

theorem emitEntryStep_spec
    (B N L : ℕ) (a : String) (qs : List ℚ) (O : List ℕ)
    (hB : 2 < B) (hNB : N < B) (hN : N ≤ qs.length)
    (hfields : ∀ q ∈ qs,
      2 * q.num.natAbs + 1 < B ∧ q.den < B)
    (hsize : ∀ q ∈ qs,
      (Equiv.intEquivNat q.num).size + q.den.size ≤ L) :
    Spec B
      (fun σ => Invariant a qs O N σ ∧ σ.vars "vec.i" < N)
      (emitEntryStep a)
      (fun σ τ => Invariant a qs O N τ ∧
        τ.vars "vec.i" = σ.vars "vec.i" + 1)
      (37 + 23 * L) := by
  intro σ ⟨⟨hrepr, hle, hcount, hout⟩, hlt⟩
  let i := σ.vars "vec.i"
  have hi : i < qs.length := hlt.trans_le hN
  have hiB : i < B := hlt.trans hNB
  have hi1B : i + 1 < B := by omega
  have hentryMem : qs[i] ∈ qs := List.getElem_mem hi
  obtain ⟨hnumB, hdenB⟩ := hfields qs[i] hentryMem
  have hmagB : qs[i].num.natAbs < B := by omega
  obtain ⟨υ, hload, hs, hn, hd, hidxυ, harrυ, houtυ⟩ :=
    loadEntry_spec B a qs i hi (by omega) hiB hmagB hdenB
      σ ⟨hrepr, rfl⟩
  obtain ⟨θ, hemit, houtθ⟩ :=
    RationalEntryWriterRAM.emitRationalEntry_spec
      B qs[i] hB hnumB hdenB υ ⟨hs, hn, hd⟩
  have hidxθ : θ.vars "vec.i" = i := by
    rw [hemit.frame_var "vec.i" (by decide)]
    exact hidxυ
  have hcountθ : θ.vars "table.count" = N := by
    rw [hemit.frame_var "table.count" (by decide)]
    rw [hload.frame_var "table.count" (by simp [loadEntry, Com.wvars])]
    exact hcount
  have harrθ : Represents a qs θ := by
    have hθarr : θ.arrs = υ.arrs := by
      funext b
      exact hemit.frame_arr b (by change b ∉ ([] : List String); simp)
    simpa only [Represents, hθarr, harrυ] using hrepr
  have hidxEval : (Expr.var "vec.i").evalB B θ = some i := by
    simpa only [hidxθ] using
      (evalB_var (B := B) (σ := θ) (x := "vec.i")
        (by simpa only [hidxθ] using hiB))
  have hnext :
      (Expr.add (.var "vec.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (op:=.add) hidxEval
        (evalB_lit (by omega : 1 < B))
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := θ.setVar "vec.i" (i + 1)
  have hinc : Run B
      (.assign "vec.i" (.add (.var "vec.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using Run.assign hnext
  have hτout : τ.out = O ++ tableBitWords (qs.take (i + 1)) := by
    change θ.out = _
    rw [houtθ, houtυ, hout]
    change (O ++ tableBitWords (qs.take i)) ++ bitWords (FairDivision.FE.rationalEntryBits qs[i]) =
      O ++ tableBitWords (qs.take (i + 1))
    rw [List.take_succ_eq_append_getElem hi]
    simp only [tableBitWords, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa [emitEntryStep, τ] using
      (hload.seq (hemit.seq hinc)).mono (K':=37+23*L)
        (by have := hsize qs[i] hentryMem; omega)
  · refine ⟨?_, ?_, ?_, hτout⟩
    · simpa [τ, Represents] using harrθ
    · simp [τ]
      omega
    · simpa [τ] using hcountθ
  · simp [τ, i]

/-- The complete table body, starting after an arbitrary output prefix. -/
def emitTablePrefix (a : String) : Com :=
  .seq (.assign "vec.i" (.lit 0))
    (.while (.lt (.var "vec.i") (.var "table.count"))
      (emitEntryStep a))

theorem emitTablePrefix_spec
    (B N L : ℕ) (a : String) (qs : List ℚ)
    (hB : 2 < B) (hNB : N < B) (hN : N ≤ qs.length)
    (hfields : ∀ q ∈ qs,
      2 * q.num.natAbs + 1 < B ∧ q.den < B)
    (hsize : ∀ q ∈ qs,
      (Equiv.intEquivNat q.num).size + q.den.size ≤ L) :
    Spec B
      (fun σ => Represents a qs σ ∧
        σ.vars "table.count" = N)
      (emitTablePrefix a)
      (fun σ τ =>
        τ.out = σ.out ++ tableBitWords (qs.take N) ∧
        τ.arrs = σ.arrs ∧
        τ.vars "table.count" = N)
      ((41 + 23 * L) * N + 6) := by
  intro σ ⟨harr, hcount⟩
  let I := Invariant a qs σ.out N
  have hstep := emitEntryStep_spec B N L a qs σ.out
    hB hNB hN hfields hsize
  have hle : ∀ ρ, I ρ → ρ.vars "vec.i" ≤ N :=
    fun _ h => h.2.1
  have hlimit : ∀ ρ, I ρ → ρ.vars "table.count" = N :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero "vec.i" "table.count"
    I N (37 + 23 * L) hNB hle hlimit hstep
  have hpre : I (σ.setVar "vec.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Represents] using harr
    · simp
    · simpa using hcount
    · simp [tableBitWords]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have houtτ : τ.out = σ.out ++
      tableBitWords (qs.take N) := by
    simpa only [hidxτ] using hIτ.2.2.2
  have hCost : 37 + 23 * L + 4 = 41 + 23 * L := by omega
  refine ⟨τ, ?_, houtτ, ?_, hIτ.2.2.1⟩
  · simpa only [emitTablePrefix, hCost] using hr
  · exact hr.frame_arrs_eqOn (by rfl)

end RationalTableWriterRAM
end FairDivision.FE.Hardness
