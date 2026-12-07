import FairDivision.Markets.HyllandZeckhauser.ThresholdMarket.HardnessThresholdMarketRoleTag
import ArithmeticPrograms.RAM.SparseSelectedMinorWordOutput

/-!
# Costed row-major writer from a represented three-value tag table

The table writer receives the source market's row-major natural tags in an
IMP+ array and emits their exact Boolean rational-entry codes. This fixed
loop accounts for array reads, both conditional tests, literal output, and
the cursor increment. A separate graph-to-tag phase will populate the array.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace MarketTagTableWriterRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM ThreeValueBitEmitterRAM

/-- The Boolean market body represented on the IMP+ natural output tape. -/
def tagTableBitWords (tags : List ℕ) : List ℕ :=
  tags.flatMap (fun tag => bitWords (entryBits tag))

/-- Read one tag, emit its literal rational code, and advance the cursor. -/
def emitTagStep (a : String) : Com :=
  .seq (.assign "entry.tag" (.get a (.var "table.i")))
    (.seq emitEntry
      (.assign "table.i" (.add (.var "table.i") (.lit 1))))

/-- The tag-array prefix already serialized to the output. -/
def TagWriterInvariant
    (a : String) (tags O : List ℕ) (N : ℕ)
    (ρ : Env) : Prop :=
  ρ.arrs a = tags ∧
  ρ.vars "table.i" ≤ N ∧
  ρ.vars "table.count" = N ∧
  ρ.out = O ++ tagTableBitWords (tags.take (ρ.vars "table.i"))

/-- One table-cell output step has a constant cost depending only on the
three fixed entry-code lengths. -/
theorem emitTagStep_spec
    (B N : ℕ) (a : String) (tags O : List ℕ)
    (hB : 2 < B) (hNB : N < B) (hN : N ≤ tags.length)
    (htags : ∀ tag ∈ tags, tag ≤ 2) :
    Spec B
      (fun ρ => TagWriterInvariant a tags O N ρ ∧
        ρ.vars "table.i" < N)
      (emitTagStep a)
      (fun ρ τ =>
        TagWriterInvariant a tags O N τ ∧
        τ.vars "table.i" = ρ.vars "table.i" + 1)
      (16 + 2 * threeValueEntryBitBudget) := by
  intro ρ ⟨⟨harr, hle, hcount, hout⟩, hlt⟩
  let i := ρ.vars "table.i"
  have hi : i < tags.length := hlt.trans_le hN
  have hiB : i < B := hlt.trans hNB
  have hi1B : i + 1 < B := by omega
  have hidx : (Expr.var "table.i").evalB B ρ = some i := by
    simpa only [i] using
      (evalB_var (B := B) (σ := ρ) (x := "table.i") hiB)
  have hcell : (ρ.arrs a)[i]? = some tags[i] := by
    rw [harr]
    simp
  have htag : tags[i] ≤ 2 :=
    htags tags[i] (List.getElem_mem hi)
  have htagB : tags[i] < B := by omega
  have hget : (Expr.get a (.var "table.i")).evalB B ρ =
      some tags[i] := evalB_get hidx hcell htagB
  let υ := ρ.setVar "entry.tag" tags[i]
  have hrLoad : Run B (.assign "entry.tag"
      (.get a (.var "table.i"))) ρ υ 3 := by
    simpa [υ, Expr.size] using (Run.assign hget)
  obtain ⟨θ, hrEntry, houtEntry⟩ :=
    emitEntry_run B hB tags[i] htag υ (by simp [υ])
  have hLiteralFrame (bits : List Bool) :
      (emitLiteralBits bits).wvars = [] ∧
        (emitLiteralBits bits).warrs = [] := by
    induction bits with
    | nil => exact ⟨rfl, rfl⟩
    | cons b rest ih =>
        simpa only [emitLiteralBits, Com.wvars, Com.warrs,
          List.nil_append] using ih
  have hLiteralVars : ∀ bits, (emitLiteralBits bits).wvars = [] :=
    fun bits => (hLiteralFrame bits).1
  have hLiteralArrs : ∀ bits, (emitLiteralBits bits).warrs = [] :=
    fun bits => (hLiteralFrame bits).2
  have hEntryVars : emitEntry.wvars = [] := by
    simp only [emitEntry, Com.wvars, emitZeroEntry, emitHalfEntry,
      emitOneEntry, hLiteralVars, List.nil_append]
  have hEntryArrs : emitEntry.warrs = [] := by
    simp only [emitEntry, Com.warrs, emitZeroEntry, emitHalfEntry,
      emitOneEntry, hLiteralArrs, List.nil_append]
  have hiθ : θ.vars "table.i" = i := by
    rw [hrEntry.frame_var "table.i" (by simp only [hEntryVars, List.not_mem_nil, not_false_eq_true])]
    simp [υ, i]
  have hcountθ : θ.vars "table.count" = N := by
    rw [hrEntry.frame_var "table.count" (by simp only [hEntryVars, List.not_mem_nil, not_false_eq_true])]
    simpa [υ] using hcount
  have harrθ : θ.arrs a = tags := by
    rw [hrEntry.frame_arr a (by simp only [hEntryArrs, List.not_mem_nil, not_false_eq_true])]
    simpa [υ] using harr
  have hidxθ : (Expr.var "table.i").evalB B θ = some i := by
    have hiθB : θ.vars "table.i" < B := by simpa [hiθ] using hiB
    simpa only [hiθ] using
      (evalB_var (B := B) (σ := θ) (x := "table.i") hiθB)
  have honeθ : (Expr.lit 1).evalB B θ = some 1 :=
    evalB_lit (by omega)
  have hnext :
      (Expr.add (.var "table.i") (.lit 1)).evalB B θ =
        some (i + 1) := by
    simpa only [Bop.apply_add] using
      (evalB_bin (B := B) (op := Bop.add)
        (e := Expr.var "table.i") (f := Expr.lit 1)
        (σ := θ) (m := i) (n := 1) hidxθ honeθ
        (by simpa only [Bop.apply_add] using hi1B))
  let τ := θ.setVar "table.i" (i + 1)
  have hrInc : Run B
      (.assign "table.i" (.add (.var "table.i") (.lit 1)))
      θ τ 4 := by
    simpa [τ, Expr.size] using (Run.assign hnext)
  have houtτ : τ.out =
      O ++ tagTableBitWords (tags.take (i + 1)) := by
    change θ.out = _
    rw [houtEntry]
    have houtυ : υ.out = ρ.out := rfl
    have houtρ : ρ.out = O ++ tagTableBitWords (tags.take i) := hout
    have hwords : tagTableBitWords (tags.take (i + 1)) =
        tagTableBitWords (tags.take i) ++ bitWords (entryBits tags[i]) := by
      rw [List.take_succ_eq_append_getElem hi]
      simp only [tagTableBitWords, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [houtυ, houtρ, hwords, List.append_assoc]
  refine ⟨τ, ?_, ?_, ?_⟩
  · simpa only [emitTagStep] using
      (hrLoad.seq (hrEntry.seq hrInc)).mono
        (K' := 16 + 2 * threeValueEntryBitBudget) (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [τ] using harrθ
    · simp [τ]
      omega
    · simpa [τ] using hcountθ
    · exact houtτ
  · simp [τ, i]

/-- A fixed IMP+ loop emits the complete represented prefix of the tag
table. Its cost is linear in the number of cells. -/
def emitTagPrefix (a : String) : Com :=
  .seq (.assign "table.i" (.lit 0))
    (.while (.lt (.var "table.i") (.var "table.count"))
      (emitTagStep a))

theorem emitTagPrefix_spec
    (B N : ℕ) (a : String) (tags : List ℕ)
    (hB : 2 < B) (hNB : N < B) (hN : N ≤ tags.length)
    (htags : ∀ tag ∈ tags, tag ≤ 2) :
    Spec B
      (fun σ => σ.arrs a = tags ∧
        σ.vars "table.count" = N)
      (emitTagPrefix a)
      (fun σ τ =>
        τ.out = σ.out ++ tagTableBitWords (tags.take N) ∧
        τ.arrs = σ.arrs ∧
        τ.vars "table.count" = N)
      ((20 + 2 * threeValueEntryBitBudget) * N + 6) := by
  intro σ ⟨harr, hcount⟩
  let I := TagWriterInvariant a tags σ.out N
  have hstep := emitTagStep_spec B N a tags σ.out
    hB hNB hN htags
  have hle : ∀ ρ, I ρ → ρ.vars "table.i" ≤ N :=
    fun _ h => h.2.1
  have hlimit : ∀ ρ, I ρ → ρ.vars "table.count" = N :=
    fun _ h => h.2.2.1
  have hloop := Spec.forRangeZero "table.i" "table.count"
    I N (16 + 2 * threeValueEntryBitBudget)
    hNB hle hlimit hstep
  have hpre : I (σ.setVar "table.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using harr
    · simp
    · simpa using hcount
    · simp [tagTableBitWords]
  obtain ⟨τ, hr, hIτ, hidxτ⟩ := hloop σ hpre
  have houtτ : τ.out = σ.out ++
      tagTableBitWords (tags.take N) := by
    have h := hIτ.2.2.2
    simpa only [hidxτ] using h
  have hcost : 16 + 2 * threeValueEntryBitBudget + 4 =
      20 + 2 * threeValueEntryBitBudget := by omega
  refine ⟨τ, ?_, houtτ, ?_, hIτ.2.2.1⟩
  · simpa only [emitTagPrefix, hcost] using hr
  · have hLiteralArrs : ∀ bits, (emitLiteralBits bits).warrs = [] := by
      intro bits
      induction bits with
      | nil => rfl
      | cons b rest ih =>
          simpa only [emitLiteralBits, Com.warrs, List.nil_append] using ih
    have hEntryArrs : emitEntry.warrs = [] := by
      simp only [emitEntry, Com.warrs, emitZeroEntry, emitHalfEntry,
        emitOneEntry, hLiteralArrs, List.nil_append]
    apply hr.frame_arrs_eqOn
    simp only [Com.warrs, emitTagStep, hEntryArrs, List.nil_append]

end MarketTagTableWriterRAM
end FairDivision.FE.Hardness
