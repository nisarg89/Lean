import FairDivision.Markets.HyllandZeckhauser.Encoding.Trace.HardnessHZHighBaseStepRAM

/-!
# Complete high-good base table from the prepared market arrays

This fixed counted pass visits every source vertex and writes the starting
price index of its 32 consecutive high goods. It reuses the graph-degree
and listed-good-prefix arrays already produced for the market serializer.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace ThresholdMarketScale

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open MarketTagArrayPrefix

variable {n : ℕ} (s : ThresholdMarketScale)
    (G : ThresholdGraph n) (hG : G.IsAdmissible)

/-- Prefix-filled invariant for the target high-base array. -/
def HighBasesInvariant (ρ : Env) : Prop :=
  PrefixFilled (s.highBlockBaseArray G)
    (ρ.arrs "hz.highBases") (ρ.vars "hz.base.i") ∧
  ρ.arrs "graph.outdegree" = graphOutDegreeWords G ∧
  ρ.arrs "market.goodPrefix" =
    s.goodBlockPrefixWords G ∧
  ρ.vars "hz.base.count" = n

/-- Counted pass after `hz.base.count` has been assigned. -/
def buildHighBasesCore : Com :=
  .seq (.assign "hz.base.i" (.lit 0))
    (.while (.lt (.var "hz.base.i")
      (.var "hz.base.count"))
      (s.buildHighBaseStep))

/-- Populate the count and run the high-base pass. -/
def buildHighBases : Com :=
  .seq (.assign "hz.base.count" (.lit n))
    (s.buildHighBasesCore)

include hG in
/-- The target array equals the exact source-vertex block starts after
the counted pass. -/
theorem buildHighBasesCore_spec
    (B : ℕ) (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        σ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        (σ.arrs "hz.highBases").length = n ∧
        σ.vars "hz.base.count" = n)
      (s.buildHighBasesCore)
      (fun σ τ =>
        τ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        τ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.vars "hz.base.count" = n ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      (19 * n + 6) := by
  let I := s.HighBasesInvariant G
  have hstep : Spec B
      (fun ρ => I ρ ∧ ρ.vars "hz.base.i" < n)
      (s.buildHighBaseStep)
      (fun ρ υ => I υ ∧
        υ.vars "hz.base.i" =
          ρ.vars "hz.base.i" + 1)
      15 := by
    intro ρ ⟨hI, hlt⟩
    let v : Fin n := ⟨ρ.vars "hz.base.i", hlt⟩
    obtain ⟨υ, hrun, hfilled, hiυ,
      hdegreeυ, hgoodυ, _, _⟩ :=
      s.buildHighBaseStep_run G hG v B
        hnB hmarketB ρ rfl
        hI.2.1 hI.2.2.1 hI.1
    have hcountυ : υ.vars "hz.base.count" = n := by
      rw [hrun.frame_var "hz.base.count" (by simp [buildHighBaseStep, Com.wvars])]
      exact hI.2.2.2
    refine ⟨υ, hrun, ?_, ?_⟩
    · exact ⟨by simpa [v, hiυ] using hfilled,
        hdegreeυ, hgoodυ, hcountυ⟩
    · simpa [v] using hiυ
  have hle : ∀ ρ, I ρ →
      ρ.vars "hz.base.i" ≤ n := by
    intro ρ hI
    have h := hI.1.2.1
    simpa [s.highBlockBaseArray_length G]
      using h
  have hcount : ∀ ρ, I ρ →
      ρ.vars "hz.base.count" = n :=
    fun _ hI => hI.2.2.2
  have hloop := Spec.forRangeZero
    "hz.base.i" "hz.base.count" I n 15
    (by omega) hle hcount hstep
  intro σ ⟨hdegree, hgood, hlen, hcountσ⟩
  have hpre : I (σ.setVar "hz.base.i" 0) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htarget :
          (σ.arrs "hz.highBases").length =
            (s.highBlockBaseArray G).length := by
        simpa [s.highBlockBaseArray_length G] using hlen
      simpa [I] using
        (PrefixFilled.zero
          (s.highBlockBaseArray G)
          (σ.arrs "hz.highBases") htarget)
    · simpa [I] using hdegree
    · simpa [I] using hgood
    · simpa [I, Env.setVar] using hcountσ
  obtain ⟨τ, hrun, hIτ, hiτ⟩ :=
    hloop σ hpre
  have hfull : τ.arrs "hz.highBases" =
      s.highBlockBaseArray G := by
    apply PrefixFilled.finish
    simpa only [hiτ, s.highBlockBaseArray_length G]
      using hIτ.1
  refine ⟨τ, by simpa [buildHighBasesCore]
    using hrun, hfull,
    hIτ.2.1, hIτ.2.2.1,
    hIτ.2.2.2, ?_, ?_⟩
  · exact hrun.frame_inp (by simp [buildHighBaseStep, Com.reads])
  · exact hrun.out_eq (by simp [buildHighBaseStep, Com.NoWrite])

include hG in
/-- The complete initializer starts from zeroed high-base memory of the
correct extent and the graph preprocessing arrays. -/
theorem buildHighBases_spec
    (B : ℕ) (hnB : n + 1 < B)
    (hmarketB : s.marketSize G < B) :
    Spec B
      (fun σ =>
        σ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        σ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        (σ.arrs "hz.highBases").length = n)
      (s.buildHighBases (n := n))
      (fun σ τ =>
        τ.arrs "hz.highBases" =
          s.highBlockBaseArray G ∧
        τ.arrs "graph.outdegree" =
          graphOutDegreeWords G ∧
        τ.arrs "market.goodPrefix" =
          s.goodBlockPrefixWords G ∧
        τ.inp = σ.inp ∧
        τ.out = σ.out)
      (19 * n + 8) := by
  intro σ ⟨hdegree, hgood, hlen⟩
  let υ := σ.setVar "hz.base.count" n
  have hassign : Run B
      (.assign "hz.base.count" (.lit n))
      σ υ 2 := by
    simpa [υ] using
      (Run.assign (evalB_lit (B := B) (σ := σ)
        (by omega : n < B)))
  obtain ⟨τ, hcore, hbases, hdegreeτ,
    hgoodτ, _, hinpτ, houtτ⟩ :=
    s.buildHighBasesCore_spec G hG B hnB hmarketB
      υ ⟨by simpa [υ] using hdegree,
        by simpa [υ] using hgood,
        by simpa [υ] using hlen,
        by simp [υ]⟩
  refine ⟨τ, ?_, hbases, hdegreeτ,
    hgoodτ, ?_, ?_⟩
  · have hCost : 2 + (19 * n + 6) = 19 * n + 8 := by omega
    simpa only [buildHighBases, hCost] using hassign.seq hcore
  · exact hinpτ
  · exact houtτ

end ThresholdMarketScale
end FairDivision.FE.Hardness
