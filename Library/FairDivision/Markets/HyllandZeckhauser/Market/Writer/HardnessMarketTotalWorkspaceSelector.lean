import FairDivision.Markets.HyllandZeckhauser.Market.Writer.HardnessMarketPhysicalWriterRAM
import FairDivision.Markets.HyllandZeckhauser.Market.GraphInput.HardnessMarketInputLengthRuntime
import FairDivision.Markets.HyllandZeckhauser.ThresholdGame.Decoding.HardnessThresholdOffsetHZWordTransform
import Mathlib.Tactic

/-!
# Polynomial zeroed workspace selected from a public graph word

The fixed market program needs arrays whose sizes depend on the decoded
public graph. A uniform RAM execution can choose those initial logical
extents from the input word before running its fixed command. Invalid,
nonadmissible, and oversized words receive zero extents. This selector
is a proof-level initial-memory map; its values are not hard-coded into
the market program.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace FairDivision.FE.Hardness
namespace MarketTotalWorkspaceSelector

open ThresholdMarketScale

variable (s : ThresholdMarketScale)

/-- A broad common bound for every graph and market array cell at a
fixed scale. -/
def workspaceLimit (L : ℕ) : ℕ :=
  (L + 1) + L * L +
    L * s.perVertexBuyerBound +
    (L * s.perVertexBuyerBound) *
      (L * s.perVertexBuyerBound)

/-- Rejected but syntactically complete graphs still need their
dense edge, transpose, and degree arrays for the physical guard. -/
def graphGuardExt (n : ℕ) (a : String) : ℕ :=
  if a = "graph.edges" ∨
      a = "graph.original" ∨
      a = "graph.transpose" then n * n
  else if a = "graph.degree" ∨
      a = "graph.outdegree" ∨
      a = "graph.indegree" then n
  else 0

theorem graphGuardExt_le_workspaceLimit
    {n L : ℕ} (hn : n ≤ L) (a : String) :
    graphGuardExt n a ≤ workspaceLimit s L := by
  have hsq : n * n ≤ L * L :=
    Nat.mul_le_mul hn hn
  unfold graphGuardExt workspaceLimit
  split_ifs <;> omega

/-- Only a complete, admissible graph with a bounded dimension is
handed the market writer's physical array extents. -/
noncomputable def totalMarketExt
    (bits : List Bool) (a : String) : ℕ :=
  match decodeThresholdGraphPrefix bits with
  | some ⟨n, (G, [])⟩ =>
      if hn : n ≤ bits.length then
        if hG : G.IsAdmissible then
          s.marketWriterExt G a
        else graphGuardExt n a
      else 0
  | _ => 0

theorem totalMarketExt_on_canonical
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) (a : String) :
    totalMarketExt s (thresholdGraphBits G) a =
      s.marketWriterExt G a := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hdecode := decodeThresholdGraphPrefix_append G []
  simpa [totalMarketExt, show decodeThresholdGraphPrefix (thresholdGraphBits G) =
    some ⟨n, G, []⟩ from by simpa only [List.append_nil] using hdecode, hG, hn]

theorem totalMarketExt_on_nonadmissible
    {n : ℕ} (G : ThresholdGraph n)
    (hG : ¬ G.IsAdmissible) (a : String) :
    totalMarketExt s (thresholdGraphBits G) a =
      graphGuardExt n a := by
  have hn := thresholdGraphBits_vertex_le_length G
  have hdecode := decodeThresholdGraphPrefix_append G []
  simpa [totalMarketExt, show decodeThresholdGraphPrefix (thresholdGraphBits G) =
    some ⟨n, G, []⟩ from by simpa only [List.append_nil] using hdecode, hG, hn]

/-- Every array touched by the degree guard has its exact capacity on
canonical graphs, including those rejected by the degree promise. -/
theorem totalMarketExt_graphArrayLength
    {n : ℕ} (G : ThresholdGraph n)
    (a : String)
    (ha : a = "graph.edges" ∨
      a = "graph.original" ∨
      a = "graph.transpose" ∨
      a = "graph.degree" ∨
      a = "graph.outdegree" ∨
      a = "graph.indegree") :
    totalMarketExt s (thresholdGraphBits G) a =
      graphGuardExt n a := by
  by_cases hG : G.IsAdmissible
  · rw [totalMarketExt_on_canonical s G hG a]
    unfold ThresholdMarketScale.marketWriterExt
      graphGuardExt
    rcases ha with h | h | h | h | h | h <;>
      subst a <;> simp
  · exact totalMarketExt_on_nonadmissible s
      G hG a

/-- Every selected array extent is polynomial in the original public
input length, including the rejected branches. -/
theorem totalMarketExt_le_workspaceLimit
    (bits : List Bool) (a : String) :
    totalMarketExt s bits a ≤
      workspaceLimit s bits.length := by
  classical
  unfold totalMarketExt
  cases hdecode : decodeThresholdGraphPrefix bits with
  | none =>
      simp [workspaceLimit]
  | some packed =>
      rcases packed with ⟨n, G, tail⟩
      cases tail with
      | cons b rest =>
          simp [workspaceLimit]
      | nil =>
          by_cases hG : G.IsAdmissible
          · by_cases hn : n ≤ bits.length
            · simp only [hG, hn, ↓reduceDIte,
                ↓reduceIte]
              have hbase :=
                s.marketWriterExt_le_polynomial G hG a
              have hnp : n * s.perVertexBuyerBound ≤ bits.length * s.perVertexBuyerBound :=
                Nat.mul_le_mul_right s.perVertexBuyerBound hn
              have hnn : n * n ≤
                  bits.length * bits.length :=
                Nat.mul_le_mul hn hn
              have hpp :
                  (n * s.perVertexBuyerBound) * (n * s.perVertexBuyerBound) ≤
                    (bits.length * s.perVertexBuyerBound) *
                      (bits.length * s.perVertexBuyerBound) :=
                Nat.mul_le_mul hnp hnp
              dsimp [workspaceLimit]
              omega
            · simp [hG, hn, workspaceLimit]
          · by_cases hn : n ≤ bits.length
            · simpa [hn, hG] using
                graphGuardExt_le_workspaceLimit s hn a
            · simp [hn, workspaceLimit]

/-- A word limit for either the accepted fixed writer or a short
rejected input. -/
noncomputable def totalMarketWordBound
    (bits : List Bool) : ℕ :=
  match decodeThresholdGraphPrefix bits with
  | some ⟨n, (G, [])⟩ =>
      if hG : G.IsAdmissible then
        if n ≤ bits.length then
          s.marketWriterPhysicalWordBound G
        else 10 * (bits.length + 1) ^ 2 + 11
      else 10 * (bits.length + 1) ^ 2 + 11
  | _ => 10 * (bits.length + 1) ^ 2 + 11

/-- The accepted limit is at most quadratic in the public word length;
the rejected limit is also quadratic. -/
theorem totalMarketWordBound_le_inputEnvelope
    (bits : List Bool) :
    totalMarketWordBound s bits ≤
      s.marketWriterInputWordLimit bits.length +
        20 * (bits.length + 1) ^ 2 + 20 := by
  classical
  unfold totalMarketWordBound
  cases hdecode : decodeThresholdGraphPrefix bits with
  | none =>
      simp [marketWriterInputWordLimit] <;> nlinarith
  | some packed =>
      rcases packed with ⟨n, G, tail⟩
      cases tail with
      | cons b rest =>
          simp [marketWriterInputWordLimit] <;> nlinarith
      | nil =>
          by_cases hG : G.IsAdmissible
          · by_cases hn : n ≤ bits.length
            · simp only [hG, hn, ↓reduceDIte,
                ↓reduceIte]
              have hwriter :=
                s.marketWriterWordBound_le_polynomial G hG
              change s.marketWriterWordBound G ≤
                s.marketWriterInputWordLimit n at hwriter
              have hmono :=
                s.marketWriterWordLimit_mono hn
              have hsize : Nat.size n ≤ n :=
                Lax109476Proofs.RationalSizeBounds.size_le_self n
              have hsq : n * n ≤
                  bits.length * bits.length :=
                Nat.mul_le_mul hn hn
              have hgraphLength :
                  (thresholdGraphBits G).length ≤
                    2 * bits.length + 1 +
                      bits.length * bits.length := by
                rw [thresholdGraphBits_length]
                omega
              dsimp [ThresholdMarketScale.marketWriterPhysicalWordBound]
              nlinarith
            · simp [hG, hn, marketWriterInputWordLimit] <;> nlinarith
          · simp [hG, marketWriterInputWordLimit] <;> nlinarith

/-- The selected zero-memory layout feeds the same fixed physical
market program on every canonical admissible graph. -/
theorem physicalMarketWriter_run_from_totalExt
    {n : ℕ} (G : ThresholdGraph n)
    (hG : G.IsAdmissible) :
    let x := LiteralBitEmitterRAM.bitWords
      (thresholdGraphBits G)
    let B := s.marketWriterPhysicalWordBound G
    ∃ τ,
      Lax808846Proofs.Reasoning.Run B
        (s.physicalMarketWriterProgram)
        (Lax808846Proofs.Imp.initEnv
          (totalMarketExt s (thresholdGraphBits G))
          (x.length :: x)) τ
        (3 + s.marketWriterPolynomialCost (n := n)) ∧
      τ.inp = [] ∧
      τ.out = LiteralBitEmitterRAM.bitWords
        (FairDivision.FE.rationalInstanceBits
          (s.marketValueFinOffset G hG)) := by
  have hext :
      totalMarketExt s (thresholdGraphBits G) =
        s.marketWriterExt G := by
    funext a
    exact totalMarketExt_on_canonical s G hG a
  simpa only [hext] using
    (s.physicalMarketWriter_initial_run G hG)

end MarketTotalWorkspaceSelector

namespace ThresholdMarketScale

export MarketTotalWorkspaceSelector
  (workspaceLimit graphGuardExt_le_workspaceLimit totalMarketExt totalMarketExt_on_canonical
    totalMarketExt_on_nonadmissible totalMarketExt_graphArrayLength totalMarketExt_le_workspaceLimit
    totalMarketWordBound totalMarketWordBound_le_inputEnvelope)

end ThresholdMarketScale
end FairDivision.FE.Hardness
