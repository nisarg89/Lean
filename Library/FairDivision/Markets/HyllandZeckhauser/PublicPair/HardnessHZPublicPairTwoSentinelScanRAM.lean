import FairDivision.Markets.HyllandZeckhauser.PublicPair.HardnessHZPublicPairTwoSentinelArrayPrefix
import Lax808846Proofs.Reasoning
import Mathlib.Tactic

/-!
# Costed fixed scan of one numeric-2-delimited Boolean segment

The same fixed command scans the source and graph segments. It reads
one cell at a time, stops at the guaranteed numeric 2, stores every
preceding zero/one cell in an input-sized zeroed array, and records the
exact segment length. The loop proof is by induction on the physical
Boolean segment; its command does not contain that segment.


-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness
namespace HZPublicPairTwoSentinelScanRAM

open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
open LiteralBitEmitterRAM
open HZPublicPairTwoSentinelPhysicalProgram
open HZPublicPairTwoSentinelArrayPrefix

private theorem while_true_run
    {B : ℕ} {b : Cond} {c : Com}
    {σ υ τ : Env} {K L : ℕ}
    (hcond : b.evalB B σ = some true)
    (hbody : Run B c σ υ K)
    (htail : Run B (.while b c) υ τ L) :
    Run B (.while b c) σ τ
      (1 + b.size + K + L) := by
  obtain ⟨k, hk, hb⟩ := hbody
  obtain ⟨l, hl, ht⟩ := htail
  exact ⟨1 + b.size + k + l, by omega,
    BigStepB.while_true hcond hb ht⟩

/-- One loop body stores the current cell at the current count,
increments that count, and reads the next cell. -/
private theorem scan_body_run
    (B : ℕ) (array count : String)
    (hname : count ≠ "segment.cell")
    (σ : Env) (i v next : ℕ)
    (rest : List ℕ)
    (hi : σ.vars count = i)
    (hv : σ.vars "segment.cell" = v)
    (hin : σ.inp = next :: rest)
    (hiB : i + 1 < B)
    (hvB : v < B)
    (hcap : i < (σ.arrs array).length) :
    let τ :=
      { ((σ.setArr array i v).setVar count
          (i + 1)).setVar "segment.cell" next
        with inp := rest }
    Run B
      (.seq (.store array (.var count)
        (.var "segment.cell"))
        (.seq (.assign count
          (.add (.var count) (.lit 1)))
          readSentinelCell))
      σ τ 8 ∧
    τ.vars count = i + 1 ∧
    τ.vars "segment.cell" = next ∧
    τ.arrs array = (σ.arrs array).set i v ∧
    τ.out = σ.out := by
  let υ := σ.setArr array i v
  let θ := υ.setVar count (i + 1)
  let τ := { θ.setVar "segment.cell" next with inp := rest }
  have hiEval : (Expr.var count).evalB B σ = some i := by
    have hBound : σ.vars count < B := by rw [hi]; omega
    simpa only [hi] using evalB_var (B := B) hBound
  have hvEval :
      (Expr.var "segment.cell").evalB B σ = some v := by
    have hBound : σ.vars "segment.cell" < B := by rw [hv]; exact hvB
    simpa only [hv] using evalB_var (B := B) hBound
  have hs : Run B
      (.store array (.var count)
        (.var "segment.cell")) σ υ 3 := by
    simpa [υ, Expr.size] using
      Run.store hiEval hvEval hcap
  have hcountυ : υ.vars count = i := by
    simpa [υ] using hi
  have hcellυ : υ.vars "segment.cell" = v := by
    simpa [υ] using hv
  have hsum :
      (Expr.add (.var count) (.lit 1)).evalB B υ =
        some (i + 1) := by
    have hCountEval : (Expr.var count).evalB B υ = some i := by
      have hBound : υ.vars count < B := by rw [hcountυ]; omega
      simpa only [hcountυ] using evalB_var (B := B) hBound
    exact evalB_bin (op := .add) hCountEval (evalB_lit (by omega : 1 < B)) hiB
  have ha : Run B
      (.assign count
        (.add (.var count) (.lit 1)))
      υ θ 4 := by
    simpa [θ, Expr.size] using
      Run.assign hsum
  have hinθ : θ.inp = next :: rest := by
    simpa [θ, υ, Env.setVar]
      using hin
  have hr : Run B readSentinelCell θ τ 1 := by
    simpa [readSentinelCell, τ] using
      (Run.read (x := "segment.cell") hinθ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [τ, υ, θ,
      Nat.add_assoc] using
      hs.seq (ha.seq hr)
  · simp [τ, θ, υ, Env.setVar, hname]
  · simp [τ, θ, υ, Env.setVar]
  · simp [τ, θ, υ, Env.setVar,
      Env.setArr]
  · simp [τ, θ, υ, Env.setVar]

/-- The array's faithful prefix and the unread input move one cell
forward at each true loop guard. The loop's final false guard is the
first numeric 2 sentinel. -/
theorem scan_loop_run
    (B : ℕ) (array count : String)
    (hname : count ≠ "segment.cell")
    («prefix» remaining tail : List ℕ)
    (σ : Env)
    (hB : «prefix».length + remaining.length + 2 < B)
    (hbit : ∀ v ∈ remaining, v < 2)
    (hcount : σ.vars count = «prefix».length)
    (hcell : σ.vars "segment.cell" =
      (remaining ++ [2]).headD 2)
    (hin : σ.inp =
      (remaining ++ [2]).tail ++ tail)
    (hprefix :
      (σ.arrs array).take «prefix».length = «prefix»)
    (hcap : «prefix».length + remaining.length ≤
      (σ.arrs array).length) :
    ∃ τ, Run B
        (.while (.lt (.var "segment.cell") (.lit 2))
          (.seq (.store array (.var count)
            (.var "segment.cell"))
            (.seq (.assign count
              (.add (.var count) (.lit 1)))
              readSentinelCell)))
        σ τ (12 * remaining.length + 4) ∧
      τ.vars count =
        «prefix».length + remaining.length ∧
      τ.vars "segment.cell" = 2 ∧
      τ.inp = tail ∧
      (τ.arrs array).take
        («prefix».length + remaining.length) =
          «prefix» ++ remaining ∧
      τ.out = σ.out := by
  induction remaining generalizing «prefix» σ with
  | nil =>
      have hc :
          (Cond.lt (.var "segment.cell")
            (.lit 2)).evalB B σ = some false := by
        have htwo : 2 < B := by omega
        simpa [hcell] using
          (evalB_condLt
            (evalB_var (B := B) (x := "segment.cell") (σ := σ)
              (by simpa [hcell] using htwo))
            (evalB_lit htwo))
      refine ⟨σ, ?_, ?_, hcell, ?_, ?_, rfl⟩
      · simpa [Cond.size, Expr.size] using
          Run.while_false hc
      · simpa using hcount
      · simpa using hin
      · simpa using hprefix
  | cons v rest ih =>
      have hv : v < 2 :=
        hbit v (by simp)
      have hrest : ∀ u ∈ rest, u < 2 := by
        intro u hu
        exact hbit u (by simp [hu])
      have hcapIdx : «prefix».length <
          (σ.arrs array).length := by
        simpa using
          (lt_of_lt_of_le
            (by simp : «prefix».length <
              «prefix».length + (v :: rest).length)
            hcap)
      have hcond :
          (Cond.lt (.var "segment.cell")
            (.lit 2)).evalB B σ = some true := by
        have hvB : v < B := by omega
        have htwo : 2 < B := by omega
        simpa [hcell, hv] using
          (evalB_condLt
            (evalB_var (B := B) (x := "segment.cell") (σ := σ)
              (by simpa [hcell] using hvB))
            (evalB_lit htwo))
      let nextInput := rest ++ 2 :: tail
      have hnext : ∃ next suffix,
          nextInput = next :: suffix ∧
          next = (rest ++ [2]).headD 2 ∧
          suffix = (rest ++ [2]).tail ++ tail := by
        cases rest with
        | nil =>
            exact ⟨2, tail, rfl, rfl, rfl⟩
        | cons a xs =>
            exact ⟨a, xs ++ 2 :: tail,
              rfl, rfl, by simp [List.append_assoc]⟩
      obtain ⟨next, suffix, hnextInput,
        hnextCell, hnextTail⟩ := hnext
      have hinNext : σ.inp =
          next :: suffix := by
        rw [hin]
        simpa [nextInput, hnextInput,
          List.append_assoc]
      let υ :=
        { ((σ.setArr array «prefix».length v).setVar
            count («prefix».length + 1)).setVar
            "segment.cell" next with inp := suffix }
      obtain ⟨hbody, hcountυ, hcellυ,
        harrυ, houtυ⟩ :=
        scan_body_run B array count hname σ
          «prefix».length v next suffix
          hcount
          (by simpa using hcell)
          hinNext
          (by omega)
          (by omega) hcapIdx
      have hprefixυ :
          (υ.arrs array).take
            («prefix» ++ [v]).length =
          «prefix» ++ [v] := by
        simpa [υ, harrυ] using
          extend_faithful_prefix
            (σ.arrs array) «prefix» v
            hcapIdx hprefix
      have hcapυ :
          («prefix» ++ [v]).length + rest.length ≤
            (υ.arrs array).length := by
        simpa [υ, Env.setArr, List.length_set,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap
      obtain ⟨τ, hloop, hcountτ,
        hcellτ, hinτ, harrτ, houtτ⟩ :=
        ih («prefix» ++ [v]) υ
          (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
            using hB)
          hrest
          (by simpa [υ] using hcountυ)
          (by simpa [υ, hnextCell] using
            hcellυ)
          (by simpa [υ, hnextTail] using
            (show υ.inp = suffix by rfl))
          hprefixυ hcapυ
      refine ⟨τ, ?_, ?_, hcellτ,
        hinτ, ?_, ?_⟩
      · have hClock : 12 + (12 * rest.length + 4) = 12 * (v :: rest).length + 4 := by
          simp only [List.length_cons]
          omega
        rw [← hClock]
        simpa only [Cond.size, Expr.size] using while_true_run hcond hbody hloop
      · simpa [List.length_append,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcountτ
      · simpa [List.length_append,
          List.append_assoc,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using harrτ
      · rw [houtτ, houtυ]

end HZPublicPairTwoSentinelScanRAM
end FairDivision.FE.Hardness
