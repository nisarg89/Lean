import SantaClaus.Algorithm.RootOutput
import SantaClaus.Algorithm.TraceSerialize
import SantaClaus.Algorithm.SelectionCompletion

/-! Read the flow, round the root, fix the other coins and issue the paths. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

variable {f : ∀ a, RootEdge (d a) → ℚ} {i j : ∀ a, Agent (d a)}
    {g : ∀ a, Good (d a)} {gs : ∀ a, List (Good (d a))} {k : α → ℕ}

variable {s : ExchangeInput} {U : History s → ExchangeTree.Flow s}
  {A : History s → PathSplit.Tape s} {y : RootEdge s → ℚ}

theorem terminal_bitmap (r : RoundedRoot U y) :
    (fun i => (terminals y i : ℝ)) = endpointBit (ending y) := by
  funext i
  rcases r.binary (rootExit s i) with he|he <;> simp [terminals,endpointBit,ending,he]

theorem terminal_positive (h : Feasible U) (r : RoundedRoot U y) :
    ∀ i ∈ ending y, 0 < (U [i]).mass := by
  intro i hi
  have hx : y (rootExit s i) = 1 := (Finset.mem_filter.mp hi).2
  rw [h.child [] s.depth.1 i]
  refine lt_of_le_of_ne ((h.localFlow [] (Nat.zero_le _)).endAt i) ?_
  intro he
  exact zero_ne_one ((r.keep (rootExit s i) he.symm).symm.trans hx)

def decision (U : History s → ExchangeTree.Flow s) (A : History s → PathSplit.Tape s)
    (y : RootEdge s → ℚ) :=
  ForestWords.output U A (tracePaths y) (ending y)
    (Estimate.fixed U (PathSplit.parts A) (terminals y))

set_option maxHeartbeats 850000 in
theorem decision_ok (c : RouteWords.Certificate T L) (v : Valid s)
    (r : RoundedRoot (T s) y)
    (m : selectionMark (T s) (PathSplit.parts (L s))
        (fun i => (terminals y i : ℝ)) (meanSchedule (T s)) < 1) :
    exchangeSpec s (decision (T s) (L s) y) := by
  have ht := c.feasible _ v
  obtain ⟨h₀,h₁,h₂⟩ := r.tracePaths_valid ht
  let A := PathSplit.parts (L s)
  let p := Estimate.realCoins (Estimate.fixed (T s) A (terminals y))
  have he : p = fixMany (T s) A (endpointBit (ending y)) (coinKeys s) := by
    rw [← terminal_bitmap r]
    exact Estimate.fixed_real _ _ _
  have hb := fixMany_binary (T s) A (endpointBit (ending y)) ht
  have hs := fixMany_spec (T s) A (endpointBit (ending y)) ht (coinKeys s)
  rw [terminal_bitmap r] at m
  let a : ExchangeSelection s := ⟨T s,L s,tracePaths y,ending y,p,ht,c.paths _ v,c.trace _ v,
    h₀,h₁,h₂,terminal_positive ht r,by rw [he];exact hs.1,
    by rw [he];exact hb,by rw [he];exact lt_of_le_of_lt hs.2.1 m⟩
  exact a.output_ok

theorem routine (hs : Writer.Source e d) (hv : ∀ a, Valid (d a)) :
    ∃ w : α → Word, W e w ∧ ∀ a, exchangeSpec (d a) (w a) := by
  obtain ⟨T,L,c⟩ := RouteWords.solve
  obtain ⟨f,hf,hr⟩ := root_output c hs hv
  have h : Integral e d f := ⟨hs,hf,fun a => ⟨_,c.feasible _ (hv a),(hr a).1⟩⟩
  have ht := read_terminals (f := f) hs hf
  have hp := Estimate.fixed_read (x := fun a => terminals (f a)) c hs hv ht
  let w := fun a => decision (T (d a)) (L (d a)) (f a)
  refine ⟨w,?_, fun a => decision_ok c (hv a) (hr a).1 (hr a).2⟩
  exact ForestWords.output_read (Y := fun a => tracePaths (f a))
    (E := fun a => ending (f a))
    (p := fun a => Estimate.fixed (T (d a)) (PathSplit.parts (L (d a))) (terminals (f a)))
    c hs hv h.trails h.ends hp

end SantaClaus.RoundCode
