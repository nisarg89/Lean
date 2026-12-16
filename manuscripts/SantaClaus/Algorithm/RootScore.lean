import SantaClaus.Algorithm.WalkAccess
import SantaClaus.Algorithm.CoinWords
import SantaClaus.Algorithm.RootRounding

/-! Compare the two feasible displacements by the exact rational estimator. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

def terminals {s : ExchangeInput} (f : RootEdge s → ℚ) (i : Agent s) :=
  f (rootExit s i)

theorem read_terminals (h : Writer.Source e d)
    {f : ∀ a, RootEdge (d a) → ℚ} (hf : W e fun a => edgeWord (f a)) :
    W e fun a => Estimate.vector (terminals (f a)) := by
  let n := fun a => (d a).I.n
  have hq := ask_outer e n
  have hn := h.agents.pull Sigma.fst hq
  have hm := h.goods.pull Sigma.fst hq
  have he := hn.add ((hn.mul hm).add (hm.add (ask_inner e n)))
  refine W.table h.agents (fun a i => ratBits (terminals (f a) i)) ?_
  exact ((hf.pull Sigma.fst hq).field he).congr fun z =>
    edgeWord_get (f z.1) (rootExit _ z.2)

def pivotMark (T : Tree) (L : Routes) (s : ExchangeInput) (D : ℤ) (x : RootEdge s → ℤ) :=
  Estimate.score (T s) (PathSplit.parts (L s)) (terminals (scaled D x)) (Estimate.mean (T s))

theorem pivotMark_real (T : Tree) (L : Routes) (s : ExchangeInput) (D : ℤ)
    (x : RootEdge s → ℤ) :
    (pivotMark T L s D x : ℝ) = networkMark (T s) (PathSplit.parts (L s)) D x := by
  simp only [pivotMark,Estimate.score_real,Estimate.mean_real,networkMark_eq,terminals,scaled,
    Rat.cast_div,Rat.cast_intCast]

theorem Data.score_read (h : Data e d D x) (c : RouteWords.Certificate T L)
    (hv : ∀ a, Valid (d a)) :
    Q e fun a => pivotMark T L (d a) (D a) (x a) := by
  exact Estimate.mean_score_read (x := fun a => terminals (scaled (D a) (x a))) c h.src hv
    (read_terminals h.src h.code)

theorem Data.compare {y : ∀ a, RootEdge (d a) → ℤ}
    (hx : Data e d D x) (hy : Data e d D y)
    (c : RouteWords.Certificate T L) (hv : ∀ a, Valid (d a)) :
    P e fun a => networkMark (T (d a)) (PathSplit.parts (L (d a))) (D a) (x a) ≤
      networkMark (T (d a)) (PathSplit.parts (L (d a))) (D a) (y a) := by
  refine ((hx.score_read c hv).le (hy.score_read c hv)).congr fun a => ?_
  rw [← pivotMark_real T L (d a) (D a) (x a),← pivotMark_real T L (d a) (D a) (y a)]
  exact_mod_cast Iff.rfl

end SantaClaus.RoundCode
