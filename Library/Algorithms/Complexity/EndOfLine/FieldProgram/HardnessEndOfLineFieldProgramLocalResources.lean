import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgram
import ArithmeticPrograms.CircuitCompiler.RationalCircuitExpressionResources
import Mathlib.Tactic

/-!
# Polynomial expression counts for literal local field routines

The estimates count the actual postorder expression tree, including all
branches and repeated subterms. Finite coordinate sums contribute additive
node counts. Each displayed local estimate is linear in the input tree-size
bound and at most quadratic in the ambient coordinate count; there is no
iteration over binary graph vertices.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE
open scoped BigOperators

variable {inputs D N : ℕ}

def CountBound (f : Fin D → Expr inputs) (B : ℕ) : Prop := ∀ i, (f i).nodeCount ≤ B

theorem CountBound.mono {f : Fin D → Expr inputs} {A B : ℕ}
    (h : CountBound f A) (hAB : A ≤ B) : CountBound f B := fun i => (h i).trans hAB

private theorem sum_counts_le (f : Fin D → Expr inputs) (B : ℕ) (h : CountBound f B) :
    (∑ i : Fin D, (f i).nodeCount) ≤ D * B := by
  calc
    _ ≤ ∑ _i : Fin D, B := Finset.sum_le_sum (fun i _ => h i)
    _ = D * B := by simp

theorem sum_count (f : Fin D → Expr inputs) (B : ℕ) (hf : CountBound f B) :
    (sum f).nodeCount ≤ D * (B + 1) + 1 := by
  have h := sum_counts_le f B hf
  simp only [sum, Expression.sum_fold_nodeCount, List.length_ofFn, List.map_ofFn,
    List.sum_ofFn, Function.comp_apply]
  nlinarith

theorem allList_count (xs : List (Expr inputs)) :
    (allList xs).nodeCount = (xs.map Expression.nodeCount).sum + 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
      change (boolAnd e (allList xs)).nodeCount = _
      simp only [boolAnd, Expression.nodeCount, ih, List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem all_count (f : Fin D → Expr inputs) (B : ℕ) (hf : CountBound f B) :
    (all f).nodeCount ≤ D * (B + 2) + 1 := by
  have h := sum_counts_le f B hf
  simp only [all, allList_count, List.length_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  nlinarith

theorem circuitNode_count {gates : ℕ} (C : BoolCircuit N N gates) (hC : C.WellScoped)
    (u : Node inputs N) (B : ℕ) (hu : CountBound u B) :
    CountBound (circuitNode C hC u) (N * B + 1) := by
  intro j
  simpa [circuitNode, Expression.nodeCount] using Nat.add_le_add_right (sum_counts_le u B hu) 1

theorem bit_count (e : Expr inputs) : (bit e).nodeCount = e.nodeCount + 3 := rfl

theorem equalNode_count (u v : Node inputs N) (B : ℕ) (hu : CountBound u B) (hv : CountBound v B) :
    (equalNode u v).nodeCount ≤ N * (2 * B + 9) + 1 := by
  apply all_count
  intro i
  simp only [boolFlag, Expression.nodeCount]
  nlinarith [hu i, hv i]

theorem equalVector_count (u v : Vec inputs D) (B : ℕ) (hu : CountBound u B) (hv : CountBound v B) :
    (equalVector u v).nodeCount ≤ D * (2 * B + 3) + 1 := by
  apply all_count
  intro i
  simp only [Expression.nodeCount]
  nlinarith [hu i, hv i]

theorem dot_count (a b : Vec inputs D) (A B : ℕ) (ha : CountBound a A) (hb : CountBound b B) :
    (dot a b).nodeCount ≤ D * (A + B + 2) + 1 := by
  apply sum_count
  intro i
  simp only [Expression.nodeCount]
  have := ha i
  have := hb i
  omega

theorem squareNorm_count (a : Vec inputs D) (B : ℕ) (ha : CountBound a B) :
    (squareNorm a).nodeCount ≤ D * (2 * B + 2) + 1 := by
  simpa [squareNorm, Nat.two_mul] using dot_count a a B B ha ha

theorem difference_count (a b : Vec inputs D) (A B : ℕ) (ha : CountBound a A) (hb : CountBound b B) :
    CountBound (difference a b) (A + B + 1) := by
  intro i
  simp only [difference, Expression.nodeCount]
  have := ha i
  have := hb i
  omega

theorem scaled_count (a : Expr inputs) (v : Vec inputs D) (A B : ℕ)
    (ha : a.nodeCount ≤ A) (hv : CountBound v B) : CountBound (scaled a v) (A + B + 1) := by
  intro i
  simp only [scaled, Expression.nodeCount]
  have := hv i
  omega

theorem blend_count (a b : Expr inputs) (v w : Vec inputs D) (A B C E : ℕ)
    (ha : a.nodeCount ≤ A) (hb : b.nodeCount ≤ B) (hv : CountBound v C) (hw : CountBound w E) :
    CountBound (blend a v b w) (A + B + C + E + 3) := by
  intro i
  simp only [blend, Expression.nodeCount]
  have := hv i
  have := hw i
  omega

theorem selectVector_count (c : Expr inputs) (a b : Vec inputs D) (A B C : ℕ)
    (hc : c.nodeCount ≤ A) (ha : CountBound a B) (hb : CountBound b C) :
    CountBound (selectVector c a b) (A + B + C + 1) := by
  intro i
  simp only [selectVector, Expression.nodeCount]
  have := ha i
  have := hb i
  omega

theorem relativeParameter_count (vertex direction x : Vec inputs D) (B : ℕ)
    (hv : CountBound vertex B) (hd : CountBound direction B) (hx : CountBound x B) :
    (relativeParameter vertex direction x).nodeCount ≤ 10 * (D + 1) * (B + 1) := by
  have hDiff : CountBound (difference vertex x) (2 * B + 1) := by
    simpa only [Nat.two_mul] using difference_count vertex x B B hv hx
  have hDot := dot_count direction (difference vertex x) B (2 * B + 1) hd hDiff
  have hNorm := squareNorm_count direction B hd
  simp only [relativeParameter, Expression.nodeCount]
  nlinarith

theorem lineParameter_count (start finish x : Vec inputs D) (B : ℕ)
    (hs : CountBound start B) (hf : CountBound finish B) (hx : CountBound x B) :
    (lineParameter start finish x).nodeCount ≤ 10 * (D + 1) * (B + 1) := by
  have hT : CountBound (difference start finish) (2 * B + 1) := by
    simpa only [Nat.two_mul] using difference_count start finish B B hs hf
  have hX : CountBound (difference start x) (2 * B + 1) := by
    simpa only [Nat.two_mul] using difference_count start x B B hs hx
  have hDot := dot_count (difference start finish) (difference start x)
    (2 * B + 1) (2 * B + 1) hT hX
  have hNorm := squareNorm_count (difference start finish) (2 * B + 1) hT
  simp only [lineParameter, Expression.nodeCount]
  nlinarith

theorem projectionNormal_count (start finish x : Vec inputs D) (B : ℕ)
    (hs : CountBound start B) (hf : CountBound finish B) (hx : CountBound x B) :
    CountBound (projectionNormal start finish x) (20 * (D + 1) * (B + 1)) := by
  have hParameter := lineParameter_count start finish x B hs hf hx
  intro i
  simp only [projectionNormal, difference, Expression.nodeCount]
  nlinarith [hs i, hf i, hx i]

theorem radiusParameter_count (normal : Vec inputs D) (h : Expr inputs) (B : ℕ)
    (hn : CountBound normal B) (hh : h.nodeCount ≤ B) :
    (radiusParameter normal h).nodeCount ≤ 4 * (D + 1) * (B + 1) := by
  have hNorm := squareNorm_count normal B hn
  simp only [radiusParameter, Expression.nodeCount]
  nlinarith

/-- The entire four-branch profile has only a fixed number of repeated
squared-radius expressions; all coordinate sums remain additive. -/
theorem profile_count (tangent normal fallback : Vec inputs D) (h : Expr inputs) (B : ℕ)
    (ht : CountBound tangent B) (hn : CountBound normal B) (he : CountBound fallback B)
    (hh : h.nodeCount ≤ B) :
    CountBound (profile tangent normal fallback h) (500 * (D + 1) * (B + 1)) := by
  have hQ := radiusParameter_count normal h B hn hh
  intro i
  simp only [profile, selectVector, blend, scaled, Expression.nodeCount]
  nlinarith [ht i, hn i, he i]

theorem incomingOffset_count (vertex direction x : Vec inputs D) (H : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hd : CountBound direction B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) :
    (incomingOffset vertex direction x H).nodeCount ≤ 12 * (D + 1) * (B + 1) := by
  have h := relativeParameter_count vertex direction x B hv hd hx
  simp only [incomingOffset, Expression.nodeCount]
  nlinarith

theorem outgoingOffset_count (vertex direction x : Vec inputs D) (H : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hd : CountBound direction B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) :
    (outgoingOffset vertex direction x H).nodeCount ≤ 12 * (D + 1) * (B + 1) := by
  have h := relativeParameter_count vertex direction x B hv hd hx
  simp only [outgoingOffset, Expression.nodeCount]
  nlinarith

theorem alpha_count (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hi : CountBound incoming B) (ho : CountBound outgoing B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) :
    (alpha vertex incoming outgoing x H).nodeCount ≤ 40 * (D + 1) * (B + 1) := by
  have hIn := incomingOffset_count vertex incoming x H B hv hi hx hH
  have hOut := outgoingOffset_count vertex outgoing x H B hv ho hx hH
  simp only [alpha, Expression.nodeCount]
  nlinarith

theorem cornerPoint_count (vertex incoming outgoing x : Vec inputs D) (H : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hi : CountBound incoming B) (ho : CountBound outgoing B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) :
    CountBound (cornerPoint vertex incoming outgoing x H) (100 * (D + 1) * (B + 1)) := by
  have hA := alpha_count vertex incoming outgoing x H B hv hi ho hx hH
  intro i
  simp only [cornerPoint, Expression.nodeCount]
  nlinarith [hv i, hi i, ho i]

theorem cornerVelocity_count (vertex incoming outgoing x : Vec inputs D) (H s : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hi : CountBound incoming B) (ho : CountBound outgoing B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hs : s.nodeCount ≤ B) :
    CountBound (cornerVelocity vertex incoming outgoing x H s) (100 * (D + 1) * (B + 1)) := by
  have hA := alpha_count vertex incoming outgoing x H B hv hi ho hx hH
  have hI := squareNorm_count incoming B hi
  have hO := squareNorm_count outgoing B ho
  intro i
  simp only [cornerVelocity, blend, Expression.nodeCount]
  nlinarith [hi i, ho i]

theorem guardedCorner_count (vertex incoming outgoing x fallback : Vec inputs D) (H h s : Expr inputs) (B : ℕ)
    (hv : CountBound vertex B) (hi : CountBound incoming B) (ho : CountBound outgoing B)
    (hx : CountBound x B) (he : CountBound fallback B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) (hs : s.nodeCount ≤ B) :
    CountBound (guardedCorner vertex incoming outgoing x fallback H h s)
      (1000000 * (D + 1) ^ 2 * (B + 1)) := by
  let A := 110 * (D + 1) * (B + 1)
  have hA : B ≤ A := by dsimp [A]; nlinarith
  have hV := cornerVelocity_count vertex incoming outgoing x H s B hv hi ho hx hH hs
  have hP := cornerPoint_count vertex incoming outgoing x H B hv hi ho hx hH
  have hN := difference_count x (cornerPoint vertex incoming outgoing x H) B
    (100 * (D + 1) * (B + 1)) hx hP
  have hVC : CountBound (cornerVelocity vertex incoming outgoing x H s) A := hV.mono (by dsimp [A]; nlinarith)
  have hNC : CountBound (difference x (cornerPoint vertex incoming outgoing x H)) A := hN.mono (by dsimp [A]; nlinarith)
  have hProfile := profile_count (cornerVelocity vertex incoming outgoing x H s)
    (difference x (cornerPoint vertex incoming outgoing x H)) fallback h A hVC hNC (he.mono hA) (hh.trans hA)
  have hIn := incomingOffset_count vertex incoming x H B hv hi hx hH
  have hOut := outgoingOffset_count vertex outgoing x H B hv ho hx hH
  intro i
  simp only [guardedCorner, selectVector, Expression.nodeCount]
  have hp := hProfile i
  dsimp [A] at hp
  nlinarith [he i]

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
