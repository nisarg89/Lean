import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramPhaseResources
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial resources of the actual six-route patched field

All bounds concern the expression syntax that is lowered to the shared
scoped Program, with all six routes and all guards present. In particular,
this file does not rely on a polynomial-time evaluation oracle. The final
budget is represented by an explicit natural polynomial below.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE
open scoped BigOperators

variable {inputs N gs gp : ℕ}

namespace Budget

def tube (N B : ℕ) := 3 * N * (5 * B + 15) + 1 + (N * (7 * B + 22) + 1) +
  2 * (N * (10 * B + 31) + 1) + 5

def active (N B : ℕ) := piece N B + (3 * N + 1) * (2 * phase N B + 3) + 5

def keep (N B : ℕ) := edge N B + tube N (2 * B + 5) + active N B + 4

def candidate (N B : ℕ) := N * (B + 2) + B + 3

def upper (N B : ℕ) := 6 * (keep N (candidate N B) + phase N (candidate N B) + 1) + 1

def normal (N B : ℕ) := 20 * (3 * N + 2) * (atomic N B + 1)
def radius (N B : ℕ) := 4 * (3 * N + 2) * (normal N B + 1)
def entrance (N B : ℕ) := 1000 * (radius N B + normal N B + B + 10)
def field (N B : ℕ) := 2 * B + 7 + entrance N B + upper N B

end Budget

theorem coordinateLower_count (a b x r : Expr inputs) (B : ℕ)
    (ha : a.nodeCount ≤ B) (hb : b.nodeCount ≤ B) (hx : x.nodeCount ≤ B) (hr : r.nodeCount ≤ B) :
    (coordinateLower a b x r).nodeCount ≤ 10 * B + 30 := by
  simp only [coordinateLower, sameBit, boolFlag, Expression.nodeCount]
  omega

theorem coordinateUpper_count (a b x r : Expr inputs) (B : ℕ)
    (ha : a.nodeCount ≤ B) (hb : b.nodeCount ≤ B) (hx : x.nodeCount ≤ B) (hr : r.nodeCount ≤ B) :
    (coordinateUpper a b x r).nodeCount ≤ 10 * B + 30 := by
  simp only [coordinateUpper, sameBit, boolFlag, Expression.nodeCount]
  omega

theorem lower_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hr : r.nodeCount ≤ B) :
    (lower u v phase x r).nodeCount ≤ N * (10 * B + 31) + 1 := by
  have h (i : Fin N) := coordinateLower_count (u i) (v i)
    (body x (RationalTube.movingBlock phase) i) r B (hu i) (hv i) (hx _) hr
  have hsum : (∑ i : Fin N, (coordinateLower (u i) (v i)
      (body x (RationalTube.movingBlock phase) i) r).nodeCount) ≤ N * (10 * B + 30) := by
    calc
      _ ≤ ∑ _i : Fin N, (10 * B + 30) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp
  simp only [lower, Expression.max_fold_nodeCount, List.map_ofFn, List.length_ofFn,
    List.sum_ofFn, Function.comp_apply]
  nlinarith

theorem upper_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hr : r.nodeCount ≤ B) :
    (upper u v phase x r).nodeCount ≤ N * (10 * B + 31) + 1 := by
  have h (i : Fin N) := coordinateUpper_count (u i) (v i)
    (body x (RationalTube.movingBlock phase) i) r B (hu i) (hv i) (hx _) hr
  have hsum : (∑ i : Fin N, (coordinateUpper (u i) (v i)
      (body x (RationalTube.movingBlock phase) i) r).nodeCount) ≤ N * (10 * B + 30) := by
    calc
      _ ≤ ∑ _i : Fin N, (10 * B + 30) := Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp
  simp only [upper, Expression.min_fold_nodeCount, List.map_ofFn, List.length_ofFn,
    List.sum_ofFn, Function.comp_apply]
  nlinarith

theorem fixedFits_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hr : r.nodeCount ≤ B) :
    (fixedFits u v phase x r).nodeCount ≤ 3 * N * (5 * B + 15) + 1 := by
  apply all_count
  intro j
  let p : Fin 3 × Fin N := finProdFinEquiv.symm j
  have hs := startBody_count u v phase B hu hv p.1 p.2
  have hxi := body_count x B hx p.1 p.2
  change (if p.1 = RationalTube.movingBlock phase then Expression.literal 1
    else Expression.leq (abs (Expression.sub (body x p.1 p.2)
      (startBody u v phase p.1 p.2))) r).nodeCount ≤ 5 * B + 13
  by_cases hp : p.1 = RationalTube.movingBlock phase
  · simp [hp, Expression.nodeCount]
  · simp only [if_neg hp, abs, Expression.nodeCount]
    omega

theorem constantFits_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hr : r.nodeCount ≤ B) :
    (constantFits u v phase x r).nodeCount ≤ N * (7 * B + 22) + 1 := by
  apply all_count
  intro i
  have hui := hu i
  have hvi := hv i
  have hxi := body_count x B hx (RationalTube.movingBlock phase) i
  simp only [sameBit, boolFlag, abs, bit, Expression.nodeCount]
  omega

theorem tubeTest_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (r : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hr : r.nodeCount ≤ B) :
    (tubeTest u v phase x r).nodeCount ≤ Budget.tube N B := by
  have hf := fixedFits_count u v phase x r B hu hv hx hr
  have hc := constantFits_count u v phase x r B hu hv hx hr
  have hl := lower_count u v phase x r B hu hv hx hr
  have hh := upper_count u v phase x r B hu hv hx hr
  simp only [tubeTest, boolAnd, Expression.nodeCount, Budget.tube]
  omega

theorem active_count (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (route : Route inputs N) (B : ℕ)
    (hs : CountBound source B) (hu : CountBound route.1.1 B) (hv : CountBound route.1.2 B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    (active C source x H h route).nodeCount ≤ Budget.active N B := by
  have hp := inPiece_count C _ _ route.2 x H B hu hv hx hH
  have hf := phaseField_count C source _ _ route.2 x H h B hs hu hv hx hH hh
  have hOne : 1 ≤ Budget.phase N B := by simp [Budget.phase]
  have he := equalVector_count _ _ (Budget.phase N B) hf (default_count.mono hOne)
  simp only [active, boolAnd, boolNot, Expression.nodeCount, Budget.active]
  omega

theorem keep_count (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (route : Route inputs N) (B : ℕ)
    (hs : CountBound source B) (hu : CountBound route.1.1 B) (hv : CountBound route.1.2 B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    (keep C source x H h route).nodeCount ≤ Budget.keep N B := by
  let R := 2 * B + 5
  have hBR : B ≤ R := by dsimp [R]; omega
  have hr : (.add (.div H (.literal 2)) (.mul (.literal 3) h) : Expr inputs).nodeCount ≤ R := by
    simp only [Expression.nodeCount]
    dsimp [R]
    omega
  have he := edge_count C _ _ B hu hv
  have ht := tubeTest_count _ _ route.2 x _ R (hu.mono hBR) (hv.mono hBR) (hx.mono hBR) hr
  have ha := active_count C source x H h route B hs hu hv hx hH hh
  simp only [keep, boolAnd, Expression.nodeCount, Budget.keep]
  dsimp [R] at ht
  omega

theorem roundedBlock_count (x : Fin N → Expr inputs) (B : ℕ) (hx : CountBound x B) :
    CountBound (roundedBlock x) (B + 2) := by
  intro i
  have hi := hx i
  simp only [roundedBlock, Expression.nodeCount]
  omega

theorem candidates_count (C : EOLCircuitPair N gs gp) (x : Vec inputs (3 * N + 1))
    (B : ℕ) (hx : CountBound x B) :
    ∀ route ∈ candidates C x,
      CountBound route.1.1 (Budget.candidate N B) ∧ CountBound route.1.2 (Budget.candidate N B) := by
  have hu := roundedBlock_count _ B (body_count x B hx 0)
  have hv := roundedBlock_count _ B (body_count x B hx 2)
  have hs := circuitNode_count C.successor C.successorScoped _ (B + 2) hu
  have hp := circuitNode_count C.predecessor C.predecessorScoped _ (B + 2) hv
  have hSmall : B + 2 ≤ Budget.candidate N B := by unfold Budget.candidate; omega
  have hLarge : N * (B + 2) + 1 ≤ Budget.candidate N B := by unfold Budget.candidate; omega
  intro route hr
  simp only [candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map] at hr
  obtain ⟨e, he, p, hp', rfl⟩ := hr
  rcases he with rfl | rfl
  · exact ⟨hu.mono hSmall, hs.mono hLarge⟩
  · exact ⟨hp.mono hLarge, hv.mono hSmall⟩

theorem upperField_count (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hs : CountBound source B) (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (upperField C source x H h) (Budget.upper N B) := by
  let A := Budget.candidate N B
  have hBA : B ≤ A := by dsimp [A, Budget.candidate]; omega
  have hRoutes := candidates_count C x B hx
  have hFold (routes : List (Route inputs N))
      (hRoutes : ∀ route ∈ routes, CountBound route.1.1 A ∧ CountBound route.1.2 A) :
      CountBound (routes.foldr (fun route fallback => selectVector (keep C source x H h route)
        (phaseField C source route.1.1 route.1.2 route.2 x H h) fallback) (default N))
        (routes.length * (Budget.keep N A + Budget.phase N A + 1) + 1) := by
    induction routes with
    | nil => simpa using (default_count : CountBound (default N : Vec inputs (3 * N + 1)) 1)
    | cons route routes ih =>
        have hu := (hRoutes route (by simp)).1
        have hv := (hRoutes route (by simp)).2
        have hk := keep_count C source x H h route A (hs.mono hBA) hu hv
          (hx.mono hBA) (hH.trans hBA) (hh.trans hBA)
        have hp := phaseField_count C source _ _ route.2 x H h A (hs.mono hBA) hu hv
          (hx.mono hBA) (hH.trans hBA) (hh.trans hBA)
        have hi := ih (fun r hr => hRoutes r (by simp [hr]))
        exact (selectVector_count _ _ _ _ _ _ hk hp hi).mono (by simp [Nat.add_mul]; omega)
  simpa [upperField, Budget.upper, A] using hFold (candidates C x) hRoutes

theorem radialCoefficient_count (q : Expr inputs) (Q : ℕ) (hq : q.nodeCount ≤ Q) :
    (radialCoefficient q).nodeCount ≤ 4 * Q + 11 := by
  simp only [radialCoefficient, Expression.nodeCount]
  omega

theorem heightCoefficient_count (V q : Expr inputs) (Vb Q : ℕ)
    (hV : V.nodeCount ≤ Vb) (hq : q.nodeCount ≤ Q) :
    (heightCoefficient V q).nodeCount ≤ 100 * (Q + Vb + 10) := by
  simp only [heightCoefficient, Expression.nodeCount]
  omega

theorem entrancePatch_count (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (h : Expr inputs) (B : ℕ)
    (hs : CountBound source B) (hx : CountBound x B) (hh : h.nodeCount ≤ B) :
    CountBound (entrancePatch source x h) (Budget.entrance N B) := by
  let A := Budget.atomic N B
  let R := Budget.normal N B
  let Q := Budget.radius N B
  have hBA : B ≤ A := Budget.self_le_atomic N B
  have hAR : A ≤ R := by dsimp [R, Budget.normal]; nlinarith
  have hBR := hBA.trans hAR
  have hStart : CountBound (entranceStart source) A :=
    (entranceStart_count source B hs).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hFinish : CountBound (entranceFinish source) A :=
    (entranceFinish_count source B hs).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hn := projectionNormal_count _ _ x A hStart hFinish (hx.mono hBA)
  have hq := radiusParameter_count _ h R hn (hh.trans hBR)
  have hRadial := radialCoefficient_count _ Q hq
  have hHeight := heightCoefficient_count (.mul (.literal (4 / 3)) (speed N)) _ 3 Q
    (by simp [Expression.nodeCount]) hq
  intro i
  have hni : (projectionNormal (entranceStart source) (entranceFinish source) x i).nodeCount ≤
      Budget.normal N B := by
    have hDim : 3 * N + 1 + 1 = 3 * N + 2 := by omega
    simpa only [Budget.normal, hDim] using hn i
  have hxi := hx 0
  have hUnit := heightUnit_count (inputs := inputs) (N := N) i
  simp only [entrancePatch, blend, scaled, clip, Expression.nodeCount, speed_count]
  dsimp [Q] at hRadial hHeight
  simp only [Budget.entrance]
  omega

theorem field_count (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hs : CountBound source B) (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (field C source x H h) (Budget.field N B) := by
  have he := entrancePatch_count source x h B hs hx hh
  have hu := upperField_count C source x H h B hs hx hH hh
  intro i
  have hei := he i
  have hui := hu i
  have hxi := hx 0
  simp only [field, selectVector, Expression.nodeCount, Budget.field]
  omega

/-! The same formulas over `ℕ[X]` exhibit the resource bound as an explicit
polynomial, rather than relying on an informal polynomial annotation. -/

noncomputable section

namespace Budget.Polynomials

abbrev P := Polynomial ℕ

def neighbor (n b : P) : P := n * b + b + 1
def atomic (n b : P) : P := 2 * neighbor n b + 7
def parameter (n b : P) : P := 10 * (3 * n + 2) * (atomic n b + 1)
def straight (n b : P) : P := 500 * (3 * n + 2) * (30 * (3 * n + 2) * (atomic n b + 1) + 1)
def corner (n b : P) : P := 1000000 * (3 * n + 2) ^ 2 * (atomic n b + 1)
def cap (n b : P) : P := straight n b + 2 * parameter n b + 4 * b + 30
def edge (n b : P) : P := 3 * (n * (2 * neighbor n b + 9) + 1) + 6
def routine (n b : P) : P := edge n (neighbor n b) + corner n b + cap n b + 1
def ordinary (n b : P) : P := 2 * parameter n b + 2 * b + 8 + 2 * routine n b + straight n b + 2
def phase (n b : P) : P := ordinary n b + corner n b + n * (2 * b + 9) + parameter n b + b + 10
def piece (n b : P) : P := 2 * parameter n b + 2 * b + 8 +
  2 * (edge n (neighbor n b) + 12 * (3 * n + 2) * (atomic n b + 1) + 4) + 1
def tube (n b : P) : P := 3 * n * (5 * b + 15) + 1 + (n * (7 * b + 22) + 1) +
  2 * (n * (10 * b + 31) + 1) + 5
def active (n b : P) : P := piece n b + (3 * n + 1) * (2 * phase n b + 3) + 5
def keep (n b : P) : P := edge n b + tube n (2 * b + 5) + active n b + 4
def candidate (n b : P) : P := n * (b + 2) + b + 3
def upper (n b : P) : P := 6 * (keep n (candidate n b) + phase n (candidate n b) + 1) + 1
def normal (n b : P) : P := 20 * (3 * n + 2) * (atomic n b + 1)
def radius (n b : P) : P := 4 * (3 * n + 2) * (normal n b + 1)
def entrance (n b : P) : P := 1000 * (radius n b + normal n b + b + 10)
def field (n b : P) : P := 2 * b + 7 + entrance n b + upper n b

end Budget.Polynomials

def coordinateNodePolynomial : Polynomial ℕ := Budget.Polynomials.field Polynomial.X 1

def programCellPolynomial : Polynomial ℕ := (3 * Polynomial.X + 1) * coordinateNodePolynomial

@[simp] theorem coordinateNodePolynomial_eval (N : ℕ) :
    coordinateNodePolynomial.eval N = Budget.field N 1 := by
  simp [coordinateNodePolynomial, Budget.Polynomials.field, Budget.Polynomials.entrance,
    Budget.Polynomials.radius, Budget.Polynomials.normal, Budget.Polynomials.upper,
    Budget.Polynomials.candidate, Budget.Polynomials.keep, Budget.Polynomials.active,
    Budget.Polynomials.tube, Budget.Polynomials.phase, Budget.Polynomials.piece,
    Budget.Polynomials.ordinary, Budget.Polynomials.routine, Budget.Polynomials.edge,
    Budget.Polynomials.cap, Budget.Polynomials.corner, Budget.Polynomials.straight,
    Budget.Polynomials.parameter, Budget.Polynomials.atomic, Budget.Polynomials.neighbor,
    Budget.field, Budget.entrance, Budget.radius, Budget.normal, Budget.upper,
    Budget.candidate, Budget.keep, Budget.active, Budget.tube, Budget.phase, Budget.piece,
    Budget.ordinary, Budget.routine, Budget.edge, Budget.cap, Budget.corner,
    Budget.straight, Budget.parameter, Budget.atomic, Budget.neighbor]

/-- Concrete expression-tree bound, uniform in every actual circuit and source. -/
theorem fixed_field_count (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    CountBound (field C (literalNode source) (Expression.coordinate : Vec (3 * N + 1) (3 * N + 1))
      (.literal (1 / 100)) (.literal (1 / 10000))) (coordinateNodePolynomial.eval N) := by
  rw [coordinateNodePolynomial_eval]
  apply field_count C _ _ _ _ 1
  · intro i; cases source i <;> rfl
  · intro i; rfl
  · rfl
  · rfl

end

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
