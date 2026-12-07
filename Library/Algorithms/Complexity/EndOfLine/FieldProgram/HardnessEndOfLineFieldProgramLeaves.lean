import Algorithms.Complexity.EndOfLine.Geometry.HardnessEndOfLineFieldLabelProgram
import Mathlib.Data.Nat.Size

/-!
# Literal fields and actual Boolean gates in the field syntax

All rational constants except the integer phase speed belong to the displayed
fixed finite set. The phase speed is the literal integer `3*N+1`. Thus raw
literal fields have the explicit bound `3*N+100`; every Boolean instruction
calls one of the two supplied pointer circuits with its actual gate count.

-/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {inputs N gs gp : ℕ}

private def smallLiterals : List ℚ :=
  [0, 1, 2, 3, 4, 5, 9, 10, -1, -1 / 2, 1 / 2, 1 / 4, 3 / 4, 4 / 3, 1 / 100, 1 / 10000]

private theorem small_literal_bound (q : ℚ) (hq : q ∈ smallLiterals) :
    (Expression.literal q : Expr inputs).LiteralsBounded 100 := by
  simp only [smallLiterals, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Expression.LiteralsBounded] <;> decide

private theorem literals_mono {A B : ℕ} {e : Expr inputs}
    (h : e.LiteralsBounded A) (hAB : A ≤ B) : e.LiteralsBounded B := by
  induction e with
  | literal q => exact h.trans hAB
  | coordinate j => trivial
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb
  | maximum a b ha hb | minimum a b ha hb | leq a b ha hb
  | less a b ha hb | equal a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | negate a ha => exact ha h
  | select c a b hc ha hb => exact ⟨hc h.1, ha h.2.1, hb h.2.2⟩
  | circuit arity gates C hScoped args ih => exact fun j => ih j (h j)

private theorem literal_finCases {D B : ℕ} (a : Expr inputs) (f : Fin D → Expr inputs)
    (ha : a.LiteralsBounded B) (hf : ∀ j, (f j).LiteralsBounded B) (i : Fin (D + 1)) :
    (Fin.cases (motive := fun _ => Expr inputs) a f i).LiteralsBounded B := by
  cases i using Fin.cases with
  | zero => exact ha
  | succ j => exact hf j

private theorem circuit_finCases {D G : ℕ} (a : Expr inputs) (f : Fin D → Expr inputs)
    (ha : a.CircuitsBounded G) (hf : ∀ j, (f j).CircuitsBounded G) (i : Fin (D + 1)) :
    (Fin.cases (motive := fun _ => Expr inputs) a f i).CircuitsBounded G := by
  cases i using Fin.cases with
  | zero => exact ha
  | succ j => exact hf j

private theorem literal_finCases_apply {D E B : ℕ}
    (a : Fin E → Expr inputs) (f : Fin D → Fin E → Expr inputs)
    (ha : ∀ j, (a j).LiteralsBounded B) (hf : ∀ i j, (f i j).LiteralsBounded B)
    (i : Fin (D + 1)) (j : Fin E) :
    (Fin.cases (motive := fun _ => Fin E → Expr inputs) a f i j).LiteralsBounded B := by
  cases i using Fin.cases with
  | zero => exact ha j
  | succ i => exact hf i j

private theorem circuit_finCases_apply {D E G : ℕ}
    (a : Fin E → Expr inputs) (f : Fin D → Fin E → Expr inputs)
    (ha : ∀ j, (a j).CircuitsBounded G) (hf : ∀ i j, (f i j).CircuitsBounded G)
    (i : Fin (D + 1)) (j : Fin E) :
    (Fin.cases (motive := fun _ => Fin E → Expr inputs) a f i j).CircuitsBounded G := by
  cases i using Fin.cases with
  | zero => exact ha j
  | succ i => exact hf i j

private theorem literal_addFold (xs : List (Expr inputs)) (q : ℚ) (B : ℕ)
    (hq : (Expression.literal q : Expr inputs).LiteralsBounded B)
    (hx : ∀ e ∈ xs, e.LiteralsBounded B) :
    (xs.foldr Expression.add (.literal q)).LiteralsBounded B := by
  induction xs with
  | nil => exact hq
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem literal_maxFold (xs : List (Expr inputs)) (q : ℚ) (B : ℕ)
    (hq : (Expression.literal q : Expr inputs).LiteralsBounded B)
    (hx : ∀ e ∈ xs, e.LiteralsBounded B) :
    (xs.foldr Expression.maximum (.literal q)).LiteralsBounded B := by
  induction xs with
  | nil => exact hq
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem literal_minFold (xs : List (Expr inputs)) (q : ℚ) (B : ℕ)
    (hq : (Expression.literal q : Expr inputs).LiteralsBounded B)
    (hx : ∀ e ∈ xs, e.LiteralsBounded B) :
    (xs.foldr Expression.minimum (.literal q)).LiteralsBounded B := by
  induction xs with
  | nil => exact hq
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem circuit_addFold (xs : List (Expr inputs)) (q : ℚ) (G : ℕ)
    (hx : ∀ e ∈ xs, e.CircuitsBounded G) :
    (xs.foldr Expression.add (.literal q)).CircuitsBounded G := by
  induction xs with
  | nil => trivial
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem circuit_maxFold (xs : List (Expr inputs)) (q : ℚ) (G : ℕ)
    (hx : ∀ e ∈ xs, e.CircuitsBounded G) :
    (xs.foldr Expression.maximum (.literal q)).CircuitsBounded G := by
  induction xs with
  | nil => trivial
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem circuit_minFold (xs : List (Expr inputs)) (q : ℚ) (G : ℕ)
    (hx : ∀ e ∈ xs, e.CircuitsBounded G) :
    (xs.foldr Expression.minimum (.literal q)).CircuitsBounded G := by
  induction xs with
  | nil => trivial
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha]))⟩

private theorem literal_allList (xs : List (Expr inputs)) (B : ℕ)
    (h0 : (Expression.literal 0 : Expr inputs).LiteralsBounded B)
    (h1 : (Expression.literal 1 : Expr inputs).LiteralsBounded B)
    (hx : ∀ e ∈ xs, e.LiteralsBounded B) : (allList xs).LiteralsBounded B := by
  induction xs with
  | nil => exact h1
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha])), h0⟩

private theorem circuit_allList (xs : List (Expr inputs)) (G : ℕ)
    (hx : ∀ e ∈ xs, e.CircuitsBounded G) : (allList xs).CircuitsBounded G := by
  induction xs with
  | nil => trivial
  | cons e xs ih => exact ⟨hx e (by simp), ih (fun a ha => hx a (by simp [ha])), trivial⟩

private theorem selectFoldBound {D : ℕ} {α : Type} (P : Expr inputs → Prop)
    (hSelect : ∀ c a b, P c → P a → P b → P (.select c a b))
    (guard : α → Expr inputs) (value : α → Vec inputs D) (fallback : Vec inputs D)
    (hFallback : ∀ i, P (fallback i)) (routes : List α)
    (hGuard : ∀ r ∈ routes, P (guard r)) (hValue : ∀ r ∈ routes, ∀ i, P (value r i)) :
    ∀ i, P ((routes.foldr (fun r acc => selectVector (guard r) (value r) acc) fallback) i) := by
  induction routes with
  | nil => exact hFallback
  | cons r rs ih =>
      intro i
      exact hSelect _ _ _ (hGuard r (by simp)) (hValue r (by simp) i)
        (ih (fun a ha => hGuard a (by simp [ha])) (fun a ha => hValue a (by simp [ha])) i)

-- Reusable finite-fold closures keep coordinate sums symbolic while the
-- remaining proof unfolds the literal finite phase and six-route syntax.
local macro "field_literal_closure" "[" expand:term "]" "using" rule:tacticSeq : tactic => `(tactic|
  (simp only [upperField, candidates, FiniteLocalRoutes.phases,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, keep, active, tubeTest, fixedFits, constantFits,
      lower, upper, coordinateLower, coordinateUpper, sameBit, roundedBlock,
      ordinaryPhaseField, startRoutine, finishRoutine, inPiece,
      entrancePatch, radialCoefficient, heightCoefficient, entranceCorner,
      entranceStart, entranceFinish, entranceTangent, startCap, finishCap,
      taper, straight, corner, cornerVelocity, cornerPoint,
      alpha, incomingOffset, outgoingOffset, relativeParameter, parameter,
      profile, radiusParameter, projectionNormal, lineParameter, squareNorm,
      sum, dot, scaled, blend, difference, selectVector, equalVector, equalNode,
      hasIncoming, hasOutgoing, edge, circuitNode, outputCircuit,
      start, finish, tangent, flattenBody, startBody, finishBody, body,
      heightUnit, default, bit, boolFlag, boolNot, boolAnd, clip, abs, all,
      Expression.LiteralsBounded, true_and, and_true, and_self, $expand:term]
   repeat' first
     | $rule
     | apply And.intro
     | exact True.intro
     | apply literal_finCases
     | apply literal_finCases_apply
     | apply literal_addFold
     | apply literal_maxFold
     | apply literal_minFold
     | apply literal_allList
     | assumption
     | (intro e hm; obtain ⟨j, he⟩ := List.mem_ofFn.mp hm
        subst e; try simp only [Expression.LiteralsBounded, true_and, and_true, and_self])
     | intro j
     | split <;> simp only [Expression.LiteralsBounded, true_and, and_true, and_self]
     | apply_assumption))

local macro "field_circuit_closure" "[" expand:term "]" "using" rule:tacticSeq : tactic => `(tactic|
  (simp only [upperField, candidates, FiniteLocalRoutes.phases,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, keep, active, tubeTest, fixedFits, constantFits,
      lower, upper, coordinateLower, coordinateUpper, sameBit, roundedBlock,
      ordinaryPhaseField, startRoutine, finishRoutine, inPiece,
      entrancePatch, radialCoefficient, heightCoefficient, entranceCorner,
      entranceStart, entranceFinish, entranceTangent, startCap, finishCap,
      taper, straight, corner, cornerVelocity, cornerPoint,
      alpha, incomingOffset, outgoingOffset, relativeParameter, parameter,
      profile, radiusParameter, projectionNormal, lineParameter, squareNorm,
      sum, dot, scaled, blend, difference, selectVector, equalVector, equalNode,
      hasIncoming, hasOutgoing, edge, circuitNode, outputCircuit,
      start, finish, tangent, flattenBody, startBody, finishBody, body,
      heightUnit, default, bit, boolFlag, boolNot, boolAnd, clip, abs, all,
      speed, Expression.CircuitsBounded, true_and, and_true, and_self, $expand:term]
   repeat' first
     | $rule
     | apply And.intro
     | exact True.intro
     | apply circuit_finCases
     | apply circuit_finCases_apply
     | apply circuit_addFold
     | apply circuit_maxFold
     | apply circuit_minFold
     | apply circuit_allList
     | assumption
     | (intro e hm; obtain ⟨j, he⟩ := List.mem_ofFn.mp hm
        subst e; try simp only [Expression.CircuitsBounded, true_and, and_true, and_self])
     | intro j
     | split <;> simp only [Expression.CircuitsBounded, true_and, and_true, and_self]
     | apply_assumption))

private theorem guardedCorner_literals {D B : ℕ}
    (vertex incoming outgoing x fallback : Vec inputs D) (H h speed : Expr inputs)
    (hVertex : ∀ i, (vertex i).LiteralsBounded B)
    (hIncoming : ∀ i, (incoming i).LiteralsBounded B)
    (hOutgoing : ∀ i, (outgoing i).LiteralsBounded B)
    (hx : ∀ i, (x i).LiteralsBounded B)
    (hFallback : ∀ i, (fallback i).LiteralsBounded B)
    (hH : H.LiteralsBounded B) (hh : h.LiteralsBounded B) (hSpeed : speed.LiteralsBounded B)
    (h0 : (Expression.literal 0 : Expr inputs).LiteralsBounded B)
    (h1 : (Expression.literal 1 : Expr inputs).LiteralsBounded B)
    (h3 : (Expression.literal 3 : Expr inputs).LiteralsBounded B)
    (h4 : (Expression.literal 4 : Expr inputs).LiteralsBounded B)
    (h5 : (Expression.literal 5 : Expr inputs).LiteralsBounded B)
    (h9 : (Expression.literal 9 : Expr inputs).LiteralsBounded B)
    (hneg : (Expression.literal (-1) : Expr inputs).LiteralsBounded B) :
    ∀ i, (guardedCorner vertex incoming outgoing x fallback H h speed i).LiteralsBounded B := by
  intro i
  field_literal_closure [guardedCorner] using (fail "no further corner")

private theorem guardedCorner_circuits {D G : ℕ}
    (vertex incoming outgoing x fallback : Vec inputs D) (H h speed : Expr inputs)
    (hVertex : ∀ i, (vertex i).CircuitsBounded G)
    (hIncoming : ∀ i, (incoming i).CircuitsBounded G)
    (hOutgoing : ∀ i, (outgoing i).CircuitsBounded G)
    (hx : ∀ i, (x i).CircuitsBounded G)
    (hFallback : ∀ i, (fallback i).CircuitsBounded G)
    (hH : H.CircuitsBounded G) (hh : h.CircuitsBounded G) (hSpeed : speed.CircuitsBounded G) :
    ∀ i, (guardedCorner vertex incoming outgoing x fallback H h speed i).CircuitsBounded G := by
  intro i
  field_circuit_closure [guardedCorner] using (fail "no further corner")

/-- All primitive constants are accounted for; the only variable literal is
passed explicitly as the integer speed, not as a canonical-height promise. -/
theorem field_literalsBounded (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ) (hB : 100 ≤ B)
    (hs : ∀ i, (source i).LiteralsBounded B) (hx : ∀ i, (x i).LiteralsBounded B)
    (hH : H.LiteralsBounded B) (hh : h.LiteralsBounded B)
    (hSpeed : (speed N : Expr inputs).LiteralsBounded B) :
    ∀ i, (field C source x H h i).LiteralsBounded B := by
  have hSmall (q : ℚ) (hq : q ∈ smallLiterals) :
      (Expression.literal q : Expr inputs).LiteralsBounded B :=
    literals_mono (small_literal_bound q hq) hB
  have h0 := hSmall 0 (by simp [smallLiterals])
  have h1 := hSmall 1 (by simp [smallLiterals])
  have h2 := hSmall 2 (by simp [smallLiterals])
  have h3 := hSmall 3 (by simp [smallLiterals])
  have h4 := hSmall 4 (by simp [smallLiterals])
  have h5 := hSmall 5 (by simp [smallLiterals])
  have h9 := hSmall 9 (by simp [smallLiterals])
  have h10 := hSmall 10 (by simp [smallLiterals])
  have hminusone := hSmall (-1) (by simp [smallLiterals])
  have hmhalf := hSmall (-1 / 2) (by simp [smallLiterals])
  have hhalf := hSmall (1 / 2) (by simp [smallLiterals])
  have hquarter := hSmall (1 / 4) (by simp [smallLiterals])
  have hthreequarters := hSmall (3 / 4) (by simp [smallLiterals])
  have hfourthirds := hSmall (4 / 3) (by simp [smallLiterals])
  have hRounded (block : Fin 3) (i : Fin N) :
      (roundedBlock (body x block) i).LiteralsBounded B := ⟨hhalf, hx _⟩
  have hEnd (r : Route inputs N) (hr : r ∈ candidates C x) :
      (∀ i, (r.1.1 i).LiteralsBounded B) ∧ (∀ i, (r.1.2 i).LiteralsBounded B) := by
    simp only [candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hr
    obtain ⟨e, he, p, _, rfl⟩ := hr
    rcases he with rfl | rfl
    · exact ⟨hRounded 0, fun _ => hRounded 0⟩
    · exact ⟨fun _ => hRounded 2, hRounded 2⟩
  have hDefault (i : Fin (3 * N + 1)) : (default N i : Expr inputs).LiteralsBounded B := by
    field_literal_closure [field] using (apply guardedCorner_literals)
  have hStart (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) :
      ∀ j, ((start u v p) j).LiteralsBounded B := by
    intro i
    cases p <;> field_literal_closure [field] using (fail "closed constituent")
  have hFinish (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) :
      ∀ j, ((finish u v p) j).LiteralsBounded B := by
    intro i
    cases p <;> field_literal_closure [field] using (fail "closed constituent")
  have hTangent (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) :
      ∀ j, ((tangent u v p) j).LiteralsBounded B :=
    fun i => ⟨hFinish u v hu hv p i, hStart u v hu hv p i⟩
  have hParameter (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) :
      (parameter u v p x).LiteralsBounded B := by
    let first := start u v p
    let last := finish u v p
    have hFirst := hStart u v hu hv p
    have hLast := hFinish u v hu hv p
    change (lineParameter first last x).LiteralsBounded B
    field_literal_closure [field] using (first | exact hFirst _ | exact hLast _ | exact hx _)
  have hStraight (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) :
      ∀ j, ((straight u v p x h) j).LiteralsBounded B := by
    let a := tangent u v p
    let first := start u v p
    let last := finish u v p
    have ha := hTangent u v hu hv p
    have hFirst := hStart u v hu hv p
    have hLast := hFinish u v hu hv p
    have hNormal (i : Fin (3 * N + 1)) :
        (projectionNormal first last x i).LiteralsBounded B := by
      change (Expression.sub (.add (first i) (.mul (parameter u v p x) (.sub (last i) (first i)))) (x i)).LiteralsBounded B
      exact ⟨⟨hFirst i, hParameter u v hu hv p, hLast i, hFirst i⟩, hx i⟩
    let normal := projectionNormal first last x
    let fallback := default (inputs := inputs) N
    have hf : ∀ i, (fallback i).LiteralsBounded B := hDefault
    intro i
    change (profile (scaled (.div (speed N) (squareNorm a)) a) normal fallback h i).LiteralsBounded B
    have hN : ∀ i, (normal i).LiteralsBounded B := hNormal
    field_literal_closure [field] using (first | exact hN _ | exact ha _ | exact hf _ | exact hSpeed)
  have hCorner (vertex : Vec inputs (3 * N + 1)) (hvtx : ∀ j, (vertex j).LiteralsBounded B)
      (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B)
      (u' v' : Node inputs N) (hu' : ∀ j, (u' j).LiteralsBounded B) (hv' : ∀ j, (v' j).LiteralsBounded B)
      (p q : Phase) : ∀ j, ((corner vertex u v u' v' p q x H h) j).LiteralsBounded B :=
    guardedCorner_literals _ _ _ _ _ _ _ _ hvtx (hTangent u v hu hv p)
      (hTangent u' v' hu' hv' q) hx hDefault hH hh hSpeed h0 h1 h3 h4 h5 h9 hminusone
  have hEntrance (v : Node inputs N) (hv : ∀ j, (v j).LiteralsBounded B) :
      ∀ j, ((entranceCorner source v x H h) j).LiteralsBounded B := by
    have hFirst (i : Fin (3 * N + 1)) : (entranceFinish source i).LiteralsBounded B := by
      field_literal_closure [field] using (fail "closed constituent")
    have ht (i : Fin (3 * N + 1)) : ((entranceTangent N : Vec inputs (3 * N + 1)) i).LiteralsBounded B := by
      simp only [entranceTangent]
      apply literal_finCases
      all_goals field_literal_closure [field] using (fail "closed constituent")
    exact guardedCorner_literals _ _ _ _ _ _ _ _ hFirst ht
      (hTangent source v hs hv .first) hx hDefault hH hh hSpeed h0 h1 h3 h4 h5 h9 hminusone
  have hOrdinary (u v : Node inputs N) (hu : ∀ j, (u j).LiteralsBounded B) (hv : ∀ j, (v j).LiteralsBounded B) (p : Phase) (i : Fin (3 * N + 1)) :
      (ordinaryPhaseField C u v p x H h i).LiteralsBounded B := by
    have hParam := hParameter u v hu hv p
    have hLine := hStraight u v hu hv p i
    refine ⟨⟨hParam, hH⟩, ?_, ⟨⟨⟨h1, hH⟩, hParam⟩, ?_, hLine⟩⟩
    · cases p
      · have hPred : ∀ j, ((circuitNode C.predecessor C.predecessorScoped u) j).LiteralsBounded B :=
          fun _ => hu
        refine ⟨?_, hCorner _ (hStart u v hu hv .first) _ u hPred hu u v hu hv .last .first i, ?_⟩
        · field_literal_closure [field] using (fail "closed constituent")
        · let line := straight u v .first x h
          let t := parameter u v .first x
          let deflt := default (inputs := inputs) N
          have hLine' : (line i).LiteralsBounded B := hLine
          have hT : (t).LiteralsBounded B := hParam
          have hDeflt : (deflt i).LiteralsBounded B := hDefault i
          change (taper line deflt H t i).LiteralsBounded B
          field_literal_closure [field] using (fail "closed constituent")
      · exact hCorner _ (hStart u v hu hv .middle) u v hu hv u v hu hv .first .middle i
      · exact hCorner _ (hStart u v hu hv .last) u v hu hv u v hu hv .middle .last i
    · cases p
      · exact hCorner _ (hFinish u v hu hv .first) u v hu hv u v hu hv .first .middle i
      · exact hCorner _ (hFinish u v hu hv .middle) u v hu hv u v hu hv .middle .last i
      · have hSucc : ∀ j, ((circuitNode C.successor C.successorScoped v) j).LiteralsBounded B :=
          fun _ => hv
        refine ⟨?_, hCorner _ (hFinish u v hu hv .last) u v hu hv v _ hv hSucc .last .first i, ?_⟩
        · field_literal_closure [field] using (fail "closed constituent")
        · let line := straight u v .last x h
          let t := parameter u v .last x
          let deflt := default (inputs := inputs) N
          have hLine' : (line i).LiteralsBounded B := hLine
          have hT : (t).LiteralsBounded B := hParam
          have hDeflt : (deflt i).LiteralsBounded B := hDefault i
          change (taper line deflt H (.sub (.literal 1) t) i).LiteralsBounded B
          field_literal_closure [field] using (fail "closed constituent")
  have hPhase (r : Route inputs N) (hr : r ∈ candidates C x) (i : Fin (3 * N + 1)) :
      (phaseField C source r.1.1 r.1.2 r.2 x H h i).LiteralsBounded B := by
    obtain ⟨hu, hv⟩ := hEnd r hr
    rcases r with ⟨⟨u, v⟩, p⟩
    cases p
    · refine ⟨⟨?_, ⟨hParameter u v hu hv .first, hH⟩, h0⟩,
        hEntrance v hv i, hOrdinary u v hu hv .first i⟩
      field_literal_closure [field] using (fail "closed constituent")
    · exact hOrdinary u v hu hv .middle i
    · exact hOrdinary u v hu hv .last i
  have hKeep (r : Route inputs N) (hr : r ∈ candidates C x) : (keep C source x H h r).LiteralsBounded B := by
    obtain ⟨hu, hv⟩ := hEnd r hr
    have hRoute := hPhase r hr
    rcases r with ⟨⟨u, v⟩, p⟩
    let radius : Expr inputs := .add (.div H (.literal 2)) (.mul (.literal 3) h)
    have hRadius : (radius).LiteralsBounded B := ⟨⟨hH, h2⟩, h3, hh⟩
    have hTube : (tubeTest u v p x radius).LiteralsBounded B := by
      cases p <;> field_literal_closure [field] using (fail "closed constituent")
    have hPiece : (inPiece C u v p x H).LiteralsBounded B := by
      cases p <;> field_literal_closure [field] using (fail "closed constituent")
    have hEdge : (edge C u v).LiteralsBounded B := by field_literal_closure [field] using (fail "closed constituent")
    have hEqual : (equalVector (phaseField C source u v p x H h) (default N)).LiteralsBounded B := by
      unfold equalVector all
      apply literal_allList
      · exact h0
      · exact h1
      · intro e he
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
        exact ⟨hRoute i, hDefault i⟩
    exact ⟨⟨hEdge, hTube, h0⟩, ⟨hPiece, ⟨hEqual, h0⟩, h0⟩, h0⟩
  have hUpper : ∀ i, (upperField C source x H h i).LiteralsBounded B :=
    selectFoldBound (fun e => e.LiteralsBounded B) (fun _ _ _ hc ha hb => ⟨hc, ha, hb⟩)
      (keep C source x H h) (fun route => phaseField C source route.1.1 route.1.2 route.2 x H h)
      (default N) hDefault (candidates C x) hKeep hPhase
  intro i
  refine ⟨⟨hx 0, hthreequarters, h1, hH⟩, ?_, hUpper i⟩
  field_literal_closure [field] using (apply guardedCorner_literals)

theorem field_circuitsBounded (C : EOLCircuitPair N gs gp) (source : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (G : ℕ)
    (hgs : gs ≤ G) (hgp : gp ≤ G)
    (hs : ∀ i, (source i).CircuitsBounded G) (hx : ∀ i, (x i).CircuitsBounded G)
    (hH : H.CircuitsBounded G) (hh : h.CircuitsBounded G) :
    ∀ i, (field C source x H h i).CircuitsBounded G := by
  have hRounded (block : Fin 3) (i : Fin N) :
      (roundedBlock (body x block) i).CircuitsBounded G := ⟨trivial, hx _⟩
  have hEnd (r : Route inputs N) (hr : r ∈ candidates C x) :
      (∀ i, (r.1.1 i).CircuitsBounded G) ∧ (∀ i, (r.1.2 i).CircuitsBounded G) := by
    simp only [candidates, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map] at hr
    obtain ⟨e, he, p, _, rfl⟩ := hr
    rcases he with rfl | rfl
    · exact ⟨hRounded 0, fun _ => ⟨hgs, hRounded 0⟩⟩
    · exact ⟨fun _ => ⟨hgp, hRounded 2⟩, hRounded 2⟩
  have hDefault (i : Fin (3 * N + 1)) : (default N i : Expr inputs).CircuitsBounded G := by
    field_circuit_closure [field] using (apply guardedCorner_circuits)
  have hStart (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) :
      ∀ j, ((start u v p) j).CircuitsBounded G := by
    intro i
    cases p <;> field_circuit_closure [field] using (fail "closed constituent")
  have hFinish (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) :
      ∀ j, ((finish u v p) j).CircuitsBounded G := by
    intro i
    cases p <;> field_circuit_closure [field] using (fail "closed constituent")
  have hTangent (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) :
      ∀ j, ((tangent u v p) j).CircuitsBounded G :=
    fun i => ⟨hFinish u v hu hv p i, hStart u v hu hv p i⟩
  have hParameter (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) :
      (parameter u v p x).CircuitsBounded G := by
    let first := start u v p
    let last := finish u v p
    have hFirst := hStart u v hu hv p
    have hLast := hFinish u v hu hv p
    change (lineParameter first last x).CircuitsBounded G
    field_circuit_closure [field] using (first | exact hFirst _ | exact hLast _ | exact hx _)
  have hStraight (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) :
      ∀ j, ((straight u v p x h) j).CircuitsBounded G := by
    let a := tangent u v p
    let first := start u v p
    let last := finish u v p
    have ha := hTangent u v hu hv p
    have hFirst := hStart u v hu hv p
    have hLast := hFinish u v hu hv p
    have hNormal (i : Fin (3 * N + 1)) :
        (projectionNormal first last x i).CircuitsBounded G := by
      change (Expression.sub (.add (first i) (.mul (parameter u v p x) (.sub (last i) (first i)))) (x i)).CircuitsBounded G
      exact ⟨⟨hFirst i, hParameter u v hu hv p, hLast i, hFirst i⟩, hx i⟩
    let normal := projectionNormal first last x
    let fallback := default (inputs := inputs) N
    have hf : ∀ i, (fallback i).CircuitsBounded G := hDefault
    intro i
    change (profile (scaled (.div (speed N) (squareNorm a)) a) normal fallback h i).CircuitsBounded G
    have hN : ∀ i, (normal i).CircuitsBounded G := hNormal
    field_circuit_closure [field] using (first | exact hN _ | exact ha _ | exact hf _)
  have hCorner (vertex : Vec inputs (3 * N + 1)) (hvtx : ∀ j, (vertex j).CircuitsBounded G)
      (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G)
      (u' v' : Node inputs N) (hu' : ∀ j, (u' j).CircuitsBounded G) (hv' : ∀ j, (v' j).CircuitsBounded G)
      (p q : Phase) : ∀ j, ((corner vertex u v u' v' p q x H h) j).CircuitsBounded G :=
    guardedCorner_circuits _ _ _ _ _ _ _ _ hvtx (hTangent u v hu hv p)
      (hTangent u' v' hu' hv' q) hx hDefault hH hh trivial
  have hEntrance (v : Node inputs N) (hv : ∀ j, (v j).CircuitsBounded G) :
      ∀ j, ((entranceCorner source v x H h) j).CircuitsBounded G := by
    have hFirst (i : Fin (3 * N + 1)) : (entranceFinish source i).CircuitsBounded G := by
      field_circuit_closure [field] using (fail "closed constituent")
    have ht (i : Fin (3 * N + 1)) : ((entranceTangent N : Vec inputs (3 * N + 1)) i).CircuitsBounded G := by
      simp only [entranceTangent]
      apply circuit_finCases
      all_goals field_circuit_closure [field] using (fail "closed constituent")
    exact guardedCorner_circuits _ _ _ _ _ _ _ _ hFirst ht
      (hTangent source v hs hv .first) hx hDefault hH hh trivial
  have hOrdinary (u v : Node inputs N) (hu : ∀ j, (u j).CircuitsBounded G) (hv : ∀ j, (v j).CircuitsBounded G) (p : Phase) (i : Fin (3 * N + 1)) :
      (ordinaryPhaseField C u v p x H h i).CircuitsBounded G := by
    have hParam := hParameter u v hu hv p
    have hLine := hStraight u v hu hv p i
    refine ⟨⟨hParam, hH⟩, ?_, ⟨⟨⟨trivial, hH⟩, hParam⟩, ?_, hLine⟩⟩
    · cases p
      · have hPred : ∀ j, ((circuitNode C.predecessor C.predecessorScoped u) j).CircuitsBounded G :=
          fun _ => ⟨hgp, hu⟩
        refine ⟨?_, hCorner _ (hStart u v hu hv .first) _ u hPred hu u v hu hv .last .first i, ?_⟩
        · field_circuit_closure [field] using (fail "closed constituent")
        · let line := straight u v .first x h
          let t := parameter u v .first x
          let deflt := default (inputs := inputs) N
          have hLine' : (line i).CircuitsBounded G := hLine
          have hT : (t).CircuitsBounded G := hParam
          have hDeflt : (deflt i).CircuitsBounded G := hDefault i
          change (taper line deflt H t i).CircuitsBounded G
          field_circuit_closure [field] using (fail "closed constituent")
      · exact hCorner _ (hStart u v hu hv .middle) u v hu hv u v hu hv .first .middle i
      · exact hCorner _ (hStart u v hu hv .last) u v hu hv u v hu hv .middle .last i
    · cases p
      · exact hCorner _ (hFinish u v hu hv .first) u v hu hv u v hu hv .first .middle i
      · exact hCorner _ (hFinish u v hu hv .middle) u v hu hv u v hu hv .middle .last i
      · have hSucc : ∀ j, ((circuitNode C.successor C.successorScoped v) j).CircuitsBounded G :=
          fun _ => ⟨hgs, hv⟩
        refine ⟨?_, hCorner _ (hFinish u v hu hv .last) u v hu hv v _ hv hSucc .last .first i, ?_⟩
        · field_circuit_closure [field] using (fail "closed constituent")
        · let line := straight u v .last x h
          let t := parameter u v .last x
          let deflt := default (inputs := inputs) N
          have hLine' : (line i).CircuitsBounded G := hLine
          have hT : (t).CircuitsBounded G := hParam
          have hDeflt : (deflt i).CircuitsBounded G := hDefault i
          change (taper line deflt H (.sub (.literal 1) t) i).CircuitsBounded G
          field_circuit_closure [field] using (fail "closed constituent")
  have hPhase (r : Route inputs N) (hr : r ∈ candidates C x) (i : Fin (3 * N + 1)) :
      (phaseField C source r.1.1 r.1.2 r.2 x H h i).CircuitsBounded G := by
    obtain ⟨hu, hv⟩ := hEnd r hr
    rcases r with ⟨⟨u, v⟩, p⟩
    cases p
    · refine ⟨⟨?_, ⟨hParameter u v hu hv .first, hH⟩, trivial⟩,
        hEntrance v hv i, hOrdinary u v hu hv .first i⟩
      field_circuit_closure [field] using (fail "closed constituent")
    · exact hOrdinary u v hu hv .middle i
    · exact hOrdinary u v hu hv .last i
  have hKeep (r : Route inputs N) (hr : r ∈ candidates C x) : (keep C source x H h r).CircuitsBounded G := by
    obtain ⟨hu, hv⟩ := hEnd r hr
    have hRoute := hPhase r hr
    rcases r with ⟨⟨u, v⟩, p⟩
    let radius : Expr inputs := .add (.div H (.literal 2)) (.mul (.literal 3) h)
    have hRadius : (radius).CircuitsBounded G := ⟨⟨hH, trivial⟩, trivial, hh⟩
    have hTube : (tubeTest u v p x radius).CircuitsBounded G := by
      cases p <;> field_circuit_closure [field] using (fail "closed constituent")
    have hPiece : (inPiece C u v p x H).CircuitsBounded G := by
      cases p <;> field_circuit_closure [field] using (fail "closed constituent")
    have hEdge : (edge C u v).CircuitsBounded G := by field_circuit_closure [field] using (fail "closed constituent")
    have hEqual : (equalVector (phaseField C source u v p x H h) (default N)).CircuitsBounded G := by
      unfold equalVector all
      apply circuit_allList
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨hRoute i, hDefault i⟩
    exact ⟨⟨hEdge, hTube, trivial⟩, ⟨hPiece, ⟨hEqual, trivial⟩, trivial⟩, trivial⟩
  have hUpper : ∀ i, (upperField C source x H h i).CircuitsBounded G :=
    selectFoldBound (fun e => e.CircuitsBounded G) (fun _ _ _ hc ha hb => ⟨hc, ha, hb⟩)
      (keep C source x H h) (fun route => phaseField C source route.1.1 route.1.2 route.2 x H h)
      (default N) hDefault (candidates C x) hKeep hPhase
  intro i
  refine ⟨⟨hx 0, trivial, trivial, hH⟩, ?_, hUpper i⟩
  field_circuit_closure [field] using (apply guardedCorner_circuits)

def literalBudget (N : ℕ) : ℕ := 3 * N + 100

theorem speed_literalsBounded : (speed N : Expr inputs).LiteralsBounded (literalBudget N) := by
  have hsize : (3 * N + 1).size ≤ 3 * N + 1 :=
    Nat.size_le.mpr (Nat.lt_two_pow_self (n := 3 * N + 1))
  simp only [speed, PhaseCornerField.speed, Expression.LiteralsBounded,
    Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
  norm_num only [Nat.size_one]
  simp only [literalBudget]
  omega

theorem fixedExpression_literalsBounded (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    ∀ i, (fixedExpression C source i).LiteralsBounded (literalBudget N) := by
  apply field_literalsBounded C _ _ _ _ (literalBudget N) (by simp [literalBudget])
  · intro i
    cases hSource : source i <;>
      norm_num [literalNode, ofBool, hSource, Expression.LiteralsBounded, literalBudget]
  · intro i; trivial
  · exact literals_mono (small_literal_bound (1 / 100) (by simp [smallLiterals])) (by simp [literalBudget])
  · exact literals_mono (small_literal_bound (1 / 10000) (by simp [smallLiterals])) (by simp [literalBudget])
  · exact speed_literalsBounded

theorem fixedExpression_circuitsBounded (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    ∀ i, (fixedExpression C source i).CircuitsBounded (gs + gp) := by
  apply field_circuitsBounded C _ _ _ _ (gs + gp) (by omega) (by omega)
  · intro i; cases source i <;> trivial
  · intro i; trivial
  · trivial
  · trivial

theorem labelExpression_literalsBounded (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    ∀ i, (labelExpression C source i).LiteralsBounded (literalBudget N) := by
  intro i
  exact ⟨by norm_num [Expression.LiteralsBounded, literalBudget], fixedExpression_literalsBounded C source i⟩

theorem labelExpression_circuitsBounded (C : EOLCircuitPair N gs gp) (source : Fin N → Bool) :
    ∀ i, (labelExpression C source i).CircuitsBounded (gs + gp) := by
  intro i
  exact ⟨trivial, fixedExpression_circuitsBounded C source i⟩

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
