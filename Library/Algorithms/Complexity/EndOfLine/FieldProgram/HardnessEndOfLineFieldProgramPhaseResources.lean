import Algorithms.Complexity.EndOfLine.FieldProgram.HardnessEndOfLineFieldProgramLocalResources

/-!
# Concrete phase and pointer expression budgets

The budgets in this file are explicit natural polynomials. They charge every
copy of an argument made by a pointer circuit, every coordinate sum, both
sides of a guard, and all endpoint/corner branches. They do not use geometric
nonvanishing facts or assume that a compiler shares common subexpressions.

-/

set_option autoImplicit false

namespace FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram

open FairDivision.Optimization.RationalCircuitProgram
open FairDivision.FE

variable {inputs N gs gp : ℕ}

namespace Budget

def neighbor (N B : ℕ) := N * B + B + 1
def atomic (N B : ℕ) := 2 * neighbor N B + 7
def parameter (N B : ℕ) := 10 * (3 * N + 2) * (atomic N B + 1)
def straight (N B : ℕ) := 500 * (3 * N + 2) * (30 * (3 * N + 2) * (atomic N B + 1) + 1)
def corner (N B : ℕ) := 1000000 * (3 * N + 2) ^ 2 * (atomic N B + 1)
def cap (N B : ℕ) := straight N B + 2 * parameter N B + 4 * B + 30
def edge (N B : ℕ) := 3 * (N * (2 * neighbor N B + 9) + 1) + 6
def routine (N B : ℕ) := edge N (neighbor N B) + corner N B + cap N B + 1
def ordinary (N B : ℕ) := 2 * parameter N B + 2 * B + 8 + 2 * routine N B + straight N B + 2
def phase (N B : ℕ) := ordinary N B + corner N B + N * (2 * B + 9) + parameter N B + B + 10
def piece (N B : ℕ) := 2 * parameter N B + 2 * B + 8 +
  2 * (edge N (neighbor N B) + 12 * (3 * N + 2) * (atomic N B + 1) + 4) + 1

@[simp] theorem self_le_neighbor (N B : ℕ) : B ≤ neighbor N B := by
  unfold neighbor
  omega
@[simp] theorem one_le_neighbor (N B : ℕ) : 1 ≤ neighbor N B := by simp [neighbor]
@[simp] theorem self_le_atomic (N B : ℕ) : B ≤ atomic N B := by
  have := self_le_neighbor N B
  simp only [atomic]
  omega

end Budget

@[simp] theorem default_count : CountBound (default N : Vec inputs (3 * N + 1)) 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem heightUnit_count : CountBound (heightUnit N : Vec inputs (3 * N + 1)) 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem entranceTangent_count :
    CountBound (entranceTangent N : Vec inputs (3 * N + 1)) 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

@[simp] theorem speed_count : (speed N : Expr inputs).nodeCount = 1 := rfl

theorem body_count (x : Vec inputs (3 * N + 1)) (B : ℕ) (hx : CountBound x B)
    (block : Fin 3) : CountBound (body x block) B := fun i => hx _

theorem startBody_count (u v : Node inputs N) (phase : Phase) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (block : Fin 3) (i : Fin N) :
    (startBody u v phase block i).nodeCount ≤ B + 3 := by
  cases phase <;> fin_cases block <;> simp only [startBody, Fin.cases_zero, Fin.cases_succ,
    bit_count] <;> first | exact Nat.add_le_add_right (hu i) 3 | exact Nat.add_le_add_right (hv i) 3

theorem finishBody_count (u v : Node inputs N) (phase : Phase) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (block : Fin 3) (i : Fin N) :
    (finishBody u v phase block i).nodeCount ≤ B + 3 := by
  cases phase <;> fin_cases block <;> simp only [finishBody, Fin.cases_zero, Fin.cases_succ,
    bit_count] <;> first | exact Nat.add_le_add_right (hu i) 3 | exact Nat.add_le_add_right (hv i) 3

theorem start_count (u v : Node inputs N) (phase : Phase) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) : CountBound (start u v phase) (B + 3) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [start, flattenBody, Expression.nodeCount]
  · exact startBody_count u v phase B hu hv _ _

theorem finish_count (u v : Node inputs N) (phase : Phase) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) : CountBound (finish u v phase) (B + 3) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [finish, flattenBody, Expression.nodeCount]
  · exact finishBody_count u v phase B hu hv _ _

theorem tangent_count (u v : Node inputs N) (phase : Phase) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) : CountBound (tangent u v phase) (2 * B + 7) := by
  simpa [tangent, Nat.two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    difference_count (start u v phase) (finish u v phase) (B + 3) (B + 3)
      (start_count u v phase B hu hv) (finish_count u v phase B hu hv)

theorem entranceStart_count (source : Node inputs N) (B : ℕ) (hs : CountBound source B) :
    CountBound (entranceStart source) (B + 3) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [entranceStart, flattenBody, Expression.nodeCount]
  · simpa [entranceStart, flattenBody, bit_count] using Nat.add_le_add_right (hs _) 3

theorem entranceFinish_count (source : Node inputs N) (B : ℕ) (hs : CountBound source B) :
    CountBound (entranceFinish source) (B + 3) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [entranceFinish, flattenBody, Expression.nodeCount]
  · simpa [entranceFinish, flattenBody, bit_count] using Nat.add_le_add_right (hs _) 3

theorem pointer_count (C : EOLCircuitPair N gs gp) (u : Node inputs N) (B : ℕ)
    (hu : CountBound u B) :
    CountBound (circuitNode C.predecessor C.predecessorScoped u) (Budget.neighbor N B) ∧
    CountBound (circuitNode C.successor C.successorScoped u) (Budget.neighbor N B) := by
  constructor
  · exact (circuitNode_count _ _ u B hu).mono (by simp [Budget.neighbor])
  · exact (circuitNode_count _ _ u B hu).mono (by simp [Budget.neighbor])

theorem edge_count (C : EOLCircuitPair N gs gp) (u v : Node inputs N) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) :
    (edge C u v).nodeCount ≤ Budget.edge N B := by
  let A := Budget.neighbor N B
  have huA := hu.mono (Budget.self_le_neighbor N B)
  have hvA := hv.mono (Budget.self_le_neighbor N B)
  have hp := (pointer_count C v B hv).1
  have hs := (pointer_count C u B hu).2
  have h₁ := equalNode_count _ _ A hs hvA
  have h₂ := equalNode_count _ _ A hp huA
  have h₃ := equalNode_count u v A huA hvA
  simp only [edge, boolAnd, boolNot, Expression.nodeCount]
  dsimp [Budget.edge, A] at *
  omega

theorem hasIncoming_count (C : EOLCircuitPair N gs gp) (u : Node inputs N) (B : ℕ)
    (hu : CountBound u B) :
    (hasIncoming C u).nodeCount ≤ Budget.edge N (Budget.neighbor N B) := by
  exact edge_count C _ _ _ (pointer_count C u B hu).1
    (hu.mono (Budget.self_le_neighbor N B))

theorem hasOutgoing_count (C : EOLCircuitPair N gs gp) (u : Node inputs N) (B : ℕ)
    (hu : CountBound u B) :
    (hasOutgoing C u).nodeCount ≤ Budget.edge N (Budget.neighbor N B) := by
  exact edge_count C _ _ _ (hu.mono (Budget.self_le_neighbor N B))
    (pointer_count C u B hu).2

theorem parameter_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (B : ℕ) (hu : CountBound u B)
    (hv : CountBound v B) (hx : CountBound x B) :
    (parameter u v phase x).nodeCount ≤ Budget.parameter N B := by
  apply lineParameter_count _ _ _ (Budget.atomic N B)
  · exact (start_count u v phase B hu hv).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  · exact (finish_count u v phase B hu hv).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  · exact hx.mono (Budget.self_le_atomic N B)

theorem straight_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hh : h.nodeCount ≤ B) :
    CountBound (straight u v phase x h) (Budget.straight N B) := by
  let A := Budget.atomic N B
  let S := 30 * (3 * N + 2) * (A + 1)
  have hBA : B ≤ A := Budget.self_le_atomic N B
  have hA : 1 ≤ A := by simp [A, Budget.atomic]
  have hS : A ≤ S := by dsimp [S]; nlinarith
  have ht : CountBound (tangent u v phase) A :=
    (tangent_count u v phase B hu hv).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hs : CountBound (start u v phase) A :=
    (start_count u v phase B hu hv).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hf : CountBound (finish u v phase) A :=
    (finish_count u v phase B hu hv).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hn := squareNorm_count (tangent u v phase) A ht
  have hV : CountBound (scaled (.div (speed N) (squareNorm (tangent u v phase)))
      (tangent u v phase)) S := by
    intro i
    simp only [scaled, speed_count, Expression.nodeCount]
    dsimp [S]
    nlinarith [ht i]
  have hNormal := projectionNormal_count _ _ x A hs hf (hx.mono hBA)
  have hNormal' : CountBound (projectionNormal (start u v phase) (finish u v phase) x) S :=
    hNormal.mono (by dsimp [S]; nlinarith)
  exact profile_count _ _ _ h S hV hNormal' (default_count.mono (hA.trans hS))
    (hh.trans (hBA.trans hS))

theorem corner_count (vertex : Vec inputs (3 * N + 1))
    (u v u' v' : Node inputs N) (phase phase' : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hvtx : CountBound vertex (Budget.atomic N B))
    (hu : CountBound u (Budget.neighbor N B)) (hv : CountBound v (Budget.neighbor N B))
    (hu' : CountBound u' (Budget.neighbor N B)) (hv' : CountBound v' (Budget.neighbor N B))
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (corner vertex u v u' v' phase phase' x H h) (Budget.corner N B) := by
  apply guardedCorner_count _ _ _ _ _ H h (speed N) (Budget.atomic N B) hvtx
  · exact tangent_count u v phase _ hu hv
  · exact tangent_count u' v' phase' _ hu' hv'
  · exact hx.mono (Budget.self_le_atomic N B)
  · exact default_count.mono (by simp [Budget.atomic])
  · exact hH.trans (Budget.self_le_atomic N B)
  · exact hh.trans (Budget.self_le_atomic N B)
  · simp [Budget.atomic]

theorem taper_count {D : ℕ} (f e : Vec inputs D) (H d : Expr inputs)
    (F E B P : ℕ) (hf : CountBound f F) (he : CountBound e E)
    (hH : H.nodeCount ≤ B) (hd : d.nodeCount ≤ P) :
    CountBound (taper f e H d) (F + E + 2 * P + 4 * B + 21) := by
  intro i
  have hfi := hf i
  have hei := he i
  simp only [taper, clip, blend, Expression.nodeCount]
  omega

theorem startCap_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (startCap u v phase x H h) (Budget.cap N B) := by
  have hc := taper_count _ _ H _ _ 1 B _ (straight_count u v phase x h B hu hv hx hh)
    default_count hH (parameter_count u v phase x B hu hv hx)
  exact hc.mono (by simp [Budget.cap]; omega)

theorem finishCap_count (u v : Node inputs N) (phase : Phase)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (finishCap u v phase x H h) (Budget.cap N B) := by
  have hp := parameter_count u v phase x B hu hv hx
  have hd : (.sub (.literal 1) (parameter u v phase x) : Expr inputs).nodeCount ≤
      Budget.parameter N B + 2 := by simp [Expression.nodeCount]; omega
  have hc := taper_count _ _ H _ _ 1 B _ (straight_count u v phase x h B hu hv hx hh)
    default_count hH hd
  exact hc.mono (by simp [Budget.cap]; omega)

theorem entranceCorner_count (source target : Node inputs N)
    (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hs : CountBound source B) (ht : CountBound target B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (entranceCorner source target x H h) (Budget.corner N B) := by
  apply guardedCorner_count _ _ _ x _ H h (speed N) (Budget.atomic N B)
  · exact (entranceFinish_count source B hs).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  · exact entranceTangent_count.mono (by simp [Budget.atomic])
  · exact (tangent_count source target .first B hs ht).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  · exact hx.mono (Budget.self_le_atomic N B)
  · exact default_count.mono (by simp [Budget.atomic])
  · exact hH.trans (Budget.self_le_atomic N B)
  · exact hh.trans (Budget.self_le_atomic N B)
  · simp [Budget.atomic]

theorem startRoutine_count (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (startRoutine C u v phase x H h) (Budget.routine N B) := by
  have hu' := hu.mono (Budget.self_le_neighbor N B)
  have hv' := hv.mono (Budget.self_le_neighbor N B)
  have hp := (pointer_count C u B hu).1
  have hStart (p : Phase) : CountBound (start u v p) (Budget.atomic N B) :=
    (start_count u v p B hu hv).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  have hIn := hasIncoming_count C u B hu
  have hCap := startCap_count u v .first x H h B hu hv hx hH hh
  cases phase with
  | first =>
      have hc := corner_count (start u v .first) _ _ _ _ .last .first x H h B
        (hStart _) hp hu' hu' hv' hx hH hh
      exact (selectVector_count _ _ _ _ _ _ hIn hc hCap).mono (by simp [Budget.routine])
  | middle =>
      exact (corner_count _ u v u v .first .middle x H h B (hStart _) hu' hv' hu' hv' hx hH hh).mono
        (by unfold Budget.routine; omega)
  | last =>
      exact (corner_count _ u v u v .middle .last x H h B (hStart _) hu' hv' hu' hv' hx hH hh).mono
        (by unfold Budget.routine; omega)

theorem finishRoutine_count (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (finishRoutine C u v phase x H h) (Budget.routine N B) := by
  have hu' := hu.mono (Budget.self_le_neighbor N B)
  have hv' := hv.mono (Budget.self_le_neighbor N B)
  have hs := (pointer_count C v B hv).2
  have hFinish (p : Phase) : CountBound (finish u v p) (Budget.atomic N B) :=
    (finish_count u v p B hu hv).mono (by simp [Budget.atomic, Budget.neighbor]; omega)
  have hOut := hasOutgoing_count C v B hv
  have hCap := finishCap_count u v .last x H h B hu hv hx hH hh
  cases phase with
  | first =>
      exact (corner_count _ u v u v .first .middle x H h B (hFinish _) hu' hv' hu' hv' hx hH hh).mono
        (by unfold Budget.routine; omega)
  | middle =>
      exact (corner_count _ u v u v .middle .last x H h B (hFinish _) hu' hv' hu' hv' hx hH hh).mono
        (by unfold Budget.routine; omega)
  | last =>
      have hc := corner_count (finish u v .last) _ _ _ _ .last .first x H h B
        (hFinish _) hu' hv' hv' hs hx hH hh
      exact (selectVector_count _ _ _ _ _ _ hOut hc hCap).mono (by simp [Budget.routine])

theorem ordinaryPhaseField_count (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B)
    (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (ordinaryPhaseField C u v phase x H h) (Budget.ordinary N B) := by
  have hp := parameter_count u v phase x B hu hv hx
  have h₁ := startRoutine_count C u v phase x H h B hu hv hx hH hh
  have h₂ := finishRoutine_count C u v phase x H h B hu hv hx hH hh
  have h₃ := straight_count u v phase x h B hu hv hx hh
  intro i
  simp only [ordinaryPhaseField, selectVector, Expression.nodeCount]
  have := h₁ i
  have := h₂ i
  have := h₃ i
  simp only [Budget.ordinary]
  omega

theorem phaseField_count (C : EOLCircuitPair N gs gp) (source u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H h : Expr inputs) (B : ℕ)
    (hs : CountBound source B) (hu : CountBound u B) (hv : CountBound v B)
    (hx : CountBound x B) (hH : H.nodeCount ≤ B) (hh : h.nodeCount ≤ B) :
    CountBound (phaseField C source u v phase x H h) (Budget.phase N B) := by
  have ho := ordinaryPhaseField_count C u v phase x H h B hu hv hx hH hh
  have he := equalNode_count u source B hu hs
  have hp := parameter_count u v .first x B hu hv hx
  have hc := entranceCorner_count source v x H h B hs hv hx hH hh
  cases phase with
  | first =>
      intro i
      have hci := hc i
      have hoi := ho i
      simp only [phaseField, selectVector, boolAnd, Expression.nodeCount, Budget.phase]
      omega
  | middle => exact ho.mono (by unfold Budget.phase; omega)
  | last => exact ho.mono (by unfold Budget.phase; omega)

theorem inPiece_count (C : EOLCircuitPair N gs gp) (u v : Node inputs N)
    (phase : Phase) (x : Vec inputs (3 * N + 1)) (H : Expr inputs) (B : ℕ)
    (hu : CountBound u B) (hv : CountBound v B) (hx : CountBound x B) (hH : H.nodeCount ≤ B) :
    (inPiece C u v phase x H).nodeCount ≤ Budget.piece N B := by
  let A := Budget.atomic N B
  have hu' := hu.mono (Budget.self_le_neighbor N B)
  have hv' := hv.mono (Budget.self_le_neighbor N B)
  have hp := (pointer_count C u B hu).1
  have hs := (pointer_count C v B hv).2
  have hT (a b : Node inputs N) (p : Phase)
      (ha : CountBound a (Budget.neighbor N B)) (hb : CountBound b (Budget.neighbor N B)) :
      CountBound (tangent a b p) A := tangent_count a b p _ ha hb
  have hStart (p : Phase) : CountBound (start u v p) A :=
    (start_count u v p B hu hv).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hFinish (p : Phase) : CountBound (finish u v p) A :=
    (finish_count u v p B hu hv).mono (by dsimp [A, Budget.atomic, Budget.neighbor]; omega)
  have hX := hx.mono (Budget.self_le_atomic N B)
  have hH' := hH.trans (Budget.self_le_atomic N B)
  have hBefore (p : Phase) (a b : Node inputs N) (q : Phase)
      (ha : CountBound a (Budget.neighbor N B)) (hb : CountBound b (Budget.neighbor N B)) :=
    incomingOffset_count (start u v p) (tangent a b q) x H A (hStart p) (hT a b q ha hb) hX hH'
  have hAfter (p : Phase) (a b : Node inputs N) (q : Phase)
      (ha : CountBound a (Budget.neighbor N B)) (hb : CountBound b (Budget.neighbor N B)) :=
    outgoingOffset_count (finish u v p) (tangent a b q) x H A (hFinish p) (hT a b q ha hb) hX hH'
  have hI := hasIncoming_count C u B hu
  have hO := hasOutgoing_count C v B hv
  have hP := parameter_count u v phase x B hu hv hx
  have hDim : 3 * N + 1 + 1 = 3 * N + 2 := by omega
  cases phase with
  | first =>
      have hi := hBefore .first _ _ .last hp hu'
      have ho := hAfter .first _ _ .middle hu' hv'
      simp only [inPiece, Expression.nodeCount, Budget.piece]
      dsimp [A] at hi ho
      rw [hDim] at hi ho
      omega
  | middle =>
      have hi := hBefore .middle _ _ .first hu' hv'
      have ho := hAfter .middle _ _ .last hu' hv'
      simp only [inPiece, Expression.nodeCount, Budget.piece]
      dsimp [A] at hi ho
      rw [hDim] at hi ho
      omega
  | last =>
      have hi := hBefore .last _ _ .middle hu' hv'
      have ho := hAfter .last _ _ .first hv' hs
      simp only [inPiece, Expression.nodeCount, Budget.piece]
      dsimp [A] at hi ho
      rw [hDim] at hi ho
      omega

end FairDivision.FE.Hardness.EndOfLineCubicalEmbedding.FieldProgram
