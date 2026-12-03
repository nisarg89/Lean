import EF1FPO.StronglyPolynomial.NativeOracleDialogue
import EF1FPO.StronglyPolynomial.SymbolicStrictRow
import EF1FPO.StronglyPolynomial.NativeShortPoint

/-! The compiled contraction controller observes the positive mass thresholds
in native row-major order at each requested dyadic point. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Controller

open OAI.Optimization.LinearProgramming OracleSpec BitRAM
open V5DecisionSystem (Primitive decisionSystem)
open V5BoundedNativeTrial (Request requestWord)
open V5NativeCallback (GridReply)
open StrictEvaluator (rootsAt symbolic_reply_eq)

def strictRoots {I : Instance} (d : V5DecisionAlgorithm.Input I) (C : ℕ)
    (c : Primitive I → ℤ) (sentinel : ℚ) (r : Request I.n) : List ℚ :=
  (List.finRange I.n).flatMap fun i =>
    rootsAt d (fun k => (c k : ℚ)) (V5TrialDriver.trialInput C r.1 r.2.2) i sentinel

noncomputable def strictReply {I : Instance} (f : V5Localize.Factors I) (C b : ℕ)
    (c : Primitive I → ℤ) (q : ℚ) : GridReply I.n :=
  V5BoundedNativeTrial.replyGrid (V5TrialDriver.biased (V5NativeShortPoint.realMap (decisionSystem f (q : ℝ)) c) C b)

private theorem cast_eval {n : ℕ} {κ : Type} (e : V5Trial.Expr (Fin n) κ)
    (c : κ → ℚ) (x : Fin n → ℚ) :
    ((e.eval c x : ℚ) : ℝ) = e.eval (fun k => (c k : ℝ)) (fun j => (x j : ℝ)) := by
  induction e with
  | leaf l =>
    cases l with
    | mk t a => cases t <;> simp [V5Trial.Expr.eval,V5Trial.Leaf.eval]
  | min l r hl hr => simp [V5Trial.Expr.eval,Rat.cast_min,hl,hr]
  | max l r hl hr => simp [V5Trial.Expr.eval,Rat.cast_max,hl,hr]

private theorem request_length {I : Instance} (d : V5DecisionAlgorithm.Input I) (C : ℕ)
    (c : Primitive I → ℤ) (sentinel : ℚ) (r : Request I.n) :
    (strictRoots d C c sentinel r).length ≤ I.n*I.m := by
  have H (l : List I.Agent) : (l.flatMap fun i =>
      rootsAt d (fun k => (c k : ℚ)) (V5TrialDriver.trialInput C r.1 r.2.2) i sentinel).length
      ≤ l.length*I.m := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have one : (rootsAt d (fun k => (c k : ℚ)) (V5TrialDriver.trialInput C r.1 r.2.2) i sentinel).length ≤ I.m :=
        by
          unfold rootsAt ThresholdEvents.roots
          exact (List.length_filterMap_le _ _).trans_eq List.length_range
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using
        Nat.add_le_add one ih
  simpa [strictRoots] using H (List.finRange I.n)

theorem strict_batches {I : Instance} (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (C b : ℕ) (c : Primitive I → ℤ) (sentinel : ℚ) (hd : d.Matches f)
    (floor : sentinel ≤ (c .floor : ℚ)) :
    ∃ B : Batches,
      (∀ r, B.roots (requestWord r) = strictRoots d C c sentinel r) ∧
      (∀ q, 0 < q → B.oracle (probe q) = V5BoundedNativeTrial.oracle (strictReply f C b c q)) ∧
      (∀ w, (B.roots w).length ≤ I.n*I.m) := by
  refine native_batches (strictRoots d C c sentinel) (strictReply f C b c) ?_ _ (request_length d C c sentinel)
  rintro ⟨p,s,a⟩ q q' hl hr h
  let x := V5TrialDriver.trialInput C p a
  let cost : Primitive I → ℚ := fun k => (c k : ℚ)
  have eq (i : I.Agent) : (decisionSystem f (q : ℝ)).eval cost x i = (decisionSystem f (q' : ℝ)).eval cost x i := by
    apply symbolic_reply_eq d f q q' cost x i sentinel hd hl hr floor
    apply List.map_congr_left
    intro v hv
    exact ThresholdEvents.map_pointwise h v (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,hv⟩)
  have point j : (x j : ℝ) = (C : ℝ) * dyadicPoint p a j := by
    simp [x,V5TrialDriver.trialInput,dyadicPoint,precisionError]
  have ev (t : ℚ) (i : I.Agent) :
      V5NativeShortPoint.realMap (decisionSystem f (t : ℝ)) c (fun j => (C : ℝ) * dyadicPoint p a j) i =
        (((decisionSystem f (t : ℝ)).eval cost x i : ℚ) : ℝ) := by
    symm
    simpa only [V5NativeShortPoint.realMap,V5Trial.System.eval,point,cost,Rat.cast_intCast] using
      cast_eval ((decisionSystem f (t : ℝ)).expr i) cost x
  funext i
  simp only [strictReply,V5BoundedNativeTrial.replyGrid,V5TrialDriver.biased,ev,eq]

end EF1FPO.V5StrictRecorder.Dialogue.Controller
