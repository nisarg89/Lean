import EF1FPO.StronglyPolynomial.ControllerDialogue
import EF1FPO.StronglyPolynomial.BoundedNativeTrial

/-! Transport a probe-independent roster on dyadic requests into the word
oracle of the same compiled contraction controller. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Controller

open OAI.Optimization.LinearProgramming OracleSpec BitRAM
open V5BoundedNativeTrial (Request requestWord)
open V5NativeCallback (GridReply response)

theorem native_batches {n : ℕ} (roots : Request n → List ℚ) (reply : ℚ → GridReply n)
    (stable : ∀ r q q', 0 < q → 0 < q' →
      (roots r).map (probe q) = (roots r).map (probe q') →
      reply q r.1 r.2.1 r.2.2 = reply q' r.1 r.2.1 r.2.2)
    (cap : ℕ) (length : ∀ r, (roots r).length ≤ cap) :
    ∃ B : Batches,
      (∀ r, B.roots (requestWord r) = roots r) ∧
      (∀ q, 0 < q → B.oracle (probe q) = V5BoundedNativeTrial.oracle (reply q)) ∧
      (∀ w, (B.roots w).length ≤ cap) := by
  classical
  let wireRoots (w : Word) : List ℚ :=
    if h : ∃ r : Request n, requestWord r = w then roots h.choose else []
  let actual (q : ℚ) (w : Word) := V5BoundedNativeTrial.oracle (reply q) [] w
  have agrees (r : Request n) : wireRoots (requestWord r) = roots r := by
    have h : ∃ s : Request n, requestWord s = requestWord r := ⟨r,rfl⟩
    unfold wireRoots
    rw [dite_eq_left h,V5BoundedNativeTrial.requestWord_injective n h.choose_spec]
  have agreement (w : Word) (q q' : ℚ) (hq : 0<q) (hq' : 0<q')
      (answers : (wireRoots w).map (probe q) = (wireRoots w).map (probe q')) :
      actual q w = actual q' w := by
    by_cases h : ∃ r : Request n, requestWord r = w
    · obtain ⟨r,eq⟩ := h
      subst w
      rw [agrees] at answers
      rw [show requestWord r = dyadicQuery r.1 r.2.1 r.2.2 from rfl]
      simp only [actual, V5BoundedNativeTrial.oracle_agrees, response,
        stable r q q' hq hq' answers]
    · simp only [actual,V5BoundedNativeTrial.oracle,dite_eq_right h]
  obtain ⟨B,roster,hB⟩ := batches wireRoots actual agreement
  refine ⟨B,?_,?_,?_⟩
  · simpa only [roster] using agrees
  · intro q hq
    rw [hB q hq]
    rfl
  · intro w
    rw [roster]
    unfold wireRoots
    split
    · exact length _
    · simp

end EF1FPO.V5StrictRecorder.Dialogue.Controller
