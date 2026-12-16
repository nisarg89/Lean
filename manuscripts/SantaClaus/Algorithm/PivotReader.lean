import SantaClaus.Algorithm.CycleTurns
import SantaClaus.Algorithm.ForestWords
import SantaClaus.Algorithm.ShiftReader
import SantaClaus.Algorithm.RootScore
import SantaClaus.Algorithm.PivotStep

/-! Compare both displaced flow tables and return the better one. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

variable {w : ∀ a, PivotState (d a) (D a)}

theorem read_active (h : Data e d D fun a => (w a).x) : P e fun a => (w a).active := by
  let n := fun a => rootSize (d a)
  have h₁ := h.pull Sigma.fst (ask_outer e n)
  have hp : P (ask e n) (fun z =>
      UnitNetwork.fractional (D z.1) (w z.1).x ((rootIndex _).symm z.2)) := by
    apply h₁.live (r := fun z : Index n => (rootIndex (d z.1)).symm z.2)
    exact (ask_inner e n).congr fun z => by rw [arcRank,Equiv.apply_symm_apply]
  refine (test (edges h.src)
    (fun a i => UnitNetwork.fractional (D a) (w a).x ((rootIndex _).symm i)) hp).congr
    fun a => ?_
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,hi⟩
  · rintro ⟨r,hr⟩
    exact ⟨rootIndex _ r,by rw [Equiv.symm_apply_apply]; exact hr⟩

theorem signed_cycle (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a)) :
    Signed e d fun a => (C a).direction := by
  intro β t l hl r hr
  exact (h.pull l hl).turn (r := r) (fun b => C (l b)) hr

set_option maxHeartbeats 950000 in
theorem Data.negShift (h : Data e d D x) {z : ∀ a, RootEdge (d a) → ℤ} {t₀ : α → ℤ}
    (hs : Signed e d z) (hm : ∀ a, movable (D a) (x a) (z a))
    (ht : ∀ a, 0 < t₀ a ∧ t₀ a ≤ D a)
    (hp : ∀ a, (rootNetwork (d a)).progress (D a) (rootDemand (d a)) (x a)
      (slide (x a) (z a) (-(t₀ a)))) :
    Data e d D (fun a => slide (x a) (z a) (-(t₀ a))) := by
  have hL := h.shift (t₀ := t₀) (z := fun a => -(z a)) hs.neg
    (fun a => (hm a).neg) ht (fun a => by rw [slide_neg]; exact hp a)
  exact ⟨h.src,h.pos,hL.code.congr fun a => by rw [slide_neg]⟩

set_option maxHeartbeats 950000 in
theorem read_minus (h : Data e d D fun a => (w a).x) (p : ∀ a, Pivot (w a)) :
    Data e d D (fun a => slide (w a).x (p a).C.direction (-(p a).left)) := by
  exact h.negShift (t₀ := fun a => (p a).left) (signed_cycle h (fun a => (p a).C))
    (fun a => (p a).C.is_movable) (fun a => (p a).lpos) (fun a => (p a).L)

set_option maxHeartbeats 950000 in
theorem read_plus (h : Data e d D fun a => (w a).x) (p : ∀ a, Pivot (w a)) :
    Data e d D (fun a => slide (w a).x (p a).C.direction (p a).right) := by
  exact h.shift (t₀ := fun a => (p a).right) (signed_cycle h (fun a => (p a).C))
    (fun a => (p a).C.is_movable) (fun a => (p a).rpos) (fun a => (p a).R)

theorem pick_word {s : ExchangeInput} {D : ℤ} {u : PivotState s D}
    (p : Pivot u) (F : (RootEdge s → ℤ) → ℝ) :
    (if F (slide u.x p.C.direction (-p.left)) ≤ F (slide u.x p.C.direction p.right)
    then edgeWord (scaled D (slide u.x p.C.direction (-p.left)))
    else edgeWord (scaled D (slide u.x p.C.direction p.right))) =
    edgeWord (scaled D (p.pick F).x) := by
  unfold Pivot.pick
  split <;> rfl

set_option maxHeartbeats 950000 in
theorem read_pick (c : RouteWords.Certificate T L) (hv : ∀ a, Valid (d a))
    (h : Data e d D fun a => (w a).x) (p : ∀ a, Pivot (w a)) :
    W e fun a => edgeWord (scaled (D a)
      ((p a).pick (networkMark (T (d a)) (PathSplit.parts (L (d a))) (D a))).x) := by
  have hl := read_minus (w := w) h p
  have hr := read_plus (w := w) h p
  exact (ForestWords.choice (hl.compare hr c hv) hl.code hr.code).congr
    fun a => pick_word (p a) _

set_option maxHeartbeats 950000 in
theorem read_step (c : RouteWords.Certificate T L) (hv : ∀ a, Valid (d a))
    (h : Data e d D fun a => (w a).x) :
    W e fun a => edgeWord (scaled (D a)
      ((w a).advance (networkMark (T (d a)) (PathSplit.parts (L (d a))) (D a))).x) := by
  refine Estimate.word_cases (read_active (w := w) h) ?_ ?_
  · let B := {a : α // (w a).active}
    let p (b : B) : Pivot (w b.1) := Classical.choice ((w b.1).exists_pivot b.2)
    have he := W.self (fun b : B => e b.1)
    have hp := read_pick (α := B) (e := fun b => e b.1) (d := fun b => d b.1)
      (D := fun b => D b.1) (w := fun b => w b.1) c (fun b => hv b.1)
      (h.pull Subtype.val he) p
    exact hp.congr fun b => by rw [PivotState.advance,dite_eq_left b.2]
  · let B := {a : α // ¬(w a).active}
    have he := W.self (fun b : B => e b.1)
    exact (h.code.pull Subtype.val he).congr fun b => by rw [PivotState.stable _ _ b.2]

end SantaClaus.RoundCode
