import SantaClaus.Algorithm.WalkLoop

/-! Find the first collision and read the signed cycle direction. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

theorem Data.stop (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a)) :
    N e fun a => (C a).stop := by
  let n := fun a => vertexSize (d a) + 1
  let m := fun z : Index n => z.2.val
  have hs (a : α) : (C a).stop < n a := by
    have hh := (C a).bounded
    rw [card_vertex] at hh
    exact Nat.lt_succ_of_le hh
  let b (a : α) : Fin (n a) := ⟨(C a).stop,hs a⟩
  refine N.first ((vertices h.src).add (N.const 1))
    (fun a j => ∃ i : Fin j.val, (C a).point i.val = (C a).point j.val) ?_ b
    (fun a => ⟨⟨(C a).start,(C a).nonempty⟩,(C a).close⟩) ?_
  · have h₁ := h.pull Sigma.fst (ask_outer e n)
    have h₂ := h₁.pull Sigma.fst (ask_outer (ask e n) m)
    have hj := h₁.position (fun z => C z.1) (ask_inner e n)
    have hi := h₂.position (fun z => C z.1.1) (ask_inner (ask e n) m)
    refine test (ask_inner e n)
      (fun z i => (C z.1).point i.val = (C z.1).point z.2.val) ?_
    exact (hi.eq (hj.pull Sigma.fst (ask_outer (ask e n) m))).congr fun _ =>
      vertexRank_inj.eq_iff
  · rintro a j ⟨i,he⟩
    exact (C a).stop_le i.isLt he

theorem Data.start (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a)) :
    N e fun a => (C a).start := by
  let n := fun a => (C a).stop
  have hs := h.stop C
  have h₁ := h.pull Sigma.fst (ask_outer e n)
  have hi := h₁.position (fun z => C z.1) (ask_inner e n)
  have hj := (h.position C hs).pull Sigma.fst (ask_outer e n)
  exact N.first hs (fun a i => (C a).point i.val = (C a).point (C a).stop)
    ((hi.eq hj).congr (fun _ => vertexRank_inj.eq_iff))
    (fun a => ⟨(C a).start,(C a).nonempty⟩) (fun a => (C a).close)
    (fun a _ he => (C a).start_le he)

theorem direction_sum {s : ExchangeInput} {D : ℤ} {x : RootEdge s → ℤ}
    (C : RootCycle s D x) (r : RootEdge s) :
    (C.direction r : ℚ) = ∑ j : Fin C.stop, if C.start ≤ j.val then
      (if C.arc j.val = r then (if rootSource s (C.arc j.val) = C.point j.val then
        (1 : ℚ) else -1) else 0) else 0 := by
  have hs : C.steps = (Finset.range C.stop).filter fun j => C.start ≤ j := by
    ext j
    simp [FractionalCycle.steps,and_comm]
  let f : ℕ → ℚ := fun j => if C.start ≤ j then
    (if C.arc j = r then (if rootSource s (C.arc j) = C.point j then 1 else -1)
     else 0) else 0
  change _ = ∑ j : Fin C.stop, f j.val
  rw [Fin.sum_univ_eq_sum_range, FractionalCycle.direction, hs, Finset.sum_filter]
  simp only [Int.cast_sum,FractionalCycle.sign,rootNetwork,f,apply_ite Int.cast,
    Int.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : rootSource s (C.arc i) = C.point i <;> simp [hs]

def turnValue (b j x y u v : ℕ) : ℚ :=
  if b ≤ j then if x = y then if u = v then 1 else -1 else 0 else 0

theorem turn_read {b j r z u v : α → ℕ} (hb : N e b) (hj : N e j) (hr : N e r)
    (hz : N e z) (hu : N e u) (hv : N e v) :
    Q e fun a => turnValue (b a) (j a) (r a) (z a) (u a) (v a) := by
  have hside := (hu.eq hv).choose (Q.const 1) (Q.const (-1))
  have ht := (hr.eq hz).choose hside (Q.const 0)
  have htake : P e fun a => b a ≤ j a := (hj.lt hb).not.congr fun _ => not_lt
  exact htake.choose ht (Q.const 0)

def turnEntry {s : ExchangeInput} {D : ℤ} {x : RootEdge s → ℤ} (C : RootCycle s D x)
    (r : RootEdge s) (j : ℕ) :=
  turnValue C.start j (arcRank s (C.arc j)) (arcRank s r)
    (vertexRank s (rootSource s (C.arc j))) (vertexRank s (C.point j))

theorem turn_sum {s : ExchangeInput} {D : ℤ} {x : RootEdge s → ℤ} (C : RootCycle s D x)
    (r : RootEdge s) : (∑ j : Fin C.stop, turnEntry C r j.val) = (C.direction r : ℚ) := by
  rw [direction_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [turnEntry,turnValue,arcRank_inj.eq_iff,vertexRank_inj.eq_iff]

set_option maxHeartbeats 850000 in
theorem Data.entry (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a))
    (hr : N e fun a => arcRank (d a) (r a)) {k : α → ℕ} (hk : N e k) :
    Q e fun a => turnEntry (C a) (r a) (k a) := by
  have ha := h.arc C hk
  have hu := read_src (r := fun a => (C a).arc (k a)) h.src ha
  exact turn_read (h.start C) hk ha hr hu (h.position C hk)

set_option maxHeartbeats 850000 in
theorem Data.totalTurn (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a))
    (hr : N e fun a => arcRank (d a) (r a)) :
    Q e fun a => ∑ j : Fin (C a).stop, turnEntry (C a) (r a) j.val := by
  let n := fun a => (C a).stop
  have hq := ask_outer e n
  have h₁ := h.pull Sigma.fst hq
  have ht := h₁.entry (r := fun z => r z.1) (fun z => C z.1) (hr.pull Sigma.fst hq) (ask_inner e n)
  exact Q.sum (n := n) (h.stop C) (fun a j => turnEntry (C a) (r a) j.val) ht

theorem Data.turn (h : Data e d D x) (C : ∀ a, RootCycle (d a) (D a) (x a))
    (hr : N e fun a => arcRank (d a) (r a)) :
    Q e fun a => ((C a).direction (r a) : ℚ) := by
  exact (h.totalTurn (r := r) C hr).congr fun a => turn_sum (C a) (r a)

end SantaClaus.RoundCode
