import SantaClaus.Algorithm.PivotReader
import SantaClaus.Algorithm.PivotLoop
import SantaClaus.Algorithm.CycleHeight

/-! Round the root and output its complete integral table. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

def rootTable (T : Tree) (s : ExchangeInput) := rootRat (T s [])

def rootVector (T : Tree) (L : Routes) (s : ExchangeInput) (h : Feasible (T s)) (k : ℕ) :=
  let D := arcDen (rootTable T s)
  let F := networkMark (T s) (PathSplit.parts (L s)) D
  scaled D (((rootBase h).run F k).x)

theorem rootVector_init (T : Tree) (L : Routes) (s : ExchangeInput) (h : Feasible (T s)) :
    rootVector T L s h 0 = rootTable T s := by
  funext r
  have hd : (0 : ℚ) < arcDen (rootTable T s) := by exact_mod_cast arcDen_pos (rootTable T s)
  change (arcNum (rootTable T s) r : ℚ) / arcDen (rootTable T s) = rootTable T s r
  rw [arcNum_eq,mul_comm,mul_div_cancel_right₀ _ hd.ne']

theorem rootTable_read (c : RouteWords.Certificate T L) (hs : Writer.Source e d) :
    W e fun a => edgeWord (rootTable T (d a)) := by
  exact read_edge_word hs (fun a => rootTable T (d a)) fun l hl r hr =>
    read_initial (r := r) (d := fun b => d (l b)) c (W.pull hs l hl) hr

set_option maxHeartbeats 1000000 in
theorem rootVector_read (c : RouteWords.Certificate T L)
    (hs : Writer.Source e d) (hv : ∀ a, Valid (d a)) :
    W e fun a => edgeWord (rootVector T L (d a) (c.feasible _ (hv a)) (rootSize (d a))) := by
  let D := fun a => arcDen (rootTable T (d a))
  let F := fun a => networkMark (T (d a)) (PathSplit.parts (L (d a))) (D a)
  let w := fun a k => (rootBase (c.feasible (d a) (hv a))).run (F a) k
  let v := fun a k => edgeWord (scaled (D a) (w a k).x)
  have h₀ := rootTable_read c hs
  refine Estimate.loop v (edges hs) (limit_read hs h₀.length) ?_ ?_
    (fun a k _ => scaled_limit (rootTable T (d a)) _ (w a k).valid.2.1)
  · exact h₀.congr fun a => congrArg edgeWord (rootVector_init T L (d a) (c.feasible _ (hv a))).symm
  · let enc := fun z : α × ℕ => pair (e z.1) (v z.1 z.2)
    have he : W enc (fun z => e z.1) :=
      ⟨_,Cobham.fstBlock_mem_FP,fun _ => pairFst_pair _ _⟩
    have hw : W enc (fun z => v z.1 z.2) :=
      ⟨_,Cobham.sndBlock_mem_FP,fun _ => pairSnd_pair _ _⟩
    have hp : Data enc (fun z => d z.1) (fun z => D z.1) (fun z => (w z.1 z.2).x) :=
      ⟨W.pull hs Prod.fst he,fun z => arcDen_pos _,hw⟩
    have hstep := read_step (α := α × ℕ) (e := enc) (d := fun z => d z.1)
      (D := fun z => D z.1) (w := fun z => w z.1 z.2) c (fun z => hv z.1) hp
    refine hstep.congr fun z => ?_
    simp only [v,w,PivotState.run,Function.iterate_succ_apply']
    rfl

theorem root_output (c : RouteWords.Certificate T L) (hs : Writer.Source e d)
    (hv : ∀ a, Valid (d a)) :
    ∃ f : ∀ a, RootEdge (d a) → ℚ, (W e fun a => edgeWord (f a)) ∧
      ∀ a, RoundedRoot (T (d a)) (f a) ∧
        selectionMark (T (d a)) (PathSplit.parts (L (d a)))
          (fun i => (terminals (f a) i : ℝ)) (meanSchedule (T (d a))) < 1 := by
  refine ⟨_,rootVector_read c hs hv, fun a => ?_⟩
  obtain ⟨hr,hm⟩ := solve_root (c.feasible _ (hv a)) (c.paths _ (hv a))
  refine ⟨hr,?_⟩
  simp only [terminals,rootVector,rootTable,scaled,Rat.cast_div,Rat.cast_intCast]
  exact hm

end SantaClaus.RoundCode
