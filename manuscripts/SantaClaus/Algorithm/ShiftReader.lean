import SantaClaus.Algorithm.WalkAccess
import SantaClaus.Algorithm.TableMin
import Algorithms.SC.Room

/-! A signed shift by the exact minimum residual in either direction. -/
noncomputable section
namespace SantaClaus.RoundCode
open ExchangeTree ExchangeTree.Writer ExchangeTree.RouteWords
open Complexity
open scoped Classical

variable {α β : Type} {e : α → Word} {t : β → Word} {d : α → ExchangeInput}
    {T : Tree} {L : Routes} {D : α → ℤ} {x : ∀ a, RootEdge (d a) → ℤ}
    {r : ∀ a, RootEdge (d a)}

theorem read_room {f g : α → ℚ} (hf : Q e f) (hg : Q e g) :
    Q e fun a => roomQ (f a) (g a) := by
  have eq (k : ℚ) : P e (fun a => g a = k) :=
    ((hg.le (Q.const k)).and ((Q.const k).le hg)).congr fun _ => le_antisymm_iff.symm
  exact (eq 1).choose ((Q.const 1).sub hf) ((eq (-1)).choose hf (Q.const 1))

def Signed (e : α → Word) (d : α → ExchangeInput) (z : ∀ a, RootEdge (d a) → ℤ) : Prop :=
  ∀ {β : Type} {t : β → Word} (l : β → α), W t (fun b => e (l b)) →
    ∀ r : ∀ b, RootEdge (d (l b)), (N t fun b => arcRank _ (r b)) →
      Q t fun b => (z (l b) (r b) : ℚ)

variable {z : ∀ a, RootEdge (d a) → ℤ} {t₀ : α → ℤ}

theorem Signed.neg (h : Signed e d z) : Signed e d (fun a => -(z a)) := by
  intro β t l hl r hr
  exact ((Q.const 0).sub (h l hl r hr)).congr fun b => by simp

set_option maxHeartbeats 1200000 in
theorem Data.shift (h : Data e d D x) (hs : Signed e d z)
    (hm : ∀ a, movable (D a) (x a) (z a)) (ht : ∀ a, 0 < t₀ a ∧ t₀ a ≤ D a)
    (hp : ∀ a, (rootNetwork (d a)).progress (D a) (rootDemand (d a)) (x a)
      (slide (x a) (z a) (t₀ a))) :
    Data e d D (fun a => slide (x a) (z a) (t₀ a)) := by
  let n := fun a => rootSize (d a)
  let f (a : α) (i : Fin (n a)) :=
    let r := (rootIndex (d a)).symm i
    roomQ (scaled (D a) (x a) r) (z a r)
  have ht' : Q e fun a => (t₀ a : ℚ) / D a := by
    have hq := ask_outer e n
    have hr : N (ask e n) fun u => arcRank _ ((rootIndex (d u.1)).symm u.2) :=
      (ask_inner e n).congr fun z => by rw [arcRank,Equiv.apply_symm_apply]
    refine table_min (edges h.src) f ?_ _ ?_ ?_
    · have hv := (h.pull Sigma.fst hq).value (r := fun u : Index n => (rootIndex (d u.1)).symm u.2) hr
      have hz := hs Sigma.fst hq (fun u : Index n => (rootIndex (d u.1)).symm u.2) hr
      with_reducible exact read_room hv hz
    · exact fun a i => (roomQ_minimum (hm a) (ht a) (hp a)).1 ((rootIndex _).symm i)
    · intro a
      obtain ⟨r,he⟩ := (roomQ_minimum (hm a) (ht a) (hp a)).2
      exact ⟨rootIndex _ r,by simpa only [f,Equiv.symm_apply_apply,scaled] using he⟩
  refine ⟨h.src,h.pos,read_edge_word h.src
    (fun a => scaled (D a) (slide (x a) (z a) (t₀ a))) ?_⟩
  intro β t l hl r hr
  have v := (h.pull l hl).value (r := r) hr
  refine (v.add ((ht'.pull l hl).mul (hs l hl r hr))).congr fun b => ?_
  simp only [scaled,slide,Int.cast_add,Int.cast_mul,add_div,div_mul_eq_mul_div]

end SantaClaus.RoundCode
