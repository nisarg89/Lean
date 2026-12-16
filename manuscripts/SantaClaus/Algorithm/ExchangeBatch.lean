import SantaClaus.Algorithm.TrailBalance
import SantaClaus.Algorithm.MixedOptional

/-! The two collections of trails used in one mixed round. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

structure ExchangeBatch (s : ExchangeInput) where
  P : List (TrailSC s)
  E : Finset (Agent s)
  X : Finset (Agent s)
  F : List (ℚ × TrailSC s)
  initial : initialSC s P
  ends : ∀ t ∈ P, ∃ i ∈ E, bigTrail s t.1 t.2 (some i)
  covers : ∀ i ∈ E, ∃ t ∈ P, bigTrail s t.1 t.2 (some i)
  inside : E ⊆ X
  starts : X ∩ s.R = E ∩ s.R
  members : ∀ i ∈ X, i ∈ s.R ∨ ∃ g, s.M g = some i
  valid : ∀ t ∈ F, 0 < t.1 ∧ smallTrail s X t.2
  value : ∀ i ∈ X, (1/32 : ℚ) ≤ (F.map fun t =>
    if t.2.1 = i then t.1 * (t.2.2.head?.elim 0 (s.I.v i)) else 0).sum
  load : ∀ g : Good s, (F.map fun t => if g ∈ t.2.2 then t.1 else 0).sum ≤
    2 * (congestionSC s.I.n s.h : ℚ)

variable {s : ExchangeInput} (a : ExchangeBatch s)

def ExchangeBatch.code := pack [pack (a.P.map (trailBits s)), setBitsSC a.E, setBitsSC a.X,
  pack (a.F.map fun t => pack [ratBits t.1, trailBits s t.2])]

theorem batch_of_spec {w : Word} (h : exchangeSpec s w) : ∃ a : ExchangeBatch s, w = a.code := by
  obtain ⟨P,E,X,F,hw,hp,he,hc,hi,hs,hm,hv,hu,hl⟩ := h
  exact ⟨⟨P,E,X,F,hp,he,hc,hi,hs,hm,hv,hu,hl⟩,hw⟩

def ExchangeBatch.main (i : Agent s) (g : Good s) :=
  (a.P.map fun p => trailShares s p.1 p.2 i g).sum

def ExchangeBatch.extra (i : Agent s) (g : Good s) :=
  (a.F.map fun p => p.1 * trailShares s p.2.1 p.2.2 i g).sum

def exchangeScale (s : ExchangeInput) (t : ℕ) : ℚ :=
  1 / (4 * (congestionSC s.I.n s.h : ℚ) * (t+1))

def ExchangeBatch.shift (t : ℕ) (i : Agent s) (g : Good s) :=
  (1/2 : ℚ) * a.main i g + exchangeScale s t * a.extra i g

def ExchangeBatch.used (t : ℕ) (g : Good s) := ∑ i, a.shift t i g

theorem ExchangeBatch.nd {p : TrailSC s} (hp : p ∈ a.P) : p.2.Nodup := by
  exact (List.nodup_flatMap.mp a.initial.2.2.1).1 p hp

theorem exchangeScale_pos (s : ExchangeInput) (t : ℕ) : 0 < exchangeScale s t := by
  have h : 0 < (congestionSC s.I.n s.h : ℚ) := by exact_mod_cast congestion_pos _ _
  unfold exchangeScale
  positivity

theorem ExchangeBatch.main_nonneg (i : Agent s) (g : Good s) : 0 ≤ a.main i g := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact trailShares_nonneg _ _ _ _

theorem ExchangeBatch.extra_nonneg (i : Agent s) (g : Good s) : 0 ≤ a.extra i g := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (a.valid p hp).1.le (trailShares_nonneg _ _ _ _)

theorem ExchangeBatch.shift_nonneg (t : ℕ) (i : Agent s) (g : Good s) :
    0 ≤ a.shift t i g := by
  exact add_nonneg (mul_nonneg (by norm_num) (a.main_nonneg _ _))
    (mul_nonneg (exchangeScale_pos s t).le (a.extra_nonneg _ _))

theorem ExchangeBatch.main_load (g : Good s) :
    ∑ i, a.main i g = if g ∈ a.P.flatMap Prod.snd then 1 else 0 := by
  rw [show (∑ i, a.main i g) =
      (a.P.map fun p => ∑ i, trailShares s p.1 p.2 i g).sum from
    (SlotInput.sum_over_list a.P (fun p i => trailShares s p.1 p.2 i g)).symm]
  have aux (l : List (TrailSC s)) (h : (l.flatMap Prod.snd).Nodup) :
      (l.map fun p => ∑ i, trailShares s p.1 p.2 i g).sum =
      if g ∈ l.flatMap Prod.snd then 1 else 0 := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.flatMap_cons] at h
      obtain ⟨hp,hl,hd⟩ := List.nodup_append.mp h
      rw [List.map_cons,List.sum_cons,trailShares_column _ hp,ih hl,List.flatMap_cons]
      by_cases hg : g ∈ p.2
      · have hn : g ∉ l.flatMap Prod.snd := fun h => hd g hg g h rfl
        simp only [List.mem_append,hg,hn,true_or,ite_true,ite_false,add_zero]
      · simp only [List.mem_append,hg,false_or,ite_false,zero_add]
  exact aux _ a.initial.2.2.1

theorem ExchangeBatch.extra_load (g : Good s) :
    ∑ i, a.extra i g ≤ 2 * (congestionSC s.I.n s.h : ℚ) := by
  unfold extra
  rw [← SlotInput.sum_over_list a.F (fun p i => p.1 * trailShares s p.2.1 p.2.2 i g)]
  refine le_trans (List.sum_le_sum ?_) (a.load g)
  intro p hp
  rw [← Finset.mul_sum,trailShares_column _ (a.valid p hp).2.2.1,mul_ite,mul_one,mul_zero]

end SantaClaus
