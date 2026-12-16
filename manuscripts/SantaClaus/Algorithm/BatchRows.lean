import SantaClaus.Algorithm.ExchangeBatch

/-! Outside X, every entering trail continues. Sum the resulting balance
relations before adding back the unused fraction of each matched good. -/
noncomputable section
namespace SantaClaus
open ExchangeTree

variable {s : ExchangeInput} (a : ExchangeBatch s) {B : Alloc s.I} {t : ℕ}

def ownerLoad (s : ExchangeInput) (i : Agent s) (f : SharesSC s.I) :=
  ∑ g, if s.M g = some i then ∑ j, f j g else 0

theorem trail_row {i j : Agent s} {gs : List (Good s)} {e : Option (Agent s)}
    (h : routed s i gs e) (hd : gs.Nodup) (he : e ≠ some j) :
    (∑ g, trailShares s i gs j g) =
      (if i = j then 1 else 0) + ownerLoad s j (trailShares s i gs) := by
  have h₀ := h.balance hd j
  rw [ite_eq_right he,add_zero] at h₀
  simpa only [ownerLoad,trailVisits,trailShares_column _ hd] using h₀

theorem sum_trail_row {α : Type} (l : List α) (c : α → ℚ) (f : α → SharesSC s.I)
    (j : Agent s) (v : α → ℚ)
    (h : ∀ u ∈ l, (∑ g, f u j g) = v u + ownerLoad s j (f u)) :
    (∑ g, (l.map fun u => c u * f u j g).sum) =
      (l.map fun u => c u * v u).sum +
        ownerLoad s j (fun k g => (l.map fun u => c u * f u k g).sum) := by
  rw [← SlotInput.sum_over_list l (fun u g => c u * f u j g)]
  have he : (l.map fun u => ∑ g, c u * f u j g) =
      l.map fun u => c u * v u + c u * ownerLoad s j (f u) := by
    refine List.map_congr_left fun u hu => ?_
    rw [← Finset.mul_sum,h u hu,mul_add]
  rw [he,List.sum_map_add]
  apply congrArg (_ + ·)
  simp only [ownerLoad,Finset.mul_sum,mul_ite,mul_zero]
  rw [SlotInput.sum_over_list]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hm : s.M g = some j
  · simp only [hm,ite_true]
    rw [SlotInput.sum_over_list]
  · simp [hm]

theorem ExchangeBatch.main_row (i : Agent s) (h : i ∉ a.X) :
    (∑ g, a.main i g) =
      (if i ∈ a.P.map Prod.fst then 1 else 0) + ownerLoad s i a.main := by
  have hm := sum_trail_row a.P (fun _ => 1) (fun p => trailShares s p.1 p.2) i
    (fun p => if p.1 = i then 1 else 0) (fun p hp => by
      obtain ⟨j,hj,he⟩ := a.ends p hp
      refine trail_row (bigTrail.routed (e := some j) he) (a.nd hp) ?_
      exact fun hr => h ((Option.some.inj hr) ▸ a.inside hj))
  have hhit (l : List (Agent s)) (hd : l.Nodup) :
      (l.map fun k => if k = i then (1 : ℚ) else 0).sum = if i ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨hj,hl⟩ := List.nodup_cons.mp hd
      rw [List.map_cons,List.sum_cons,ih hl]
      by_cases he : j = i
      · subst j; simp [hj]
      · simp [he,Ne.symm he]
  have hh := hhit _ a.initial.2.1
  rw [List.map_map] at hh
  simp only [Function.comp_def] at hh
  simp only [one_mul,hh] at hm
  exact hm

theorem ExchangeBatch.extra_row (i : Agent s) (h : i ∉ a.X) :
    (∑ g, a.extra i g) = ownerLoad s i a.extra := by
  have hm := sum_trail_row a.F Prod.fst (fun p => trailShares s p.2.1 p.2.2) i
    (fun _ => 0) (fun p hp => by
      have hs := (a.valid _ hp).2
      obtain ⟨e,hr,he⟩ := smallTrail.routed hs
      have hh := trail_row (j := i) hr hs.2.1 (fun heq => h (he i heq))
      rw [ite_eq_right (fun h₁ : p.2.1 = i => h (h₁ ▸ hs.1))] at hh
      exact hh)
  simp at hm
  exact hm

end SantaClaus
