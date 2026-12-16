import SantaClaus.Gap.Realization
import SantaClaus.Gap.IncidenceList

/-! Enumerate gate alternatives on the query network. Final gates try
every possible claim and disable precisely the invalid ones. -/
noncomputable section
namespace SantaClaus.QueryNetwork
open IncidenceList

variable {p : CodePair} {J s P : ℕ} (G : QueryNetwork p J s P)

abbrev ClaimNumbering (_ : QueryNetwork p J s P) :=
  (Fin J → Symbols p.r) ≃ Fin (16384 ^ (p.r * J))

def targetCount : G.Gate → ℕ
  | .inl (i,_,_) => G.count i
  | .inr _ => 16384 ^ (p.r * J)

open Classical in
def targetAt (c : G.ClaimNumbering) :
    (g : G.Gate) → Fin (G.targetCount g) → Option G.Vertex
  | .inl (i,h,a), k => some (G.choice i h a k)
  | .inr (h,t), k =>
    let w := c.symm k
    if (∀ i, w i ∈ p.W) ∧ (∑ i, w i) = 0 then
      some (G.leaf (G.terminal h t w))
    else none

set_option maxHeartbeats 800000 in
theorem targetAt_exact (c : G.ClaimNumbering) (g : G.Gate) (v : G.Vertex) :
    G.alternative g v ↔ ∃ k, G.targetAt c g k = some v := by
  rcases g with ⟨i,h,a⟩ | ⟨h,t⟩
  · change (∃ x, v = G.choice i h a x) ↔ _
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(Option.some.inj hx).symm⟩
  · constructor
    · rintro ⟨w,hw,hs,rfl⟩
      refine ⟨c w, ?_⟩
      simp [targetAt, hw, hs]
    · rintro ⟨k,hk⟩
      simp only [targetAt] at hk
      split at hk
      · rename_i hgood
        exact ⟨c.symm k, hgood.1, hgood.2, (Option.some.inj hk).symm⟩
      · contradiction

-- uses: tokenCount
theorem targetCount_le (hc : ∀ i, G.count i ≤ G.D ^ J) (g : G.Gate) :
    G.targetCount g ≤ G.D ^ J := by
  rcases g with ⟨i,h,a⟩ | ⟨h,t⟩
  · exact hc i
  · change 16384 ^ (p.r * J) ≤ _
    rw [G.tokenCount, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

variable [NeZero J]

def numberedTarget (c : G.ClaimNumbering) (e : G.Numbering) (j : Fin e.N) :
    Fin (G.targetCount (e.gate.symm j) + 1) → Option (Fin (e.M+1)) :=
  Fin.cases (some (e.good (.inr (.inl (e.gate.symm j)))))
    (fun k => (G.targetAt c (e.gate.symm j) k).map e.good)

-- uses: targetAt_exact
theorem numberedTarget_exact (c : G.ClaimNumbering) (e : G.Numbering)
    (hd : 1 < G.D) (j : Fin e.N) (a : Fin (e.M+1)) :
    a ∈ (G.table e hd).choices j ↔ ∃ k, G.numberedTarget c e j k = some a := by
  classical
  have heq : a ∈ (G.table e hd).choices j ↔ e.good.symm a = .inr (.inl (e.gate.symm j)) ∨
      G.alternative (e.gate.symm j) (e.good.symm a) :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  rw [heq, G.targetAt_exact c]
  constructor
  · rintro (he | ⟨k,hk⟩)
    · refine ⟨0, ?_⟩
      change some (e.good (.inr (.inl (e.gate.symm j)))) = some a
      rw [← he, Equiv.apply_symm_apply]
    · refine ⟨k.succ, ?_⟩
      change (G.targetAt c (e.gate.symm j) k).map e.good = some a
      rw [hk, Option.map_some, Equiv.apply_symm_apply]
  · rintro ⟨k,hk⟩
    cases k using Fin.cases
    · left
      change some (e.good (.inr (.inl (e.gate.symm j)))) = some a at hk
      exact (e.good.symm_apply_eq.mpr (Option.some.inj hk).symm)
    · rename_i k
      change (G.targetAt c (e.gate.symm j) k).map e.good = some a at hk
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
      right
      exact ⟨k, by rwa [Equiv.symm_apply_apply]⟩

def targets (c : G.ClaimNumbering) (e : G.Numbering) (hd : 1 < G.D) :
    Targets (G.table e hd) where
  count j := G.targetCount (e.gate.symm j)+1
  aim := G.numberedTarget c e
  exactRow := G.numberedTarget_exact c e hd

theorem targetGift (e : G.Numbering) (hd : 1 < G.D) (i : Fin e.O) (d : Fin (G.D+1)) :
    (G.table e hd).gift (i,d) =
      Fin.cases (if i = e.ord (.inl (0,0)) then none else some (e.good (.inl (e.ord.symm i))))
        (fun b => some (e.good (G.outgoing (e.ord.symm i) (e.seed.symm b)))) d := by
  rfl

end SantaClaus.QueryNetwork
