import SantaClaus.Algorithm.RootVisits

/-! Trace big trails in the integral network. A repeated positive predecessor
would violate a unit capacity, so traces from different starts are disjoint. -/
noncomputable section
namespace SantaClaus
open ExchangeTree Relation
variable {s : ExchangeInput} {T : History s → ExchangeTree.Flow s} {x : RootEdge s → ℚ}

theorem RoundedRoot.separate (r : RoundedRoot T x) {i j k : Agent s}
    (hi : i ∈ s.R) (hj : j ∈ s.R)
    (a : ReflTransGen (rootStep x) i k) (b : ReflTransGen (rootStep x) j k) : i = j := by
  induction a with
  | refl =>
    rcases b.cases_tail with he|⟨k,_,g,_,hm⟩
    · exact he
    · exact (s.unmatched _ hi g hm).elim
  | @tail l t _ hlt ih =>
    rcases b.cases_tail with he|⟨m,hjm,hmt⟩
    · subst t
      obtain ⟨g,_,hm⟩ := hlt
      exact (s.unmatched _ hj g hm).elim
    · obtain rfl := r.prev hlt hmt
      exact ih hjm

theorem RoundedRoot.trace (r : RoundedRoot T x) (h : Feasible T)
    (S : Finset (Agent s)) (i : Agent s) (hi : i ∈ S) (hon : rootActive x i)
    (hsrc : ∀ k ∈ S, ¬rootStep x k i)
    (hcl : ∀ k ∈ S, ∀ j, rootStep x k j → j ∈ S) :
    ∃ (gs : List (Good s)) (e : Agent s), bigTrail s i gs (some e) ∧
      gs.Nodup ∧ ReflTransGen (rootStep x) i e ∧ x (rootExit s e) = 1 ∧
      ∀ g ∈ gs, ∃ j ∈ S, rootVisitWeight x j g = 1 ∧ ReflTransGen (rootStep x) i j := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases ht : x (rootExit s i) = 1
    · exact ⟨[],i,rfl, by simp,.refl,ht,by simp⟩
    obtain ⟨g,j,hg,hbig,hm,hj⟩ := r.advance h i hon ht
    have e : rootStep x i j := ⟨g,hg,hm⟩
    have hjne : j ≠ i := fun he => hsrc i hi (he ▸ e)
    have hjS : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hjne,hcl i hi j e⟩
    have hsrc' : ∀ k ∈ S.erase i, ¬rootStep x k j := by
      intro k hk hk'
      exact (Finset.mem_erase.mp hk).1 (r.prev hk' e)
    have hcl' : ∀ k ∈ S.erase i, ∀ v, rootStep x k v → v ∈ S.erase i := by
      intro k hk v hv
      have hk' := (Finset.mem_erase.mp hk).2
      refine Finset.mem_erase.mpr ⟨?_,hcl k hk' v hv⟩
      rintro rfl
      exact hsrc k hk' hv
    obtain ⟨us,t,hb,hnd,hr,he,hv⟩ :=
      ih (S.erase i) (Finset.erase_ssubset hi) j hjS hj hsrc' hcl'
    refine ⟨g::us,t,?_,List.nodup_cons.mpr ⟨?_,hnd⟩,.head e hr,he,?_⟩
    · rw [bigTrail, hm]
      exact ⟨hbig,hb⟩
    · intro hgu
      obtain ⟨k,hk,hkg,_⟩ := hv g hgu
      exact (Finset.mem_erase.mp hk).1 ((r.visited hg).2 k hkg)
    · intro v hvg
      rcases List.mem_cons.mp hvg with rfl|hu
      · exact ⟨i,hi,hg,.refl⟩
      obtain ⟨k,hk,hkv,hrk⟩ := hv v hu
      exact ⟨k,(Finset.mem_erase.mp hk).2,hkv,.head e hrk⟩

end SantaClaus
