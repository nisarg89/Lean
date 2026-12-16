import SantaClaus.Appendix.Queue
import SantaClaus.Appendix.SamplingData

/-! Stopping and complete output of the simultaneous exploration. -/
namespace SantaClaus
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {I : Inst} {ω : Labeling I}

def queryLimit (ω : Labeling I) : ℝ≥0∞ :=
  I.n + ∑ g : Fin I.m, (I.n : ℝ≥0∞) * totalVisits g ω

-- uses: Explored.bound
theorem Explored.limit {n F q R T} (h : Explored ω n F q R T) :
    ((n + q.length : ℕ) : ℝ≥0∞) ≤ queryLimit ω := by
  refine (Nat.cast_le.mpr h.bound).trans ?_
  rw [queryLimit,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro g _
  exact mul_le_mul_right (le_iSup (fun d => (visits g d 1 Finset.univ ∅ ω : ℝ≥0∞)) (n+1)) _

theorem Explored.entries {n F q R T} (h : Explored ω n F q R T) (g : Fin I.m) (i : Fin I.n) :
    T g i ≤ n := by
  induction h with
  | root => exact le_rfl
  | @next n F e q R T h ih =>
    simp only [Pi.add_apply,PendingEdge.earned]
    split <;> omega

theorem Explored.run (ω : Labeling I) (k : ℕ) :
    (∃ n F R T, Explored ω n F [] R T) ∨ (∃ F q R T, Explored ω k F q R T) := by
  induction k with
  | zero => exact .inr ⟨_,_,_,_,.root⟩
  | succ k ih =>
    rcases ih with hs | ⟨F,q,R,T,h⟩
    · exact .inl hs
    cases q with
    | nil => exact .inl ⟨_,_,_,_,h⟩
    | cons e q => exact .inr ⟨_,_,_,_,.next h⟩

-- uses: explorationTerminates Explored.run Explored.bound visits_mono
theorem queueTerminates (D : RequestLaw I) (hD : D.fits) :
    ∀ᵐ ω ∂edgeMeasure D, ∃ n F R T, Explored ω n F [] R T := by
  filter_upwards [explorationTerminates D hD] with ω h
  choose d hd using h
  let N := I.n + I.n * ∑ g : Fin I.m, visits g (d g) 1 Finset.univ ∅ ω
  rcases Explored.run ω (N+1) with hs | ⟨F,q,R,T,ht⟩
  · exact hs
  have hb : N+1 + q.length ≤ N := by
    refine ht.bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) _)
    intro g _
    rcases le_total (N+1+1) (d g) with hl | hl
    · exact visits_mono (I := I) g 1 Finset.univ ∅ hl ω
    · exact (hd g _ hl).le
  omega

-- uses: ticketList_length
theorem ticketTotal (ω : Labeling I) (d : ℕ) (g : Fin I.m) :
    (∑ i, branchTickets ω d g i) + 1 = visits g (d+1) 1 Finset.univ ∅ ω := by
  simpa only [ticketList,List.length_cons,List.length_flatten,List.map_ofFn,
    List.sum_ofFn,Function.comp_apply,List.length_replicate] using ticketList_length ω d g

-- uses: Explored.finished ticketTotal
theorem Explored.stops {n F R T} (h : Explored ω n F [] R T) : stops ω n := by
  intro g
  rw [← ticketTotal ω (n+1) g,← ticketTotal ω n g]
  apply congrArg (· + 1)
  apply Finset.sum_congr rfl
  intro i _
  exact (h.finished (Nat.le_succ n) g i).symm.trans (h.finished le_rfl g i)

-- uses: Explored.stops stoppedCuts Explored.finished Explored.rootLabels
theorem Explored.result {n F R T} (h : Explored ω n F [] R T) :
    R = rootRequests I ω ∧ T = branchTickets ω (stopDepth ω) := by
  classical
  constructor
  · funext i
    simpa using h.rootLabels i
  have hs : ∃ d, SantaClaus.stops ω d := ⟨n,h.stops⟩
  have hd : SantaClaus.stops ω (stopDepth ω) := by
    rw [stopDepth,dite_eq_left hs]
    exact Nat.find_spec hs
  funext g i
  rw [h.finished (le_refl n) g i,branchTickets,branchTickets]
  split
  · rename_i hg
    exact (stoppedCuts hg (h.stops g)).2.symm.trans (stoppedCuts hg (hd g)).2
  · rfl

end
end SantaClaus
