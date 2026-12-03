import EF1FPO.StronglyPolynomial.StrictCall
import EF1FPO.StronglyPolynomial.StrictRootWidth
import EF1FPO.StronglyPolynomial.StrictPlan

/-! Match the physical callback batch order to the ghost search and check
   the heights of every root from the original valuation words. -/
set_option autoImplicit false
namespace EF1FPO.StronglyPolynomial.StrictVisit

open OAI.Optimization.LinearProgramming OracleSpec
open V5StrictRecorder.Dialogue (probe)
open V5StrictRecorder.Dialogue.Search
open V5StrictRecorder.Dialogue.Search.Strict (costBound integerCosts floor_of_bound)
open V5SignSearch (State)
open NativePrimitiveNames (strictCount strictIndex)
open V5RamSize (Height)

theorem observations_eq {D : ℕ} {R : Type} (p : BitProgram) (center : ℕ → State D → Center p D R)
    (test : ℚ → Bool) (k : ℕ) (s : State D) (h : Transcript) :
    (observations p center test k s h).map Prod.fst =
      h.flatMap ((center k s).batches.roots ∘ Prod.fst) := by
  induction h with
  | nil => rfl
  | cons ex h ih =>
    unfold observations at ih ⊢
    simp [V5StrictRecorder.Dialogue.Controller.Batches.observations,Function.comp_def] at ih ⊢
    exact ih

theorem heights {J : Instance} {d : V5DecisionAlgorithm.Input J} {f : V5Localize.Factors J}
    (matched : d.Matches f) (i : J.Agent) (q : ℚ) (k : ℕ) (s : State (strictCount J))
    (z : Fin (strictCount J) → ℤ) (h : Transcript) (A V : ℕ)
    (valid : V5NativeCallback.ValidHistory J.n h)
    (scale : ∀ e, (2:ℚ)^(V5ShortScaleRAM.gridAt (strictCount J) k)*s.2 e=(z e:ℚ))
    (bounded : ∀ e, |(z e : ℝ)| ≤ costBound (strictCount J) k)
    (hρ : ∀ j, Height A (d.rho j)) (hv : ∀ j g, Height V (J.v j g)) :
    ∀ a yes, (a,yes) ∈ observations ExactController.program (StrictCall.world matched i)
      (probe q) k s h → 0<a ∧ Height (A+(V*(J.m+1)+J.m)) a := by
  intro a yes hSeen
  obtain ⟨row,member,event⟩ := List.mem_flatMap.mp hSeen
  unfold V5StrictRecorder.Dialogue.Controller.Batches.observations at event
  obtain ⟨root,hRoot,eq⟩ := List.mem_map.mp event
  have equal : root=a := congrArg Prod.fst eq
  subst root
  obtain ⟨p,t,x,cube,request⟩ := valid row member
  unfold StrictCall.world V5StrictRecorder.Dialogue.Search.Strict.center at hRoot
  dsimp only at hRoot
  rw [V5StrictRecorder.Dialogue.Search.Strict.integerCosts_eq k s z scale, request] at hRoot
  let c : V5DecisionSystem.Primitive J → ℤ := fun e => z (strictIndex e)
  let C := costBound (strictCount J) k
  have floor := floor_of_bound C z bounded
  have roots := V5StrictRecorder.Dialogue.Search.Strict.bats_roots matched C c floor (p,t,x)
  change a ∈ (V5StrictRecorder.Dialogue.Search.Strict.bats matched C c).roots
    (V5BoundedNativeTrial.requestWord (p,t,x)) at hRoot
  rw [roots] at hRoot
  exact StrictEvaluator.strictRoots_height d C c _ (p,t,x) A V
    (fun j => Rat.cast_pos.mp (by rw [matched.1 j]; exact f.rho_pos j)) hρ hv a hRoot

theorem withHistory {n D : ℕ} {κ : Type}
    {p : BitProgram} {row : RAM.Callable.Fragment}
    {G : V5Trial.System (Fin n) κ} {name : κ → Fin D} {z : Fin D → ℤ}
    {L : V5NativeCallback.Layout} {m scaled : RAM.Memory ℚ} {pow b B W factor : ℕ}
    {post : Transcript → Word → Prop}
    (plan : TrackedCenter.Plan p row G name z L m scaled pow b B W factor post) :
    ∃ plan' : TrackedCenter.Plan p row G name z L m scaled pow b B W factor
      (fun h w => V5NativeCallback.ValidHistory n h ∧ post h w),
      plan'.target=plan.target ∧ plan'.ref=plan.ref ∧ plan'.entry=plan.entry := by
  refine ⟨⟨plan.target,plan.greatest,plan.ref,plan.entry,plan.rooms,plan.entered,plan.presence,?_,
    plan.service,plan.costAddress,plan.costData,plan.indexes,plan.data⟩,rfl,rfl,rfl⟩
  obtain ⟨elapsed,last,run,clock,stop,valid,recovered,post⟩ := plan.source
  exact ⟨elapsed,last,run,clock,stop,valid,recovered,valid,post⟩

end EF1FPO.StronglyPolynomial.StrictVisit
