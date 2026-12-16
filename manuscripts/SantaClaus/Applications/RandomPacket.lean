import SantaClaus.Applications.RandomBuilder
import SantaClaus.Hardness.Passing
import SantaClaus.Hardness.ScoreVerifier

/-! Turn a successful threshold into a verified trial or an exact decision. -/
noncomputable section
namespace SantaClaus
open Complexity
open scoped Classical

variable {M : Machine} {N : RandomMachine} {check : Word → Bool}
  {u : SizeMode} {α : ℕ → ℝ} {B C : ℕ} {g : ℕ → ℕ}

def passingPacket (N : RandomMachine) (check : Word → Bool) (s : SATInput) (w : Word) :=
  ∃ (v : Word) (T : ℕ), w = pack [v,List.replicate T true] ∧
    TrialClaim N check (satYes s) v T

set_option maxHeartbeats 650000 in
-- uses: Exhaustive.small_spec Exhaustive.found_spec Poly.skipEmpty Poly.retain Poly.bind
theorem packetOrExact {X : Type} (s : X → SATInput) (y : X → ℕ)
    (large : Poly (fun i : {x : X // Nat.log 2 (y x) ≤ satSize (s x)} =>
      searchInput (satBits (s i.val)) (y i.val)) (fun i => passingPacket N check (s i.val))) :
    Poly (fun x => searchInput (satBits (s x)) (y x)) (fun x => passingPacket N check (s x)) := by
  let enc (x : X) := searchInput (satBits (s x)) (y x)
  let gate (x : X) := if Exhaustive.small (enc x) then [] else enc x
  let claim (x : X) := passingPacket N check (s x)
  have pass (x : X) : gate x ≠ [] ↔ ¬Exhaustive.small (enc x) := by
    by_cases hx : Exhaustive.small (enc x)
    · simp [gate,hx]
    · rw [show gate x = enc x from ite_eq_right hx]
      exact iff_of_true (by simp [enc,searchInput]) hx
  have guarded : Poly gate (fun x w => if gate x = [] then w = [] else claim x w) := by
    apply Poly.skipEmpty (post := claim)
    have eq : (fun x : {x : X // gate x ≠ []} => gate x.val) =
        fun x => enc x.val := funext fun x => ite_eq_right ((pass _).mp x.property)
    rw [eq]
    exact large.pull (fun x : {x : X // gate x ≠ []} => ⟨x.val,not_lt.mp
      (fun h => (pass _).mp x.property ((Exhaustive.small_spec _ _).mpr h))⟩)
  have input : Poly enc (fun x w => w = gate x) := by
    apply poly_of_fp (Exhaustive.small_fp.ite_mem_FP (constFn_mem_FP []) id_mem_FP)
    intro x
    rfl
  have full : Poly enc (fun x w => if gate x = [] then w = [] else claim x w) := by
    apply input.bind
    let Y := {p : X × Word // p.2 = gate p.1}
    have eq : (fun p : Y => p.val.2) = fun p => gate p.val.1 := funext fun p => p.property
    rw [eq]
    exact guarded.pull (fun p : Y => p.val.1)
  apply full.retain.bind
  have hf := (Exhaustive.found_fp.comp frameBody_fp).flag_mem_FP
  have packet := Cobham.appendFn_mem_FP (frame_fp hf) (constFn_mem_FP (frame [] ++ []))
  apply poly_of_fp ((Exhaustive.small_fp.comp frameBody_fp).ite_mem_FP packet frameRest_fp)
  intro p
  obtain ⟨w,he,hw⟩ := p.property
  rw [he,(frame_split _ _).1,(frame_split _ _).2]
  by_cases h : Exhaustive.small (enc p.val.1)
  · rw [ite_eq_left h]
    let b := decide (Exhaustive.found (enc p.val.1))
    have hh : b = true ↔ satYes (s p.val.1) :=
      decide_eq_true_iff.trans (Exhaustive.found_spec (s p.val.1)
        ((Exhaustive.small_spec _ _).mp h))
    refine ⟨[b],0,rfl,?_⟩
    by_cases hb : b = true
    · exact Or.inl ⟨by rw [hb],hh.mp hb⟩
    · exact Or.inr (Or.inl ⟨by rw [Bool.eq_false_iff.mpr hb],mt hh.mpr hb⟩)
  · rw [ite_eq_right h]
    rwa [ite_eq_right ((pass _).mpr h)] at hw

-- uses: Passing.trial Passing.trial_time Passing.prepare_fp Passing.prepare_eq scoreTest scoreVerifier packetOrExact
theorem randomPassing (hG : Passing.Grouping M B C) (hC : 1 ≤ C)
    (ha : RandomApprox u α) (hmono : MonotoneOn α (Set.Ici 1))
    (hg : ∀ y, 2 ≤ y → ScanEstimate (α y) (g y)) :
    ∃ (N : RandomMachine) (check : Word → Bool), (fun w => [check w]) ∈ FP ∧
      Poly (fun p : {p : ScanInput // trialPass (scanConstant C) g p} => scanWord p.val)
        (fun p => passingPacket N check p.val.1) := by
  obtain ⟨Q,N,check,D,d,hc,hQ⟩ := scoreTest scoreVerifier ha
  let X := {p : ScanInput // trialPass (scanConstant C) g p}
  let s (p : X) := p.val.1
  let y (p : X) := p.val.2.val
  refine ⟨N,check,hc,packetOrExact s y ?_⟩
  let Z := {p : X // Nat.log 2 (y p) ≤ satSize (s p)}
  let enc (p : Z) := searchInput (satBits (s p.val)) (y p.val)
  let post (p : Z) := ScoreReady u α (satYes (s p.val))
  have prepare : Poly enc post := by
    obtain ⟨P,a,b,hP⟩ := runs_of_fp (Passing.prepare_fp B C)
    refine ⟨compose P M,2*a+2,b+1,?_⟩
    intro p
    have hy : 2 ≤ y p.val := p.val.val.2.property
    obtain ⟨ht,w,hw,h⟩ := Passing.trial (u := u) hG hC ha.1 hmono (s p.val) hy
      (hg _ hy) p.val.property p.property
    have hr : Runs M (Passing.prepare B C (enc p)) w (y p.val) := by
      unfold enc
      rw [Passing.prepare_eq _ B hC p.val.property ht]
      exact hw
    have hl : y p.val ≤ (enc p).length := by simp [enc,searchInput]
    exact ⟨w,Passing.trial_time hl (hP (enc p)) hr,h⟩
  apply prepare.bind
  refine ⟨Q,D,d,?_⟩
  intro p
  obtain ⟨v,T,hv,ht⟩ := hQ _ _ p.property
  exact ⟨_,hv,v,T,rfl,ht⟩

end SantaClaus
