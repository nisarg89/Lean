import Mathlib.Data.Fintype.Card

/-!
# Finite End-of-Line totality

The computational FE certificate needs the End-of-Line search problem. This
module isolates its finite mathematical parity core: in a graph represented
by partial predecessor/successor functions with consistent edges, any source
has a sink. The circuit representation and polynomial-time reductions are
separate computational layers.
-/

set_option autoImplicit false

namespace FairDivision.FE

/-- Consistency of partial predecessor/successor pointers. The one-way
implication already suffices for totality because it makes any everywhere-
defined successor map injective. -/
def CoherentPointers {V : Type*}
    (succ pred : V → Option V) : Prop :=
  ∀ u v, succ u = some v → pred v = some u

/-- An ordinary source in a partial directed line graph. -/
def IsEOLSource {V : Type*} (pred : V → Option V) (v : V) : Prop :=
  pred v = none

/-- An ordinary sink in a partial directed line graph. -/
def IsEOLSink {V : Type*} (succ : V → Option V) (v : V) : Prop :=
  succ v = none

/-- Finite End-of-Line totality for coherent pointers. -/
theorem exists_eol_sink_of_source {V : Type*} [Finite V]
    (succ pred : V → Option V)
    (hcoh : CoherentPointers succ pred)
    (s : V) (hsource : IsEOLSource pred s) :
    ∃ t : V, IsEOLSink succ t := by
  by_contra hno
  have htotal (v : V) : succ v ≠ none := by
    intro hv
    exact hno ⟨v, hv⟩
  let f : V → V := fun v => (succ v).getD s
  have hf (v : V) : succ v = some (f v) := by
    cases hv : succ v with
    | none => exact False.elim (htotal v hv)
    | some w => simp [f, hv]
  have hinj : Function.Injective f := by
    intro u v huv
    have hu := hcoh u (f u) (hf u)
    have hv := hcoh v (f v) (hf v)
    rw [huv] at hu
    have hsame : some u = some v := hu.symm.trans hv
    exact Option.some.inj hsame
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj s
  have hp := hcoh u (f u) (hf u)
  rw [hu] at hp
  rw [hsource] at hp
  cases hp

/-- If the supplied source has an outgoing edge, the sink is a distinct
answer, matching the usual End-of-Line output convention. -/
theorem exists_distinct_eol_sink {V : Type*} [Finite V]
    (succ pred : V → Option V)
    (hcoh : CoherentPointers succ pred)
    (s : V) (hsource : IsEOLSource pred s)
    (hout : succ s ≠ none) :
    ∃ t : V, t ≠ s ∧ IsEOLSink succ t := by
  obtain ⟨t, ht⟩ := exists_eol_sink_of_source succ pred hcoh s hsource
  refine ⟨t, ?_, ht⟩
  intro heq
  exact hout (heq ▸ ht)

end FairDivision.FE

namespace FairDivision.FE

/-- Exact consistency: the predecessor and successor partial maps describe
the same directed edges. -/
def ExactCoherentPointers {V : Type*}
    (succ pred : V → Option V) : Prop :=
  ∀ u v, succ u = some v ↔ pred v = some u

/-- A nontrivial line endpoint has exactly one incident directed edge. -/
theorem exists_active_sink_of_active_source {V : Type*} [Fintype V]
    [DecidableEq V]
    (succ pred : V → Option V)
    (hcoh : ExactCoherentPointers succ pred)
    (s : V) (hsource : pred s = none) (hout : succ s ≠ none) :
    ∃ t : V, t ≠ s ∧ pred t ≠ none ∧ succ t = none := by
  classical
  let Out : Finset V := Finset.univ.filter (fun v => succ v ≠ none)
  let In : Finset V := Finset.univ.filter (fun v => pred v ≠ none)
  have hget (o : Option V) (ho : o ≠ none) : o = some (o.getD s) := by
    cases o with
    | none => contradiction
    | some v => rfl
  let e : {v : V // v ∈ Out} ≃ {v : V // v ∈ In} := {
    toFun := fun u =>
      ⟨(succ u.1).getD s, by
        have hu : succ u.1 = some ((succ u.1).getD s) :=
          hget _ (by simpa only [Out, Finset.mem_filter, Finset.mem_univ, true_and] using u.2)
        have hp := (hcoh u.1 _).mp hu
        simp [In, hp]⟩
    invFun := fun v =>
      ⟨(pred v.1).getD s, by
        have hv : pred v.1 = some ((pred v.1).getD s) :=
          hget _ (by simpa only [In, Finset.mem_filter, Finset.mem_univ, true_and] using v.2)
        have hs := (hcoh _ v.1).mpr hv
        simp [Out, hs]⟩
    left_inv := by
      intro u
      apply Subtype.ext
      have hu : succ u.1 = some ((succ u.1).getD s) :=
        hget _ (by simpa only [Out, Finset.mem_filter, Finset.mem_univ, true_and] using u.2)
      have hp := (hcoh u.1 _).mp hu
      simp [hp]
    right_inv := by
      intro v
      apply Subtype.ext
      have hv : pred v.1 = some ((pred v.1).getD s) :=
        hget _ (by simpa only [In, Finset.mem_filter, Finset.mem_univ, true_and] using v.2)
      have hs := (hcoh _ v.1).mpr hv
      simp [hs]
  }
  have hcard : Out.card = In.card := by
    simpa using Fintype.card_congr e
  by_contra hno
  have hsubset : In ⊆ Out := by
    intro v hv
    have hpred : pred v ≠ none := by simpa [In] using hv
    by_contra hsucc
    have hsucc' : succ v = none := by
      simpa [Out] using hsucc
    exact hno ⟨v, by
      intro heq
      subst v
      exact hpred hsource, hpred, hsucc'⟩
  have heq : In = Out := Finset.eq_of_subset_of_card_le hsubset (le_of_eq hcard)
  have hsOut : s ∈ Out := by simp [Out, hout]
  have hsIn : s ∈ In := heq.symm ▸ hsOut
  have hpred : pred s ≠ none := by simpa [In] using hsIn
  exact hpred hsource

end FairDivision.FE

namespace FairDivision.FE

/-- The edge leaving `u` is retained only when the proposed predecessor
circuit agrees that it enters its target. -/
def verifiedSuccessor {V : Type*} [DecidableEq V]
    (S P : V → V) (u : V) : Option V :=
  if P (S u) = u then some (S u) else none

/-- The edge entering `v` is retained only when the proposed successor
circuit agrees that it leaves its source. -/
def verifiedPredecessor {V : Type*} [DecidableEq V]
    (S P : V → V) (v : V) : Option V :=
  if S (P v) = v then some (P v) else none

/-- The validated edges of any two circuits form exact partial predecessor
and successor maps, even if their raw outputs are inconsistent. -/
theorem verifiedPointers_coherent {V : Type*} [DecidableEq V]
    (S P : V → V) :
    ExactCoherentPointers (verifiedSuccessor S P)
      (verifiedPredecessor S P) := by
  intro u v
  constructor
  · intro h
    unfold verifiedSuccessor at h
    split_ifs at h with hvalid
    · have hv : S u = v := Option.some.inj h
      subst v
      simp [verifiedPredecessor, hvalid]
  · intro h
    unfold verifiedPredecessor at h
    split_ifs at h with hvalid
    · have hu : P v = u := Option.some.inj h
      subst u
      simp [verifiedSuccessor, hvalid]

/-- End-of-Line totality for a finite circuit vertex set. Under the usual
promised initial edge, the returned vertex has a valid incoming edge and
no valid outgoing edge. -/
theorem exists_circuit_end_of_line {V : Type*} [Fintype V]
    [DecidableEq V]
    (S P : V → V) (s : V)
    (hP : P s = s) (hS : S s ≠ s)
    (hfirst : P (S s) = s) :
    ∃ t : V, t ≠ s ∧
      verifiedPredecessor S P t ≠ none ∧
      verifiedSuccessor S P t = none := by
  have hsource : verifiedPredecessor S P s = none := by
    simp [verifiedPredecessor, hP, hS]
  have hout : verifiedSuccessor S P s ≠ none := by
    simp [verifiedSuccessor, hfirst]
  exact exists_active_sink_of_active_source
    (verifiedSuccessor S P) (verifiedPredecessor S P)
    (verifiedPointers_coherent S P) s hsource hout

end FairDivision.FE
