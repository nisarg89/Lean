import BalancedEF1fPO.Proofs.Shared.Verification.WordMachines.SpernerPublicInstanceData
import ArithmeticPrograms.Rational.RationalTableReconstruction
import BalancedEF1fPO.Proofs.Shared.Verification.Encoding.AllocationDecoding
import FairDivision.Definitions

/-!
# Intrinsic public FE search relation

The input is the manuscript's ordinary canonical rectangular rational
valuation file, with positive agent count. The answer contains only a
canonical allocation owner word. Acceptance states balance, EF[1,1],
constrained fractional Pareto optimality, and swap envy-freeness whenever
the item count is divisible by the agent count. It mentions no mesh,
regularizer, topology, selected optimizer, or recovery certificate.

Malformed, noncanonical and zero-agent input words have the sole answer
`[]`. This is the explicit total-search convention used for membership.
The output equality excludes arbitrarily padded owner words.
-/

set_option autoImplicit false

namespace FairDivision.FE.SpernerPublicAllocationRelation

/-- Only the exact public canonical spelling of a complete rational table
is an ordinary instance; all other words use the explicit fallback. -/
def decode (input : Word) : Option Instance :=
  match decodeRationalInstancePrefix input with
  | none => none
  | some ⟨n,m,(v,tail)⟩ =>
      if hComplete : tail = [] then
        if hPositive : 0 < n then
          if hCanonical : input = rationalInstanceBits v then
            some ⟨n,m,hPositive,v⟩
          else none
        else none
      else none

def Properties (a : Instance) (A : Allocation a.n a.m) : Prop :=
  IsBalanced A ∧
    IsEF11 (additiveAsBundleValue (fun i g => (a.values i g : ℝ))) A ∧
    IsConstrainedFPO (fun i g => (a.values i g : ℝ)) A ∧
    (a.n ∣ a.m → IsSwapEF (fun i g => (a.values i g : ℝ)) A)

/-- Final semantic statement requiring human comparison with the paper. -/
def relation (input answer : Word) : Prop :=
  match decode input with
  | none => answer = []
  | some a => ∃ A : Allocation a.n a.m,answer = allocationBits A ∧ Properties a A

@[simp] theorem decode_source (a : Instance) : decode (source a) = some a := by
  unfold decode source
  rw [show decodeRationalInstancePrefix (rationalInstanceBits a.values) =
      some ⟨a.n,a.m,(a.values,[])⟩ by
    simpa using decodeRationalInstancePrefix_append a.values []]
  simp [a.positive]

@[simp] theorem relation_on_source (a : Instance) (answer : Word) :
    relation (source a) answer ↔
      ∃ A : Allocation a.n a.m,answer = allocationBits A ∧ Properties a A := by
  simp [relation]

theorem decode_some_source {input : Word} {a : Instance} (h : decode input = some a) :
    source a = input := by
  unfold decode at h
  cases hp : decodeRationalInstancePrefix input with
  | none => simp [hp] at h
  | some parsed =>
      rcases parsed with ⟨n,m,v,tail⟩
      simp only [hp] at h
      split_ifs at h with hComplete hPositive hCanonical
      · cases h
        exact hCanonical.symm
      all_goals contradiction

theorem decode_eq_none_iff (input : Word) :
    decode input = none ↔ ¬ ∃ a : Instance,source a = input := by
  constructor
  · intro hn ⟨a,ha⟩
    rw [←ha,decode_source] at hn
    contradiction
  · intro h
    cases hd : decode input with
    | none => rfl
    | some a => exact False.elim (h ⟨a,decode_some_source hd⟩)

theorem fallback (input : Word) (h : decode input = none) : relation input [] := by
  simp [relation,h]

/-- The accepted owner word decodes to that same allocation with no suffix. -/
theorem accepted_decodes {input answer : Word} {a : Instance}
    (hDecode : decode input = some a) (h : relation input answer) :
    ∃ A : Allocation a.n a.m,
      decodeAllocationPrefix a.n a.m answer = some (A,[]) ∧ Properties a A := by
  rw [relation,hDecode] at h
  obtain ⟨A,rfl,hA⟩ := h
  exact ⟨A,by simpa using decodeAllocationPrefix_append A [],hA⟩

/-- Canonical output length is bounded by the physical input table, also
when the item count is zero. This is the search relation's balance bound. -/
theorem answer_length {input answer : Word} (h : relation input answer) :
    answer.length ≤ input.length := by
  cases hd : decode input with
  | none => simp [relation,hd] at h; simp [h]
  | some a =>
      obtain ⟨A,rfl,hA⟩ := (show ∃ A,answer=allocationBits A ∧ Properties a A by
        simpa [relation,hd] using h)
      rw [←decode_some_source hd]
      exact allocationBits_length_le_rationalInstanceBits a.values A

end FairDivision.FE.SpernerPublicAllocationRelation
