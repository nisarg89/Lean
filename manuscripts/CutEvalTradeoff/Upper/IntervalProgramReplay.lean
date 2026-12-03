import FairDivision.Cake.Protocol.IntervalProgramController
import CutEvalTradeoff.DeterministicReplay

/-! Compile finite query trees into native deterministic Robertson–Webb controllers. -/

set_option autoImplicit false

noncomputable section

namespace CutEvalTradeoff.Upper.IntervalProgram

open FairDivision.Cake Set
open FairDivision.Cake.IntervalProgram

def LegalPrefixRequest {n : ℕ} (profile : NormalizedProfile n) (h : DetHistory n) :
    RobertsonWebb.Query (Agent n) → Prop
  | .eval _ a b _ => a = 0 ∧ BoundaryKnown h b
  | .cut i a amount => a = 0 ∧ CutQuery.Feasible (n := n) (i, a, amount) (cakeProfile profile)

theorem suffix_compare {α : Type} {first second whole : List α}
    (a : first <:+ whole) (b : second <:+ whole) (ordered : first.length ≤ second.length) :
    first <:+ second := by
  obtain ⟨past, ha⟩ := a
  obtain ⟨future, hb⟩ := b
  have same := ha.trans hb.symm
  have lengths := congrArg List.length same
  simp only [List.length_append] at lengths
  have hLen : future.length ≤ past.length := by omega
  refine ⟨past.drop future.length, ?_⟩
  rw [← List.drop_append_of_le_length hLen, same]
  simp

theorem prefixTrace_legal_request {n : ℕ} (profile : NormalizedProfile n)
    {entry final : DetHistory n} (trace : PrefixTrace profile entry final)
    {h : DetHistory n} (h0 : entry <:+ h) {query : RobertsonWebb.Query (Agent n)}
    (reply : query.Reply) (h1 : ⟨query, reply⟩ :: h <:+ final) :
    LegalPrefixRequest profile h query := by
  induction trace with
  | nil entry =>
    have lo := h0.length_le
    have hi := h1.length_le
    simp only [List.length_cons] at hi
    omega
  | @eval start final i x ordered known tail ih =>
    let event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) :=
      ⟨.eval i 0 x ordered, (profile i).value 0 x⟩
    by_cases equal : start = h
    · subst h
      have same : (⟨query, reply⟩ : Sigma _) :: start = event :: start :=
        (suffix_compare h1 tail.preserves (by simp)).eq_of_length (by simp)
      have actual : query = .eval i 0 x ordered :=
        congrArg Sigma.fst (List.cons.inj same).1
      rw [actual]
      exact ⟨rfl, known⟩
    · have lower := h0.length_le
      have strict : start.length < h.length := by
        by_contra! rev
        exact equal (h0.eq_of_length_le rev)
      exact ih (suffix_compare tail.preserves
        ((List.suffix_cons _ _).trans h1) (by simpa using strict)) h1
  | @cut start final i amount x valid tail ih =>
    let event : Sigma (RobertsonWebb.Query.Reply (Agent := Agent n)) :=
      ⟨.cut i 0 amount, some x⟩
    by_cases equal : start = h
    · subst h
      have same : (⟨query, reply⟩ : Sigma _) :: start = event :: start :=
        (suffix_compare h1 tail.preserves (by simp)).eq_of_length (by simp)
      have actual : query = .cut i 0 amount :=
        congrArg Sigma.fst (List.cons.inj same).1
      rw [actual]
      refine ⟨rfl, ?_⟩
      apply (Replay.feasible_iff_exists_answer (cakeProfile profile) (i, 0, amount)).2
      have val := (profile i).value_coe_eq_eval (0 : Point) x
      change (profile i).value 0 x = (cakeProfile profile i).eval 0 x at val
      exact ⟨x, valid.1, val.symm.trans valid.2⟩
    · have lower := h0.length_le
      have strict : start.length < h.length := by
        by_contra! rev
        exact equal (h0.eq_of_length_le rev)
      exact ih (suffix_compare tail.preserves
        ((List.suffix_cons _ _).trans h1) (by simpa using strict)) h1

theorem compile_prefix {n : ℕ} {α : Type} (p : IntervalProgram n α) (entry : DetHistory n)
    (profile : NormalizedProfile n) (oracle : RobertsonWebb.Oracle (Agent n))
    (trace : PrefixTrace profile entry (p.run oracle entry).2)
    {t : ℕ} {h : DetHistory n} {query : RobertsonWebb.Query (Agent n)}
    (active : runFrom (compile p entry) oracle entry t = .inl h)
    (issued : compile p entry h = .inl query) : LegalPrefixRequest profile h query := by
  have more : runFrom (compile p entry) oracle entry (t + 1) = .inl (⟨query, oracle h query⟩ :: h) :=
    by simp [runFrom, active, RobertsonWebb.Protocol.advance, issued]
  exact prefixTrace_legal_request profile trace (compile_active_suffix p oracle entry active).1
    (oracle h query) (compile_active_suffix p oracle entry more).2

theorem boundaryKnown_iff {n : ℕ} (h : DetHistory n) (x : Point) :
    BoundaryKnown h x ↔ x = 0 ∨ x = 1 ∨ RobertsonWebb.History.HasCut h x := by
  constructor
  · rintro (atZero | atOne | ⟨⟨q, answer⟩, member, same⟩)
    · exact Or.inl atZero
    · exact Or.inr (Or.inl atOne)
    · refine Or.inr (Or.inr ?_)
      cases q with
      | eval => simp [eventPoint] at same
      | cut i a amount =>
        change answer = some x at same
        subst answer
        exact ⟨i, a, amount, member⟩
  · rintro (atZero | atOne | ⟨i, a, amount, mem⟩)
    · exact Or.inl atZero
    · exact Or.inr (Or.inl atOne)
    · exact Or.inr (Or.inr ⟨⟨.cut i a amount, some x⟩, mem, rfl⟩)

theorem cutCount_eq_addedCuts {n : ℕ} (h : DetHistory n) :
    RobertsonWebb.History.cutCount h = AddedCuts [] h := by
  unfold RobertsonWebb.History.cutCount AddedCuts
  simp only [List.countP_eq_length_filter, List.filter_nil, List.length_nil, Nat.sub_zero]
  congr 2
  funext event
  rcases event with ⟨q, answer⟩
  cases q <;> rfl

theorem evalCount_eq_addedEvals {n : ℕ} (h : DetHistory n) :
    RobertsonWebb.History.evalCount h = AddedEvals [] h := by
  unfold RobertsonWebb.History.evalCount AddedEvals
  simp only [List.countP_eq_length_filter, List.filter_nil, List.length_nil, Nat.sub_zero]
  congr 2
  funext event
  rcases event with ⟨q, answer⟩
  cases q <;> rfl

theorem detUpper_of_spec {n : ℕ} (tree : IntervalProgram n (Division n))
    (domain : NormalizedProfile n → Prop) (kind : Kind) (ε : ℝ) (connected : Bool)
    (cuts evals : ℝ)
    (correct : ∀ profile, domain profile → ∀ policy, policy.Legal (cakeProfile profile) →
      let result := tree.run (detOracle profile policy) []
      PrefixTrace profile [] result.2 ∧
      result.1.Complete ∧ ApproxProportional ε result.1 kind profile ∧
      (connected = true → result.1.Connected) ∧
      (∀ j : Fin result.1.1,
        BoundaryKnown result.2 (result.1.2 j).2.1 ∧
        BoundaryKnown result.2 (result.1.2 j).2.2.1) ∧
      (AddedCuts [] result.2 : ℝ) ≤ cuts ∧ (AddedEvals [] result.2 : ℝ) ≤ evals) :
    DetUpper domain kind ε connected cuts evals := by
  refine ⟨compile tree [], ?_, ?_, ?_⟩
  · intro profile admitted policy legal h reachable
    obtain ⟨t, active⟩ := reachable
    have trace := (correct profile admitted policy legal).1
    rw [← runFrom_nil] at active
    cases result : compile tree [] h with
    | inr => trivial
    | inl q =>
      have request := compile_prefix tree [] profile (detOracle profile policy) trace active result
      cases q with
      | eval => exact ⟨request.1, (boundaryKnown_iff _ _).mp request.2⟩
      | cut => exact request.1
  · intro profile admitted policy legal
    obtain ⟨trace, complete, prop, connected', ends, _, _⟩ := correct profile admitted policy legal
    refine ⟨?_, ?_⟩
    · intro h reachable i a amount asks
      obtain ⟨t, active⟩ := reachable
      rw [← runFrom_nil] at active
      exact (compile_prefix tree [] profile (detOracle profile policy) trace active asks).2
    · obtain ⟨t, reached, done⟩ := compile_return tree (detOracle profile policy) []
      rw [runFrom_nil] at reached
      refine ⟨_, _, ⟨⟨t, reached⟩, done⟩, complete, prop, connected', ?_⟩
      intro j
      exact ⟨(boundaryKnown_iff _ _).mp (ends j).1, (boundaryKnown_iff _ _).mp (ends j).2⟩
  · intro profile admitted policy legal h reachable
    obtain ⟨t, active⟩ := reachable
    rw [← runFrom_nil] at active
    obtain ⟨_, _, _, _, _, cutBound, evalBound⟩ := correct profile admitted policy legal
    let final := (tree.run (detOracle profile policy) []).2
    have suffix : h <:+ final := (compile_active_suffix tree (detOracle profile policy) [] active).2
    have hCut : RobertsonWebb.History.cutCount h ≤ RobertsonWebb.History.cutCount final := by
      simp only [RobertsonWebb.History.cutCount, List.countP_eq_length_filter]
      exact (suffix.filter _).length_le
    have hEval : RobertsonWebb.History.evalCount h ≤ RobertsonWebb.History.evalCount final := by
      simp only [RobertsonWebb.History.evalCount, List.countP_eq_length_filter]
      exact (suffix.filter _).length_le
    rw [cutCount_eq_addedCuts final] at hCut
    rw [evalCount_eq_addedEvals final] at hEval
    exact ⟨(by exact_mod_cast hCut : (_ : ℝ) ≤ _).trans cutBound,
      (by exact_mod_cast hEval : (_ : ℝ) ≤ _).trans evalBound⟩

end CutEvalTradeoff.Upper.IntervalProgram
