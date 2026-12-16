import SantaClaus.Hardness.UtilityFields

/-! One total output test for the three possible regimes of the promise input. -/
noncomputable section
namespace SantaClaus.PromiseTest
open Complexity SlotWords
open scoped Classical

def vote (w : Word) (A : ℕ) (a : Word) : Prop :=
  ScoreTest.passed (frame (pack [instanceWord w,natBits A]) ++ a)

def answer (z : Word) : Prop :=
  let w := frameBody z
  if (board w).agents = 1 then vote w 1 (first w)
  else if (board w).agents < limit w then (board w).result = true
  else vote w (divisor w) (frameRest z)

theorem vote_fp {z x : Word → Word} {A : Word → ℕ}
    (hz : z ∈ FP) (ha : UnaryFn A) (hx : x ∈ FP) :
    FPPred (fun w => vote (z w) (A w) (x w)) := by
  have h := mem_FP_comp hz fields_fp.1
  have ht := pairPack_fp h (bits_mem_FP ha)
  have hr := Cobham.appendFn_mem_FP (frame_fp ht) hx
  exact ScoreTest.passed_fp.comp hr

theorem branch_fp {p x y : Word → Prop} [DecidablePred p]
    (hp : FPPred p) (hx : FPPred x) (hy : FPPred y) :
    FPPred (fun z => if p z then x z else y z) := by
  apply ((hp.and hx).or (hp.not.and hy)).of_iff
  intro z
  by_cases h : p z <;> simp [h]

theorem answer_padded (w y : Word) :
    answer (frame w ++ y) ↔
      if (board w).agents = 1 then vote w 1 (first w)
      else if (board w).agents < limit w then (board w).result = true
      else vote w (divisor w) y := by
  unfold answer
  rw [(frame_split w y).1,(frame_split w y).2]

set_option maxHeartbeats 1600000 in
theorem answer_fp : FPPred answer := by
  have hw := frameBody_fp
  have hn := board_fp.n.comp hw
  have hf := mem_FP_comp frameBody_fp first_fp
  simp only [Function.comp_def] at hf
  have h₁ := vote_fp hw (UnaryFn.const 1) hf
  have h₂ := (result_fp board_fp).comp hw
  have h₃ := vote_fp hw (divisor_fp.comp hw) frameRest_fp
  have h₄ := branch_fp (FPPred.lt hn (fields_fp.2.2.comp hw)) h₂ h₃
  have h := branch_fp (FPPred.eq hn (UnaryFn.const 1)) h₁ h₄
  exact h

set_option maxHeartbeats 1600000 in
theorem answer_correct (C : ℕ) (x : PromiseInput) (a : Alloc x.1)
    (hc : Covers C x.1 (promiseParam x) a) :
    let y := frame (padded C x) ++ out x.1 a
    (1 ≤ opt x.1 → answer y) ∧ (promiseNo x → ¬ answer y) := by
  intro y
  have he := answer_padded (padded C x) (out x.1 a)
  obtain ⟨hn,_,hf,hd⟩ := board_exact C x
  obtain ⟨hi,_,hl,_⟩ := fields C x
  have hb : 0 < promiseParam x := x.2.property
  obtain ⟨hA,ha,_⟩ := denom_bounds x.1.hn hb
  rw [hn,hf,hd,hl] at he
  unfold y
  rw [he]
  by_cases h : x.1.n = 1
  · rw [ite_eq_left h,vote,hi,ScoreTest.exact_test x.1 1 _ le_rfl x.1.hn]
    refine ⟨?_,?_⟩
    · rw [one_agent_exact _ h]
      simp
    · intro hno
      have hz := large_no x.1 hb (allToFirst x.1) hno
      rw [show denom x.1.n (promiseParam x) = 1 by omega] at hz
      exact hz
  rw [ite_eq_right h]
  by_cases ht : x.1.n < cutoff C (promiseParam x)
  · rw [ite_eq_left ht,Board.result_correct _ _ _ (board_fits C x ht)]
    refine ⟨demandMet_yes _ _,?_⟩
    intro hno hyes
    exact (not_lt_of_ge (demandMet_sound x.1 (by have := x.1.hn; omega) hb hyes)) hno
  · rw [ite_eq_right ht,vote,hi,ScoreTest.exact_test _ _ _ hA ha]
    exact ⟨hc (le_of_not_gt ht),large_no x.1 hb a⟩

end SantaClaus.PromiseTest
