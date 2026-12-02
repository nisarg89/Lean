import RandomizedProportionalCake.Lower.PrefixPrograms
import FairDivision.Cake.Protocol.Replay

/-!
# Physical replay on restricted hard-family queries

The cut oracle is the measurable interpreter of the inverse-prefix program.
The restricted replay itself sees only its fixed tape and answers to asks.
-/

set_option autoImplicit false

noncomputable section

namespace RandomizedProportionalCake.PhysicalReplay

open FairDivision.Cake

open Geometry HardMeasures PrefixPrograms MeasureTheory Set
open scoped ENNReal

variable {n : ℕ}

private theorem measurable_find_cases {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (l : List I) (test : X → I → Prop) [∀ x i, Decidable (test x i)]
    (no : X → Y) (yes : I → X → Y) (ht : ∀ i, MeasurableSet {x | test x i})
    (hn : Measurable no) (hy : ∀ i, Measurable (yes i)) :
    Measurable (fun x => match l.find? (fun i => decide (test x i)) with
      | none => no x
      | some i => yes i x) := by
  induction l with
  | nil => exact hn
  | cons i l ih =>
    have he : (fun x => match (i :: l).find? (fun j => decide (test x j)) with
      | none => no x | some j => yes j x) =
        (fun x => if test x i then yes i x else match l.find? (fun j => decide (test x j)) with
          | none => no x | some j => yes j x) := by
      funext x
      by_cases hx : test x i <;> simp [hx]
    rw [he]
    exact Measurable.ite (ht i) (hy i) ih

private def clip (x : ℝ) : Point := Set.projIcc 0 1 zero_le_one x

private theorem measurable_clip : Measurable clip := by
  have h : Continuous clip := continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))
  exact h.measurable

private def affine (a b m u : ℝ) : ℝ := a + u / m * (b - a)

private theorem measurable_affine (a b m : ℝ) : Measurable (affine a b m) :=
  measurable_const.add ((measurable_id.div_const m).mul_const (b - a))

private def goodsInverse (i k : Fin n) (u : ℝ) : Point :=
  if u ≤ leftMass i then
    clip (affine (bumpLeft i k).val (slotPoint i k).val (leftMass i) u)
  else clip (affine (slotPoint i k).val (bumpRight i k).val (rightMass i) (u - leftMass i))

private theorem measurable_goodsInverse (i k : Fin n) : Measurable (goodsInverse i k) := by
  apply Measurable.ite (measurableSet_le measurable_id measurable_const)
  · exact measurable_clip.comp (measurable_affine _ _ _)
  · exact (measurable_clip.comp (measurable_affine _ _ _)).comp (measurable_id.sub_const _)

private def localInverse (kind : Kind) (i k : Fin n) (u : ℝ) : Point :=
  match kind with
  | .cake => goodsInverse i k u
  | .burntCake => reflect i.succ (goodsInverse i k
      (goodsMass n - u / (((n : ℝ) + 1) / ((n : ℝ) - 1))))

private theorem measurable_localInverse (kind : Kind) (i k : Fin n) :
    Measurable (localInverse kind i k) := by
  cases kind
  · exact measurable_goodsInverse i k
  · exact (measurable_reflect i.succ).comp ((measurable_goodsInverse i k).comp
      (measurable_const.sub (measurable_id.div_const _)))

/-- Point-valued denotation, so no measurable structure on programs is needed. -/
private def inverseAnswer (kind : Kind) (T : Table n) (p : Agent n) (t : ℝ) : Point := by
  classical
  exact if t ≤ 0 ∨ 1 < t then 0
    else if t = 1 then 1
    else if t ≤ blockMass kind (0 : Block n) then
      clip (affine 0 (epsilon n / 2) (blockMass kind (0 : Block n)) t)
    else match (List.finRange n).find? (fun i => @decide
      (massBefore kind i < t ∧ t ≤ massBefore kind i + blockMass kind i.succ)
      (Classical.propDecidable _)) with
    | none => 1
    | some i => if t = massBefore kind i + blockMass kind i.succ then guardRight i.succ
      else localInverse kind i (T i p) (t - massBefore kind i)

private theorem run_inverse_eq (kind : Kind) (T : Table n) (p : Agent n) (t : ℝ) :
    ((inversePrefixProgram kind p t).run T).1 = inverseAnswer kind T p t := by
  classical
  unfold inversePrefixProgram inverseAnswer
  by_cases h₀ : t ≤ 0 ∨ 1 < t
  · simp only [ite_eq_left h₀, QueryProgram.run]
  simp only [ite_eq_right h₀]
  by_cases h₁ : t = 1
  · simp only [ite_eq_left h₁, QueryProgram.run]
  simp only [ite_eq_right h₁]
  by_cases hm : t ≤ blockMass kind (0 : Block n)
  · simp only [ite_eq_left hm, QueryProgram.run]
    rfl
  simp only [ite_eq_right hm]
  split
  · rename_i hf
    have hf' : (List.finRange n).find? (fun i => @decide
      (massBefore kind i < t ∧ t ≤ massBefore kind i + blockMass kind i.succ)
      (Classical.propDecidable _)) = none := hf
    simp only [hf', QueryProgram.run]
  · rename_i i hf
    have hf' : (List.finRange n).find? (fun j => @decide
      (massBefore kind j < t ∧ t ≤ massBefore kind j + blockMass kind j.succ)
      (Classical.propDecidable _)) = some i := hf
    rw [hf']
    by_cases hk : t = massBefore kind i + blockMass kind i.succ
    · simp only [ite_eq_left hk, QueryProgram.run]
    · simp only [ite_eq_right hk, QueryProgram.run]
      rfl

theorem inversePrefixProgram_measurable (kind : Kind) (T : Table n) (p : Agent n) :
    Measurable (fun t : ℝ => ((inversePrefixProgram kind p t).run T).1) := by
  classical
  simp only [run_inverse_eq, inverseAnswer]
  apply Measurable.ite ((measurableSet_le measurable_id measurable_const).union
    (measurableSet_lt measurable_const measurable_id)) measurable_const
  apply Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
  apply Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_clip.comp (measurable_affine _ _ _))
  convert @measurable_find_cases ℝ (Fin n) Point _ _ (List.finRange n)
    (fun t i => massBefore kind i < t ∧ t ≤ massBefore kind i + blockMass kind i.succ)
    (fun _ _ => Classical.propDecidable _) (fun _ => 1)
    (fun i t => if t = massBefore kind i + blockMass kind i.succ then guardRight i.succ
      else localInverse kind i (T i p) (t - massBefore kind i)) ?_ measurable_const ?_ using 1
  · funext t
    split <;> rename_i he <;> simp only [he]
  · intro i
    exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · intro i
    exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      ((measurable_localInverse kind i (T i p)).comp (measurable_id.sub_const _))

private theorem prefixProgram_measurable (hn : 2 ≤ n) (kind : Kind) (T : Table n) (p : Agent n) :
    Measurable (fun x : Point => ((prefixProgram kind p x).run T).1) := by
  have he : (fun x : Point => ((prefixProgram kind p x).run T).1) =
      fun x => prefixValue (profile hn kind T p) x :=
    funext fun x => (prefixProgram_correct hn kind T p x).1
  rw [he]
  have h₀ : Measurable (fun _ : Point => (0 : Point)) := measurable_const
  have hp : Measurable (fun _ : Point => p) := measurable_const
  have hq : Measurable (fun x : Point => (p, (0 : Point), x)) :=
    hp.prodMk (h₀.prodMk measurable_id)
  simpa only [Function.comp_def, prefixValue] using
    (Replay.measurable_eval (profile hn kind T)).comp hq

theorem simulateCut_measurable (hn : 2 ≤ n) (kind : Kind) (T : Table n) :
    Measurable (fun q : CutQuery n => ((simulateCut kind q).run T).1) := by
  classical
  apply measurable_from_prod_countable_right
  intro p
  simp only [simulateCut]
  have he : (fun q : Point × ℝ => ((if q.2 ≤ 0 then QueryProgram.done q.1 else
      (prefixProgram kind p q.1).bind fun a =>
        if a + q.2 ≤ 1 then inversePrefixProgram kind p (a + q.2)
        else QueryProgram.done q.1).run T).1) =
      (fun q : Point × ℝ => if q.2 ≤ 0 then q.1 else
        let t := ((prefixProgram kind p q.1).run T).1 + q.2
        if t ≤ 1 then ((inversePrefixProgram kind p t).run T).1 else q.1) := by
    funext q
    split
    · rfl
    · simp only [QueryProgram.run_bind]
      split <;> rfl
  rw [he]
  have ht : Measurable (fun q : Point × ℝ => ((prefixProgram kind p q.1).run T).1 + q.2) :=
    ((prefixProgram_measurable hn kind T p).comp measurable_fst).add measurable_snd
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_fst
    (Measurable.ite (measurableSet_le ht measurable_const)
      ((inversePrefixProgram_measurable kind T p).comp ht) measurable_fst)

def simPolicy (hn : 2 ≤ n) (kind : Kind) (T : Table n) : CutPolicy n where
  reply h := ((simulateCut kind h.2).run T).1
  measurable_reply := (simulateCut_measurable hn kind T).comp measurable_snd

theorem simPolicy_legal (hn : 2 ≤ n) (kind : Kind) (T : Table n) :
    (simPolicy hn kind T).Legal (profile hn kind T) := by
  intro _ q hq
  exact (simulateCut_correct hn kind T q hq).1

/-- One step of the physical machine expressed only using restricted lookups. -/
def replayStep (p : Protocol n) (kind : Kind) (seed : Seed) :
    RunState n → QueryProgram n (RunState n)
  | .returned h D q => .done (.returned h D q)
  | .running h transcript d =>
    match p.next h with
    | .inl (.inl req) => (simulateEval kind req).bind fun a =>
      .done (.running (h.push (.inl (req, a))) (transcript.push (.inl (req, a))) d)
    | .inl (.inr req) => (simulateCut kind req).bind fun a =>
      .done (.running (h.push (.inr (.inl (req, a)))) (transcript.push (.inr (req, a))) d)
    | .inr (.inl ()) => .done (.running (h.push (.inr (.inr (seed d)))) transcript (d + 1))
    | .inr (.inr D) => .done (.returned h D transcript.1)

def replayProgram (p : Protocol n) (kind : Kind) (seed : Seed) : ℕ → QueryProgram n (RunState n)
  | 0 => .done (.running History.empty QueryHistory.empty 0)
  | t + 1 => (replayProgram p kind seed t).bind (replayStep p kind seed)

private theorem replayStep_correct (hn : 2 ≤ n) (p : Protocol n) (kind : Kind) (T : Table n)
    (hp : p.Legal (profile hn kind T) (simPolicy hn kind T)) (seed : Seed) (t : ℕ) :
    let s := p.run (profile hn kind T) (simPolicy hn kind T) seed t
    let r := (replayStep p kind seed s).run T
    r.1 = p.advance (profile hn kind T) (simPolicy hn kind T) seed s ∧
      r.2.length + 2 * s.queryCount ≤ 2 * r.1.queryCount := by
  dsimp only
  cases hs : p.run (profile hn kind T) (simPolicy hn kind T) seed t with
  | returned h D q => simp [replayStep, Protocol.advance, QueryProgram.run]
  | running h transcript d =>
    have hl := hp seed t h transcript d hs
    simp only [replayStep, Protocol.advance]
    cases ha : p.next h with
    | inl req =>
      cases req with
      | inl q =>
        rw [ha] at hl
        obtain ⟨he, hc⟩ := simulateEval_correct hn kind T q hl
        simp only [QueryProgram.run_bind, QueryProgram.run, List.append_nil, he,
          RunState.queryCount, QueryHistory.push]
        exact ⟨trivial, by omega⟩
      | inr q =>
        rw [ha] at hl
        have hc := (simulateCut_correct hn kind T q hl).2
        simp only [QueryProgram.run_bind, QueryProgram.run, List.append_nil, simPolicy,
          RunState.queryCount, QueryHistory.push]
        exact ⟨trivial, by omega⟩
    | inr req =>
      cases req with
      | inl u => cases u; simp [QueryProgram.run, RunState.queryCount]
      | inr D => simp [QueryProgram.run, RunState.queryCount]

theorem replayProgram_correct (hn : 2 ≤ n) (p : Protocol n) (kind : Kind) (T : Table n)
    (hp : p.Legal (profile hn kind T) (simPolicy hn kind T)) (seed : Seed) (t : ℕ) :
    let r := (replayProgram p kind seed t).run T
    r.1 = p.run (profile hn kind T) (simPolicy hn kind T) seed t ∧
      r.2.length ≤ 2 * r.1.queryCount := by
  induction t with
  | zero => simp [replayProgram, QueryProgram.run, Protocol.run, Protocol.runFrom,
      RunState.queryCount, QueryHistory.empty]
  | succ t ih =>
    obtain ⟨he, hc⟩ := ih
    obtain ⟨hs, hh⟩ := replayStep_correct hn p kind T hp seed t
    simp only [replayProgram, QueryProgram.run_bind, he, List.length_append]
    rw [he] at hc
    exact ⟨hs, by omega⟩

/-- On a returned run the bound is in terms of the actual RW query cost, not fuel. -/
theorem replayProgram_at_return (hn : 2 ≤ n) (p : Protocol n) (kind : Kind) (T : Table n)
    (hp : p.Legal (profile hn kind T) (simPolicy hn kind T)) (seed : Seed)
    {t : ℕ} {h : History n} {D : Division n} {q : ℕ}
    (ht : p.run (profile hn kind T) (simPolicy hn kind T) seed t = .returned h D q) :
    let r := (replayProgram p kind seed t).run T
    r.1 = .returned h D q ∧
      (r.2.length : ℝ≥0∞) ≤
        2 * p.queryCost (profile hn kind T) (simPolicy hn kind T) seed := by
  obtain ⟨he, hc⟩ := replayProgram_correct hn p kind T hp seed t
  rw [he, ht] at hc
  refine ⟨he.trans ht, ?_⟩
  rw [Replay.queryCost_of_return p (profile hn kind T) (simPolicy hn kind T) seed ht]
  exact_mod_cast hc

/-- A solver therefore has a successful restricted replay for every fixed tape. -/
theorem replayProgram_solves_return (hn : 2 ≤ n) (p : Protocol n) (kind : Kind) (T : Table n)
    (accept : History n → Division n → Prop) (hp : p.Solves kind accept) (seed : Seed) :
    ∃ t h D q, let r := (replayProgram p kind seed t).run T
      r.1 = .returned h D q ∧ D.Complete ∧
        D.Proportional kind (profile hn kind T) ∧ accept h D ∧
        (r.2.length : ℝ≥0∞) ≤
          2 * p.queryCost (profile hn kind T) (simPolicy hn kind T) seed := by
  obtain ⟨hlegal, hret⟩ := hp (profile hn kind T) (simPolicy hn kind T)
    (simPolicy_legal hn kind T)
  obtain ⟨t, h, D, q, hr, hD, hprop, hacc⟩ := hret seed
  obtain ⟨he, hc⟩ := replayProgram_at_return hn p kind T hlegal seed hr
  exact ⟨t, h, D, q, he, hD, hprop, hacc, hc⟩

end RandomizedProportionalCake.PhysicalReplay
