import Algorithms.SC.RaceProgram
import Algorithms.SC.RandomPrefix

/-! Time and output laws for the compiled fair-bit search. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

def stageWeight (v : ℝ) (g : Bool → ℝ) : Option Bool → ℝ
  | none => v
  | some b => g b

def stageLoss (q : Bool) (s : ℕ) : ℝ :=
  if q then 1 / (3 * ((s:ℝ)+1)) else 0

def raceMachine (M : Machine) :=
  withLeader false (withLeader false (wordController M).machine)

variable {F : Stage} {M : Machine} {x : Word} {A d s t : ℕ} {T : ℝ} {P : Prop}

-- uses: WordRule.tape
theorem StageMachine.charge (h : StageMachine M F A d) (x : Word) (p : ℝ)
    (fee : Word → ℝ) (v : ℕ → ℝ) (g : ℕ → Bool → ℝ)
    (hp : 0 ≤ p) (hf : ∀ y, 0 ≤ fee y) (hv : ∀ s, 0 ≤ v s) (hg : ∀ s b, 0 ≤ g s b)
    (hend : ∀ s b, p * stagePrice A d x.length s + fee [b] ≤ g s b)
    (hstep : ∀ s, p * stagePrice A d x.length s + bitAverage (stageWidth s)
      (fun w => stageWeight (v (s+1)) (g s) (F x s w)) ≤ v s) :
    WordBound M (ENNReal.ofReal p) (fun y => ENNReal.ofReal (fee y))
      (false::false::x) (ENNReal.ofReal (v 0)) := by
  let R : Word → ℝ≥0∞ → Prop := fun z a =>
    (∃ s, Offers M A d x s z ∧ a = ENNReal.ofReal (v s)) ∨
    (∃ s b, Stops M A d x s z b ∧ a = ENNReal.ofReal (g s b))
  refine ⟨R,.inl ⟨0,h.enter x,rfl⟩,?_⟩
  rintro z a (⟨s,⟨n,he,hc⟩,rfl⟩|⟨s,b,⟨n,he,hc⟩,rfl⟩)
  · let W := fun w => stageWeight (v (s+1)) (g s) (F x s w)
    refine WordRule.tape (k:=stageWidth s) (s:=raceTail x s) hp he W ?_ ?_ ?_
    · intro w _
      unfold W
      cases F x s w with
      | none => exact hv _
      | some b => exact hg _ _
    · intro j hj
      have hu := h.reply x s j hj
      change R _ (ENNReal.ofReal (stageWeight _ _ (F x s (raceTape s j))))
      cases hh : F x s (raceTape s j) with
      | none =>
        rw [hh] at hu
        exact .inl ⟨s+1,hu,rfl⟩
      | some b =>
        rw [hh] at hu
        exact .inr ⟨s,b,hu,rfl⟩
    · exact (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp) le_rfl).trans
        (hstep s)
  · apply WordRule.done he
    have hu := (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hp) le_rfl).trans
      (hend s b)
    have hh := ENNReal.ofReal_le_ofReal hu
    rwa [ENNReal.ofReal_add (by positivity) (hf _), ENNReal.ofReal_mul hp,
      ENNReal.ofReal_natCast] at hh

-- uses: bitAverage_mono bitAverage_add bitAverage_mul bitAverage_const
theorem stageTime (f : Word → Option Bool) (k : ℕ) {v c : ℝ} (_hv : 0 ≤ v) (hc : 0 ≤ c) :
    bitAverage k (fun w => stageWeight v (fun _ => c) (f w)) ≤
      c + eventProb k (fun w => f w = none) * v := by
  classical
  let u := fun w => if f w = none then (1:ℝ) else 0
  have he : bitAverage k u = eventProb k (fun w => f w = none) := by
    unfold eventProb
    congr 1
    funext w
    by_cases h : f w = none <;> simp [u,h]
  calc
    _ ≤ bitAverage k (fun w => c + v*u w) := by
      apply bitAverage_mono
      intro w _
      cases h : f w <;> simp [stageWeight,u,h,hc]
    _ = _ := by rw [bitAverage_add,bitAverage_const,bitAverage_mul,mul_comm v,he]

-- uses: bitAverage_mono bitAverage_add bitAverage_const
theorem stageAccuracy (h : StageAccurate F x P) {q : Bool} (hq : q = true ↔ P) (s : ℕ) :
    bitAverage (stageWidth s) (fun w => stageWeight (stageLoss q (s+1))
      (fun b => if [b] ≠ [q] then 1 else 0) (F x s w)) ≤ stageLoss q s := by
  classical
  cases q with
  | false =>
    have hh := (h s).2 (by simp at hq; exact hq)
    refine le_trans (b := bitAverage (stageWidth s) (fun _ => 0)) ?_ ?_
    · apply bitAverage_mono
      intro w _
      have he := hh w
      rcases hu : F x s w with _|(_|_) <;> simp [stageWeight,stageLoss,hu] at *
    · simp [bitAverage_const,stageLoss]
  | true =>
    have hh := (h s).1 (hq.mp rfl)
    let u := fun w => if F x s w = some false then (1:ℝ) else 0
    have he : bitAverage (stageWidth s) u =
        eventProb (stageWidth s) (fun w => F x s w = some false) := by
      unfold eventProb
      congr 1
      funext w
      by_cases hh : F x s w = some false <;> simp [u,hh]
    have hv : 0 ≤ stageLoss true (s+1) := by simp only [stageLoss,ite_true]; positivity
    calc
      _ ≤ bitAverage (stageWidth s) (fun w => stageLoss true (s+1) + u w) := by
        apply bitAverage_mono
        intro w _
        rcases hu : F x s w with _|(_|_) <;> simp [stageWeight,u,hu,hv]
      _ = stageLoss true (s+1) + eventProb (stageWidth s) (fun w => F x s w = some false) := by
        rw [bitAverage_add,bitAverage_const,he]
      _ ≤ stageLoss true (s+1) + stageError s := add_le_add le_rfl hh
      _ = _ := by
        simp only [stageLoss,stageError,ite_true,Nat.cast_add,Nat.cast_one,add_assoc]
        norm_num
        field_simp
        ring

-- uses: WordDeadline.ask WordDeadline.finish WordDeadline.mono stagePrice_mono
theorem StageMachine.deadline (h : StageMachine M F A d) {m : ℕ}
    (hs : ∀ w, F x m w ≠ none) :
    WordDeadline M (false::false::x) ((m+2)*stagePrice A d x.length m) := by
  let c := stagePrice A d x.length m
  have hrun (u : ℕ) : ∀ s, s+u = m → ∀ z, Offers M A d x s z →
      WordDeadline M z ((u+2)*c) := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rintro s he z ⟨n,hn,hc⟩
      have hle : stagePrice A d x.length s ≤ c := stagePrice_mono A d x.length (by omega : s ≤ m)
      have next (j : ℕ) (hj : j < 2^stageWidth s) :
          WordDeadline M (driverReply j (raceTail x s)) ((u+1)*c) := by
        have hu := h.reply x s j hj
        cases ha : F x s (raceTape s j) with
        | none =>
          have hpos : 0 < u := by
            by_contra! hn
            have heq : s = m := by omega
            rw [heq] at ha
            exact hs _ ha
          rw [ha] at hu
          rw [show u+1 = u-1+2 by omega]
          exact ih (u-1) (by omega) (s+1) (by omega) _ hu
        | some b =>
          rw [ha] at hu
          obtain ⟨k,hk,hb⟩ := hu
          exact (WordDeadline.finish hk).mono (hb.trans
            (hle.trans (Nat.le_mul_of_pos_left c (by omega))))
      refine (WordDeadline.ask (k:=stageWidth s) (tail:=raceTail x s) hn next).mono ?_
      rw [show (u+2)*c = (u+1)*c+c by ring]
      omega
  exact hrun m 0 (by omega) _ (h.enter x)

-- uses: bitAverage_const
theorem fixedTimeout (hT : 0 ≤ T) (h : ∀ s : ℕ, T ≤ s → ∀ w, F x s w ≠ none) :
    StageTimeout F x 0 T := by
  intro b _ hb
  have hl : T ≤ (Nat.pair b 0 : ℝ) :=
    hb.trans (by exact_mod_cast Nat.left_le_pair b 0)
  simp [eventProb,h _ hl,bitAverage_const]
  positivity

-- uses: StageMachine.charge stageTime eventProb_nonneg eventProb_not raceCost WordBound.time leaderTime
theorem StageMachine.expected (h : StageMachine M F A d) (hT : 0 ≤ T)
    (ht : StageTimeout F x t T) :
    MeanTime (raceMachine M) x ≤ ENNReal.ofReal
      ((raceScale A d : ℝ) * (x.length+(t:ℝ)+T+1)^(2*(d+1))) := by
  let p (s : ℕ) := eventProb (stageWidth s) (fun w => F x s w = none)
  have hp (s : ℕ) : p s ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨eventProb_nonneg ..,?_⟩
    exact sub_nonneg.mp ((eventProb_not _ (fun w => F x s w = none)) ▸
      (eventProb_nonneg (stageWidth s) (fun w => ¬ F x s w = none)))
  obtain ⟨v,hv,hs⟩ := raceCost A d x.length t p hT hp ht
  have hc := h.charge x 1 (fun _ => 0) v (fun s _ => stagePrice A d x.length s)
    (by norm_num) (fun _ => le_rfl) (fun s => (hs s).1) (fun _ _ => Nat.cast_nonneg _)
    (by simp) (by
      intro s
      have hu := stageTime (F x s) (stageWidth s) (hs (s+1)).1
        (Nat.cast_nonneg (α:=ℝ) (stagePrice A d x.length s))
      rw [one_mul]
      exact (add_le_add le_rfl hu).trans (by
        rw [← add_assoc,← two_mul]
        exact (hs s).2))
  simp only [ENNReal.ofReal_one,ENNReal.ofReal_zero] at hc
  rw [raceMachine,leaderTime,leaderTime]
  calc
    _ ≤ 1 + (1 + ENNReal.ofReal (v 0)) := add_le_add le_rfl (add_le_add le_rfl hc.time)
    _ = ENNReal.ofReal (2 + v 0) := by
      rw [← add_assoc,one_add_one_eq_two,ENNReal.ofReal_add (by norm_num) (hs 0).1,
        ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hv

-- uses: StageMachine.charge stageAccuracy WordBound.machine BoundedCharge.output leaderMass
theorem StageMachine.failure (h : StageMachine M F A d) (ha : StageAccurate F x P)
    {q : Bool} (hq : q = true ↔ P) :
    Mass (raceMachine M) x (fun y => y ≠ [q]) ≤ stageLoss q 0 := by
  classical
  let fee : Word → ℝ := fun y => if y ≠ [q] then 1 else 0
  have hf (y) : 0 ≤ fee y := by unfold fee; split <;> norm_num
  have hv (s) : 0 ≤ stageLoss q s := by unfold stageLoss; split <;> positivity
  have hu := h.charge x 0 fee (stageLoss q) (fun _ b => fee [b])
    le_rfl hf hv (fun _ _ => hf _) (by simp) (by
      intro s
      rw [zero_mul,zero_add]
      exact stageAccuracy ha hq s)
  rw [raceMachine,leaderMass,leaderMass]
  have hh : WordBound M 0 (fun y => if y ≠ [q] then 1 else 0)
      (false::false::x) (ENNReal.ofReal (stageLoss q 0)) := by
    rw [ENNReal.ofReal_zero] at hu
    convert hu using 1
    funext y
    unfold fee
    split <;> simp
  rw [← ENNReal.toReal_ofReal (hv 0)]
  apply BoundedCharge.output (wordController M) ENNReal.ofReal_ne_top
  convert hh.machine using 1
  funext y
  by_cases h : y ≠ [q] <;> simp [h]

-- uses: StageMachine.failure finiteMean_complement mass_nonneg
theorem StageMachine.accurate (h : StageMachine M F A d) (ha : StageAccurate F x P)
    (ht : MeanTime (raceMachine M) x ≠ ⊤) :
    (P → 2/3 ≤ Mass (raceMachine M) x (· = [true])) ∧
    (¬P → Mass (raceMachine M) x (· = [false]) = 1) := by
  have he (q : Bool) : Mass (raceMachine M) x (· = [q]) +
      Mass (raceMachine M) x (fun y => y ≠ [q]) = 1 := finiteMean_complement ht _
  constructor
  · intro hp
    have hu := h.failure ha (q:=true) (by simp [hp])
    norm_num [stageLoss] at hu
    linarith only [he true,hu]
  · intro hp
    have hu := h.failure ha (q:=false) (by simp [hp])
    have hn := mass_nonneg (raceMachine M) x (fun y => y ≠ [false])
    norm_num [stageLoss] at hu
    linarith only [he false,hu,hn]

-- uses: StageMachine.deadline WordDeadline.halts leaderHalt raceDeadline
theorem StageMachine.halts (h : StageMachine M F A d) (hT : 0 ≤ T)
    (hs : ∀ s : ℕ, T ≤ s → ∀ w, F x s w ≠ none) :
    HaltsBy (raceMachine M) x ((((A * 3^(d+1) + 2) : ℕ) : ℝ) * (x.length + T + 1 : ℝ)^(d+1)) := by
  have hd := h.deadline (hs _ (Nat.le_ceil T))
  have hl := leaderHalt false x (leaderHalt false (false::x) (hd.halts le_rfl))
  obtain ⟨n,hn,hb⟩ := hl
  refine ⟨n, hn.trans ?_,hb⟩
  rw [add_assoc,one_add_one_eq_two,add_comm]
  exact raceDeadline A d x.length hT

end
end SantaClaus
