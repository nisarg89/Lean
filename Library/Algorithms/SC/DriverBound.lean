import Algorithms.SC.WordDriver
import Algorithms.SC.AdaptiveLaw

/-! Lifting a bound on calls to a deterministic word transducer to bounds on the
complete adaptive random machine, including all input and output transfers. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

variable {Q K : Type} [Fintype Q] [Fintype K] (P : DrawController Q K)

def WithinPath (p : ℝ≥0∞) (R : Config P.machine → ℝ≥0∞ → Prop)
    (c : Config P.machine) (v : ℝ≥0∞) : Prop :=
  ∃ u a n, DriverPath c u n ∧ R u a ∧ p * n + a ≤ v

-- uses: DriverPath.trans
theorem WithinPath.then_path {p : ℝ≥0∞} {R : Config P.machine → ℝ≥0∞ → Prop}
    {c u : Config P.machine} {n : ℕ} {a v : ℝ≥0∞} (h : DriverPath c u n)
    (h' : WithinPath P p R u a) (ha : p * n + a ≤ v) :
    WithinPath P p R c v := by
  obtain ⟨z,b,m,hp,hr,hb⟩ := h'
  refine ⟨z,b,m+n,h.trans hp,hr,?_⟩
  rw [Nat.cast_add,mul_add,add_comm (p * (m:ℝ≥0∞)),add_assoc]
  exact (add_le_add le_rfl hb).trans ha

theorem WithinPath.closed {p : ℝ≥0∞} {fee : Word → ℝ≥0∞}
    {R : Config P.machine → ℝ≥0∞ → Prop}
    (hR : ∀ u a, R u a → ChargeStep P p fee (WithinPath P p R) u a)
    {c : Config P.machine} {v : ℝ≥0∞} (hc : WithinPath P p R c v) :
    BoundedCharge P p fee c v := by
  refine ⟨WithinPath P p R,hc,?_⟩
  rintro z b ⟨u,a,n,hp,hr,hb⟩
  cases hp with
  | refl =>
    have he : a ≤ b := (le_add_of_nonneg_left zero_le).trans hb
    cases hR _ _ hr with
    | done h hv => exact .done h (hv.trans he)
    | step h ha hw hv => exact .step h ha hw (hv.trans he)
    | draw hd w hw hv => exact .draw hd w hw (hv.trans he)
  | @step c c' _ k ha he h =>
    exact .step ha he ⟨u,a,k,h,hr,le_rfl⟩ (by
      simpa [Nat.cast_add, mul_add, add_comm, add_left_comm, add_assoc] using hb)

def wordComplete (M : Machine) (x y : Word) (n : ℕ) : Prop :=
  let c := execute M x (List.replicate n ())
  c.state = none ∧ c.revOut.reverse = y

def finishCost (x y : Word) (n : ℕ) := y.length + 2 + (x.length + n + 1 + n)
def requestCost (x tail : Word) (d n : ℕ) :=
  tail.length + 2 * Nat.clog 2 d + 4 + (x.length + n + 1 + n)
def replyCost (d j : ℕ) := Nat.clog 2 d + 2 * (natBits j).length + 4

def continuationCharge (p : ℝ≥0∞) (d : ℕ) (w : ℕ → ℝ≥0∞) :=
  p * drawClock d * 2 + (∑ j ∈ Finset.range d, (p * replyCost d j + w j)) / d

/-- Each call supplies a certificate for the deterministic transducer on its
current input. The caller may use a different bound for every possible reply. -/
inductive WordRule (M : Machine) (p : ℝ≥0∞) (fee : Word → ℝ≥0∞)
    (R : Word → ℝ≥0∞ → Prop) : Word → ℝ≥0∞ → Prop where
  | done {x y n v} (h : wordComplete M x (driverFinish y) n)
      (hv : p * finishCost x y n + fee y ≤ v) : WordRule M p fee R x v
  | ask {x tail d n v} (h : wordComplete M x (driverAsk d tail) n)
      (hd : 0 < d) (w : ℕ → ℝ≥0∞) (hnext : ∀ j < d, R (driverReply j tail) (w j))
      (hv : p * requestCost x tail d n + continuationCharge p d w ≤ v) : WordRule M p fee R x v

def WordBound (M : Machine) (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) (x : Word) (v : ℝ≥0∞) : Prop :=
  ∃ R, R x v ∧ ∀ y a, R y a → WordRule M p fee R y a

variable {M : Machine}

def AtBoundary (M : Machine) (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) (R : Word → ℝ≥0∞ → Prop)
    (c : Config (wordController M).machine) (v : ℝ≥0∞) : Prop :=
  (∃ y, c = finishedWord M y ∧ v = fee y) ∨
    ∃ tail d w, c = (wordController M).call .answer (savedWord M tail) [] d ∧ 0 < d ∧
      (∀ j < d, R (driverReply j tail) (w j)) ∧ v = continuationCharge p d w

-- uses: dispatch_path finish_path ask_path DriverPath.trans
theorem WordRule.boundary {p : ℝ≥0∞} {fee : Word → ℝ≥0∞} {R : Word → ℝ≥0∞ → Prop}
    {x : Word} {v : ℝ≥0∞} (h : WordRule M p fee R x v) :
    WithinPath (wordController M) p (AtBoundary M p fee R) (startWord M x) v := by
  cases h with
  | @done y n _ h hv =>
    exact ⟨finishedWord M y, fee y, _, (dispatch_path M _ _ n h.1 h.2).trans (finish_path M y),
      .inl ⟨y,rfl,rfl⟩, hv⟩
  | @ask tail d n _ h hd w hn hv =>
    exact ⟨_, continuationCharge p d w, _, (dispatch_path M _ _ n h.1 h.2).trans (ask_path M hd tail),
      .inr ⟨tail,d,w,rfl,hd,hn,rfl⟩, hv⟩

-- uses: WithinPath.then_path WordRule.boundary reply_path
theorem AtBoundary.step {p : ℝ≥0∞} {fee : Word → ℝ≥0∞} {R : Word → ℝ≥0∞ → Prop}
    (hr : ∀ x v, R x v → WordRule M p fee R x v)
    {c : Config (wordController M).machine} {a : ℝ≥0∞} (h : AtBoundary M p fee R c a) :
    ChargeStep (wordController M) p fee
      (WithinPath (wordController M) p (AtBoundary M p fee R)) c a := by
  rcases h with ⟨y,rfl,rfl⟩ | ⟨tail,d,w,rfl,hd,hn,rfl⟩
  · apply ChargeStep.done rfl
    change fee y.reverse.reverse ≤ fee y
    rw [List.reverse_reverse]
  · refine ChargeStep.draw hd (fun j => p * replyCost d j + w j) ?_ le_rfl
    intro j hj
    exact WithinPath.then_path _ (reply_path M hd j tail) ((hr _ _ (hn j hj)).boundary) le_rfl

-- uses: WithinPath.closed AtBoundary.step WordRule.boundary startWord_eq
theorem WordBound.machine {p : ℝ≥0∞} {fee : Word → ℝ≥0∞} {x : Word} {v : ℝ≥0∞}
    (h : WordBound M p fee x v) :
    BoundedCharge (wordController M) p fee (execute (wordController M).machine x []) v := by
  obtain ⟨R,hx,hr⟩ := h
  rw [startWord_eq]
  exact WithinPath.closed (wordController M) (fun _ _ hb => AtBoundary.step hr hb)
    (WordRule.boundary (hr _ _ hx))

-- uses: WordBound.machine BoundedCharge.time
theorem WordBound.time {x : Word} {v : ℝ≥0∞} (h : WordBound M 1 (fun _ => 0) x v) :
    MeanTime (wordController M).machine x ≤ v := by
  exact BoundedCharge.time _ (WordBound.machine h)

open Classical in
-- uses: WordBound.machine BoundedCharge.output finiteMean_complement
theorem WordBound.exact {x : Word} {E : Word → Prop} {p q : ℝ≥0∞}
    (ht : MeanTime (wordController M).machine x ≠ ⊤) (hp : p + q = 1)
    (hs : WordBound M 0 (fun y => if E y then 1 else 0) x p)
    (hn : WordBound M 0 (fun y => if ¬ E y then 1 else 0) x q) :
    Mass (wordController M).machine x E = p.toReal := by
  have hp' : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hp]; exact le_add_of_nonneg_right zero_le)
  have hq' : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hp]; exact le_add_of_nonneg_left zero_le)
  have h₁ := BoundedCharge.output (wordController M) (E := E) hp' hs.machine
  have h₂ : Mass (wordController M).machine x (fun y => ¬ E y) ≤ q.toReal := by
    apply BoundedCharge.output (wordController M) hq'
    convert hn.machine using 1
    funext y
    by_cases hy : E y <;> simp [hy]
  have he := finiteMean_complement ht E
  have hm := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_add hp' hq', ENNReal.toReal_one] at hm
  linarith

end
end SantaClaus
