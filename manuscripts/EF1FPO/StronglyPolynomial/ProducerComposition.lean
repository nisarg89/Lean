import EF1FPO.StronglyPolynomial.Preparation
import EF1FPO.StronglyPolynomial.PublicAssembly
import EF1FPO.StronglyPolynomial.RamSize

/-! Conditional composition of the four native stages before public owner compaction. -/

set_option autoImplicit false

namespace EF1FPO.V5ProducerComposition

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape

abbrev Table := V5PublicAssembly.Table
abbrev OwnerLayout := V5OwnerOutputRAM.Layout
abbrev Width {n m : ℕ} (Q : Polynomial ℕ) (a b : Table n m) : ℕ :=
  V5PublicAssembly.scalarWidth Q a b
abbrev Safe (W : ℕ) (s : Memory ℚ) : Prop := s.AllData (fun q => RAM.ratBits q ≤ W)

structure Stage where
  code : Fragment
  coefficient : ℕ
  degree : ℕ
  scalar : Polynomial ℕ
  fixedAccess : code.FixedAccess

instance (S : Stage) : S.code.FixedAccess := S.fixedAccess

def Stage.Run (S : Stage) (W n m : ℕ) (s t : Memory ℚ) : Prop :=
  S.code.Run (fun q => RAM.ratBits q ≤ W) s (RAM.polyBound S.coefficient S.degree (n + m)) t

/-- The pending native stages may choose their own representations, but the same
    relation connects the output and input at each stage boundary. -/
structure Representation where
  scaledCell : ℕ → ℕ → ℕ → ℕ
  scaledAux : Instance → Memory ℚ → Prop
  prepared : {I : Instance} → Preparation I true → Memory ℚ → Prop
  weighted : {I : Instance} → (P : Preparation I true) → (P.prepared.Agent → ℚ) → Memory ℚ → Prop

def IntegralAt (R : Representation) (I : Instance) (s : Memory ℚ) : Prop :=
  R.scaledAux I s ∧ ∀ i g, s.data (R.scaledCell I.m i.val g.val) = I.v i g

def ScaleSound (R : Representation) (scale : Stage) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g) (W : ℕ),
    Width scale.scalar a b ≤ W →
    let s := V5RamBridge.initial n m (V5RamBridge.input a b)
    Safe W s → ∃ t, scale.Run W n m s t ∧ IntegralAt R (V5Preparation.integral hn a b) t

def PrepareSound (R : Representation) (prepare : Stage) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g)
    (W : ℕ) (s : Memory ℚ),
    Width prepare.scalar a b ≤ W → Safe W s → IntegralAt R (V5Preparation.integral hn a b) s →
    ∃ (t : Memory ℚ) (P : Preparation (V5Preparation.integral hn a b) true),
      prepare.Run W n m s t ∧ P.IsPreparation ∧ R.prepared P t

def WeightSound (R : Representation) (weight : Stage) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g)
    (W : ℕ) (s : Memory ℚ) (P : Preparation (V5Preparation.integral hn a b) true),
    Width weight.scalar a b ≤ W → Safe W s → P.IsPreparation → R.prepared P s →
    ∃ (t : Memory ℚ) (q : P.prepared.Agent → ℚ),
      weight.Run W n m s t ∧
      P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ)) ∧ R.weighted P q t

/-- Native rounding needs to certify its decoded allocations, not raw EF1/fPO.
    The prepared allocation has the verified rounding bands and support; the
    original owner window decodes to its standard recovery. -/
def RoundSound (R : Representation) (finish : Stage) (L : OwnerLayout) (stride : ℕ) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (a b : Table n m) (_hb : ∀ i g, 0 < b i g)
    (W : ℕ) (s : Memory ℚ) (P : Preparation (V5Preparation.integral hn a b) true)
    (q : P.prepared.Agent → ℚ),
    Width finish.scalar a b ≤ W → Safe W s → P.IsPreparation →
    P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ)) → R.weighted P q s →
    ∃ (t : Memory ℚ) (A : P.prepared.Allocation) (B : (V5Preparation.integral hn a b).Allocation),
      finish.Run W n m s t ∧ P.prepared.IsSupported (fun i => (q i : ℝ)) A ∧
      P.prepared.Bands (fun i => (q i : ℝ)) A 1 ∧ P.IsRecoveredAllocation A B ∧
      t.index L.dim = m ∧ m ≤ t.index L.base ∧ V5OwnerOutputRAM.buffered L stride t B

def pipeline (scale prepare weight finish : Stage) : Fragment :=
  ((scale.code.seq prepare.code).seq weight.code).seq finish.code

def coefficient (scale prepare weight finish : Stage) : ℕ :=
  scale.coefficient + prepare.coefficient + weight.coefficient + finish.coefficient

def degree (scale prepare weight finish : Stage) : ℕ :=
  max (max (max scale.degree prepare.degree) weight.degree) finish.degree

noncomputable def envelope (scale prepare weight finish : Stage) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C 3 + scale.scalar + prepare.scalar + weight.scalar + finish.scalar


instance (scale prepare weight finish : Stage) : (pipeline scale prepare weight finish).FixedAccess := by
  unfold pipeline
  infer_instance

theorem integralAt_of_rowProducts {n m : ℕ} (hn : 0 < n) (a b : Table n m)
    (hb : ∀ i g, 0 < b i g) (R : Representation) (s : Memory ℚ)
    (haux : R.scaledAux (V5Preparation.integral hn a b) s)
    (hvalues : ∀ i : Fin n, ∀ g : Fin m, s.data (R.scaledCell m i.val g.val) =
      (V5Preparation.rowDen b i : ℚ) * (V5Preparation.input hn a b).v i g) :
    IntegralAt R (V5Preparation.integral hn a b) s :=
  ⟨haux, fun i g => (hvalues i g).trans (V5Preparation.integral_eq hb i g).symm⟩

private theorem recovered_unique {I : Instance} {mode : Bool} (P : Preparation I mode)
    (hP : P.IsPreparation) (A : P.prepared.Allocation) (B B' : I.Allocation)
    (hB : P.IsRecoveredAllocation A B) (hB' : P.IsRecoveredAllocation A B') : B = B' := by
  funext g
  by_cases hg : ∃ k, P.keptGood k = g
  · obtain ⟨k, rfl⟩ := hg
    exact (hB.1 k).trans (hB'.1 k).symm
  · have hz (i : I.Agent) : I.v i g = 0 :=
      le_antisymm (le_of_not_gt (fun hi => hg ((hP.2.1 g).mpr ⟨i, hi⟩))) (I.nonneg i g)
    exact (hB.2 g hz).trans (hB'.2 g hz).symm

/-- Fairness is established here by checked preparation recovery, rather than
    promised by a native fragment. Uniqueness identifies the actual window's owners. -/
theorem recovered_fair {n m : ℕ} (hn : 0 < n) (a b : Table n m) (hb : ∀ i g, 0 < b i g)
    (P : Preparation (V5Preparation.integral hn a b) true) (hP : P.IsPreparation)
    (q : P.prepared.Agent → ℚ) (A : P.prepared.Allocation)
    (B : (V5Preparation.integral hn a b).Allocation)
    (hq : P.prepared.IsGreatestFeasible P.prepared.cap (fun i => (q i : ℝ)))
    (hs : P.prepared.IsSupported (fun i => (q i : ℝ)) A)
    (hbds : P.prepared.Bands (fun i => (q i : ℝ)) A 1) (hB : P.IsRecoveredAllocation A B) :
    (V5Preparation.input hn a b).IsEF1 B ∧ (V5Preparation.input hn a b).IsFPO B := by
  have hpos : P.prepared.Positive (fun i => (q i : ℝ)) := hq.1.1
  have hfair := P.prepared.ef1_of_bands _ A 1 hpos hs hbds
  obtain ⟨B', _, hB', hef1, hfpo, _, _⟩ := V5Preparation.recover P hb hP A hfair _ hpos hs
  have he := recovered_unique P hP A B B' hB hB'
  exact he.symm ▸ ⟨hef1, hfpo⟩

private theorem initial_safe {n m : ℕ} (a b : Table n m) {W : ℕ}
    (hzero : 3 ≤ W) (hinput : RAM.totalBits (V5RamBridge.input a b) ≤ W) :
    Safe W (V5RamBridge.initial n m (V5RamBridge.input a b)) := by
  have hraw := V5RamBridge.initial_scalarBound n m (V5RamBridge.input a b) hzero hinput
  intro j
  by_cases h : j % 2 = 0
  · rw [show j = 2 * (j / 2) by omega, V5RamBridge.initial, Odd.data_even]
    change RAM.ratBits (0 : ℚ) ≤ W
    exact (show RAM.ratBits (0 : ℚ) = 3 by decide).le.trans hzero
  · have hj : j = Odd.slot (j / 2) := by unfold Odd.slot; omega
    rw [hj, V5RamBridge.initial, Odd.data_slot]
    exact hraw (j / 2)

private theorem envelope_domination {n m : ℕ} (a b : Table n m)
    (scale prepare weight finish : Stage) :
    let W := Width (envelope scale prepare weight finish) a b
    3 ≤ W ∧ RAM.totalBits (V5RamBridge.input a b) ≤ W ∧
    Width scale.scalar a b ≤ W ∧ Width prepare.scalar a b ≤ W ∧
    Width weight.scalar a b ≤ W ∧ Width finish.scalar a b ≤ W := by
  simp only [Width, V5PublicAssembly.scalarWidth, envelope, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

theorem pipeline_run (scale prepare weight finish : Stage) (W n m : ℕ)
    (s₀ s₁ s₂ s₃ s₄ : Memory ℚ)
    (hs : scale.Run W n m s₀ s₁) (hp : prepare.Run W n m s₁ s₂)
    (hw : weight.Run W n m s₂ s₃) (hf : finish.Run W n m s₃ s₄) :
    (pipeline scale prepare weight finish).Run (fun q => RAM.ratBits q ≤ W) s₀
      (RAM.polyBound (coefficient scale prepare weight finish) (degree scale prepare weight finish)
        (n + m)) s₄ := by
  let x := n + m
  let c₁ := scale.coefficient + prepare.coefficient
  let e₁ := max scale.degree prepare.degree
  have r₁ := (Fragment.Run.seq hs hp).mono
    (V5RamSize.polyBound_add_le scale.coefficient prepare.coefficient scale.degree prepare.degree x)
  have r₂ := (r₁.seq hw).mono (V5RamSize.polyBound_add_le c₁ weight.coefficient e₁ weight.degree x)
  have r₃ := (r₂.seq hf).mono (V5RamSize.polyBound_add_le (c₁ + weight.coefficient)
    finish.coefficient (max e₁ weight.degree) finish.degree x)
  exact r₃

/-- Compose the actual native fragments under one dimension clock and one scalar
    envelope; no stage is responsible for the public trace or fairness theorem. -/
theorem producer_of_stages (R : Representation) (scale prepare weight finish : Stage)
    (L : OwnerLayout) (stride : ℕ) (hscale : ScaleSound R scale) (hprepare : PrepareSound R prepare)
    (hweight : WeightSound R weight) (hfinish : RoundSound R finish L stride) :
    V5PublicAssembly.ProducerSound (pipeline scale prepare weight finish)
      (coefficient scale prepare weight finish) (degree scale prepare weight finish)
      (envelope scale prepare weight finish) L stride := by
  intro n m hn a b hb
  let W := Width (envelope scale prepare weight finish) a b
  obtain ⟨hz, hin, hWs, hWp, hWw, hWf⟩ := envelope_domination a b scale prepare weight finish
  obtain ⟨s₁, r₁, hrows⟩ := hscale n m hn a b hb W hWs (initial_safe a b hz hin)
  obtain ⟨s₂, P, r₂, hP, hpre⟩ := hprepare n m hn a b hb W s₁ hWp
    (Fragment.Run.safe_end r₁) hrows
  obtain ⟨s₃, q, r₃, hq, hweighted⟩ := hweight n m hn a b hb W s₂ P hWw
    (Fragment.Run.safe_end r₂) hP hpre
  obtain ⟨s₄, A, B, r₄, hs, hbds, hB, hdim, hseparate, hbuffer⟩ :=
    hfinish n m hn a b hb W s₃ P q hWf (Fragment.Run.safe_end r₃) hP hq hweighted
  obtain ⟨hef1, hfpo⟩ := recovered_fair hn a b hb P hP q A B hq hs hbds hB
  exact ⟨s₄, B, pipeline_run scale prepare weight finish W n m _ s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄,
    hdim, hseparate, hbuffer, hef1, hfpo⟩

end EF1FPO.V5ProducerComposition
