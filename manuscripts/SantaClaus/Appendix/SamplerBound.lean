import SantaClaus.Appendix.SamplerProtocol
import SantaClaus.Appendix.SamplerCost

/-! The adaptive execution law and polynomial expected number of stack transitions. -/
namespace SantaClaus
noncomputable section
open MeasureTheory Classical
open scoped ENNReal

variable {I : Inst} {C k L : ℕ} {M : Machine} {D : RequestLaw I}

def edgeBudget (C k L : ℕ) (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) (t : ℕ) (ω : Labeling I) :=
  p * remainingPrice C k L t ω + stoppedFee ω fee

def ticketBudget (C k L : ℕ) (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) (t : ℕ) (R : Requested I)
    (T : TicketTable I) (b : ℕ) (a : Alloc I) :=
  p * callPrice C k L t * (I.m + 1 - b : ℕ) +
    lotteryFee T a b (fun z => fee (sampledWord R z))

/-- A word awaiting the next call is paired with an observed cylinder, or with
the actual completed tally while revealing the remaining lottery choices. -/
inductive SamplerState (M : Machine) (D : RequestLaw I) (C k L : ℕ)
    (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) : Word → ℝ≥0∞ → Prop where
  | edge {ω t F q R T x v} (h : Explored ω t F q R T) (hp : edgeMeasure D (observed F ω) ≠ 0)
      (hx : Delivered M x (callPrice C k L t) (edgeStage D q R T))
      (hv : conditioned D F ω (edgeBudget C k L p fee t) ≤ v) :
      SamplerState M D C k L p fee x v
  | ticket {R T b a} {t : ℕ} {x v} (he : ∀ g i, T g i ≤ t) (hb : b ≤ I.m)
      (hx : Delivered M x (callPrice C k L t) (ticketStage D R T b a))
      (hv : ticketBudget C k L p fee t R T b a ≤ v) : SamplerState M D C k L p fee x v

variable {p : ℝ≥0∞} {fee : Word → ℝ≥0∞} {x : Word} {v : ℝ≥0∞}

-- uses: average_add_const lotteryFee_step
theorem ticketBudget_step (t : ℕ) (R : Requested I) (T : TicketTable I) (g : Fin I.m) (a : Alloc I) :
    let d := (ticketOptions T g).length
    p * callPrice C k L t + (∑ j ∈ Finset.range d, ticketBudget C k L p fee t R T (g.val+1)
      (Function.update a g (ticketWinner T g j))) / d = ticketBudget C k L p fee t R T g.val a := by
  have hd : 0 < (ticketOptions T g).length := by simp [ticketOptions]
  have he : I.m + 1 - g.val = I.m + 1 - (g.val + 1) + 1 := by omega
  dsimp only [ticketBudget]
  rw [average_add_const _ _ hd,lotteryFee_step T a g,he,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  ac_rfl

-- uses: remainingPrice_query conditioned_step Explored.local Explored.limit mem_observed
theorem edgeBudget_step {ω t F e q R T} (h : Explored ω t F (e :: q) R T)
    (hp : edgeMeasure D (observed F ω) ≠ 0) :
    p * callPrice C k L t + conditioned D F ω (edgeBudget C k L p fee (t+1)) ≤
      conditioned D F ω (edgeBudget C k L p fee t) := by
  apply conditioned_step D F ω hp
  refine ae_of_all _ (fun η hη => ?_)
  have hl := (h.local ((mem_observed F ω).mp hη)).limit
  have ht : (t:ℝ≥0∞)+1 ≤ queryLimit η := by
    rw [← Nat.cast_one (R := ℝ≥0∞),← Nat.cast_add]
    exact (Nat.cast_le.mpr (by simp)).trans hl
  rw [edgeBudget,edgeBudget,← add_assoc,← mul_add]
  exact add_le_add_left (mul_le_mul_right (remainingPrice_query C k L ht) p) _

-- uses: remainingPrice_ticket conditioned_step conditioned_constant Explored.local Explored.limit Explored.result mem_observed
theorem edgeBudget_final {ω t F R T} (h : Explored ω t F [] R T)
    (hp : edgeMeasure D (observed F ω) ≠ 0) :
    ticketBudget C k L p fee t R T 0 (fun _ => none) ≤
      conditioned D F ω (edgeBudget C k L p fee t) := by
  have hr : conditioned D F ω (fun η => stoppedFee η fee) =
      lotteryFee T (fun _ => none) 0 (fun z => fee (sampledWord R z)) := by
    apply conditioned_constant D F ω hp
    refine ae_of_all _ (fun η hη => ?_)
    obtain ⟨hr,ht⟩ := (h.local ((mem_observed F ω).mp hη)).result
    rw [hr,ht]
    rfl
  rw [ticketBudget,← hr,Nat.sub_zero,Nat.cast_add,Nat.cast_one,mul_assoc]
  apply conditioned_step D F ω hp
  refine ae_of_all _ (fun η hη => ?_)
  have hl := (h.local ((mem_observed F ω).mp hη)).limit
  have ht : (t : ℝ≥0∞) ≤ queryLimit η := by simpa using hl
  exact add_le_add_left (mul_le_mul_right (remainingPrice_ticket C k L ht) p) _

-- uses: Explored.fresh observed_insert observed_next rowLabel_pos Explored.local mem_observed
theorem Explored.extend {ω t F e q R T} (h : Explored ω t F (e :: q) R T)
    (hp : edgeMeasure D (observed F ω) ≠ 0) {j : ℕ} (hj : j < rowDenominator (D.rows e.color)) :
    let B := rowLabel D e.color j
    let η := Function.update ω e.coord B
    edgeMeasure D (observed (insert e.coord F) η) ≠ 0 ∧
    Explored η (t+1) (insert e.coord F) (e.children B ++ q)
      (e.save R B) (T + e.earned B) := by
  let B := rowLabel D e.color j
  let η := Function.update ω e.coord B
  have he := h.fresh
  have ho := (observed_next F ω he B η).mp ((mem_observed _ _).mpr (Set.eqOn_refl ..))
  refine ⟨?_,?_⟩
  · rw [observed_insert D F ω he]
    exact mul_ne_zero hp (rowLabel_pos D e.color hj)
  · have hn := (h.local ((mem_observed F ω).mp ho.1)).next
    rw [ho.2] at hn
    exact hn

variable (hc : SamplerController M D (fun t => callPrice C k L t))
include hc

-- uses: Delivered.finish Delivered.ask ticketBudget_step lotteryFee_final
theorem SamplerController.ticketRule {R T b a} {t : ℕ} (he : ∀ g i, T g i ≤ t) (hb : b ≤ I.m)
    (hx : Delivered M x (callPrice C k L t) (ticketStage D R T b a))
    (hv : ticketBudget C k L p fee t R T b a ≤ v) :
    WordRule M p fee (SamplerState M D C k L p fee) x v := by
  rcases hb.eq_or_lt with rfl | hlt
  · rw [ticketStage,dite_eq_right (lt_irrefl _)] at hx
    apply hx.finish
    simpa [ticketBudget,lotteryFee_final] using hv
  · let g : Fin I.m := ⟨b,hlt⟩
    rw [ticketStage,dite_eq_left hlt] at hx
    apply hx.ask (by simp [ticketOptions])
      (fun j => ticketBudget C k L p fee t R T (b+1) (Function.update a g (ticketWinner T g j)))
    · intro j hj
      exact .ticket he hlt (hc.ticket he g a j hj) le_rfl
    · exact (ticketBudget_step (C := C) (k := k) (L := L) (p := p) (fee := fee)
        t R T g a).le.trans hv

-- uses: Delivered.ask Explored.extend Explored.fresh conditioned_draw edgeBudget_step rowDenominator_spec
theorem SamplerController.edgeRule {ω t F e q R T} (h : Explored ω t F (e :: q) R T)
    (hp : edgeMeasure D (observed F ω) ≠ 0)
    (hx : Delivered M x (callPrice C k L t) (edgeStage D (e :: q) R T))
    (hv : conditioned D F ω (edgeBudget C k L p fee t) ≤ v) :
    WordRule M p fee (SamplerState M D C k L p fee) x v := by
  let f := edgeBudget (I := I) C k L p fee (t+1)
  let w := fun j => conditioned D (insert e.coord F)
    (Function.update ω e.coord (rowLabel D e.color j)) f
  rw [edgeStage] at hx
  apply hx.ask (rowDenominator_spec _).1 w
  · intro j hj
    obtain ⟨hp',h'⟩ := h.extend hp hj
    exact .edge h' hp' (hc.edge h j hj) le_rfl
  · have hw : (∑ j ∈ Finset.range (rowDenominator (D.rows e.color)), w j) /
        rowDenominator (D.rows e.color) = conditioned D F ω f :=
      conditioned_draw D F ω h.fresh hp f
    rw [hw]
    exact (edgeBudget_step h hp).trans hv

-- uses: SamplerController.ticketRule SamplerController.edgeRule Explored.entries edgeBudget_final
theorem SamplerController.step (h : SamplerState M D C k L p fee x v) :
    WordRule M p fee (SamplerState M D C k L p fee) x v := by
  cases h with
  | @edge ω t F q R T x v h hp hx hv =>
    cases q with
    | nil =>
      rw [edgeStage] at hx
      exact hc.ticketRule h.entries (Nat.zero_le _) hx ((edgeBudget_final h hp).trans hv)
    | cons e q => exact hc.edgeRule h hp hx hv
  | ticket he hb hx hv => exact hc.ticketRule he hb hx hv

-- uses: SamplerController.step conditioned_empty
theorem SamplerController.wordBound (p : ℝ≥0∞) (fee : Word → ℝ≥0∞) :
    WordBound M p fee (requestLawBits I D)
      (∫⁻ ω, edgeBudget C k L p fee 0 ω ∂edgeMeasure D) := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  let ω : Labeling I := fun _ => ∅
  refine ⟨SamplerState M D C k L p fee,?_,fun _ _ h => hc.step h⟩
  refine .edge (ω := ω) .root ?_ hc.enter (conditioned_empty D ω _).le
  simp [observed]

-- uses: SamplerController.wordBound WordBound.time remainingPrice_bound
theorem SamplerController.expected (hD : D.fits) (hm : I.m+1 ≤ L) (hn : I.n+1 ≤ L) :
    MeanTime (wordController M).machine (requestLawBits I D) ≤
      (samplerFactor C k : ℝ≥0∞) * (L : ℝ≥0∞)^(samplerDegree k) := by
  have he : edgeBudget (I := I) C k L 1 (fun _ => 0) 0 = remainingPrice C k L 0 := by
    funext ω
    simp [edgeBudget,stoppedFee,lotteryFee]
  have hm' := (hc.wordBound 1 (fun _ => 0)).time
  rw [he] at hm'
  exact hm'.trans (remainingPrice_bound C k L D hD hm hn)

-- uses: SamplerController.wordBound WordBound.machine BoundedCharge.output
theorem SamplerController.upper (E : Word → Prop)
    (hb : (∫⁻ ω, stoppedFee ω (fun w => if E w then 1 else 0) ∂edgeMeasure D) ≠ ⊤) :
    Mass (wordController M).machine (requestLawBits I D) E ≤
      (∫⁻ ω, stoppedFee ω (fun w => if E w then 1 else 0) ∂edgeMeasure D).toReal := by
  apply BoundedCharge.output (wordController M) hb
  have h := (hc.wordBound 0 (fun w => if E w then 1 else 0)).machine
  simpa only [edgeBudget,zero_mul,zero_add] using h

-- uses: SamplerController.upper finiteMean_complement lotteryFee_sum
theorem SamplerController.output (ht : MeanTime (wordController M).machine (requestLawBits I D) ≠ ⊤)
    (E : Word → Prop) :
    Mass (wordController M).machine (requestLawBits I D) E =
      (∫⁻ ω, stoppedFee ω (fun w => if E w then 1 else 0) ∂edgeMeasure D).toReal := by
  have hμ : IsProbabilityMeasure (edgeMeasure D) := by unfold edgeMeasure; infer_instance
  let f := fun (P : Word → Prop) (w : Word) => if P w then (1 : ℝ≥0∞) else 0
  let F := fun (P : Word → Prop) (ω : Labeling I) => stoppedFee ω (f P)
  let Z := fun P => ∫⁻ ω, F P ω ∂edgeMeasure D
  let N := fun w => ¬ E w
  have he (ω : Labeling I) : F E ω + F N ω = 1 := by
    unfold F stoppedFee
    apply lotteryFee_sum
    intro a
    by_cases h : E (sampledWord (rootRequests I ω) a) <;> simp [f,N,h]
  have hz : Z E + Z N ≤ 1 := by
    refine (le_lintegral_add (μ := edgeMeasure D) (F E) (F N)).trans ?_
    simp_rw [he]
    simp
  have ha : Z E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_add_of_nonneg_right zero_le).trans hz)
  have hb : Z N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((le_add_of_nonneg_left zero_le).trans hz)
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hz
  rw [ENNReal.toReal_add ha hb,ENNReal.toReal_one] at hr
  have hu := hc.upper E ha
  have hv := hc.upper N hb
  have hm := finiteMean_complement ht E
  change Mass _ _ E ≤ (Z E).toReal at hu
  change Mass _ _ N ≤ (Z N).toReal at hv
  change Mass _ _ E + Mass _ _ N = 1 at hm
  change Mass _ _ E = (Z E).toReal
  linarith

-- uses: SamplerController.output stoppedFee_event
theorem SamplerController.samples (ht : MeanTime (wordController M).machine (requestLawBits I D) ≠ ⊤) :
    SamplesStopped (wordController M).machine I D := by
  intro P
  change Mass (wordController M).machine (requestLawBits I D) (sampledEvent P) = _
  rw [hc.output ht]
  simp_rw [stoppedFee_event]

end
end SantaClaus
