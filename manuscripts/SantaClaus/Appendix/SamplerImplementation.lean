import SantaClaus.Appendix.SamplerBound
import SantaClaus.Appendix.SamplerSize

/-! From a polynomial-time deterministic word transducer to the reflected tree program. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal

variable {I : Inst}

structure ImplementsSampler (f : Word → Word) (D : RequestLaw I) : Prop where
  dims : I.m+1 ≤ (requestLawBits I D).length+1 ∧ I.n+1 ≤ (requestLawBits I D).length+1
  enter : f (requestLawBits I D) =
    (edgeStage D (initialQueue I) (fun _ => ∅) 0).bits
  edge : ∀ (e : PendingEdge I) q R T, ∀ j < rowDenominator (D.rows e.color),
      let B := rowLabel D e.color j
      f (driverReply j (edgeTail D (e :: q) R T)) =
        (edgeStage D (e.children B ++ q) (e.save R B) (T + e.earned B)).bits
  ticket : ∀ R T (g : Fin I.m) (a : Alloc I), ∀ j < (ticketOptions T g).length,
      f (driverReply j (ticketTail D R T g.val a)) =
        (ticketStage D R T (g.val+1) (Function.update a g (ticketWinner T g j))).bits

variable {M : Machine} {A b : ℕ} {f : Word → Word}

-- uses: delivered_of_run edgeReply_length ticketReply_length
theorem ImplementsSampler.controller {D : RequestLaw I} (hf : ImplementsSampler f D)
    (hr : ∀ x, Runs M x (f x) ((A : ℝ) * (x.length + 1 : ℝ)^b)) :
    SamplerController M D (fun t => callPrice (controllerFactor A b) (controllerDegree b)
      ((requestLawBits I D).length + 1) t) := by
  let L := (requestLawBits I D).length+1
  obtain ⟨hm,hn⟩ := hf.dims
  constructor
  · have he := hr (requestLawBits I D)
    rw [hf.enter] at he
    refine delivered_of_run (L := L) (t := 0) ?_ he
    change L ≤ 600*(L+0)^5
    rw [Nat.add_zero]
    have hp : 1 ≤ L := Nat.succ_pos _
    have hq := Nat.pow_le_pow_right hp (show 1 ≤ 5 by decide)
    rw [pow_one] at hq
    omega
  · intro ω t F e q R T h j hj
    have he := hr (driverReply j (edgeTail D (e :: q) R T))
    rw [hf.edge e q R T j hj] at he
    exact delivered_of_run (L := L) (t := t+1) (edgeReply_length hm hn rfl h hj) he
  · intro R T t ht g a j hj
    have he := hr (driverReply j (ticketTail D R T g.val a))
    rw [hf.ticket R T g a j hj] at he
    exact delivered_of_run (L := L) (t := t) (ticketReply_length hm hn rfl R ht g a hj) he

-- uses: ImplementsSampler.controller SamplerController.expected SamplerController.samples SamplesStopped.tree SamplesTree.reflects
theorem efficient_of_transducer (hf : ∀ I (D : RequestLaw I), ImplementsSampler f D)
    (hr : ∀ x, Runs M x (f x) ((A : ℝ) * (x.length + 1 : ℝ)^b)) :
    EfficientReflection (wordController M).machine := by
  refine ⟨samplerFactor (controllerFactor A b) (controllerDegree b),
    samplerDegree (controllerDegree b),fun I D hD => ?_⟩
  have hf' := hf I D
  have hc := hf'.controller hr
  have ht := hc.expected hD hf'.dims.1 hf'.dims.2
  have hn : MeanTime (wordController M).machine (requestLawBits I D) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) ht
  exact ⟨by simpa only [Nat.cast_add,Nat.cast_one] using ht,
    ((hc.samples hn).tree hD).reflects⟩

end
end SantaClaus
