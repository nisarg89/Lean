import Algorithms.SC.DriverBound
import SantaClaus.Appendix.QueueLaw
import SantaClaus.Appendix.Cylinder
import SantaClaus.Appendix.TicketDraw

/-! Messages and exact transducer obligations for the reflected tree sampler. -/
namespace SantaClaus
noncomputable section
open scoped ENNReal
open Classical

inductive SamplerMessage where
  | finish (y : Word)
  | ask (d : ℕ) (tail : Word)

def SamplerMessage.bits : SamplerMessage → Word
  | .finish y => driverFinish y
  | .ask d tail => driverAsk d tail

def SamplerMessage.options : SamplerMessage → ℕ
  | .finish _ => 1
  | .ask d _ => d

def SamplerMessage.cost (x : Word) (n j : ℕ) : SamplerMessage → ℕ
  | .finish y => finishCost x y n
  | .ask d tail => requestCost x tail d n + drawClock d * 2 + replyCost d j

def Delivered (M : Machine) (x : Word) (v : ℝ≥0∞) (m : SamplerMessage) : Prop :=
  ∃ n, wordComplete M x m.bits n ∧ ∀ j < m.options, (m.cost x n j : ℝ≥0∞) ≤ v

variable {I : Inst}

def pendingWord (e : PendingEdge I) : Word :=
  pack [natBits e.color.val, natBits (e.first.elim 0 fun i => i.val + 1), bundleBits e.live]

def rootsWord (R : Requested I) := tab fun i => bundleBits (R i)
def countsWord (T : TicketTable I) := tab fun g => tab fun i => List.replicate (T g i) true

def edgeTail (D : RequestLaw I) (q : List (PendingEdge I)) (R : Requested I) (T : TicketTable I) :=
  pack [requestLawBits I D,pack (q.map pendingWord),rootsWord R,countsWord T]

def ticketTail (D : RequestLaw I) (R : Requested I) (T : TicketTable I) (k : ℕ) (a : Alloc I) :=
  pack [requestLawBits I D,[],rootsWord R,countsWord T,natBits k,out I a]

def ticketStage (D : RequestLaw I) (R : Requested I) (T : TicketTable I) (k : ℕ) (a : Alloc I) :
    SamplerMessage :=
  if hk : k < I.m then .ask (ticketOptions T ⟨k,hk⟩).length (ticketTail D R T k a)
  else .finish (sampledWord R a)

def edgeStage (D : RequestLaw I) (q : List (PendingEdge I)) (R : Requested I) (T : TicketTable I) :
    SamplerMessage :=
  match q with
  | [] => ticketStage D R T 0 (fun _ => none)
  | e :: q => .ask (rowDenominator (D.rows e.color)) (edgeTail D (e :: q) R T)

structure SamplerController (M : Machine) (D : RequestLaw I) (W : ℕ → ℝ≥0∞) : Prop where
  enter : Delivered M (requestLawBits I D) (W 0)
    (edgeStage D (initialQueue I) (fun _ => ∅) 0)
  edge : ∀ {ω t F e q R T}, Explored ω t F (e :: q) R T →
    ∀ j < rowDenominator (D.rows e.color),
      let B := rowLabel D e.color j
      Delivered M (driverReply j (edgeTail D (e :: q) R T)) (W (t+1))
        (edgeStage D (e.children B ++ q) (e.save R B) (T + e.earned B))
  ticket : ∀ {R T t}, (∀ g i, T g i ≤ t) → ∀ (g : Fin I.m) (a : Alloc I),
    ∀ j < (ticketOptions T g).length,
      Delivered M (driverReply j (ticketTail D R T g.val a)) (W t)
        (ticketStage D R T (g.val+1) (Function.update a g (ticketWinner T g j)))

theorem average_add_const (a : ℝ≥0∞) (w : ℕ → ℝ≥0∞) {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ Finset.range d, (a + w j)) / d = a + (∑ j ∈ Finset.range d, w j) / d := by
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,mul_add,← mul_assoc,
    ENNReal.inv_mul_cancel hd' (ENNReal.natCast_ne_top _),one_mul]

variable {M : Machine} {p : ℝ≥0∞} {fee : Word → ℝ≥0∞} {A : Word → ℝ≥0∞ → Prop}
  {x y tail : Word} {a v : ℝ≥0∞}

theorem Delivered.finish (h : Delivered M x a (.finish y)) (hv : p * a + fee y ≤ v) :
    WordRule M p fee A x v := by
  obtain ⟨n,hn,hc⟩ := h
  exact .done hn ((add_le_add_left (mul_le_mul_right (hc 0 Nat.zero_lt_one) p) _).trans hv)

-- uses: average_add_const
theorem Delivered.ask {d : ℕ} (h : Delivered M x a (.ask d tail)) (hd : 0 < d)
    (w : ℕ → ℝ≥0∞) (hw : ∀ j < d, A (driverReply j tail) (w j))
    (hv : p * a + (∑ j ∈ Finset.range d, w j) / d ≤ v) :
    WordRule M p fee A x v := by
  obtain ⟨n,hn,hc⟩ := h
  refine WordRule.ask hn hd w hw (le_trans ?_ hv)
  rw [continuationCharge,← add_assoc,← average_add_const _ _ hd,← average_add_const (p*a) w hd,
    ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro j hj
  have hl := mul_le_mul_right (hc j (Finset.mem_range.mp hj)) p
  simp only [SamplerMessage.cost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,← mul_assoc] at hl
  simpa [add_assoc] using add_le_add_left hl (w j)

end
end SantaClaus
