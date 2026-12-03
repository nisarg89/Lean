import EF1FPO.StronglyPolynomial.RecordedRivals
import EF1FPO.StronglyPolynomial.ThresholdEvents
import EF1FPO.StronglyPolynomial.DecisionRowsRAM

/-! The physical strict row returns its clipped value and records the
comparison roots of the same cutoff run. -/
set_option autoImplicit false
namespace EF1FPO.StrictEvaluator

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5DecisionSystem (Primitive decisionSystem)
open V5RivalLevelsRAM (Mem Ready Safe Protected Key)
open V5RamSize (Height)

def clock (I : Instance) : ℕ := V5RivalLevelsRAM.cost I.m I.n 1 true+10*I.m+7

structure Setup {I : Instance} (d : V5DecisionAlgorithm.Input I) (q : ℚ)
    (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (m : Mem)
    (slot : Option ℕ) (old : List ℚ) (B W : ℕ) : Prop where
  packet : V5DecisionRowsRAM.Packet d q c x i m
  safe : Safe (fun z => ratBits z ≤ W) m
  gateWidth : V5CutoffRAM.width B I.m 1 ≤ W
  weightWidth : ∀ g, ratBits (I.v i g) ≤ B
  scaleWidth : ratBits (d.rho i*q) ≤ B
  query : m.data 23 = q
  zero : m.index 26 = 0
  mode : V5ParametricBracketRAM.Slot V5CutoffRAM.Trace.recorder.bracket m slot
  save : RecordedRivals.External m slot old
  capture : Protected m (m.index 690)
  captureFar : 64 ≤ m.index 690
  rootsWidth : ∀ v, Ready false m v → ∀ j < I.m,
    0 < V5CutoffRAM.Trace.totalScore 2 v j → ratBits (q / V5CutoffRAM.Trace.totalScore 2 v j) ≤ W
  floor : V5RivalLevelsRAM.floor m ≤ V5CutoffRAM.ReadKey m 52 54
  separated : ∀ k < I.m*I.n, V5RivalLevelsRAM.flag m k →
     V5RivalLevelsRAM.floor m < V5RivalLevelsRAM.leaf false m k

def masses (v : Mem) (j : ℕ) : ℚ :=
  V5CutoffRAM.total 2 v (V5CutoffRAM.key 2 v j) (v.index 50)

theorem run {I : Instance} (d : V5DecisionAlgorithm.Input I) (f : V5Localize.Factors I)
    (q : ℚ) (c : Primitive I → ℚ) (x : I.Agent → ℚ) (i : I.Agent) (m : Mem)
    (slot : Option ℕ) (old : List ℚ) (B W : ℕ)
    (hd : d.Matches f) (pos : 0 < q) (s : Setup d q c x i m slot old B W) :
    ∃ v t, RecordedRivals.fragment.Run (fun z => ratBits z ≤ W) m (clock I) t ∧
      Ready false m v ∧ t.data 0 = (decisionSystem f (q : ℝ)).eval c x i ∧
      RecordedRivals.Keep m t ∧
      RecordedRivals.External t slot (old ++ ThresholdEvents.roots (d.rho i) (masses v) I.m) := by
  have rho : 0 < d.rho i := Rat.cast_pos.mp (by rw [hd.1 i]; exact f.rho_pos i)
  have weight (j : ℕ) (hj : j < m.index 50) :
      0 ≤ V5CutoffRAM.weight 2 m j ∧ ratBits (V5CutoffRAM.weight 2 m j) ≤ B := by
    rw [s.packet.goods] at hj
    rw [show V5CutoffRAM.weight 2 m j = I.v i ⟨j,hj⟩ from s.packet.weight ⟨j,hj⟩]
    exact ⟨I.nonneg i _,s.weightWidth _⟩
  have arith : V5RivalLevelsRAM.Operands (fun z => ratBits z ≤ W) true m := by
    apply V5RivalLevelsRAM.operands_of_width m true B W
    · simpa only [s.packet.goods,s.packet.exponent] using s.gateWidth
    · exact weight
    · simpa only [s.packet.scale] using s.scaleWidth
  have scale : 0 ≤ m.data 50 := s.packet.scale ▸ (mul_pos rho pos).le
  have sep : ∀ k < m.index 50*m.index 62, V5RivalLevelsRAM.flag m k →
      V5RivalLevelsRAM.floor m < V5RivalLevelsRAM.leaf false m k := by
    simpa only [s.packet.goods,s.packet.rivals] using s.separated
  have rootBound : ∀ v, Ready false m v → ∀ j < m.index 50,
      0 < V5CutoffRAM.Trace.totalScore 2 v j →
      ratBits (q / V5CutoffRAM.Trace.totalScore 2 v j) ≤ W := by
    simpa only [s.packet.goods] using s.rootsWidth
  obtain ⟨v,t,run,ready,value,frame,recorded⟩ := RecordedRivals.run m q slot old W s.packet.layout
    s.safe arith scale (fun j hj => (weight j hj).1) s.floor sep s.query s.zero s.mode s.save s.capture s.captureFar rootBound
  have pScale : Protected m 50 := by
    refine ⟨.inr (by decide),?_,?_⟩ <;> intro g hg <;>
      have h := s.packet.layout.values g hg <;> have k := s.packet.layout.marks g hg <;> omega
  have vScale : v.data 50 = d.rho i*q := (ready.frame.1 50 pScale).trans s.packet.scale
  have events := ThresholdEvents.history 2 v q (d.rho i) (masses v) I.m pos rho vScale (by intro j _; rfl)
  have val := value.trans (V5DecisionRowsRAM.packet_agreement s.packet hd pos.le)
  have key : V5CutoffRAM.ReadKey t 0 2 = toLex (V5DecisionAlgorithm.row d q c x i,0) :=
    WithBot.coe_inj.mp (WithTop.coe_inj.mp val)
  have out : t.data 0 = (decisionSystem f (q : ℝ)).eval c x i := by
    exact (congrArg (fun k : Key => (ofLex k).1) key).trans
      (V5DecisionAlgorithm.row_correct hd q pos.le c x i)
  exact ⟨v,t,by simpa only [clock,s.packet.goods,s.packet.rivals,s.packet.exponent] using run,
    ready,out,frame,by simpa only [s.packet.goods,events] using recorded⟩

end EF1FPO.StrictEvaluator
