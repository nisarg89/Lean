import EF1FPO.StronglyPolynomial.StrictFloor
import EF1FPO.StronglyPolynomial.ValuationScale
import EF1FPO.StronglyPolynomial.StrictGains

/-! Runtime primitive factor order is floor, ceiling, then row-major
own, rival, good. Reuse the one-power gain runner on the rho-scaled matrix. -/
set_option autoImplicit false
namespace EF1FPO.FactorLoader

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def gainHeaders (grid : Bool) : List Boot.AddressOp :=
  [.copy 8 552, .copy 6 554, .copy 11 (if grid then 556 else 682),
    if grid then .incr 43 552 else .set 43 1]

def gainHeaderBlock (grid : Bool) : Block := Boot.program (gainHeaders grid)

def strict : Fragment := .seq (ValuationScale.fragment 682) <|
  .seq StrictFloor.fragment <| .seq (.ofBlock (gainHeaderBlock false)) (V5GridGainsRAM.fragment 694)

structure StrictSetup (I : Instance) (d : V5DecisionAlgorithm.Input I) (m : Mem) : Prop where
  layout : ValuationScale.Layout 682 m I.n I.m
  phi : m.data (m.index 560) = d.phi
  phiBeforeScale : 32 ≤ m.index 560 ∧ m.index 560 < m.index 682
  values : ∀ (i : I.Agent) (g : I.Good), m.data (m.index 556+i.val*I.m+g.val) = I.v i g
  rho : ∀ i : I.Agent, m.data (m.index 558+i.val) = d.rho i
  factorBase : 32 ≤ m.index 610
  gainBase : m.index 694 = m.index 610+2
  factorsBeforeScale : m.index 610+2+I.n*I.n*I.m ≤ m.index 682

def strictClock (n e : ℕ) : ℕ :=
  ValuationScale.clock n e + (16*n+20) + 4 + V5GridGainsRAM.costAt n e 0

instance : strict.FixedAccess := by unfold strict; infer_instance

theorem strict_run (I : Instance) (d : V5DecisionAlgorithm.Input I) (m : Mem) (P : ℚ → Prop)
    (pos : ∀ i, 0 < d.rho i) (safe : m.AllData P) (layout : StrictSetup I d m)
    (scaled : ∀ (i : I.Agent) (g : I.Good), P (d.rho i*I.v i g))
    (floor : StrictFloor.Arithmetic P I.n d.phi)
    (gains : V5GridGainsRAM.ArithmeticAt (StrictGains.scaled I d pos) 0 P) :
    ∃ t, strict.Run P m (strictClock I.n I.m) t ∧
      t.data (m.index 610) = V5DecisionAlgorithm.factors d .floor ∧
      t.data (m.index 610+1) = V5DecisionAlgorithm.factors d .ceiling ∧
      (∀ i j g, t.data (m.index 610+2+(i.val*I.n+j.val)*I.m+g.val) =
        V5DecisionAlgorithm.factors d (.gain i j g)) ∧
      (∀ j, 32 ≤ j → (j < m.index 610 ∨ m.index 610+2+I.n*I.n*I.m ≤ j) →
        (j < m.index 682 ∨ m.index 682+I.n*I.m ≤ j) → t.data j = m.data j) ∧
      ∀ j, ¬ValuationScale.indexScratch j → j ∉ ([410,416,418,50,8,6,11,43] : List ℕ) →
        ¬V5GridGainsRAM.workIndex j → t.index j = m.index j := by
  have allowed (j : ℕ) (hj : j < I.n) (g : ℕ) (hg : g < I.m) :
      P (m.data (m.index 558+j)*m.data (m.index 556+j*I.m+g)) := by
    let i : I.Agent := ⟨j,hj⟩
    let k : I.Good := ⟨g,hg⟩
    simpa only [← layout.rho i,← layout.values i k] using scaled i k
  obtain ⟨a, makeScaled, scaledVals, aD, aI⟩ := ValuationScale.run 682 m I.n I.m P layout.layout safe allowed
  have hi := layout.phiBeforeScale.1
  have lo := layout.phiBeforeScale.2
  have phiA : a.data (a.index 560) = d.phi := by
    rw [aI 560 (by decide),aD _ (by omega) (by omega) (Or.inl lo),layout.phi]
  have countA : a.index 552 = I.n := (aI 552 (by decide)).trans layout.layout.count
  have outA : 32 ≤ a.index 610 := by rw [aI 610 (by decide)]; exact layout.factorBase
  obtain ⟨b, boundsRun, loFactor, hiFactor, bD, bI⟩ :=
    StrictFloor.run a I.n d.phi P makeScaled.safe_end phiA countA outA floor
  let ops := gainHeaders false
  let c := Boot.applyOps ops b
  have boot := Boot.ops_spec P ops b boundsRun.safe_end
  have cI (j : ℕ) (hj : j ∉ ([8,6,11,43] : List ℕ)) : c.index j = b.index j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hj
    obtain ⟨h8,h6,h11,h43⟩ := hj
    simp [c,ops,gainHeaders,Boot.applyOps,Boot.AddressOp.apply,h8,h6,h11,h43]
  have c8 : c.index 8 = I.n := by
    simp [c,ops,gainHeaders,Boot.applyOps,Boot.AddressOp.apply,bI 552 (by decide),countA]
  have c6 : c.index 6 = I.m := by
    simp [c,ops,gainHeaders,Boot.applyOps,Boot.AddressOp.apply,bI 554 (by decide),aI 554 (by decide),layout.layout.entries]
  have scBase : c.index 11 = m.index 682 := by
    simp [c,ops,gainHeaders,Boot.applyOps,Boot.AddressOp.apply,bI 682 (by decide),aI 682 (by decide)]
  have gainBase : c.index 694 = m.index 610+2 :=
    (cI _ (by decide)).trans ((bI _ (by decide)).trans ((aI _ (by decide)).trans layout.gainBase))
  have cle : 24 ≤ c.index 694 := by
    rw [gainBase]
    have := layout.factorBase
    omega
  have floorOut := layout.factorBase
  have beforeScaled := layout.factorsBeforeScale
  have clearB (j : ℕ) (hj : 32 ≤ j)
      (hv : j < m.index 610 ∨ m.index 610+2 ≤ j) : b.data j = a.data j := by
    apply bD j
    rw [aI 610 (by decide)]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    rcases hv with h|h <;> omega
  let J := StrictGains.scaled I d pos
  have realLayout : V5GridGainsRAM.LayoutAt J 694 0 c := by
    refine ⟨by unfold V5GridGainsRAM.workIndex; decide,c8,c6,?_,?_,cle,?_,?_⟩
    · simp [c,ops,gainHeaders,Boot.applyOps,Boot.AddressOp.apply]
    · rw [scBase]
      exact (by decide : 24 ≤ 32).trans layout.layout.out
    · exact Or.inr (by rw [scBase,gainBase]; exact beforeScaled)
    · intro i g
      unfold V5GridGainsRAM.valAddr
      change c.data (c.index 11+i.val*I.m+g.val) = d.rho i*I.v i g
      rw [scBase,Boot.ops_data,clearB _ (by have := layout.layout.out; omega) (Or.inr (by omega)),
        scaledVals _ i.isLt _ g.isLt,layout.rho i,layout.values i g]
  obtain ⟨z, run, packet⟩ := V5GridGainsRAM.packet_run_at J 694 0 c P boot.safe_end realLayout gains
  have composed : strict.Run P m
      (ValuationScale.clock I.n I.m+((16*I.n+20)+(4+V5GridGainsRAM.costAt I.n I.m 0))) z :=
    makeScaled.seq (boundsRun.seq ((Fragment.Run.ofBlock boot).seq run))
  refine ⟨z,composed.mono (by unfold strictClock; omega),?_,?_,?_,?_,?_⟩
  · have keep : ¬V5GridGainsRAM.scratch (m.index 610) := by unfold V5GridGainsRAM.scratch; omega
    rw [packet.dataFrame _ keep (Or.inl (by rw [gainBase]; omega)),Boot.ops_data,← aI 610 (by decide),loFactor]
    rfl
  · have keep : ¬V5GridGainsRAM.scratch (m.index 610+1) := by unfold V5GridGainsRAM.scratch; omega
    rw [packet.dataFrame _ keep (Or.inl (by rw [gainBase]; omega)),Boot.ops_data,← aI 610 (by decide),hiFactor]
    rfl
  · intro i j g
    have gain := packet.gains ((i,j,g) : V5GridGainsRAM.Rival J)
    change z.data (V5GridGainsRAM.gainAddr J (c.index 694) (i,j,g)) =
      V5GridGainsRAM.primitiveAt (StrictGains.scaled I d pos) 0 (i,j,g) at gain
    rw [StrictGains.strict_factor I d pos i j g] at gain
    simpa [V5GridGainsRAM.gainAddr,V5GridGainsRAM.offset,gainBase,J,StrictGains.scaled,Nat.add_assoc] using gain
  · intro j low hf hs
    have keep : ¬V5GridGainsRAM.scratch j := by unfold V5GridGainsRAM.scratch; omega
    have out : j < c.index 694 ∨ c.index 694+J.n*J.n*J.m ≤ j := by
      rw [gainBase]
      exact hf.imp_left (by intro h; omega)
    rw [packet.dataFrame _ keep out,Boot.ops_data,clearB _ low (hf.imp_right (by intro h; omega)),
      aD _ (by omega) (by omega) hs]
  · intro j notScale notFloor notGain
    have apart (h : j ∈ ([8,6,11,43] : List ℕ)) : False := by
      apply notFloor
      simp at h ⊢
      tauto
    have apart' (h : j ∈ ([410,416,418,50] : List ℕ)) : False := by
      apply notFloor
      simp at h ⊢
      tauto
    exact (packet.indexFrame j notGain).trans ((cI j apart).trans ((bI j apart').trans (aI j notScale)))

end EF1FPO.FactorLoader
