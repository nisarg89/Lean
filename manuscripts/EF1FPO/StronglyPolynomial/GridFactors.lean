import EF1FPO.StronglyPolynomial.StrictFloor
import EF1FPO.StronglyPolynomial.GridGainsRAM

/-! Install all raw grid primitive factors, with two neutral leading entries,
using the common runtime layout and the existing level and gain runners. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace EF1FPO.GridFactors

open OAI.Optimization.LinearProgramming RAM RAM.Callable
abbrev Mem := Memory ℚ

def ports : V5GridLevelsRAM.Ports := ⟨564,572⟩
def headers : List Boot.AddressOp :=
  [.copy 8 552,.copy 6 554,.copy 11 556,.copy 42 410,.incr 43 552,.decr 44 576,.incr 418 610]
def init : Block := .straight [.load 6 560,.const 18 1,.store 610 18,.store 418 18]
def fragment : Fragment := .seq (.ofBlock StrictFloor.span) <|
  .seq (.ofBlock (Boot.program headers)) <| .seq (.ofBlock init) <|
  .seq (V5GridLevelsRAM.fragment ports) (V5GridGainsRAM.fragment 694)

structure Setup (I : Instance) (b : I.Agent → ℚ) (phi : ℚ) (m : Mem) : Prop where
  agents : m.index 552 = I.n
  goods : m.index 554 = I.m
  levelCount : m.index 576 = V5GridLevelsRAM.span I.n
  phi : m.data (m.index 560) = phi
  centers : ∀ i : I.Agent, m.data (m.index 564+i.val) = b i
  values : ∀ (i : I.Agent) (g : I.Good), m.data (m.index 556+i.val*I.m+g.val) = I.v i g
  basesHigh : 32 ≤ m.index 610 ∧ 32 ≤ m.index 564 ∧ 32 ≤ m.index 556 ∧ 32 ≤ m.index 560
  centersBefore : m.index 564+I.n ≤ m.index 610
  valuesBefore : m.index 556+I.n*I.m ≤ m.index 610
  phiBefore : m.index 560 < m.index 610
  levelBase : m.index 572 = m.index 610+2
  gainBase : m.index 694 = m.index 610+2+I.n*V5GridLevelsRAM.span I.n

def clock (n e : ℕ) : ℕ := 8*n+16+V5GridLevelsRAM.cost n+V5GridGainsRAM.cost n e

structure Packet (I : Instance) (b : I.Agent → ℚ) (phi : ℚ) (m t : Mem) : Prop where
  pad₀ : t.data (m.index 610) = 1
  pad₁ : t.data (m.index 610+1) = 1
  levels : ∀ (i : I.Agent) (a : V5Grid.Index I.n),
    t.data (m.index 610+2+i.val*V5GridLevelsRAM.span I.n+a.val) = V5Grid.level I.n (b i) phi a
  gains : ∀ (i j : I.Agent) (g : I.Good),
    t.data (m.index 610+2+I.n*V5GridLevelsRAM.span I.n+(i.val*I.n+j.val)*I.m+g.val) =
      V5Grid.Solver.primitiveValue I b phi (.inr (i,j,g))
  dataFrame : ∀ r, 32 ≤ r → (r < m.index 610 ∨
    m.index 610+2+I.n*V5GridLevelsRAM.span I.n+I.n*I.n*I.m ≤ r) → t.data r = m.data r
  indexFrame : ∀ r, r ∉ ([410,416,8,6,11,42,43,44,418] : List ℕ) →
    ¬V5GridLevelsRAM.workIndex r → ¬V5GridGainsRAM.workIndex r → t.index r = m.index r

instance : fragment.FixedAccess := by unfold fragment; infer_instance

theorem run (I : Instance) (b : I.Agent → ℚ) (phi : ℚ) (m : Mem) (P : ℚ → Prop)
    (safe : m.AllData P) (layout : Setup I b phi m) (pos : 0 < phi)
    (lv : V5GridLevelsRAM.Arithmetic P b phi) (gn : V5GridGainsRAM.Arithmetic I P) :
    ∃ t, fragment.Run P m (clock I.n I.m) t ∧ Packet I b phi m t := by
  obtain ⟨a,span,exp,ad,ai⟩ := StrictFloor.span_run m I.n P safe layout.agents
  let h := Boot.applyOps headers a
  have hRun := Boot.ops_spec P headers a span.safe_end
  have hD : h.data = m.data := (Boot.ops_data headers a).trans ad
  have hI (r : ℕ) (hr : r ∉ ([8,6,11,42,43,44,418] : List ℕ)) : h.index r = a.index r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    obtain ⟨h8,h6,h11,h42,h43,h44,h418⟩ := hr
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,h8,h6,h11,h42,h43,h44,h418]
  have head (r : ℕ) (hr : r ∉ ([410,416,8,6,11,42,43,44,418] : List ℕ)) : h.index r = m.index r := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    exact (hI r (by simpa using hr.2.2)).trans (ai r hr.1 hr.2.1)
  have n : h.index 8 = I.n := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,ai 552 (by decide) (by decide),layout.agents]
  have g : h.index 6 = I.m := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,ai 554 (by decide) (by decide),layout.goods]
  have v : h.index 11 = m.index 556 := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,ai 556 (by decide) (by decide)]
  have ex₀ : h.index 42 = 2*I.n := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,exp]
  have ex₁ : h.index 43 = I.n+1 := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,ai 552 (by decide) (by decide),layout.agents]
  have last : h.index 44 = 2*V5Grid.radius I.n := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,
      ai 576 (by decide) (by decide),layout.levelCount,V5GridLevelsRAM.span]
  have pad1 : h.index 418 = m.index 610+1 := by
    simp [h,headers,Boot.applyOps,Boot.AddressOp.apply,ai 610 (by decide) (by decide)]
  have inPhi : h.data (h.index 560) = phi := by rw [hD,head 560 (by decide),layout.phi]
  let F := m.index 610
  have large := layout.basesHigh.1
  let d := h.putData 6 phi
  let e := d.putData 18 1
  let f := e.putData F 1
  let s := f.putData (F+1) 1
  have dSafe : d.AllData P := hRun.safe_end.putData _ (inPhi ▸ hRun.safe_end (h.index 560))
  have eSafe : e.AllData P := dSafe.putData _ lv.unit
  have fSafe : f.AllData P := eSafe.putData _ lv.unit
  have sSafe : s.AllData P := fSafe.putData _ lv.unit
  have load : Block.Eval (Memory.AllData P) (.op (.load 6 560)) h 1 d := by
    simpa only [inPhi] using Block.Eval.op_load h 6 560 hRun.safe_end
      (hRun.safe_end.putData _ (hRun.safe_end (h.index 560)))
  have one : Block.Eval (Memory.AllData P) (.op (.const 18 1)) d 1 e :=
    .op_const _ _ _ dSafe eSafe
  have put₀ : Block.Eval (Memory.AllData P) (.op (.store 610 18)) e 1 f := by
    have ix : e.index 610 = F := head 610 (by decide)
    have val : e.data 18 = 1 := by simp [e]
    simpa only [ix,val] using Block.Eval.op_store e 610 18 eSafe (eSafe.putData _ (eSafe 18))
  have put₁ : Block.Eval (Memory.AllData P) (.op (.store 418 18)) f 1 s := by
    have ix : f.index 418 = F+1 := pad1
    have val : f.data 18 = 1 := by simp [f,e,show 18≠F by dsimp [F]; omega]
    simpa only [ix,val] using Block.Eval.op_store f 418 18 fSafe (fSafe.putData _ (fSafe 18))
  have initRun : Block.Eval (Memory.AllData P) init h 4 s :=
    load.seq (one.seq (put₀.seq (put₁.seq (.skip sSafe))))
  have stageIndex : s.index = h.index := rfl
  have stageFrame (r : ℕ) (hr : 32 ≤ r) (hr0 : r ≠ F) (hr1 : r ≠ F+1) :
      s.data r = m.data r := by
    simp [s,f,e,d,hD,hr0,hr1,show r≠18 by omega,show r≠6 by omega]
  have centerPtr : s.index ports.centerBase = m.index 564 := head 564 (by decide)
  have levelPtr : s.index ports.levelBase = F+2 := (head 572 (by decide)).trans layout.levelBase
  have gainPtr : s.index 694 = F+2+I.n*V5GridLevelsRAM.span I.n :=
    (head 694 (by decide)).trans layout.gainBase
  have lo : V5GridLevelsRAM.Layout ports I.n s := by
    refine ⟨by simp [V5GridLevelsRAM.workIndex,ports],by simp [V5GridLevelsRAM.workIndex,ports],n,ex₀,ex₁,last,?_,?_,?_⟩
    · rw [centerPtr]; have := layout.basesHigh.2.1; omega
    · rw [levelPtr]; change 32 ≤ F at large; omega
    · left
      rw [centerPtr,levelPtr]
      exact layout.centersBefore.trans (by omega)
  have phiHere : s.data 6 = phi := by
    have bnd : 32 ≤ F := large
    simp [s,f,e,d,show 6≠F by omega,show 6≠F+1 by omega]
  have centers (i : I.Agent) : s.data (s.index ports.centerBase+i.val) = b i := by
    rw [centerPtr]
    have below : m.index 564+i.val < F := by
      have := layout.centersBefore
      have := i.isLt
      dsimp [F]
      omega
    rw [stageFrame _ (by have := layout.basesHigh.2.1; omega) (by omega) (by omega),layout.centers]
  obtain ⟨u,levelsRun,levels⟩ := V5GridLevelsRAM.packet_run ports s P initRun.safe_end lo b phi pos phiHere centers lv
  have gainAfter : u.index 694 = F+2+I.n*V5GridLevelsRAM.span I.n :=
    (levels.indexFrame _ (by norm_num [V5GridLevelsRAM.workIndex])).trans gainPtr
  have valsAfter : u.index 11 = m.index 556 :=
    (levels.indexFrame _ (by norm_num [V5GridLevelsRAM.workIndex])).trans v
  have goodLayout : V5GridGainsRAM.Layout I 694 u := by
    refine ⟨by norm_num [V5GridGainsRAM.workIndex],(levels.indexFrame _ (by norm_num [V5GridLevelsRAM.workIndex])).trans n,
      (levels.indexFrame _ (by norm_num [V5GridLevelsRAM.workIndex])).trans g,(levels.indexFrame _ (by norm_num [V5GridLevelsRAM.workIndex])).trans ex₁,?_,?_,?_,?_⟩
    · rw [valsAfter]; have := layout.basesHigh.2.2.1; omega
    · rw [gainAfter]; have : 32 ≤ F := large; omega
    · left
      rw [valsAfter,gainAfter]
      exact layout.valuesBefore.trans (by omega)
    · intro i k
      unfold V5GridGainsRAM.valAddr
      rw [valsAfter]
      have less : m.index 556+i.val*I.m+k.val < F := by
        have vbound := V5GridGainsRAM.flatten_lt i.isLt k.isLt
        have := layout.valuesBefore
        dsimp [F]
        omega
      have lower : 32 ≤ m.index 556+i.val*I.m+k.val := by have := layout.basesHigh.2.2.1; omega
      rw [levels.dataFrame _ (by unfold V5GridLevelsRAM.scratch; omega)
        (Or.inl (by rw [levelPtr]; omega)),stageFrame _ lower (by omega) (by omega),layout.values]
  obtain ⟨z,gainsRun,gains⟩ := V5GridGainsRAM.packet_run I 694 u P levelsRun.safe_end goodLayout gn
  have run : fragment.Run P m
      ((8*I.n+5)+(7+(4+(V5GridLevelsRAM.cost I.n+V5GridGainsRAM.cost I.n I.m)))) z :=
    span.seq ((Fragment.Run.ofBlock hRun).seq ((Fragment.Run.ofBlock initRun).seq (levelsRun.seq gainsRun)))
  refine ⟨z,run.mono (by unfold clock; omega),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · change z.data F = 1
    rw [gains.dataFrame _ (by unfold V5GridGainsRAM.scratch; have : 32 ≤ F := large; omega)
      (Or.inl (by rw [gainAfter]; omega)),
      levels.dataFrame _ (by unfold V5GridLevelsRAM.scratch; have : 32 ≤ F := large; omega)
      (Or.inl (by rw [levelPtr]; omega))]
    simp [s,f,show F ≠ F+1 by omega]
  · change z.data (F+1) = 1
    rw [gains.dataFrame _ (by unfold V5GridGainsRAM.scratch; have : 32 ≤ F := large; omega)
      (Or.inl (by rw [gainAfter]; omega)),
      levels.dataFrame _ (by unfold V5GridLevelsRAM.scratch; have : 32 ≤ F := large; omega)
      (Or.inl (by rw [levelPtr]; omega))]
    simp [s]
  · intro i a
    let j := F+2+i.val*V5GridLevelsRAM.span I.n+a.val
    change z.data j = _
    have left : j < u.index 694 := by
      rw [gainAfter]
      have d := V5GridGainsRAM.flatten_lt i.isLt a.isLt
      dsimp [j]
      change i.val*V5GridLevelsRAM.span I.n+a.val < I.n*V5GridLevelsRAM.span I.n at d
      omega
    have high : 32 ≤ j := by dsimp [j]; have : 32 ≤ F := large; omega
    rw [gains.dataFrame _ (by unfold V5GridGainsRAM.scratch; omega) (Or.inl left)]
    simpa only [V5GridLevelsRAM.levelAddr,levelPtr] using levels.levels i a
  · intro i j g
    simpa [V5GridGainsRAM.gainAddr,V5GridGainsRAM.offset,gainAfter,F,Nat.add_assoc,V5GridGainsRAM.primitive,V5Grid.Solver.primitiveValue] using
      gains.gains ((i,j,g) : V5GridGainsRAM.Rival I)
  · intro r high out
    change r < F ∨ F+2+I.n*V5GridLevelsRAM.span I.n+I.n*I.n*I.m ≤ r at out
    have ga : r < u.index 694 ∨ u.index 694+I.n*I.n*I.m ≤ r := by
      rw [gainAfter]; omega
    have la : r < s.index ports.levelBase ∨ s.index ports.levelBase+I.n*V5GridLevelsRAM.span I.n ≤ r := by
      rw [levelPtr]; omega
    rw [gains.dataFrame _ (by unfold V5GridGainsRAM.scratch; omega) ga,
      levels.dataFrame _ (by unfold V5GridLevelsRAM.scratch; omega) la,stageFrame _ high (by omega) (by omega)]
  · intro r hr hl hg
    exact (gains.indexFrame r hg).trans ((levels.indexFrame r hl).trans (head r hr))

end EF1FPO.GridFactors
