import EF1FPO.StronglyPolynomial.RivalLevelsRAM
import EF1FPO.StronglyPolynomial.StrictRecorder

/-! The strict rival kernel loads its recorder state after the level scan's index-16
work is done, runs the true strict cutoff, then moves the report back to even high
registers and the active scalar tape. -/
set_option autoImplicit false
namespace EF1FPO.RecordedRivals

open OAI.Optimization.LinearProgramming RAM RAM.Callable
open V5RivalLevelsRAM
open V5CutoffRAM.Trace (recorder history totalScore)

def enter : Block := .straight
  [.addrCopy 16 686,.addrCopy 24 688,.load 24 690,.const 20 0]
def leave : Block := .straight
  [.addrCopy 686 16,.addrCopy 688 24,.store 690 24]
def fragment : Fragment := .seq (.ofBlock (prepare false)) <|
  .seq (.ofBlock enter) <| .seq (V5CutoffRAM.Trace.fragment 2) (.ofBlock leave)

def External (m : Mem) (slot : Option ℕ) (old : List ℚ) : Prop :=
  m.index 686 = (if slot.isSome then old.length else 0) ∧
  match V5StrictRecorder.rootAt old slot with
  | none => m.index 688 = 0
  | some r => m.index 688 = 1 ∧ m.data (m.index 690) = r

def Keep (m t : Mem) : Prop :=
  (∀ r, Protected m r → r ≠ m.index 690 → t.data r = m.data r) ∧
  ∀ r, V5CutoffRAM.Kept r → r ≠ 686 → r ≠ 688 → t.index r = m.index r

instance : fragment.FixedAccess := by
  unfold fragment
  infer_instance

theorem run (m : Mem) (q : ℚ) (slot : Option ℕ) (old : List ℚ) (W : ℕ) (layout : Layout m)
    (safe : Safe (fun z => ratBits z ≤ W) m)
    (arith : Operands (fun z => ratBits z ≤ W) true m) (nonneg : 0 ≤ m.data 50)
    (weights : ∀ i < m.index 50, 0 ≤ V5CutoffRAM.weight 2 m i)
    (floorbound : floor m ≤ V5CutoffRAM.ReadKey m 52 54)
    (separation : ∀ k < m.index 50*m.index 62, flag m k → floor m < leaf false m k)
    (query : m.data 23 = q) (zeroI : m.index 26 = 0)
    (mode : V5ParametricBracketRAM.Slot recorder.bracket m slot)
    (save : External m slot old) (capture : Protected m (m.index 690))
    (captureFar : 64 ≤ m.index 690)
    (wide : ∀ v, Ready false m v → ∀ i < m.index 50,
      0 < totalScore 2 v i → ratBits (q / totalScore 2 v i) ≤ W) :
    ∃ v t, fragment.Run (fun z => ratBits z ≤ W) m
      (cost (m.index 50) (m.index 62) (m.index 58) true+10*m.index 50+7) t ∧
      Ready false m v ∧
      (↑(↑(V5CutoffRAM.ReadKey t 0 2) : WithBot Key) : V5Cutoff.Extended Key) =
        rowValue false true m ∧ Keep m t ∧ External t slot (old ++ history 2 v q (m.index 50)) := by
  let P := fun z : ℚ => ratBits z ≤ W
  obtain ⟨a, install, before⟩ := prepare_correct false m P layout safe
  let a₁ := a.putIndex 16 (a.index 686)
  let a₂ := a₁.putIndex 24 (a₁.index 688)
  let a₃ := a₂.putData 24 (a₂.data (a₂.index 690))
  let v := a₃.putData 20 0
  have a₁safe : a₁.AllData P := install.safe_end
  have a₂safe : a₂.AllData P := a₁safe
  have a₃safe : a₃.AllData P := a₂safe.putData _ (a₂safe _)
  have vSafe : v.AllData P := a₃safe.putData _ safe.zero
  have e₁ : Block.Eval (Memory.AllData P) (.op (.addrCopy 16 686)) a 1 a₁ :=
    .op_addrCopy _ _ _ install.safe_end a₁safe
  have e₂ : Block.Eval (Memory.AllData P) (.op (.addrCopy 24 688)) a₁ 1 a₂ :=
    .op_addrCopy _ _ _ a₁safe a₂safe
  have e₃ : Block.Eval (Memory.AllData P) (.op (.load 24 690)) a₂ 1 a₃ :=
    .op_load _ _ _ a₂safe a₃safe
  have e₄ : Block.Eval (Memory.AllData P) (.op (.const 20 0)) a₃ 1 v :=
    .op_const _ _ _ a₃safe vSafe
  have enterRun : (Fragment.ofBlock enter).Run P a 4 v :=
    Fragment.Run.ofBlock (e₁.seq (e₂.seq (e₃.seq (e₄.seq (.skip vSafe)))))
  have avoid (r : ℕ) (h : V5CutoffRAM.Kept r) :
      r ≠ 16 ∧ r ≠ 24 ∧ r ≠ 20 := by
    unfold V5CutoffRAM.Kept at h
    omega
  have ri (r : ℕ) (h : V5CutoffRAM.Kept r) : v.index r = m.index r := by
    have ha := avoid r h
    simp [v,a₃,a₂,a₁,ha.1,ha.2.1,before.frame.2 r h]
  have rd (r : ℕ) (h : Protected m r) : v.data r = m.data r := by
    have ha := avoid r h.1
    simp [v,a₃,a₂,a₁,ha.2.1,ha.2.2,before.frame.1 r h]
  have readBack : Ready false m v := by
    refine ⟨⟨rd,ri⟩,?_⟩
    intro g hg
    have hi := layout.values g hg
    have hj := layout.marks g hg
    obtain ⟨x,y⟩ := before.levels g hg
    simpa [v,a₃,a₂,a₁,show valueCell m g ≠ 20 by omega, show valueCell m g ≠ 24 by omega,
      show markCell m g ≠ 20 by omega, show markCell m g ≠ 24 by omega] using And.intro x y
  have qv : v.data 23 = q := by
    have inside : Protected m 23 := ⟨.inl (by decide),fun g hg => by have := layout.values g hg; omega,
      fun g hg => by have := layout.marks g hg; omega⟩
    exact (rd _ inside).trans query
  have zv : v.index 26 = 0 := (ri _ (.inr (by decide))).trans zeroI
  have md : V5ParametricBracketRAM.Slot recorder.bracket v slot := by
    have ord := ri 19 (.inl (by decide))
    have cap := ri 23 (.inl (by decide))
    cases slot <;> simpa [V5ParametricBracketRAM.Slot,recorder,V5ParametricBracketRAM.Layout.ordinal,
      V5ParametricBracketRAM.Layout.capture,ord,cap] using mode
  have ac (r : ℕ) (hi : 26 ≤ r) : a.index r = m.index r := before.frame.2 r (.inr hi)
  have capBk : a₂.data (a₂.index 690) = m.data (m.index 690) := by
    have eq := before.frame.1 _ capture
    simpa [a₂,a₁,ac 690 (by decide)] using eq
  have capPlain : a.data (a.index 690) = m.data (m.index 690) := by
    rw [ac 690 (by decide)]
    exact before.frame.1 _ capture
  have vin : V5StrictRecorder.Recorded recorder slot old v := by
    obtain ⟨count,report⟩ := save
    refine ⟨?_,?_⟩
    · simpa [recorder,v,a₃,a₂,a₁,ac 686 (by decide)] using count
    change (match V5StrictRecorder.rootAt old slot with
      | none => v.index 24 = 0
      | some r => v.index 24 = 1 ∧ v.data 24 = r)
    cases h : V5StrictRecorder.rootAt old slot <;>
      simpa [h,v,a₃,a₂,a₁,capPlain,ac 688 (by decide)] using report
  obtain ⟨places,ss,agrees⟩ := prepared_cutoff false true m v P layout safe arith nonneg weights
    floorbound separation readBack vSafe
  have e : v.index 58 = m.index 58 := ri _ (.inr (by decide))
  have g : v.index 50 = m.index 50 := ri _ (.inr (by decide))
  obtain ⟨z, body, result, framed, did⟩ := V5CutoffRAM.Trace.run q slot old places ss qv (by simp [v])
    zv md vin (fun j hj => wide v readBack j (g ▸ hj))
  rw [g,e] at body
  rw [g] at did
  let z₁ := z.putIndex 686 (z.index 16)
  let z₂ := z₁.putIndex 688 (z₁.index 24)
  let t := z₂.putData (z₂.index 690) (z₂.data 24)
  have b₁ : z₁.AllData P := body.safe_end
  have b₂ : z₂.AllData P := b₁
  have b₃ : t.AllData P := b₂.putData _ (b₂ 24)
  have restore₁ : Block.Eval (Memory.AllData P) (.op (.addrCopy 686 16)) z 1 z₁ :=
    .op_addrCopy _ _ _ body.safe_end b₁
  have restore₂ : Block.Eval (Memory.AllData P) (.op (.addrCopy 688 24)) z₁ 1 z₂ :=
    .op_addrCopy _ _ _ b₁ b₂
  have restore₃ : Block.Eval (Memory.AllData P) (.op (.store 690 24)) z₂ 1 t :=
    .op_store _ _ _ b₂ b₃
  have leaveRun : (Fragment.ofBlock leave).Run P z 3 t :=
    Fragment.Run.ofBlock (restore₁.seq (restore₂.seq (restore₃.seq (.skip b₃))))
  have run := install.seq (enterRun.seq (body.seq leaveRun))
  have ad : z₂.index 690 = m.index 690 := by
    simpa [z₂,z₁,framed.2 690 (.inr (by decide)),ri 690 (.inr (by decide))]
  have finalKey : V5CutoffRAM.ReadKey t 0 2 = V5CutoffRAM.ReadKey z 0 2 := by
    have j0 : 0 ≠ z₂.index 690 := by omega
    have j2 : 2 ≠ z₂.index 690 := by omega
    have q0 : t.data 0 = z.data 0 := Memory.putData_ne z₂ j0 _
    have q2 : t.data 2 = z.data 2 := Memory.putData_ne z₂ j2 _
    simp [V5CutoffRAM.ReadKey,q0,q2]
  refine ⟨v,t,run.mono ?_,readBack,?_,?_,?_⟩
  · unfold cost
    omega
  · rw [finalKey,result,agrees]
  · refine ⟨?_,?_⟩
    · intro r p hr
      exact (Memory.putData_ne _ (ad.symm ▸ hr) _).trans ((framed.1 r p.1).trans (rd r p))
    · intro r kp x y
      simp [t,z₂,z₁,x,y,framed.2 r kp,ri r kp]
  · have count : t.index 686 = z.index 16 := by simp [t,z₂,z₁]
    have found : t.index 688 = z.index 24 := by simp [t,z₂,z₁]
    have value : t.data (t.index 690) = z.data 24 := Memory.putData_same _ _ _
    obtain ⟨ctr, report⟩ := did
    refine ⟨count.trans ctr,?_⟩
    change (match V5StrictRecorder.rootAt (old ++ history 2 v q (m.index 50)) slot with
      | none => t.index 688 = 0
      | some r => t.index 688 = 1 ∧ t.data (t.index 690) = r)
    cases h : V5StrictRecorder.rootAt (old ++ history 2 v q (m.index 50)) slot <;>
      simpa [h,recorder,V5ParametricBracketRAM.Layout.found,V5ParametricBracketRAM.Layout.captured,
        found,value] using report

end EF1FPO.RecordedRivals
