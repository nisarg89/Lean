import EF1FPO.StronglyPolynomial.DecisionDialogue
import OAI.Optimization.LinearProgramming.BitRAM.DispatchSource

/-! Feed the real bit controller from one ordered cutoff batch per requested
word. The resulting dialogue has no direct access to the comparison probe. -/

set_option autoImplicit false
namespace EF1FPO.V5StrictRecorder.Dialogue.Controller

open OAI.Optimization.LinearProgramming OracleSpec BitRAM

structure Batches where
  roots : Word → List ℚ
  reply : Word → Word → Word

def Batches.packet (B : Batches) (test : ℚ → Bool) (w : Word) : Word :=
  B.reply w ((B.roots w).map test)

def Batches.oracle (B : Batches) (test : ℚ → Bool) : WordOracle := fun _ w => B.packet test w

def Batches.observations (B : Batches) (test : ℚ → Bool) (w : Word) : List (ℚ × Bool) :=
  (B.roots w).map (fun r => (r,test r))

inductive Control (p : BitProgram) where
  | machine (c : p.Config)
  | waiting (c : p.Config) (next : Fin p.states) (todo : List ℚ) (seenRev : Word)

def step (p : BitProgram) (B : Batches) : Control p → Step (Control p) p.Config
  | .machine c => match c.pc with
    | none => .done c
    | some q =>
      match p.instruction q (c.store (p.scan q)).head? with
      | .ask q' => .advance (.waiting c q' (B.roots c.bufferRev.reverse) [])
      | .jump q' => .advance (.machine {c with pc := some q'})
      | .push s b q' => .advance (.machine {c with pc := some q', store := Function.update c.store s (b::c.store s)})
      | .pop s q' => .advance (.machine {c with pc := some q', store := Function.update c.store s (c.store s).tail})
      | .emit b q' => .advance (.machine {c with pc := some q', bufferRev := b::c.bufferRev})
      | .halt => .advance (.machine {c with pc := none})
  | .waiting c q [] answers =>
    .advance (.machine (Dispatch.answered (fun _ w => B.reply w answers.reverse) c q))
  | .waiting c q (r::rs) answers => .ask r (fun b => .waiting c q rs (b::answers))

private theorem waiting_run (p : BitProgram) (B : Batches) (test : ℚ → Bool) (c : p.Config)
    (q : Fin p.states) (xs : List ℚ) (rev : Word) (fuel : ℕ) :
    let a := Dispatch.answered (fun _ w => B.reply w (rev.reverse++xs.map test)) c q
    let rest := run (step p B) test fuel (.machine a)
    run (step p B) test (fuel+xs.length+1) (.waiting c q xs rev) =
      ⟨(xs.map (fun r => (r,test r)))++rest.answers,rest.result⟩ := by
  induction xs generalizing rev with
  | nil => simp [run,step]
  | cons r rs ih =>
    have he : fuel+(r::rs).length+1 = (fuel+rs.length+1)+1 := by simp [Nat.add_assoc]
    rw [he]
    change Report.mk ((r,test r)::(run (step p B) test (fuel+rs.length+1) (.waiting c q rs (test r::rev))).answers)
      ((run (step p B) test (fuel+rs.length+1) (.waiting c q rs (test r::rev))).result) = _
    have recRun := ih (test r::rev)
    dsimp only at recRun
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at recRun
    rw [recRun]
    rfl

theorem follows (p : BitProgram) (B : Batches) (test : ℚ → Bool) (start finish : p.Config)
    (elapsed cap : ℕ) (actual : p.Run (B.oracle test) start elapsed finish) (halt : finish.pc = none)
    (limited : ∀ w, (B.roots w).length ≤ cap) :
    ∃ fuel ≤ (cap+2)*elapsed+1, ∃ ex : Transcript,
      finish.transcript = ex.reverse ++ start.transcript ∧
      (Dialogue.run (step p B) test fuel (.machine start)).answers =
        ex.flatMap (fun row => B.observations test row.1) ∧
      (Dialogue.run (step p B) test fuel (.machine start)).result = some finish := by
  induction actual with
  | refl c =>
    refine ⟨1,by simp,[],by simp,?_,?_⟩ <;> simp [run,step,halt]
  | @step c c' finish n k tick trail ih =>
    obtain ⟨f,clock,ex,events,history,result⟩ := ih halt
    let M := cap+2
    have direct (next : step p B (.machine c) = .advance (.machine c'))
        (stays : c'.transcript = c.transcript) (pos : 1≤k) :
        ∃ fuel ≤ M*(k+n)+1, ∃ ex : Transcript,
          finish.transcript = ex.reverse++c.transcript ∧
          (Dialogue.run (step p B) test fuel (.machine c)).answers = ex.flatMap (fun row => B.observations test row.1) ∧
          (Dialogue.run (step p B) test fuel (.machine c)).result = some finish := by
      refine ⟨f+1,?_,ex,events.trans (by rw [stays]),?_,?_⟩
      · have h : M ≤ M*k := by simpa using Nat.mul_le_mul_left M pos
        change f≤M*n+1 at clock
        rw [Nat.mul_add]
        omega
      · simpa only [run,next] using history
      · simpa only [run,next] using result
    cases hpc : c.pc with
    | none => simp [BitProgram.tick,hpc] at tick
    | some q =>
      cases he : p.instruction q (c.store (p.scan q)).head? with
      | ask q' =>
        have exactTick := Dispatch.tick_ask (bo := B.oracle test) hpc he
        rw [exactTick] at tick
        have parsed := Prod.mk.inj (Option.some.inj tick)
        have kEq : k = Dispatch.chargedAsk (B.oracle test) c := parsed.1.symm
        have cEq : c' = Dispatch.answered (B.oracle test) c q' := parsed.2.symm
        let w := c.bufferRev.reverse
        let reply := B.packet test w
        let xs := B.roots w
        let fuel := f+xs.length+2
        have more : M ≤ M*k := by
          have pos : 1≤k := by rw [kEq]; unfold Dispatch.chargedAsk; omega
          simpa using Nat.mul_le_mul_left M pos
        have hclock : fuel ≤ M*(k+n)+1 := by
          change f≤M*n+1 at clock
          have x := limited w
          unfold fuel xs
          rw [Nat.mul_add]
          omega
        have eq : run (step p B) test fuel (.machine c) =
            ⟨B.observations test w ++ (run (step p B) test f (.machine c')).answers,
              (run (step p B) test f (.machine c')).result⟩ := by
          change run (step p B) test ((f+xs.length+1)+1) (.machine c) = _
          have gate : step p B (.machine c) = .advance (.waiting c q' xs []) := by
            simp [step,hpc,he,xs,w]
          rw [run,gate]
          have h := waiting_run p B test c q' xs [] f
          dsimp only at h
          have eq' : Dispatch.answered (fun _ w' => B.reply w' ([].reverse++xs.map test)) c q' =
              Dispatch.answered (B.oracle test) c q' := by
            simp [Dispatch.answered,Batches.oracle,Batches.packet,xs,w]
          rw [eq'] at h
          rw [cEq]
          exact h
        have he' : c'.transcript = (w,reply)::c.transcript := by
          rw [cEq]
          rfl
        refine ⟨fuel,hclock,(w,reply)::ex,?_,?_,?_⟩
        · simpa [he',List.reverse_cons,List.append_assoc] using events
        · rw [eq]
          simp only [List.flatMap_cons]
          rw [history]
        · rw [eq]
          exact result
      | jump q' =>
        simp [BitProgram.tick,hpc,he] at tick
        obtain ⟨rfl,hc⟩ := tick
        subst c'
        exact direct (by simp [step,hpc,he]) rfl (by decide)
      | push s bit q' =>
        simp [BitProgram.tick,hpc,he] at tick
        obtain ⟨rfl,hc⟩ := tick
        subst c'
        exact direct (by simp [step,hpc,he]) rfl (by decide)
      | pop s q' =>
        simp [BitProgram.tick,hpc,he] at tick
        obtain ⟨rfl,hc⟩ := tick
        subst c'
        exact direct (by simp [step,hpc,he]) rfl (by decide)
      | emit b q' =>
        simp [BitProgram.tick,hpc,he] at tick
        obtain ⟨rfl,hc⟩ := tick
        subst c'
        exact direct (by simp [step,hpc,he]) rfl (by decide)
      | halt =>
        simp [BitProgram.tick,hpc,he] at tick
        obtain ⟨rfl,hc⟩ := tick
        subst c'
        exact direct (by simp [step,hpc,he]) rfl (by decide)

theorem batches (roots : Word → List ℚ) (actual : ℚ → Word → Word)
    (stable : ∀ w q q', 0 < q → 0 < q' →
      (roots w).map (probe q) = (roots w).map (probe q') → actual q w = actual q' w) :
    ∃ B : Batches, B.roots = roots ∧
      ∀ q, 0 < q → B.oracle (probe q) = fun _ w => actual q w := by
  classical
  let decoder (w bits : Word) : Word :=
    if h : ∃ q, 0 < q ∧ (roots w).map (probe q) = bits then actual h.choose w else []
  let b : Batches := ⟨roots,decoder⟩
  refine ⟨b,rfl,?_⟩
  intro q hq
  funext _ w
  let bits := (roots w).map (probe q)
  have h : ∃ y, 0 < y ∧ (roots w).map (probe y) = bits := ⟨q,hq,rfl⟩
  change decoder w bits = actual q w
  unfold decoder
  rw [dif_pos h]
  exact stable w _ q h.choose_spec.1 hq h.choose_spec.2

end EF1FPO.V5StrictRecorder.Dialogue.Controller
