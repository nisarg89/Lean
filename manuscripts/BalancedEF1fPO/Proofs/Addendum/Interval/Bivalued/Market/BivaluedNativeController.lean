import ArithmeticPrograms.RAM.Allocation.NativeCallback

/-! Cold execution of a bit program on an existing chronological comparison packet. -/
set_option autoImplicit false
namespace FairDivision.FE.MixedManna.Interval.BivaluedNativeController
open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Tape RAM.Callable BitRAM
open EF1FPO.V5NativeCallback

def emptyOracle : WordOracle := fun _ _ => []
def reply : Fragment := .ofBlock (.op (.addrConst recvLenReg 0))
def run (p : BitProgram) : Fragment := .seq (.ofBlock (freshHeap p))
  (.seq (.ofBlock (loadInitial p)) (NativeService.linkedOutput p reply))

instance fixed (p : BitProgram) : Fragment.FixedAccess (run p) := by
  unfold run reply
  infer_instance

private theorem keep {L : Layout} {r m t : Memory ℚ} (h : Persistent L r m)
    (ports : ∀ i, 43 ≤ i → i < 65 → i ≠ recvLenReg → t.index i=m.index i)
    (even : ∀ i, 64 ≤ i → i%2=0 → t.index i=m.index i)
    (data : ∀ i, L.dataLo ≤ i → i < L.send → t.data i=m.data i) :
    Persistent L r t := by
  refine ⟨(ports _ (by decide) (by decide) (by decide)).trans h.1,
    (ports _ (by decide) (by decide) (by decide)).trans h.2.1,?_,?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.2.2.1 i hi)
    rcases L.savedStable i hi with h | h
    · exact ports i h.1 h.2.1 h.2.2
    · exact even i h.1 h.2
  · intro i lo hi
    exact (data i lo hi).trans (h.2.2.2 i lo hi)

private theorem service (p : BitProgram) (P : ℚ → Prop) (L : Layout) (r : Memory ℚ) :
    NativeService.Implements p emptyOracle reply P (fun _ => Persistent L r) (fun _ _ => True) 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ _ h
    rw [h.1,h.2.1]
    exact ⟨L.low.trans L.inputRoom,L.low.trans (L.inputRoom.trans L.ordered)⟩
  · intro _ _ _ hd hh he h
    exact keep h (fun i lo hi _ => hh i lo hi) he (fun i _ _ => congrFun hd i)
  · intro c m t h eff
    exact keep h (fun i lo _ _ => eff.index i (by omega)) (fun i lo _ => eff.index i (by omega))
      (fun i lo hi => eff.data i (L.low.trans lo) (Or.inl (h.1.symm ▸ hi)))
  · intro _ _ _ h eff
    exact keep h (fun i lo hi _ => eff.headers i lo hi) eff.even
      (fun i lo _ => eff.data i (by have := L.low.trans lo;omega) (by have := L.low.trans lo;omega))
  · intro c q m _ _ safe h _
    let t := m.putIndex recvLenReg 0
    have step : Block.Eval (Good P) (.op (.addrConst recvLenReg 0)) m 1 t :=
      .op_addrConst m _ _ safe safe
    refine ⟨t,⟨(Fragment.Run.ofBlock step).mono ?_,?_,?_,?_⟩,?_⟩
    · simp [Dispatch.chargedAsk,emptyOracle]
    · intro i hi
      simp [emptyOracle] at hi
    · simp [t,emptyOracle]
    · intro i _ _ _ hi
      exact Memory.putIndex_ne _ hi _
    · exact keep h (fun i _ _ hi => Memory.putIndex_ne _ hi _)
        (fun i lo _ => Memory.putIndex_ne _ (show i ≠ recvLenReg by unfold recvLenReg;omega) _)
        (fun _ _ _ => rfl)

theorem execution (p : BitProgram) (bits : Word) (P : ℚ → Prop) (L : Layout)
    (reference m : Memory ℚ) (persist : Persistent L reference m)
    (safe : Good P m) (zero : P 0) (one : P 1)
    (len : m.index 24=bits.length) (packet : ScalarPacket m L.recv bits)
    (budget outBudget : ℕ) (answer : Word)
    (source : p.ComputesWithin emptyOracle bits budget (fun _ w => w=answer))
    (outputLength : answer.length ≤ outBudget) :
    ∃ out, (run p).Run P m ((p.stackCount+3)+((18*bits.length+10)+
      (((2*p.states+64+1)*budget+2)+(13*outBudget+7)))) out ∧
      Persistent L reference out ∧ out.index bufferLenReg=answer.length ∧
      ScalarPacket out L.send answer := by
  obtain ⟨u,hfresh,empty,hu,hd,hlen⟩ := freshHeap_correct p P L reference m persist safe
  have packetU : ScalarPacket u L.recv bits := packet.congr (fun i _ => congrFun hd _)
  obtain ⟨v,hinit,rep,hv⟩ := initializes p bits P L reference u hu empty hfresh.safe_end zero
    (hlen.trans len) packetU
  obtain ⟨k,d,path,hk,halt,post⟩ := source
  have valid : Dispatch.PermittedAsksFrom p emptyOracle (fun _ _ => True) (p.initial bits) :=
    fun _ _ _ _ _ _ _ => trivial
  obtain ⟨out,hout,_,ctx,width,copy⟩ := NativeService.run_output (service p P L reference)
    zero one path halt valid rep hinit.safe_end hv
  have outLen : d.bufferRev.length ≤ outBudget := by
    simpa only [← post,List.length_reverse] using outputLength
  have htime := Nat.mul_le_mul_left (2*p.states+64+1) hk
  have hsize := Nat.mul_le_mul_left 13 outLen
  refine ⟨out,(Fragment.Run.ofBlock hfresh).seq ((Fragment.Run.ofBlock hinit).seq (hout.mono (by omega))),
    ctx,?_,?_⟩
  · simpa only [post] using width
  · simpa only [ctx.1,post] using copy

end FairDivision.FE.MixedManna.Interval.BivaluedNativeController
