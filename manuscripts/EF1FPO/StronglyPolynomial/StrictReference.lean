import EF1FPO.StronglyPolynomial.StrictTrialRows
import EF1FPO.StronglyPolynomial.NativeShortPoint

/-! Reference snapshots for the capture cursor and retained comparison root. -/
set_option autoImplicit false
namespace EF1FPO.StrictReference

open OAI.Optimization.LinearProgramming RAM RAM.Callable RAM.Tape BitRAM
open V5NativeCallback (Persistent Layout)
open StrictTrialRows (reference index_reference data_reference)
open V5RivalLevelsRAM (Mem)
open V5NativeShortPoint (Workspace ScaledEntry)

theorem initial (L : Layout) (m : Mem) (slot : Option ℕ) (h : List ℚ)
    (send : m.index sendBaseReg=L.send) (recv : m.index recvBaseReg=L.recv)
    (count : RecordedRivals.External m slot h)
    (capture : m.data (m.index 690)=(V5StrictRecorder.rootAt h slot).getD 0) :
    Persistent L (reference m slot h) m := by
  refine ⟨send,recv,?_,?_⟩
  · intro i _
    by_cases a : i=686
    · subst i; simpa [reference] using count.1
    by_cases b : i=688
    · subst i
      have f := count.2
      cases x : V5StrictRecorder.rootAt h slot <;> simp [reference,x] at f ⊢
      · exact f
      · exact f.1
    · exact (index_reference m slot h i a b).symm
  · intro i _ _
    by_cases a : i=m.index 690
    · subst i; simpa [reference] using capture
    · exact (data_reference m slot h i a).symm

theorem workspace {L : Layout} {m : Mem} {n B : ℕ} (old : Workspace L m n B)
    (slot : Option ℕ) (h : List ℚ) :
    Workspace L (reference m slot h) n B := by
  let t := reference m slot h
  have ix (j : ℕ) (bound : j<686) : (reference m slot h).index j=m.index j :=
    index_reference _ _ _ _ (by omega) (by omega)
  refine ⟨⟨old.codec.dataLo,old.codec.decodeSaved,old.codec.replySaved,old.codec.countSaved,old.codec.boundSaved,
      ?_,?_,?_,?_⟩,?_,?_,old.start,old.scaleRoom,old.saveWork,old.saveDenom,old.saveScale,?_,?_,?_⟩
  · simpa only [ix 74 (by decide)] using old.codec.replyLo
  · simpa only [ix 74 (by decide)] using old.codec.replyRoom
  · exact (ix 76 (by decide)).trans old.codec.count
  · exact (ix 78 (by decide)).trans old.codec.bound
  · exact (ix sendBaseReg (by decide)).trans old.send
  · exact (ix recvBaseReg (by decide)).trans old.recv
  · simpa only [ix 70 (by decide)] using old.workAfter
  · simpa only [ix 70 (by decide),ix 72 (by decide)] using old.decodeAfter
  · simpa only [ix 72 (by decide),ix 74 (by decide)] using old.resultAfter

theorem scale {m : Mem} {n pow b : ℕ} (old : ScaledEntry m n pow b) (hi : 65 ≤ m.index 690)
    (slot : Option ℕ) (h : List ℚ) : ScaledEntry (reference m slot h) n pow b := by
  let t := reference m slot h
  have ix (j : ℕ) (bound : j<686) : (reference m slot h).index j=m.index j :=
    index_reference _ _ _ _ (by omega) (by omega)
  exact ⟨(data_reference _ _ _ _ (by omega)).trans old.cap,(ix _ (by decide)).trans old.exp,
    (ix _ (by decide)).trans old.denominator,(ix _ (by decide)).trans old.count,
    (ix _ (by decide)).trans old.bias,(ix _ (by decide)).trans old.accuracy⟩

end EF1FPO.StrictReference
