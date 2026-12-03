import EF1FPO.StronglyPolynomial.NativeShortPoint

/-! Retain the callback trajectory of the exact integral short-point
computation while using the same physical bit driver and output tape. -/
set_option autoImplicit false
namespace EF1FPO.TrackedPoint

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable RAM.Tape BitRAM
open V5NativeGridCodec (CodecSafe WidthPredicate CodecLayout)
open V5NativeCallback (Persistent response)
open V5BoundedNativeTrial (Recovered replyGrid)
open V5NativeCallback (ValidHistory)
open V5BoundedNativeTrial.Trajectory (TrackedRows extend)
open V5TrialOutputRAM (TightInput)
open V5NativeShortPoint (Workspace ScaledEntry Mem)

theorem rows_cast {n b B W factor C : ℕ} {row : Fragment} {L : V5NativeCallback.Layout}
    {ref : Transcript → Mem} {G : Vector n → Vector n} {H : (Fin n → ℚ) → Fin n → ℚ}
    (agree : V5TrialDriver.EvalAgreement G H C)
    (service : TrackedRows (V5TrialDriver.replyGrid H C b) row B W L ref factor) :
    TrackedRows (replyGrid (V5TrialDriver.biased G C b)) row B W L ref factor := by
  constructor
  intro h p s a cube time m ctx safe hp hs raw
  have eq := V5BoundedNativeTrial.reply_cast G H C b p s a cube agree
  have wire : response (V5TrialDriver.replyGrid H C b) p s a =
      response (replyGrid (V5TrialDriver.biased G C b)) p s a := congrArg encodeGrid eq
  have out := service.run h p s a cube (by simpa only [wire] using time) m ctx safe hp hs raw
  simpa only [wire,extend,eq] using out

theorem run {n pow b B W factor : ℕ} (p : BitProgram) (G : Vector n → Vector n)
    (H : (Fin n → ℚ) → Fin n → ℚ) (y : GridNumerator n) (row : Fragment)
    (L : V5NativeCallback.Layout) (ref : Transcript → Mem) (m : Mem)
    (post : Transcript → Word → Prop)
    (source : p.ComputesWithin (V5BoundedNativeTrial.oracle
      (replyGrid (V5TrialDriver.biased G (2^b : ℕ) (V5TrialDriver.biasBits n (2^b)))))
      (contractionInput n (V5TrialDriver.biasBits n (2^b)) (V5TrialDriver.outputBits (2^b))) B
      (fun h w => ValidHistory n h ∧ Recovered (2^b) y w ∧ post h w))
    (contraction : MonotoneContraction (V5TrialDriver.biased G (2^b : ℕ)
      (V5TrialDriver.biasBits n (2^b))) (V5TrialDriver.biasBits n (2^b)))
    (agree : V5TrialDriver.EvalAgreement G H (2^b))
    (rooms : ∀ h, Workspace L (ref h) n B) (entered : ∀ h, ScaledEntry (ref h) n pow b)
    (safe : CodecSafe W m) (presence : Persistent L (ref []) m)
    (count : m.index 26 = n) (bias : m.index 28 = V5TrialDriver.biasBits n (2^b))
    (accuracy : m.index 30 = V5TrialDriver.outputBits (2^b))
    (wide : V5TrialOutputRAM.width B b ≤ W)
    (service : TrackedRows (V5TrialDriver.replyGrid H (2^b) (V5TrialDriver.biasBits n (2^b)))
      row B W L ref factor) :
    ∃ t hist bits, (V5NativeShortPoint.integers p row).Run (WidthPredicate W) m
        (V5NativeShortPoint.clock p factor n b B) t ∧
      Persistent L (ref hist) t ∧ TightInput t y ∧ post hist bits := by
  have wClock : 4+B ≤ W := by unfold V5TrialOutputRAM.width at wide; omega
  have requestRoom (h : Transcript) : L.send+B ≤ (ref h).index 72 := by
    have := (rooms h).workAfter
    have := (rooms h).decodeAfter
    omega
  obtain ⟨u,h,bits,cold,ctxU,⟨recovered,finished⟩,bounded,len,wire⟩ :=
    V5BoundedNativeTrial.Trajectory.native_of_source contraction p (V5TrialDriver.outputBits (2^b)) B
      (fun h bits => Recovered (2^b) y bits ∧ post h bits) source (fun h => (rooms h).codec)
      requestRoom wClock (rows_cast agree service) m presence safe count bias accuracy
  have layout := V5NativeShortPoint.output_layout (rooms h) (entered h) ctxU
  obtain ⟨t,read,tight,values,indices⟩ := V5TrialOutputRAM.readout (2^b) B b W y u bits layout cold.safe_end wide
    len bounded (ctxU.1.symm ▸ wire) recovered
  have ctxT : Persistent L (ref h) t := V5NativeShortPoint.carry_context ctxU indices (by
    intro i lo hi
    have send : i < u.index sendBaseReg := ctxU.1.symm ▸ hi
    have work := layout.workRoom
    have dec := layout.decodeRoom
    have res := layout.resultRoom
    exact values i ((rooms h).codec.dataLo.trans lo) ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩)
  exact ⟨t,h,bits,cold.seq read,ctxT,tight,finished⟩

end EF1FPO.TrackedPoint
