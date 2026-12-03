import EF1FPO.StronglyPolynomial.TrackedPoint

/-! Scale the current short center, then execute and recover its tracked integral
point. A logical entry snapshot carries just the updated recorder state. -/
set_option autoImplicit false
namespace EF1FPO.TrackedCenter

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable RAM.Tape BitRAM
open V5NativeGridCodec (CodecSafe WidthPredicate)
open V5NativeCallback (Persistent)
open V5BoundedNativeTrial (Recovered replyGrid)
open V5NativeCallback (ValidHistory)
open V5BoundedNativeTrial.Trajectory (TrackedRows)
open V5TrialOutputRAM (TightInput)
open V5NativeShortPoint (Workspace ScaledEntry Mem realMap rationalMap)

structure Plan {n D : ℕ} {κ : Type} (p : BitProgram) (row : Fragment)
    (G : V5Trial.System (Fin n) κ) (name : κ → Fin D) (z : Fin D → ℤ)
    (L : V5NativeCallback.Layout) (m scaled : Mem) (pow b B W factor : ℕ)
    (post : Transcript → Word → Prop) where
  target : GridNumerator n
  greatest : V5TrialDriver.Greatest (realMap G (z ∘ name)) target
  ref : Transcript → Mem
  entry : Transcript → Mem
  rooms : ∀ h, Workspace L (ref h) n B
  entered : ∀ h, ScaledEntry (ref h) n pow b
  presence : Persistent L (ref []) scaled
  source : p.ComputesWithin
    (V5BoundedNativeTrial.oracle (replyGrid (V5TrialDriver.biased (realMap G (z ∘ name)) (2^b : ℕ)
      (V5TrialDriver.biasBits n (2^b)))))
    (contractionInput n (V5TrialDriver.biasBits n (2^b)) (V5TrialDriver.outputBits (2^b))) B
    (fun h w => ValidHistory n h ∧ Recovered (2^b) target w ∧ post h w)
  service : TrackedRows (V5TrialDriver.replyGrid (rationalMap G (z ∘ name)) (2^b)
    (V5TrialDriver.biasBits n (2^b))) row B W L ref factor
  costAddress : ∀ h, (entry h).index 82 = m.index 82
  costData : ∀ h (i : Fin D), (ref h).data (m.index 82+i.val) = (z i : ℚ)
  indexes : ∀ h i, L.saved i → ¬V5ShortScaleRAM.IndexScratch i → (ref h).index i = (entry h).index i
  data : ∀ h i, L.dataLo ≤ i → i < L.send → i ≠ 64 →
    V5ShortScaleRAM.Outside (m.index 82) D i → (ref h).data i = (entry h).data i

theorem run_with {n D j pow W factor B : ℕ} {κ : Type}
    (p : BitProgram) (row : Fragment) (G : V5Trial.System (Fin n) κ) (name : κ → Fin D)
    (q : Fin D → ℚ) (hn : 0<n) (L : V5NativeCallback.Layout) (m : Mem)
    (save82 : L.saved 82) (costRoom : L.dataLo ≤ m.index 82 ∧ m.index 82+D ≤ L.send)
    (entry : V5ShortScaleRAM.Entry q m j pow n)
    (grid : V5ShortScaleRAM.OnGrid pow q)
    (short : ∀ i, V5RamSize.Height (V5ShortScaleRAM.height D j) (q i))
    (safe : CodecSafe W m) (wide : V5NativeShortPoint.integerWidth D j pow n B ≤ W)
    (post : (Fin D → ℤ) → GridNumerator n → Transcript → Word → Prop)
    (keeps : ∀ v z y, Plan p row G name z L m v pow (V5ShortScaleRAM.capExp D j pow) B W factor
      (post z y) → Prop)
    (build : ∀ v z, V5ShortScaleRAM.Output z m v j pow n →
      (∀ i, (2:ℚ)^pow*q i=(z i:ℚ)) →
      (∀ i, |(z i : ℝ)| ≤ (V5ShortScaleRAM.scale D j pow : ℝ)) →
      ∃ y, ∃ plan : Plan p row G name z L m v pow (V5ShortScaleRAM.capExp D j pow) B W factor (post z y),
        y=plan.target ∧ keeps v z y plan) :
    ∃ (t v : Mem) (z : Fin D → ℤ) (h : Transcript) (bits : Word) (y : GridNumerator n)
      (plan : Plan p row G name z L m v pow (V5ShortScaleRAM.capExp D j pow) B W factor (post z y)),
      (V5NativeShortPoint.integerFragment p row).Run (WidthPredicate W) m
        (V5NativeShortPoint.integerClock p factor D j pow n B) t ∧
      Persistent L (plan.ref h) t ∧ ValidHistory n h ∧ post z y h bits ∧
      y=plan.target ∧ keeps v z y plan ∧
      V5NativeShortPoint.IntegerCenterResult G name q pow L (plan.entry h) t z plan.target := by
  let b := V5ShortScaleRAM.capExp D j pow
  have width : V5ShortScaleRAM.width D j pow n ≤ W := (le_max_left _ _).trans wide
  have outputWidth : V5TrialOutputRAM.width B b ≤ W := (le_max_right _ _).trans wide
  obtain ⟨v,z,scaleRun,sc,bounds,small⟩ := V5ShortScaleRAM.block_correct q m safe entry grid short width
  obtain ⟨y,plan,yEq,evidence⟩ := build v z sc bounds small
  obtain ⟨_,_,_,scCount,scBias,scAccuracy,_,_⟩ := sc
  obtain ⟨box,ordered,lipschitz,_,agreement,_⟩ :=
    V5NativeShortPoint.trial_math G (z ∘ name) (2^b) (fun e => small (name e))
  have contracting := V5TrialDriver.biased_contracts (realMap G (z ∘ name)) (2^b : ℕ)
    (V5TrialDriver.biasBits n (2^b)) (by positivity) box ordered lipschitz
  obtain ⟨hb,hk⟩ := V5ShortScaleRAM.exact_precisions (D := D) (j := j) (p := pow) hn
  have witnessed : p.ComputesWithin
      (V5BoundedNativeTrial.oracle
        (replyGrid (V5TrialDriver.biased (realMap G (z ∘ name)) (2^b : ℕ) (V5TrialDriver.biasBits n (2^b)))))
      (contractionInput n (V5TrialDriver.biasBits n (2^b)) (V5TrialDriver.outputBits (2^b))) B
      (fun h w => ValidHistory n h ∧ Recovered (2^b) plan.target w ∧ ValidHistory n h ∧ post z y h w) := by
    obtain ⟨elapsed,last,run,clock,halt,valid,result,next⟩ := plan.source
    exact ⟨elapsed,last,run,clock,halt,valid,result,valid,next⟩
  obtain ⟨t,h,bits,res,ctx,tight,valid,seen⟩ := TrackedPoint.run p (realMap G (z ∘ name))
    (rationalMap G (z ∘ name)) plan.target row L plan.ref v (fun h w => ValidHistory n h ∧ post z y h w) witnessed contracting agreement
    plan.rooms plan.entered scaleRun.safe_end plan.presence scCount (scBias.trans hb) (scAccuracy.trans hk)
    outputWidth plan.service
  have index82 : t.index 82 = (plan.entry h).index 82 :=
    (ctx.2.2.1 _ save82).trans (plan.indexes h _ save82 (by norm_num [V5ShortScaleRAM.IndexScratch]))
  refine ⟨t,v,z,h,bits,y,plan,(Fragment.Run.ofBlock scaleRun).seq res,ctx,valid,seen,yEq,evidence,
    tight,plan.greatest,index82,?_,bounds,?_,?_⟩
  · intro i
    rw [index82,plan.costAddress]
    exact (ctx.2.2.2 _ (by have := costRoom.1; omega)
      (by have := costRoom.2; have := i.isLt; omega)).trans (plan.costData h i)
  · intro l hl hs
    exact (ctx.2.2.1 l hl).trans (plan.indexes h l hl hs)
  · intro l lo hi ne ht
    exact (ctx.2.2.2 l lo hi).trans (plan.data h l lo hi ne (by simpa only [plan.costAddress] using ht))

theorem run {n D j pow W factor B : ℕ} {κ : Type}
    (p : BitProgram) (row : Fragment) (G : V5Trial.System (Fin n) κ) (name : κ → Fin D)
    (q : Fin D → ℚ) (hn : 0<n) (L : V5NativeCallback.Layout) (m : Mem)
    (save82 : L.saved 82) (costRoom : L.dataLo ≤ m.index 82 ∧ m.index 82+D ≤ L.send)
    (entry : V5ShortScaleRAM.Entry q m j pow n)
    (grid : V5ShortScaleRAM.OnGrid pow q)
    (short : ∀ i, V5RamSize.Height (V5ShortScaleRAM.height D j) (q i))
    (safe : CodecSafe W m) (wide : V5NativeShortPoint.integerWidth D j pow n B ≤ W)
    (post : Transcript → Word → Prop)
    (build : ∀ v z, V5ShortScaleRAM.Output z m v j pow n →
      (∀ i, (2:ℚ)^pow*q i=(z i:ℚ)) →
      ∃ plan : Plan p row G name z L m v pow (V5ShortScaleRAM.capExp D j pow) B W factor post, True) :
    ∃ (t v : Mem) (z : Fin D → ℤ) (h : Transcript) (bits : Word)
      (plan : Plan p row G name z L m v pow (V5ShortScaleRAM.capExp D j pow) B W factor post),
      (V5NativeShortPoint.integerFragment p row).Run (WidthPredicate W) m
        (V5NativeShortPoint.integerClock p factor D j pow n B) t ∧
      Persistent L (plan.ref h) t ∧ post h bits ∧
      V5NativeShortPoint.IntegerCenterResult G name q pow L (plan.entry h) t z plan.target := by
  obtain ⟨t,v,z,h,bits,y,plan,native,ctx,_valid,proof,_same,_kept,solved⟩ :=
    run_with p row G name q hn L m save82 costRoom entry grid short safe wide
      (fun _ _ => post) (fun _ _ _ _ => True)
      (fun v z scaled agree _ => by
        obtain ⟨plan,_⟩ := build v z scaled agree
        exact ⟨plan.target,plan,rfl,trivial⟩)
  exact ⟨t,v,z,h,bits,plan,native,ctx,proof,solved⟩

end EF1FPO.TrackedCenter
