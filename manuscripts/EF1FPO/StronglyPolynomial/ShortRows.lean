import EF1FPO.StronglyPolynomial.RowAffineRAM
import EF1FPO.StronglyPolynomial.BoundedNativeTrial

/-! Contract for the shared native query/reply loop. Reuse the checked affine
request and reply implementations and the fixed RAM counted-loop invariant.
A caller still supplies the real coordinate evaluator with a tightly scoped frame.
Dependency order: bounded decode → affine request → cell evaluator → affine reply → bounded rows. -/
set_option autoImplicit false
namespace EF1FPO.ShortRows

open OAI.Optimization.LinearProgramming OracleSpec RAM RAM.Callable BitRAM
open OAI.Optimization.LinearProgramming.RAM.Tape
open V5NativeGridCodec (WidthPredicate)
open V5NativeCallback (Layout Persistent)
open V5RamSize (Height)
abbrev Mem := Memory ℚ

def cursor : ℕ := 404

def row (eval : Fragment) : Fragment := .seq V5RowAffineRAM.requestFragment
  (.seq (.ofBlock (.op (.addrCopy 98 74)))
    (.forRange cursor 76 (.seq eval
      (.seq (V5RowAffineRAM.replyFragment false) (.ofBlock (.op (.incr 98 98)))))))

instance (eval : Fragment) [eval.FixedAccess] : (row eval).FixedAccess := by
  unfold row V5RowAffineRAM.requestFragment V5RowAffineRAM.request V5RowAffineRAM.requestCell
  unfold V5RowAffineRAM.replyFragment V5RowAffineRAM.reply V5RowAffineRAM.affine
  infer_instance

structure Setup (L : Layout) (ref : Mem) (n B C Lcap N U H W : ℕ) : Prop where
  codec : V5NativeGridCodec.CodecLayout L ref n B
  capResident : L.dataLo ≤ 64 ∧ 64 < L.send ∧ ref.data 64 = C
  capBound : 0 < C ∧ C ≤ 2^Lcap
  inputWidth : Lcap+2*B ≤ U
  bounds : Lcap ≤ N ∧ 0 < N ∧ n ≤ N ∧ B ≤ N ∧ H ≤ N ∧ V5ShortTrialEnvelope.budget N ≤ W
  scaledSaved : L.saved 104
  biasSaved : L.saved 102
  floorSaved : L.saved 96
  bias : ref.index 102 = V5TrialDriver.biasBits n C
  floor : ref.index 96 = 24*N+1
  decodeRoom : 65 ≤ ref.index 72 ∧ L.send ≤ ref.index 72
  scaledRoom : ref.index 72+n ≤ ref.index 104
  replyAfterSend : L.send ≤ ref.index 74
  replyBeforeScaled : ref.index 74+n ≤ ref.index 104
  scratch : ∀ i ∈ [90, 92, 94, 98, cursor], ¬ L.saved i

structure Cell {n : ℕ} (F : (Fin n → ℚ) → Fin n → ℚ) (eval : Fragment)
    (L : Layout) (ref : Mem) (C U H W T : ℕ) : Prop where
  run : ∀ (x : Fin n → ℚ) (i : Fin n) (s : ℕ) (m : Mem),
    (∀ j, -(C : ℚ) ≤ x j ∧ x j ≤ C) → (∀ j, Height U (x j)) →
    m.AllData (WidthPredicate W) → Persistent L ref m →
    m.index cursor = i.val → m.index 28 = s → m.index 98 = ref.index 74+i.val →
    (∀ j : Fin n, m.data (ref.index 104+j.val) = x j) →
    ∃ t, eval.Run (WidthPredicate W) m T t ∧ Persistent L ref t ∧
      t.data 0 = F x i ∧ Height H (F x i) ∧
      t.index cursor = m.index cursor ∧ t.index 28 = m.index 28 ∧ t.index 98 = m.index 98 ∧
      (∀ j : Fin n, t.data (ref.index 104+j.val) = x j) ∧
      (∀ j < i.val, t.data (ref.index 74+j) = m.data (ref.index 74+j)) ∧
      ∀ j, 31 ≤ j → j%2 = 1 → t.index j = m.index j

def clock (n N T : ℕ) : ℕ := 13*N+10+n*(T+292*N+48)

theorem run {n B C Lcap N U H W T factor : ℕ} (F : (Fin n → ℚ) → Fin n → ℚ) (eval : Fragment)
    (L : Layout) (ref : Mem) (setup : Setup L ref n B C Lcap N U H W)
    (cell : Cell F eval L ref C U H W T) (time : clock n N T ≤ factor) :
    V5BoundedNativeTrial.BoundedRows (V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits n C))
      (row eval) B W L ref factor := by
  constructor
  intro p s a cube len m persist safe hp hs raw
  have unary : (dyadicQuery p s a).length = p+s+2+(encodeGrid a).length := by
    simp [dyadicQuery, encodeUnary]
    omega
  have hpB : p ≤ B := by omega
  have hsB : s ≤ B := by omega
  obtain ⟨ln, nPos, nn, bn, hn, wide⟩ := setup.bounds
  obtain ⟨cPos, cBound⟩ := setup.capBound
  have fit (i : Fin n) : (a i).natAbs ≤ 2^(B+1) :=
    (V5BoundedNativeTrial.cube_width p a cube i).trans (Nat.pow_le_pow_right (by decide) (by omega))
  let x := V5TrialDriver.trialInput C p a
  have xBound (i : Fin n) : -(C : ℚ) ≤ x i ∧ x i ≤ C := by
    have rr : (x i : ℝ) = (C : ℝ)*dyadicPoint p a i := by
      simp [x, V5TrialDriver.trialInput, dyadicPoint, precisionError]
    have nonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    constructor
    · have bound : -(C : ℝ) ≤ (x i : ℝ) := by
        rw [rr]
        simpa using mul_le_mul_of_nonneg_left (cube i).1 nonneg
      exact_mod_cast bound
    · have bound : (x i : ℝ) ≤ C := by
        rw [rr]
        simpa using mul_le_mul_of_nonneg_left (cube i).2 nonneg
      exact_mod_cast bound
  have xHeight (i : Fin n) : Height U (x i) := by
    have na : Height p (a i : ℚ) := ⟨by simpa using V5BoundedNativeTrial.cube_width p a cube i,
      by simpa using Nat.one_le_pow p 2 (by decide)⟩
    have pw : Height p ((2 : ℚ)^p) := by
      have hi : Height p (((2:ℕ)^p : ℕ) : ℚ) :=
        ⟨by simp, by simpa using Nat.one_le_pow p 2 (by decide)⟩
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hi
    have cap : Height Lcap (C : ℚ) := ⟨by simpa using cBound,
      by simpa using Nat.one_le_pow Lcap 2 (by decide)⟩
    have prod := cap.mul (na.mul pw.inv)
    apply prod.mono
    exact (show Lcap + (p+p) ≤ Lcap+2*B by omega).trans setup.inputWidth
  have index {t : Mem} (ctx : Persistent L ref t) {i : ℕ} (hi : L.saved i) :
      t.index i = ref.index i := ctx.2.2.1 i hi
  have cap {t : Mem} (ctx : Persistent L ref t) : t.data 64 = C :=
    (ctx.2.2.2 _ setup.capResident.1 setup.capResident.2.1).trans setup.capResident.2.2
  have count {t : Mem} (ctx : Persistent L ref t) : t.index 76 = n :=
    (index ctx setup.codec.countSaved).trans setup.codec.count
  obtain ⟨u, request, xu, rframe⟩ := V5RowAffineRAM.request_bounded
    (N := N) (L := Lcap) a m safe nPos nn ln bn cPos cBound hpB fit wide
    (count persist) hp (cap persist)
    (by rw [index persist setup.codec.decodeSaved]; exact setup.decodeRoom.1)
    (by rw [index persist setup.codec.decodeSaved, index persist setup.scaledSaved]; exact setup.scaledRoom)
    (by intro i; simpa only [index persist setup.codec.decodeSaved] using raw i)
  have move {z t : Mem} (ctx : Persistent L ref z)
      (ix : ∀ i, i ∉ [90,92,94,98,cursor] → t.index i = z.index i)
      (dat : ∀ i, L.dataLo ≤ i → i < L.send → t.data i = z.data i) : Persistent L ref t := by
    refine ⟨(ix _ (by decide : sendBaseReg ∉ [90,92,94,98,cursor])).trans ctx.1,
      (ix _ (by decide : recvBaseReg ∉ [90,92,94,98,cursor])).trans ctx.2.1, ?_, ?_⟩
    · intro i h
      exact (ix i (fun hi => setup.scratch i hi h)).trans (index ctx h)
    · intro i lo hi
      exact (dat i lo hi).trans (ctx.2.2.2 i lo hi)
  have oddIndex (i : ℕ) (odd : i%2 = 1) : i ∉ [90,92,94,98,cursor] := by
    simp [cursor]
    omega
  have replyPtrApart : 98 ≠ cursor := by decide
  have xp : L.send ≤ ref.index 104 := setup.decodeRoom.2.trans ((Nat.le_add_right ..).trans setup.scaledRoom)
  have requestIx (i : ℕ) (hi : i ∉ [90,92,94,98,cursor]) : u.index i = m.index i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    exact rframe.2 i hi.1 hi.2.1 hi.2.2.1
  have uP : Persistent L ref u := move persist requestIx (by
    intro i lo hi
    exact rframe.1 i (by have h := setup.codec.dataLo; omega) (by have h := setup.codec.dataLo; omega)
      (Or.inl (by rw [index persist setup.scaledSaved]; omega)))
  have xready (i : Fin n) : u.data (ref.index 104+i.val) = x i := by
    simpa only [x, index persist setup.scaledSaved] using xu i
  let v := u.putIndex 98 (u.index 74)
  have bootRun : (Fragment.ofBlock (.op (.addrCopy 98 74))).Run (WidthPredicate W) u 1 v :=
    Fragment.Run.ofBlock (.op_addrCopy _ _ _ request.safe_end request.safe_end)
  let Inv (j : ℕ) (t : Mem) : Prop :=
    t.AllData (WidthPredicate W) ∧ Persistent L ref t ∧
    t.index cursor = j ∧ t.index 28 = s ∧ t.index 98 = ref.index 74+j ∧
    (∀ i : Fin n, t.data (ref.index 104+i.val) = x i) ∧
    (∀ i : Fin n, i.val < j → t.data (ref.index 74+i.val) =
      (V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits n C) p s a i : ℚ)) ∧
    ∀ i, 31 ≤ i → i%2 = 1 → t.index i = m.index i
  have init : Inv 0 (v.putIndex cursor 0) := by
    have one : Persistent L ref (v.putIndex cursor 0) :=
      move uP (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
                  simp [v, hi.2.2.2.1, hi.2.2.2.2]) (by intros; rfl)
    refine ⟨bootRun.safe_end, one, by simp, ?_, ?_, xready, ?_, ?_⟩
    · have eq := requestIx 28 (by decide)
      simpa [v, cursor, eq] using hs
    · simpa [v, cursor, index uP setup.codec.replySaved]
    · intro i hi; omega
    · intro i _ odd
      have free := oddIndex i odd
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
      simpa [v, free.2.2.2.1, free.2.2.2.2] using requestIx i (oddIndex i odd)
  let body := Fragment.seq eval
    (.seq (V5RowAffineRAM.replyFragment false) (.ofBlock (.op (.incr 98 98))))
  obtain ⟨t, loop, final⟩ := Fragment.Run.forRange_invariant cursor 76 n (T+(292*N+44)+1) body Inv
    v bootRun.safe_end init
    (fun j t h => ⟨h.1, h.2.2.1, count h.2.1⟩)
    (by
      intro j hj t h
      let i : Fin n := ⟨j,hj⟩
      obtain ⟨st, ctx, ptr, precision, outptr, xt, prev, odds⟩ := h
      obtain ⟨w, run, wctx, value, hval, iw, is, io, wx, wp, wo⟩ :=
        cell.run x i s t xBound xHeight st ctx ptr precision outptr xt
      have dest : w.index 98 = ref.index 74+j := io.trans outptr
      obtain ⟨z, reply, hz, frame⟩ := V5RowAffineRAM.replyGrid_correct
        (H := H) (N := N) (L := Lcap) false F a i w run.safe_end
        nPos nn ln bn hn cPos cBound hpB hsB (fit i) hval wide (by simp)
        (by simpa only [Bool.false_eq_true, ite_false] using value) (cap wctx)
        ((index wctx setup.biasSaved).trans setup.bias) (is.trans precision)
        ((index wctx setup.floorSaved).trans setup.floor)
      let finish := z.putIndex 98 (z.index 98+1)
      let after := finish.putIndex cursor (finish.index cursor+1)
      have bump : (Fragment.ofBlock (.op (.incr 98 98))).Run (WidthPredicate W) z 1 finish :=
        Fragment.Run.ofBlock (.op_incr _ _ _ reply.safe_end reply.safe_end)
      have zdata (k : ℕ) (k1 : 13 < k) (k2 : k ≠ ref.index 74+j) : z.data k = w.data k :=
        frame.1 k (Or.inr k1) (dest.symm ▸ k2)
      have aindex (k : ℕ) (hk : k ∉ [90,92,94,98,cursor]) : after.index k = w.index k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        exact (Memory.putIndex_ne _ hk.2.2.2.2 _).trans
          ((Memory.putIndex_ne _ hk.2.2.2.1 _).trans (frame.2 k hk.1 hk.2.2.1))
      have cache : Persistent L ref after := move wctx aindex (by
        intro k lo hi
        have hsend := setup.replyAfterSend
        have hmin := setup.codec.dataLo
        exact zdata k (by omega) (by omega))
      refine ⟨finish, run.seq (reply.seq bump), bump.safe_end, cache, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have eq := frame.2 cursor (by decide) (by decide)
        have eq' : finish.index cursor = z.index cursor := Memory.putIndex_ne _ (by decide) _
        change after.index cursor = j+1
        simp [after, eq', eq, iw, ptr]
      · change after.index 28 = s
        exact (aindex 28 (by decide)).trans (is.trans precision)
      · have eq := frame.2 98 (by decide) (by decide)
        change after.index 98 = ref.index 74+(j+1)
        simp [after, finish, replyPtrApart, eq, dest, Nat.add_assoc]
      · intro k
        have h := setup.replyBeforeScaled
        have hmin := setup.codec.replyLo
        exact (zdata _ (by omega) (by omega)).trans (wx k)
      · intro k prior
        by_cases atI : k = i
        · subst k
          simpa only [after, finish, Memory.putIndex_data, dest] using hz
        · have ne : k.val ≠ j := by
            intro eq
            exact atI (Fin.ext eq)
          have earlier : k.val < j := by omega
          have hmin := setup.codec.replyLo
          exact (zdata _ (by omega) (by omega)).trans ((wp _ earlier).trans (prev k earlier))
      · intro k hk odd
        exact (aindex k (oddIndex k odd)).trans ((wo k hk odd).trans (odds k hk odd)))
  obtain ⟨_, context, _, _, _, _, out, indices⟩ := final
  have cost : 13*N+7+(1+(n*(T+(292*N+44)+1+3)+2)) = clock n N T := by
    simp only [clock, show T+(292*N+44)+1+3 = T+292*N+48 by omega]
    omega
  have clockPos : 1 ≤ 1 + (dyadicQuery p s a).length +
      (V5NativeCallback.response (V5TrialDriver.replyGrid F C (V5TrialDriver.biasBits n C)) p s a).length := by omega
  have charge := Nat.mul_le_mul_left factor clockPos
  rw [Nat.mul_one] at charge
  exact ⟨t, (request.seq (bootRun.seq loop)).mono (cost.le.trans (time.trans charge)),
    context, fun i => out i i.isLt, indices⟩

end EF1FPO.ShortRows
