import SantaClaus.Hardness.CliqueTrial
import Algorithms.SC.CliqueReduction

/-! The promised strict gap from the same full-grouping computation. -/
noncomputable section
namespace SantaClaus.Trial
open Complexity

def dummy : Inst := ⟨1,0,by decide,fun _ _ => 0,fun _ _ => le_rfl⟩

def emitPromise (z : Word) :=
  if (frameRest z).length = 0 then request dummy 1 else input true z

theorem emitPromise_fp : emitPromise ∈ FP := by
  exact (FPPred.eq (UnaryFn.length frameRest_fp) (UnaryFn.const 0)).ite_mem_FP
    (constFn_mem_FP _) (input_fp true)

set_option maxHeartbeats 700000 in
theorem promise_of_result {s : Source} {t H C : ℕ} {w : Word}
    (h : Result s C t H w) (hC : 0 < C) (ht : 1 ≤ t) (hr : reserve C s.a t 0 ≤ H) :
    let b := accuracy C s.a t
    ∃ y : PromiseInput, emitPromise (frame (natBits b) ++ w) = promiseBits y ∧
      promiseParam y ≤ b ∧ (s.yes → opt y.1 = 1) ∧ (¬s.yes → promiseNo y) := by
  dsimp only
  let b := accuracy C s.a t
  have hb : 0 < b := accuracy_pos hC ht
  rcases h with ⟨rfl,hn⟩ | ⟨I,A,rfl,_,_,ha,_,hs,hg,hy,hn⟩
  · refine ⟨⟨dummy,1⟩,?_,hb,fun h => False.elim (hn h),?_⟩
    · simp only [emitPromise,(frame_split _ _).2,List.length_nil,ite_true]
      rfl
    · intro _
      have hzero : opt dummy ≤ 0 := by
        apply Finset.sup'_le
        intro a _
        exact (Finset.inf'_le (util dummy a) (Finset.mem_univ ⟨0,dummy.hn⟩)).trans
          (by
            unfold util
            apply Finset.sum_nonpos
            intro j _
            exact Fin.elim0 j)
      exact lt_of_le_of_lt (Rat.cast_nonpos.mpr hzero)
        (show (0:ℝ) < (dummy.n:ℝ) ^ (-(1 / ((1:ℕ+).val : ℝ))) by simp [dummy])
  · refine ⟨⟨I,⟨b,hb⟩⟩,?_,le_rfl,hy,?_⟩
    · have hw : (pack [encode I,natBits A]).length ≠ 0 := by simp [pack,frame]
      simp only [emitPromise,input,(frame_split _ _).1,(frame_split _ _).2,ite_eq_right hw,
        ite_true]
      rw [show fieldAt (pack [encode I,natBits A]) 0 = encode I from
        fieldAt_pack [encode I,natBits A] 0 (by simp)]
      rfl
    · intro h
      have hh := (margin hC ht (sizeOfSC_pos .agents I) ha hr (hs .agents).1 (hs .agents).2 hg).2
      have hle : (I.n:ℝ) ^ (1 / (b:ℝ)) ≤ A := by
        change 2 * ((2:ℝ)^0 * (I.n:ℝ) ^ (1 / (b:ℝ))) ≤ _ at hh
        linarith [show (0:ℝ) ≤ (I.n:ℝ) ^ (1 / (b:ℝ)) by positivity]
      have hopt := Rat.cast_lt (K := ℝ) |>.mpr (hn h)
      push_cast at hopt
      change (opt I:ℝ) < (I.n:ℝ) ^ (-(1 / (b:ℝ)))
      rw [Real.rpow_neg (by positivity)]
      exact hopt.trans_le (one_div_le_one_div_of_le
        (Real.rpow_pos_of_pos (by exact_mod_cast I.hn : (0:ℝ)<I.n) _) hle |>.trans_eq
          (one_div _))

theorem promise_hard (B : Builder) :
    WHard promiseBits promiseParam (fun p => opt p.1 = 1) promiseNo := by
  obtain ⟨R⟩ := graph_read
  let Z : ℕ → ℕ := fun _ => 0
  have hz : Computable Z := Computable.const _
  obtain ⟨δ,hδ,run⟩ := prepare B R hz
  obtain ⟨T,hT,hl,hd,hc⟩ := fixed_scale B hz hδ hz 1
  have hb : T.Small (fun G => (2:ℝ)^(B.C * (timeHeight B Z G:ℝ))) := by
    simpa only [Z,Nat.cast_zero,zero_add,one_mul,mul_one,← Nat.cast_mul,Real.rpow_natCast] using hc
  obtain ⟨w,hw,hs⟩ := with_source (run T hl hd) (constructor_run B R Z) hb
  have hr (G : CliqueInput) : reserve B.C (graph G).a (graph G).k 0 ≤ timeHeight B Z G := by
    rw [R.degree G]
    exact Nat.le_add_left _ _
  choose y he hk hy hn using fun G => promise_of_result (hs G) B.pos (R.start G) (hr G)
  have out : T.Call cliqueBits (fun G => promiseBits (y G)) := hw.map emitPromise_fp he
  obtain ⟨M,f,d,hf,hM⟩ := hT _ out
  apply cliqueHard
  refine ⟨M,f,fun k => prefixMax (param B) (k+2),d,hf,
    (computable_prefixMax (param_comp B)).comp
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2)),?_⟩
  intro G
  exact ⟨y G,hM G,(hk G).trans (le_prefixMax (param B) (graph_range G).2.2.1),
    fun h => hy G ((graph_yes G).mpr h),fun h => hn G (fun j => h ((graph_yes G).mp j))⟩

end SantaClaus.Trial
