import SantaClaus.Hardness.CliqueScale
import SantaClaus.Applications.MinDecision
import SantaClaus.Applications.MinMargins

/-! Full grouping for Clique. The additive parameter reserve accounts for
both the approximation threshold and the time to compute it. -/
noncomputable section
namespace SantaClaus.MinGroup
open Trial Complexity
open scoped Classical

def CliqueReserve (good : Source → ℕ → ℕ → Prop) : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ s : Source, s.a = 6 → ∀ t H : ℕ, 1 ≤ t → F t ≤ H → good s t H

variable {good : Source → ℕ → ℕ → Prop} {d : ℕ}

theorem scheduleReserve (B : ℕ) : CliqueReserve (scheduleBudget B) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine ⟨fun t => B*t^6,Primrec.nat_mul.to_comp.comp (Computable.const _)
    (pow.to_comp.comp Computable.id (Computable.const 6)),?_⟩
  intro s ha t H _ h
  simpa [scheduleBudget,width,ha,← pow_mul] using h

theorem graphReserve {F : ℕ → ℕ} (h : Computable F) : CliqueReserve (graphBudget F) := by
  exact ⟨F,h,fun _ ha _ _ _ hF => ⟨ha,hF⟩⟩

set_option maxHeartbeats 1000000 in
-- uses: graph_read graph_exp computable_machine roundsLog_bounds roundsLog_eq
theorem cliquePlan (hd : d ≤ 3) (reserve : CliqueReserve good) (C : ℕ) :
    ∃ (H : CliqueInput → ℕ) (T : Scale CliqueInput), FPTClock T ∧
      T.Call cliqueBits (fun G => EqualityMachine.input (graph G) (graph G).k (H G)) ∧
      T.Small (fun G => (2:ℝ)^((C:ℝ)*H G)) ∧
      ∀ G, Allowed (graph G) d (graph G).k (H G) ∧ good (graph G) (graph G).k (H G) := by
  obtain ⟨F,hF,bound⟩ := reserve
  obtain ⟨R⟩ := graph_read
  let Z (k : ℕ) := F k + k^6
  let H (G : CliqueInput) := 24 * roundsLog (graph G).V + Z (graph G).k
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hZ : Computable Z := Primrec.nat_add.to_comp.comp hF
    (pow.to_comp.comp Computable.id (Computable.const 6))
  obtain ⟨M,δ,hδ,run⟩ := computable_machine hZ
  have hz : Computable (fun k => C*Z k) :=
    Primrec.nat_mul.to_comp.comp (Computable.const C) hZ
  obtain ⟨T,hT,hl,ht,hb⟩ := graph_exp (C*24) (H := fun G => C*H G)
    hz hδ (Computable.const 1) (fun G => by unfold H; rw [Nat.mul_add,Nat.mul_assoc])
  refine ⟨H,T,hT,?_,?_,?_⟩
  · have h₁ : T.Call cliqueBits (fun G => List.replicate (graph G).k true) :=
      Scale.fp hl R.k_fp.mem_FP (fun G => by rw [R.k_eq])
    have h₂ : T.Call (fun G => List.replicate (graph G).k true)
        (fun G => List.replicate (Z (graph G).k) true) := ⟨M,_,ht,fun _ => run _⟩
    have hlog : UnaryFn (fun w => roundsLog (R.V (frameBody w))) := by
      simp_rw [roundsLog_eq]
      exact (UnaryFn.const 2).clog ((UnaryFn.const 2).mul (R.V_fp.comp frameBody_fp))
    have height := ((UnaryFn.const 24).mul hlog).add (UnaryFn.length frameRest_fp)
    have inputs := Cobham.appendFn_mem_FP (frame_fp (mem_FP_comp frameBody_fp R.bits_fp))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP (R.k_fp.comp frameBody_fp)))
        (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP height)) (constFn_mem_FP [])))
    refine ((h₁.trans h₂).retain hl).map inputs ?_
    intro G
    simp only [Function.comp_apply,(frame_split _ _).1,(frame_split _ _).2,
      R.k_eq,R.V_eq,R.bits_eq,List.length_replicate]
    rfl
  · apply hb.mono
    intro G
    rw [← Nat.cast_mul,Real.rpow_natCast,Nat.cast_one,one_mul]
  · intro G
    let s := graph G
    have hpos : 1 ≤ s.k := R.start G
    have hdeg : s.a = 6 := R.degree G
    have large : s.k^6 ≤ H G :=
      (Nat.le_add_left _ (F s.k)).trans (Nat.le_add_left _ _)
    have hsmall : F s.k ≤ H G :=
      (Nat.le_add_right _ (s.k^6)).trans (Nat.le_add_left _ _)
    refine ⟨⟨R.valid G,hpos,le_rfl,(Nat.le_self_pow (by decide : 6 ≠ 0) _).trans large,
      ?_,?_⟩,bound s hdeg s.k (H G) hpos hsmall⟩
    · have hp : (s.k : ℝ) ≠ 0 := by positivity
      change 24 * ((s.k:ℝ)*lg (2*s.V)/s.k) ≤ (H G : ℝ)
      rw [mul_comm (s.k:ℝ),mul_div_cancel_right₀ _ hp]
      apply (mul_le_mul_of_nonneg_left (roundsLog_bounds (R.positive G)).2.1
        (by norm_num : (0:ℝ) ≤ 24)).trans
      exact_mod_cast Nat.le_add_right (24*roundsLog s.V) (Z s.k)
    · change width s s.k ^ d ≤ H G
      simp only [width,hdeg,show ¬ (6:ℕ) = 3 by decide,↓reduceIte,← pow_mul]
      exact (Nat.pow_le_pow_right hpos (by omega : 2*d ≤ 6)).trans large

-- uses: cliquePlan graph_yes
theorem clique (hd : d ≤ 3) (reserve : CliqueReserve good) (alg : Solves d good) :
    CliqueFPT := by
  obtain ⟨P,C,_,dec⟩ := alg
  obtain ⟨H,T,clock,prep,small,valid⟩ := cliquePlan hd reserve C
  have lookup : T.Call (fun G => EqualityMachine.input (graph G) (graph G).k (H G))
      (fun G => [decide (IsCliqueYes G)]) := by
    refine ⟨P,_,small,?_⟩
    intro G
    obtain ⟨b,run,hb⟩ := dec _ _ _ (valid G).1 (valid G).2
    have eq : b = decide (IsCliqueYes G) :=
      Bool.eq_iff_iff.mpr ((hb.trans (graph_yes G)).trans decide_eq_true_iff.symm)
    rw [eq] at run
    exact run
  obtain ⟨M,f,k,hf,run⟩ := clock _ (prep.trans lookup)
  exact ⟨M,f,k,hf,fun G => ⟨_,run G,decide_eq_true_iff.symm⟩⟩

end SantaClaus.MinGroup
