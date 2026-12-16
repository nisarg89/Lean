import SantaClaus.Hardness.SparseEstimate
import SantaClaus.Hardness.SparseVote

/-! A worst-case one-sided decision from a correct width-three traversal. -/
noncomputable section
namespace SantaClaus.Sparse
open Complexity
open scoped Classical

theorem overhead (A d D r : ℕ) :
    ∃ E e : ℕ, ∀ L N : ℕ,
      (A:ℝ) * ((L:ℝ)+D*((L:ℝ)+N+1)^r+1)^d ≤ E*((L:ℝ)+N+1)^e := by
  refine ⟨A*(D+1)^d,(r+1)*d,?_⟩
  intro L N
  let s := (L:ℝ)+N+1
  have hs : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have hL : (L:ℝ)+1 ≤ s := by unfold s; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hh := hL.trans (le_self_pow₀ hs (Nat.succ_ne_zero r))
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (Nat.le_succ r))
    (Nat.cast_nonneg (α := ℝ) D)
  have he : (L:ℝ)+D*s^r+1 ≤ ((D:ℝ)+1)*s^(r+1) := by
    rw [add_right_comm,add_mul,one_mul,add_comm ((L:ℝ)+1)]
    exact add_le_add ht hh
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)

theorem randomSolver (ht : Traversal) (ρ : ℝ) (hρ : 0 < ρ) (h₁ : ρ < 1)
    (h : RandomSATTime (fun n => (2 : ℝ) ^ ((n : ℝ) ^ ρ))) :
    ∃ (M : RandomMachine) (C d : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      ∀ (v : ℕ) (cs : List (List (Fin v × Bool))), (∀ c ∈ cs, c.length ≤ 3) →
        let s := SATInput.cnf v cs
        HaltsBy M (satBits s) ((2 : ℝ) ^ (C * (v : ℝ)^ρ) * ((satBits s).length + 1 : ℝ)^d) ∧
        OneSidedSC M (satBits s) (satYes s) := by
  obtain ⟨K,witness⟩ := ht
  obtain ⟨M,C,d,hs⟩ := h
  obtain ⟨e,he,hβ,hβ'⟩ := beta_exists hρ h₁
  obtain ⟨q,τ,J,_,hτ,hτ',hf,hd⟩ := fuel (beta e) (hρ.trans_le hβ) hβ' K (2^(C+d)) d
  obtain ⟨B,hB,ok⟩ := witness q
  have hb : FamilyFP B := hB
  obtain ⟨A,D,r,plan⟩ := plan_machine (checks_enough hb K q C d e he)
  obtain ⟨R,U,u,execute⟩ := paddedDecision (leafTest_fp M hb) A
  obtain ⟨E,a,hm⟩ := overhead U u D r
  obtain ⟨F,b,hu⟩ := hd E a
  refine ⟨R,F,b,τ,hτ,hτ',?_⟩
  intro v cs hw
  let src := SATInput.cnf v cs
  let x := satBits src
  obtain ⟨h₂,hv,hc,hmax⟩ := hf v
  have hk := bound_spec hρ hβ C d (total K q v) (by unfold total; omega)
  have hgood : ample B K q C d e x (J v) := by
    apply (enough_cnf B K q C d e v cs (J v)).mpr
    refine ⟨h₂,hv,(ok v cs hw (J v)).2 hv hc,?_⟩
    exact (Nat.cast_le (α := ℝ)).mp (hk.2.trans (hmax _ le_rfl))
  obtain ⟨j,hj,hr⟩ := plan x (J v) h₂ hgood
  obtain ⟨h₂',_,h₀,hlen⟩ := (enough_cnf B K q C d e v cs j).mp hj
  obtain ⟨L,hL,hiff,hsize⟩ := (ok v cs hw j).1 h₀
  change B x j = packet L at hL
  have hl : 0 < x.length := by simp [x,src,satBits]
  have hyes : satYes src → 1/((j:ℝ)+1) ≤ eventProb j (fun c => leafTest M B x j c = true) := by
    intro h
    obtain ⟨w,hw',hy⟩ := hiff.mp h
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast h₂'
    have ht : HaltsBy M (satBits w) j :=
      (hs w).1.mono ((hk.1 _ (hsize w hw')).trans (Nat.cast_le.mpr hlen))
    have hu' : 1/((j:ℝ)+1) ≤ 2/3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [leafTest,hL,decide_eq_true_eq]
    exact hu'.trans (positive_leaf hw' ht ((hs w).2.1 hy))
  have hno : ¬ satYes src → ∀ c, leafTest M B x j c ≠ true := by
    intro h
    have hn : ∀ w ∈ L, Mass M (satBits w) (· = [false]) = 1 := by
      intro w hw'
      exact (hs w).2.2 (fun hy => h (hiff.mpr ⟨w,hw',hy⟩))
    intro c
    simp only [leafTest,hL,ne_eq,decide_eq_true_eq]
    exact negative_leaf hn c
  obtain ⟨hdone,hy⟩ := execute x (satYes src) j j _ hr hyes hno
  exact ⟨hdone.mono ((hm x.length (J v)).trans (hu v _ hl)),hy⟩

end SantaClaus.Sparse
