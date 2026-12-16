import SantaClaus.Hardness.ScanBounds
import SantaClaus.Hardness.Exhaustive
import SantaClaus.Hardness.GroupDecision

/-! Pass a successful integer threshold to the grouped approximation test.
Preprocessing has total polynomial cost even off the promise. On a passing
trial the grouped construction costs at most the unary trial length. -/
noncomputable section
namespace SantaClaus.Passing
open Complexity

def Grouping (M : Machine) (B C : ℕ) : Prop :=
  ∀ (s : SATInput) (t : ℕ), 1 ≤ t → t ≤ satSize s → t^4 ≤ satSize s →
    GroupingRun M C (.sat s) t ⌈(B : ℝ) * satSize s / t⌉₊ ((satSize s : ℝ) / t)

def prepare (B C : ℕ) (w : Word) :=
  let j := Nat.log 2 (frameSize w)
  let N := sourceCap (searchBody w) (j^4+1)
  let t := scanGroups C N j
  let H := (B*N+t-1)/t
  pack [pack [natBits 0,searchBody w],natBits t,natBits H]

variable {u : SizeMode} {α : ℕ → ℝ} {g : ℕ → ℕ} {M : Machine}
  {B C K N y m t : ℕ}

-- uses:
theorem ceil_div (L : ℕ) (ht : 1 ≤ t) :
    (L+t-1)/t = ⌈(L : ℝ)/t⌉₊ := by
  rw [← Nat.ceilDiv_eq_add_pred_div]
  have h (m : ℕ) : L ⌈/⌉ t ≤ m ↔ ⌈(L : ℝ)/t⌉₊ ≤ m := by
    rw [ceilDiv_le_iff_le_mul ht, Nat.ceil_le,div_le_iff₀ (by positivity : (0 : ℝ) < t),
      mul_comm t m]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

-- uses: frame_fp sourceCap_fp searchBody_fp
theorem prepare_fp (B C : ℕ) : prepare B C ∈ FP := by
  have j := (UnaryFn.const 2).log (UnaryFn.leadingTrueLength id_mem_FP)
  have n := sourceCap_fp searchBody_fp ((j.pow_const 4).add (UnaryFn.const 1))
  have t := ((((UnaryFn.const C).mul n).add j).sub (UnaryFn.const 1)).div j
  have H := ((((UnaryFn.const B).mul n).add t).sub (UnaryFn.const 1)).div t
  have nil := constFn_mem_FP ([] : Word)
  have s := Cobham.appendFn_mem_FP (constFn_mem_FP (frame (natBits 0)))
    (Cobham.appendFn_mem_FP (frame_fp searchBody_fp) nil)
  exact Cobham.appendFn_mem_FP (frame_fp s)
    (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP t))
      (Cobham.appendFn_mem_FP (frame_fp (bits_mem_FP H)) nil))

-- uses: searchBody_input sourceCap_sat ceil_div
theorem prepare_eq (s : SATInput) (B : ℕ) (hC : 1 ≤ C)
    (hp : ScanPass (scanConstant C) (satSize s) y m)
    (ht : 1 ≤ scanGroups C (satSize s) (Nat.log 2 y)) :
    let t := scanGroups C (satSize s) (Nat.log 2 y)
    prepare B C (searchInput (satBits s) y) =
      pack [(Source.sat s).bits,natBits t,natBits ⌈(B : ℝ)*satSize s/t⌉₊] := by
  obtain ⟨hj,hb⟩ := searchBody_input (satBits s) y
  have hK : 0 < scanConstant C := by unfold scanConstant; positivity
  have hn : satSize s ≤ (Nat.log 2 y)^4 := by
    apply le_trans _ hp
    exact ((Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hK)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  simp only [prepare,hj,hb,sourceCap_sat,min_eq_left (Nat.le_succ_of_le hn),
    ceil_div _ ht,Nat.cast_mul,Source.bits]

-- uses: scanGrouping_spec GroupDecision.testable
theorem trial (hG : Grouping M B C) (hC : 1 ≤ C)
    (hα : Factor α) (hmono : MonotoneOn α (Set.Ici 1))
    (s : SATInput) (hy : 2 ≤ y) (hm : ScanEstimate (α y) m)
    (hp : ScanPass (scanConstant C) (satSize s) y m) (hn : Nat.log 2 y ≤ satSize s) :
    let t := scanGroups C (satSize s) (Nat.log 2 y)
    1 ≤ t ∧ ∃ w, Runs M
      (pack [(Source.sat s).bits,natBits t,natBits ⌈(B : ℝ)*satSize s/t⌉₊]) w y ∧
      GroupDecision.Testable u α (satYes s) w := by
  rcases scanGrouping_spec hα hmono hC hy hm hp with h | ⟨ht,hk,h₄,hy',hg⟩
  · exact (not_lt_of_ge hn h).elim
  let t := scanGroups C (satSize s) (Nat.log 2 y)
  obtain ⟨w,hw,he⟩ := GroupDecision.testable (u := u) (α := α) (hG s t ht hk h₄)
    (fun n A hn hA _ hl ha => (hg n A hn hA hl ha).2)
  refine ⟨ht,w,hw.mono ?_,he⟩
  exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (y : ℝ))).mp hy'

-- uses: Runs.comp Runs.mono Runs.length_le
theorem trial_time {P : Machine} {a b w : Word} {D d : ℕ}
    (hy : y ≤ a.length)
    (hp : Runs P a b (D * ((a.length : ℝ)+1)^d)) (hg : Runs M b w y) :
    Runs (compose P M) a w ((2*D+2 : ℕ) * ((a.length : ℝ)+1)^(d+1)) := by
  have h₀ : (1 : ℝ) ≤ a.length + (1 : ℝ) := by simp
  have h₁ := pow_le_pow_right₀ h₀ (show 1 ≤ d+1 by omega)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ (show d ≤ d+1 by omega))
    (Nat.cast_nonneg D)
  rw [pow_one] at h₁
  have hy' : (y : ℝ) ≤ a.length := by exact_mod_cast hy
  apply (hp.comp hg).mono
  push_cast
  linarith only [hp.length_le,h₂,h₁,hy',h₀]

-- uses: trial prepare_fp prepare_eq trial_time runs_of_fp Poly.bind GroupDecision.decide
theorem large {X : Type} (s : X → SATInput) (y : X → ℕ)
    (hy : ∀ x, 2 ≤ y x) (hm : ∀ x, ScanEstimate (α (y x)) (g (y x)))
    (hp : ∀ x, ScanPass (scanConstant C) (satSize (s x)) (y x) (g (y x)))
    (hn : ∀ x, Nat.log 2 (y x) ≤ satSize (s x))
    (hG : Grouping M B C) (hC : 1 ≤ C) (hv : GroupDecision.Verifier)
    (ha : Approx u α) (hmono : MonotoneOn α (Set.Ici 1)) :
    Poly (fun x => searchInput (satBits (s x)) (y x)) (fun x => Exhaustive.answer (s x)) := by
  let input (x : X) := searchInput (satBits (s x)) (y x)
  let post (x : X) := GroupDecision.Testable u α (satYes (s x))
  have pre : Poly input post := by
    obtain ⟨P,D,d,hP⟩ := runs_of_fp (prepare_fp B C)
    refine ⟨compose P M,2*D+2,d+1,?_⟩
    intro x
    obtain ⟨ht,w,hw,h⟩ := trial (u := u) hG hC ha.1 hmono (s x) (hy x) (hm x) (hp x) (hn x)
    have hl : y x ≤ (input x).length := by simp [input,searchInput]
    have hr : Runs M (prepare B C (input x)) w (y x) := by
      unfold input
      rw [prepare_eq (s x) B hC (hp x) ht]
      exact hw
    exact ⟨w,trial_time hl (hP (input x)) hr,h⟩
  apply pre.bind
  exact GroupDecision.decide (X := {p : X × Word // post p.1 p.2})
    (enc := fun p => p.val.2) (target := fun p => satYes (s p.val.1))
    hv ha (fun p => p.property)

-- uses: large Exhaustive.withSmall
theorem solve (hG : Grouping M B C) (hC : 1 ≤ C)
    (hv : GroupDecision.Verifier) (ha : Approx u α) (hmono : MonotoneOn α (Set.Ici 1))
    (hg : ∀ y, 2 ≤ y → ScanEstimate (α y) (g y)) :
    PassingAlgorithm (scanConstant C) g := by
  let T := {p : ScanInput // trialPass (scanConstant C) g p}
  let s (p : T) := p.val.1
  let y (p : T) := p.val.2.val
  apply Exhaustive.withSmall s y
  let Z := {p : T // Nat.log 2 (y p) ≤ satSize (s p)}
  exact large (X := Z) (g := g) (C := C) (fun i => s i.val) (fun i => y i.val)
    (fun i => i.val.val.2.property) (fun i => hg _ i.val.val.2.property)
    (fun i => i.val.property) (fun i => i.property) hG hC hv ha hmono

end SantaClaus.Passing
